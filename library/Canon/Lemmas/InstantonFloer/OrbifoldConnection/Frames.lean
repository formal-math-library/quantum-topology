/-
Bundles with connection over convex open sets are product bundles.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Frames
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Product
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Frames over convex open sets

An oriented Euclidean bundle of rank three over a convex open set of Euclidean space has a global
smooth frame.  In this frame a connection is `d + B` with a matrix `B` of one-forms.

## Main results

* `InstantonWeb.SO3Connection.exists_global_frame`: global frames.
* `InstantonWeb.SO3Connection.exists_isPullback_chartProduct`: every bundle with connection over a
  convex open set is a product bundle.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace InstantonWeb

/-- A rotation as an isometry. -/
def IsRotation.toIsometry {T : End3} (hT : IsRotation T) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := T
  map_add' := map_add T
  map_smul' := map_smul T
  invFun := (star T : End3)
  left_inv v := congrArg (fun a : End3 => a v) hT.1
  right_inv v := congrArg (fun a : End3 => a v)
    (Unitary.mem_iff.1 (GaugeAnalysis.mem_unitary_of_isRotation hT)).2
  norm_map' v := by
    have h : inner ℝ (T v) (T v) = inner ℝ v v := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      exact congrArg (fun a : End3 => inner ℝ v (a v)) hT.1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact h)

/-- A rotation keeps the orientation. -/
theorem IsRotation.map_toIsometry {T : End3} (hT : IsRotation T) :
    Orientation.map (Fin 3) hT.toIsometry.toLinearEquiv standardOrientation =
      standardOrientation := by
  refine (Orientation.map_eq_iff_det_pos standardOrientation _ (by simp)).2 ?_
  have h : LinearMap.det (hT.toIsometry.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := hT.2
  rw [h]
  exact one_pos

namespace SO3Connection

section Orientation

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {o : Orientation ℝ X (Fin 3)} {o' : Orientation ℝ Y (Fin 3)} {o'' : Orientation ℝ Z (Fin 3)}

/-- The image of an orientation under a composite. -/
theorem map_trans_eq {A : X ≃ₗᵢ[ℝ] Y} {B : Y ≃ₗᵢ[ℝ] Z}
    (hA : Orientation.map (Fin 3) A.toLinearEquiv o = o')
    (hB : Orientation.map (Fin 3) B.toLinearEquiv o' = o'') :
    Orientation.map (Fin 3) (A.trans B).toLinearEquiv o = o'' := by
  rw [← hB, ← hA]
  exact Manifold.Orientation.map_trans_apply A.toLinearEquiv B.toLinearEquiv o

/-- The image of an orientation under an inverse. -/
theorem map_symm_eq {A : X ≃ₗᵢ[ℝ] Y} (hA : Orientation.map (Fin 3) A.toLinearEquiv o = o') :
    Orientation.map (Fin 3) A.symm.toLinearEquiv o' = o := by
  rw [← hA]
  exact (Orientation.map (Fin 3) A.toLinearEquiv).symm_apply_apply o

end Orientation

/-- Endomorphisms depend smoothly on a parameter if their values do. -/
theorem contMDiffAt_end {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {k : N → End3} {p : N}
    (h : ∀ u, ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q => k q u) p) :
    ContMDiffAt J 𝓘(ℝ, End3) ∞ k p := by
  let L (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] End3 :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.proj j)
  have h1 (j : Fin 3) : ContMDiffAt J 𝓘(ℝ, End3) ∞
      (fun q => L j (k q (EuclideanSpace.single j 1))) p :=
    (L j).contMDiff.contMDiffAt.comp p (h _)
  refine (((h1 0).add (h1 1)).add (h1 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => ContinuousLinearMap.ext fun u => ?_)
  conv_lhs => rw [eq_sum_single u, map_sum]
  simp only [map_smul, Fin.sum_univ_three]
  rfl

variable {n : ℕ} {D : TopologicalSpace.Opens (Coord n)} (W : SO3Connection 𝓘(ℝ, Coord n) D)

/-- Over a convex open set there is a global smooth oriented frame. -/
theorem exists_global_frame (hD : Convex ℝ (D : Set (Coord n))) :
    ∃ T : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre q, ∀ q,
      (∀ u, W.SmoothAt (fun q => T q u) q) ∧
      Orientation.map (Fin 3) (T q).toLinearEquiv standardOrientation = W.orientation q := by
  classical
  choose e he using W.exists_frame
  let P (a q : D) : Prop := (∀ u, W.SmoothAt (fun q => e a q u) q) ∧
    Orientation.map (Fin 3) (e a q).toLinearEquiv standardOrientation = W.orientation q
  let O (a : D) : Set D := interior {q | P a q}
  have hO (a : D) : a ∈ O a := mem_interior_iff_mem_nhds.2 (he a)
  have hO' {a q : D} (h : q ∈ O a) : P a q := interior_subset (s := {q | P a q}) h
  let U (a : D) : Set (Coord n) := (↑) '' O a
  have hU {a q : D} : (q : Coord n) ∈ U a ↔ q ∈ O a := by
    simp [U]
  let h (a b : D) (x : Coord n) : End3 :=
    if hx : x ∈ D then ((e a ⟨x, hx⟩).trans (e b ⟨x, hx⟩).symm : End3) else 1
  have hh (a b q : D) : h a b q = ((e a q).trans (e b q).symm : End3) := by
    simp only [h, dif_pos q.2]
  have hh' (a b q : D) (u : EuclideanSpace ℝ (Fin 3)) : h a b q u = (e b q).symm (e a q u) := by
    rw [hh]
    rfl
  have H : IsRotationCocycle (D : Set (Coord n)) U h := by
    refine ⟨fun a => D.isOpen.isOpenMap_subtype_val _ isOpen_interior, fun x hx => ?_, ?_, ?_, ?_⟩
    · exact mem_iUnion.2 ⟨⟨x, hx⟩, hU.2 (hO ⟨x, hx⟩)⟩
    · intro a b x hx ha hb
      lift x to D using hx
      rw [hh]
      exact isRotation_of_map_eq _ (map_trans_eq (hO' (hU.1 ha)).2 (map_symm_eq (hO' (hU.1 hb)).2))
    · intro a b c x hx ha hb hc
      lift x to D using hx
      refine ContinuousLinearMap.ext fun u => ?_
      show h b c x (h a b x u) = h a c x u
      rw [hh', hh', hh', LinearIsometryEquiv.apply_symm_apply]
    · intro a b x hx ha hb
      lift x to D using hx
      refine contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 (contMDiffAt_end fun u => ?_))
      simp only [hh']
      exact SmoothAt.coordinates (hO' (hU.1 hb)).1 ((hO' (hU.1 ha)).1 u)
  obtain ⟨f, hf⟩ := H.exists_frames D.isOpen hD
  have hR (q : D) : IsRotation (f q q) := (hf q q q.2 (hU.2 (hO q))).2.1
  refine ⟨fun q => (hR q).toIsometry.trans (e q q), fun q => ⟨fun u => ?_, ?_⟩⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun p : D => f q p u) q :=
      contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2
        ((hf q q q.2 (hU.2 (hO q))).1.clm_apply contDiffAt_const))
    refine ContMDiffAt.congr_of_eventuallyEq (SmoothAt.frame_apply (hO' (hO q)).1 h1) ?_
    filter_upwards [isOpen_interior.mem_nhds (hO q)] with p hp
    refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) p) ?_
    show e p p (f p p u) = e q p (f q p u)
    rw [(hf q p p.2 (hU.2 hp)).2.2 p (hU.2 (hO p))]
    exact (congrArg (e p p) (hh' q p p (f q p u))).trans (LinearIsometryEquiv.apply_symm_apply _ _)
  · exact map_trans_eq (hR q).map_toIsometry (hO' (hO q)).2

variable {W} {T : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre q}
  (hT : ∀ q u, W.SmoothAt (fun q => T q u) q)

/-- The form of the connection in a smooth frame. -/
def frameForm (x : D) (v : TangentSpace 𝓘(ℝ, Coord n) x) : End3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (T x).symm (W.cov (fun q => T q u) x v)
      map_add' := fun u w => by
        have h : (fun q => T q (u + w)) = (fun q => T q u) + fun q => T q w :=
          funext fun q => map_add (T q) u w
        rw [h, cov_add (hT x u) (hT x w), map_add]
      map_smul' := fun a u => by
        have h : (fun q => T q (a • u)) = a • fun q => T q u :=
          funext fun q => map_smul (T q) a u
        rw [h, cov_const_smul a (hT x u), map_smul]
        rfl }

/-- The form is skew. -/
theorem star_frameForm (x : D) (v : Coord n) : star (frameForm hT x v) = -frameForm hT x v := by
  refine ContinuousLinearMap.ext fun u => ext_inner_left ℝ fun w => ?_
  have h1 : MDifferentiableAt 𝓘(ℝ, Coord n) (𝓘(ℝ, Coord n).prod 𝓘(ℝ, Coord n))
      (fun y : D => TotalSpace.mk' (Coord n) y (ChernWeil.chartField 𝓘(ℝ, Coord n) x v y)) x :=
    ((ChernWeil.contMDiffOn_chartField x v).contMDiffAt ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, Coord n)) x))).mdifferentiableAt (by simp)
  have h2 := (CovariantDerivative.isMetricCompatible_iff _).1 W.isMetricCompatible h1
    (hT x w).mdifferentiableAt (hT x u).mdifferentiableAt
  have h3 : mvfderiv 𝓘(ℝ, Coord n) (fun y => inner ℝ (T y w) (T y u)) x
      (ChernWeil.chartField 𝓘(ℝ, Coord n) x v x) = 0 := by
    rw [show (fun y => inner ℝ (T y w) (T y u)) = fun _ => inner ℝ w u from
      funext fun y => (T y).inner_map_map w u]
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, Coord n)) (I' := 𝓘(ℝ, ℝ))) _
  have h4 (u : EuclideanSpace ℝ (Fin 3)) :
      W.cov (fun q => T q u) x (ChernWeil.chartField 𝓘(ℝ, Coord n) x v x) =
      T x (frameForm hT x v u) :=
    (congrArg (W.cov (fun q => T q u) x) (chartField_opens x x v)).trans
      ((T x).apply_symm_apply _).symm
  have h5 : inner ℝ (frameForm hT x v w) u + inner ℝ w (frameForm hT x v u) = 0 := by
    rw [← (T x).inner_map_map, ← (T x).inner_map_map w, ← h4, ← h4]
    exact h2.symm.trans h3
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  refine (eq_neg_of_add_eq_zero_left h5).trans ?_
  rw [← inner_neg_right]
  rfl

/-- The form is smooth. -/
theorem contMDiffAt_frameForm (x : D) (v : Coord n) :
    ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, End3) ∞ (fun y => frameForm hT y v) x := by
  refine contMDiffAt_end fun u => ?_
  have h1 : ContMDiffAt 𝓘(ℝ, Coord n)
      (𝓘(ℝ, Coord n).prod 𝓘(ℝ, Coord n →L[ℝ] EuclideanSpace ℝ (Fin 3))) ∞
      (fun y : D => TotalSpace.mk' (Coord n →L[ℝ] EuclideanSpace ℝ (Fin 3)) y
        (W.cov (fun q => T q u) y)) x :=
    (contMDiffOn_univ.1 (W.contMDiff_cov.contMDiff.contMDiff
      (contMDiffOn_univ.2 fun y => hT y u))) x
  have h2 : ContMDiffAt 𝓘(ℝ, Coord n) (𝓘(ℝ, Coord n).prod 𝓘(ℝ, Coord n)) ∞
      (fun y : D => TotalSpace.mk' (Coord n) y (ChernWeil.chartField 𝓘(ℝ, Coord n) x v y)) x :=
    (ChernWeil.contMDiffOn_chartField x v).contMDiffAt ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, Coord n)) x))
  have h3 := SmoothAt.coordinates (hT x) (h1.clm_bundle_apply h2)
  simp only [chartField_opens] at h3
  exact h3

variable (W) in
/-- **Over a convex open set** every bundle with connection is a product bundle. -/
theorem exists_isPullback_chartProduct (hD : Convex ℝ (D : Set (Coord n))) :
    ∃ (B : Coord n → Fin n → End3) (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) D)
      (hs : ∀ x μ, star (B x μ) = -B x μ) (T : ∀ x, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre x),
      (∀ x ∉ D, B x = 0) ∧ (∀ x u, W.SmoothAt (fun y => T y u) x) ∧
        (chartProduct D B hB hs).IsPullback W id T := by
  classical
  obtain ⟨T, hT'⟩ := W.exists_global_frame hD
  have hT : ∀ q u, W.SmoothAt (fun q => T q u) q := fun q => (hT' q).1
  let B (x : Coord n) (μ : Fin n) : End3 :=
    if hx : x ∈ D then frameForm hT ⟨x, hx⟩ (EuclideanSpace.single μ (1 : ℝ) : Coord n) else 0
  have hBx (x : D) (μ : Fin n) :
      B x μ = frameForm hT x (EuclideanSpace.single μ (1 : ℝ) : Coord n) := by
    simp only [B, dif_pos x.2]
  have hB (μ : Fin n) : ContDiffOn ℝ ∞ (fun x => B x μ) D := by
    intro x hx
    lift x to D using hx
    refine (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 ?_)).contDiffWithinAt
    simp only [hBx]
    exact contMDiffAt_frameForm hT x _
  have hs (x : Coord n) (μ : Fin n) : star (B x μ) = -B x μ := by
    by_cases hx : x ∈ D
    · lift x to D using hx
      rw [hBx]
      exact star_frameForm hT x _
    · rw [show B x μ = 0 from dif_neg hx, neg_zero]
      exact star_zero End3
  refine ⟨B, hB, hs, T, fun x hx => funext fun μ => dif_neg hx, hT, contMDiff_id,
    fun x => (hT' x).2, fun x => pullsBackAt_product_of_frame contMDiffAt_id (hT x) fun u => ?_⟩
  have h1 : (fun y => (T y).symm (T (id y) u)) = fun _ => u :=
    funext fun y => (T y).symm_apply_apply u
  have h2 (v : Coord n) : formOf B x v u = (T x).symm (W.cov (fun q => T q u) x v) := by
    let L : Coord n →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ((T x).symm : W.Fibre x →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (W.cov (fun q => T q u) x)
    have h : L v = ∑ μ, v μ • L (EuclideanSpace.single μ (1 : ℝ)) := by
      conv_lhs => rw [eq_sum_single v, map_sum]
      simp only [map_smul]
    refine Eq.trans ?_ h.symm
    rw [formOf_apply, _root_.sum_apply]
    exact Finset.sum_congr rfl fun μ _ => congrArg (v μ • · u) (hBx x μ)
  rw [h1]
  refine ⟨contMDiffAt_const, fun v => ?_⟩
  rw [mvfderiv_const_apply, zero_add]
  refine (congrArg (T x) (congrArg (formOf B x v) ((T x).symm_apply_apply u))).trans
    ((congrArg (T x) (h2 v)).trans (((T x).apply_symm_apply _).trans ?_))
  exact congrArg (W.cov _ x)
    (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, Coord n)) (x := x)) v).symm

end SO3Connection

end InstantonWeb

end
