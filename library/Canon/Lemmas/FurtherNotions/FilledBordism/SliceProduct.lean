import Canon.Lemmas.Bordism.Higher.StructureExtension
import Canon.Lemmas.Bordism.Higher.ZoomEdge
import Canon.Lemmas.FurtherNotions.FilledBordism.HalfSlice

/-!
# A bordism is joined to the product of its slice with an interval

## Main results

* `FurtherNotions.IsHalfSlice.isStructuredPlace`: the structure on the product of the half of a slice
  with a line.
-/

open Bundle Module Set Function Topology HigherBord FusionFieldTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Projection

variable {r n d l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l)

/-- The projection to the vertical tangent space is continuous in the point and the vector. -/
theorem continuous_proj_apply : Continuous fun w : σ.M × (Fin r → ℝ) × (Fin d → ℝ) =>
    ((StructureExtension.proj σ w.1 w.2 : verticalSpace σ.M w.1) : (Fin r → ℝ) × (Fin d → ℝ)) :=
  (euclid r d).symm.continuous.comp (((continuous_subtype_val.comp σ.continuous_gauss).comp
    continuous_fst).clm_apply ((euclid r d).continuous.comp continuous_snd))

end Projection

section Zoom

variable {r m : ℕ}

theorem dropHeight_addHeight (v : ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ) :
    dropHeight r m (addHeight r m v) = v.1 :=
  Prod.ext rfl (funext (addHeight_castSucc v))

/-- Zooming in all the way puts a point at the height `c`. -/
theorem zoom_last {l : ℕ} (x : HigherBord.Total r (m + 1) l) (c : ℝ) :
    x.zoom (fun _ => 1) c (Fin.last m) =
      (x.1, (addHeight r m (dropHeight r m (x.1, x.2.1), c)).2, x.2.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  induction i using Fin.lastCases with
  | last => simp [Total.zoom, addHeight_last]
  | cast i => simp [Total.zoom, addHeight_castSucc, dropHeight]

/-- The shear of the structure when zooming in all the way. -/
theorem add_smul_sub_single (v ξ : (Fin r → ℝ) × (Fin (m + 1) → ℝ)) :
    v + (1 * v.2 (Fin.last m)) • (ξ - (0, Pi.single (Fin.last m) 1)) =
      addHeight r m (dropHeight r m v, 0) + v.2 (Fin.last m) • ξ := by
  have h : v - v.2 (Fin.last m) • ((0, Pi.single (Fin.last m) 1) :
      (Fin r → ℝ) × (Fin (m + 1) → ℝ)) = addHeight r m (dropHeight r m v, 0) := by
    refine Prod.ext (by simp [addHeight_fst, dropHeight]) (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => simp [addHeight_last]
    | cast i => simp [addHeight_castSucc, dropHeight]
  rw [← h]
  module

end Zoom

variable {m r : ℕ} [NeZero m] {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E] {k : Fin (m + 1) → ℕ}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace m) W]
  [IsManifold (𝓡∂ m) ∞ W] {φ : Q → OrthonormalFrameB (m + 1) E}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E (r + 1) (m + 1) (m + 1) k 0} {c : ℝ}
  {o : Manifold.Orientation (𝓡∂ m) W} {j : W → (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)}

namespace IsHalfSlice

variable (h : IsHalfSlice φ σ c o j) {ξ : σ.M → (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)}

/-- The structure on the product of the half of a slice with a line: the field `ξ` is the direction
of the line. -/
def productMap (ξ : σ.M → (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) (x : W) :
    ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (σ.base (h.point x)) :=
  (σ.triv (h.point x)).toLinearMap.comp
    ((StructureExtension.proj σ.toPBordSimplex (h.point x)).comp
      (((addHeight (r + 1) m).toLinearMap.comp (LinearMap.inl ℝ _ _)).coprod
        (LinearMap.toSpanSingleton ℝ _ (ξ (h.point x)))))

theorem productMap_apply {x : W} {v : verticalSpace σ.M (h.point x)}
    {a : (Fin (r + 1) → ℝ) × (Fin m → ℝ)} {s : ℝ}
    (hv : addHeight (r + 1) m (a, 0) + s • ξ (h.point x) = v.1) :
    h.productMap ξ x (a, s) = σ.triv (h.point x) v := by
  change σ.triv (h.point x) (StructureExtension.proj σ.toPBordSimplex (h.point x)
    (addHeight (r + 1) m (a, 0) + s • ξ (h.point x))) = _
  rw [hv, StructureExtension.proj_apply]

theorem continuous_point : Continuous h.point :=
  (h.contMDiff.continuous.fst.prodMk (h.contMDiff.continuous.snd.prodMk
    continuous_const)).subtype_mk _

theorem continuous_productMap (hξ : Continuous ξ) :
    Continuous fun w : W × ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (σ.base (h.point w.1))
        (h.productMap ξ w.1 w.2) := by
  have h₁ : Continuous fun w : W × ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ => h.point w.1 :=
    h.continuous_point.comp continuous_fst
  have h₂ := (continuous_proj_apply σ.toPBordSimplex).comp (h₁.prodMk
    (((addHeight (r + 1) m).continuous.comp (continuous_snd.fst.prodMk
      (continuous_const (y := (0 : ℝ))))).add
      (continuous_snd.snd.smul (hξ.comp h₁))))
  exact σ.continuous_triv.comp (Continuous.subtype_mk (p := (· ∈ verticalBundle σ.M))
    ((continuous_subtype_val.comp h₁).prodMk h₂)
      fun w => ⟨(h.point w.1).2, (StructureExtension.proj σ.toPBordSimplex (h.point w.1) _).2⟩)

include h in
/-- The tangent vectors of the slice in terms of its embedding without the height. -/
theorem addHeight_mfderiv (x : W) (u : TangentSpace (𝓡∂ m) x) :
    addHeight (r + 1) m (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ))
      (dropHeight (r + 1) m ∘ j) x u, 0) =
        mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j x u := by
  have h₁ := addHeight_dropHeight
    (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j x u)
  rwa [h.mfderiv_last x u, ← h.mfderiv_dropHeight] at h₁

/-- The downward vector and a positive basis of the half of a slice go to a positive frame. -/
theorem exists_positiveFrame_productMap
    (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 (Fin.last m) = 1) (x : W)
    (b : Basis (Fin m) ℝ (TangentSpace (𝓡∂ m) x))
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ y : PositiveFrame φ, ∀ l, (⟨σ.base (h.point x), h.productMap ξ x ((Fin.cons (0, -1) fun a =>
      (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) (dropHeight (r + 1) m ∘ j) x (b a), 0) :
        Fin (m + 1) → ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ) l)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨y.proj, y.vec l⟩ := by
  obtain ⟨b₀, v, q, hb₀, hν, hv, hq⟩ := h.exists_frame_triv x
  obtain ⟨a, ha⟩ := exists_sum_smul_eq hq (-⟨ξ (h.point x), (hξ _).1⟩)
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Fin.cons a fun l => Fin.cons 0 fun i => b₀.repr (b l) i
  have hC : 0 < C.det := by
    have h₁ : C.det = a 0 * b₀.det b := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_]
      · have h₂ : C.submatrix (Fin.succAbove 0) Fin.succ = (b₀.toMatrix b).transpose := by
          ext l i
          simp [C, Basis.toMatrix_apply]
          rfl
        rw [h₂, Matrix.det_transpose, ← Basis.det_apply]
        simp [C]
      · simp [C]
    rw [h₁]
    refine mul_pos ?_ (EmbeddedFrames.det_pos_of_orientation_eq hb₀ hb)
    let f : verticalSpace σ.M (h.point x) →ₗ[ℝ] ℝ :=
      (heightCoord (r + 1) (Fin.last m)).toLinearMap.comp (Submodule.subtype _)
    have h₂ : a 0 * f (v 0) = -1 := by
      have h₃ := congrArg f ha
      rw [map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero, map_smul,
        map_neg] at h₃
      · exact h₃.trans (congrArg Neg.neg (hξ _).2)
      · rw [map_smul, hv]
        exact (congrArg _ (h.mfderiv_last x (b₀ i))).trans (smul_zero _)
    have h₃ : f (v 0) < 0 := hν
    nlinarith
  refine ⟨.ofCoord q C hC, fun l => Eq.trans ?_ (mk_sum_smul_eq hq (C l))⟩
  refine congrArg (fun e => (⟨σ.base (h.point x), e⟩ :
    TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) (h.productMap_apply ?_)
  refine l.cases ?_ fun l => ?_
  · refine Eq.trans ?_ (congrArg Subtype.val ha).symm
    change addHeight (r + 1) m 0 + (-1 : ℝ) • ξ (h.point x) = -ξ (h.point x)
    rw [map_zero, zero_add, neg_one_smul]
  · let D : TangentSpace (𝓡∂ m) x →ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
      (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j x).toLinearMap
    refine ((congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)).trans
      ((h.addHeight_mfderiv x (b l)).trans ?_)
    rw [Fin.sum_univ_succ, Submodule.coe_add, Submodule.coe_sum]
    change D (b l) = ((0 : ℝ) • v 0).1 + ∑ i, (b₀.repr (b l) i • v i.succ).1
    rw [zero_smul, Submodule.coe_zero, zero_add]
    conv_lhs => rw [← b₀.sum_repr (b l), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hv]
    rfl

/-- The half of a slice with the structure of the bordism, as a place of the manifold. -/
theorem isStructuredPlace [CompactSpace W] (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    {i : Fin (k (Fin.last m) + 1)} (ha : (σ.I (Fin.last m)).a i (ExtSimplex.vertex 0) ≤ c)
    (hb : c ≤ (σ.I (Fin.last m)).b i (ExtSimplex.vertex 0))
    (hbtw : ∀ x (i : Fin m), (σ.I i.castSucc).b 0 (ExtSimplex.vertex 0) < (j x).2 i.castSucc ∧
      (j x).2 i.castSucc < (σ.I i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0))
    (hξc : Continuous ξ)
    (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 (Fin.last m) = 1) :
    IsStructuredPlace φ o σ.I (dropHeight (r + 1) m ∘ j) (fun x => σ.base (h.point x))
      (h.productMap ξ) where
  isNeat := h.isNeat htr ha hb
  between := hbtw
  continuous := h.continuous_productMap hξc
  exists_positiveFrame := h.exists_positiveFrame_productMap hξ

/-- The value of the structure that zooms in all the way, at a point over the half of a slice. -/
theorem exists_total_zoom (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x) (w : W) (s : ℝ)
    (u : TangentSpace (𝓡∂ m) w) (e : ℝ) {x : HigherBord.Total (r + 1) (m + 1) 0}
    (hx : (x.1, x.2.1) = addHeight (r + 1) m (dropHeight (r + 1) m (j w), s))
    {v : (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hv : v = addHeight (r + 1) m (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ))
      (dropHeight (r + 1) m ∘ j) w u, e)) :
    ∃ (hx : x.zoom (fun _ => 1) c (Fin.last m) ∈ σ.M)
      (hv : v + (1 * v.2 (Fin.last m)) • (ξ ⟨_, hx⟩ - (0, Pi.single (Fin.last m) 1)) ∈
        verticalSpace σ.M (x.zoom (fun _ => 1) c (Fin.last m))),
      σ.total ⟨(x.zoom (fun _ => 1) c (Fin.last m), _), hx, hv⟩ =
        ⟨σ.base (h.point w), h.productMap ξ w
          (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) (dropHeight (r + 1) m ∘ j) w u,
            e)⟩ := by
  have hj := addHeight_dropHeight (j w)
  rw [(h.mem w).2.1] at hj
  have hpt : x.zoom (fun _ => 1) c (Fin.last m) = (h.point w).1 := by
    have h₁ : x.1 = (j w).1 := congrArg Prod.fst hx
    rw [zoom_last, hx, dropHeight_addHeight, h₁]
    exact Prod.ext rfl (Prod.ext (congrArg Prod.snd hj :) (Subsingleton.elim _ _))
  generalize x.zoom (fun _ => 1) c (Fin.last m) = y at hpt ⊢
  subst hpt
  have hvec : v + (1 * v.2 (Fin.last m)) • (ξ (h.point w) - (0, Pi.single (Fin.last m) 1)) =
      addHeight (r + 1) m (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ))
        (dropHeight (r + 1) m ∘ j) w u, 0) + e • ξ (h.point w) := by
    rw [add_smul_sub_single, hv, dropHeight_addHeight, addHeight_last]
  have hmem : v + (1 * v.2 (Fin.last m)) • (ξ (h.point w) - (0, Pi.single (Fin.last m) 1)) ∈
      verticalSpace σ.M (h.point w) := by
    rw [hvec, h.addHeight_mfderiv]
    exact Submodule.add_mem _ (h.mfderiv_mem w u) (Submodule.smul_mem _ _ (hξ _))
  exact ⟨(h.point w).2, hmem, congrArg (fun e => (⟨σ.base (h.point w), e⟩ :
    TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E))
      (h.productMap_apply (v := ⟨_, hmem⟩) hvec.symm).symm⟩

/-- The path that zooms in on the half of a slice ends at its product with an interval. -/
theorem preimage_zoomEdge_eq (hk : k (Fin.last m) = 0)
    (hc : c ∈ Ioo ((σ.I (Fin.last m)).a 0 (ExtSimplex.vertex 0))
      ((σ.I (Fin.last m)).b (Fin.last _) (ExtSimplex.vertex 0))) (hξc : Continuous ξ)
    (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 (Fin.last m) = 1) :
    GraphInf.map (fun _ : Fin (0 + 1) => (1 : Fin 2)) ⁻¹'
      ((σ.zoomEdge Fin.le_last hk hc hξc hξ).graphInf ∩ GraphInf.halfSpace _ E (m + 1) 1) =
    heightGraph σ.I (dropHeight (r + 1) m ∘ j) (fun x => σ.base (h.point x)) (h.productMap ξ) := by
  have hT : Real.smoothTransition ((ExtSimplex.map (fun _ : Fin (0 + 1) => (1 : Fin 2))
      (ExtSimplex.vertex 0)).1 1) = 1 := by
    rw [ExtSimplex.map_vertex]
    simp [ExtSimplex.vertex]
  ext z
  rw [mem_preimage, mem_inter_iff, σ.map_mem_graphInf_zoomEdge Fin.le_last hk hc hξc hξ hT]
  constructor
  · rintro ⟨⟨x, v, hx, hv, hb, rfl⟩, hz0⟩
    have hz := congrArg (fun x => x.2.1) (zoom_last x c)
    have hy : (x.1, (x.zoom (fun _ => 1) c (Fin.last m)).2.1) ∈
        {y | y ∈ bordismSlice σ.toPBordSimplex (Fin.last m) c ∧ 0 ≤ wallCoord (r + 1) (m + 1) y} :=
      ⟨⟨(congrArg (fun s => (x.1, (x.zoom (fun _ => 1) c (Fin.last m)).2.1, s) ∈ σ.M)
        (ExtSimplex.eq_vertex_zero x.2.2)).mp hx, (congrFun hz (Fin.last m)).trans
          (addHeight_last _)⟩, hz0.trans_eq (firstCoord_apply x.1).symm⟩
    obtain ⟨w, hw⟩ := h.range_eq.ge hy
    have hpt : x.zoom (fun _ => 1) c (Fin.last m) = (h.point w).1 :=
      Prod.ext (congrArg Prod.fst hw).symm
        (Prod.ext (congrArg Prod.snd hw).symm (Subsingleton.elim _ _))
    have hxw : (x.1, x.2.1) = addHeight (r + 1) m (dropHeight (r + 1) m (j w),
        x.2.1 (Fin.last m)) := by
      have hw₁ : j w = addHeight (r + 1) m (dropHeight (r + 1) m (x.1, x.2.1), c) :=
        hw.trans (Prod.ext rfl hz)
      rw [hw₁, dropHeight_addHeight]
      exact (addHeight_dropHeight _).symm
    have hv₁ := hv
    rw [add_smul_sub_single] at hv₁
    have hv₂ := Submodule.sub_mem _ hv₁
      (Submodule.smul_mem _ (v.2 (Fin.last m)) (hξ ⟨_, hx⟩).1)
    rw [add_sub_cancel_right, hpt] at hv₂
    obtain ⟨u, hu⟩ := h.exists_mfderiv_eq w hv₂ (addHeight_last _)
    have hvu : v = addHeight (r + 1) m (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ))
        (dropHeight (r + 1) m ∘ j) w u, v.2 (Fin.last m)) := by
      rw [h.mfderiv_dropHeight, hu, dropHeight_addHeight]
      exact (addHeight_dropHeight v).symm
    obtain ⟨hx', hv', ht⟩ := h.exists_total_zoom (fun x => (hξ x).1) w _ u _ hxw hvu
    have hx₀ : x = ((addHeight (r + 1) m (dropHeight (r + 1) m (j w), x.2.1 (Fin.last m))).1,
        (addHeight (r + 1) m (dropHeight (r + 1) m (j w), x.2.1 (Fin.last m))).2,
          ExtSimplex.vertex 0) :=
      Prod.ext (Prod.ext_iff.1 hxw).1
        (Prod.ext (Prod.ext_iff.1 hxw).2 (ExtSimplex.eq_vertex_zero _))
    exact ⟨w, x.2.1 (Fin.last m), u, v.2 (Fin.last m),
      (congrArg (fun x => x.2 ∈ boxFamily σ.I) hx₀).mp hb,
      Prod.ext (Prod.ext (congrArg Total.toInf hx₀)
        (congrArg (extendZeroProd (r + 1) (m + 1)) hvu)) ht⟩
  · rintro ⟨w, s, u, e, hb, rfl⟩
    obtain ⟨hx, hv, ht⟩ := h.exists_total_zoom (fun x => (hξ x).1) w s u e
      (x := ((addHeight (r + 1) m (dropHeight (r + 1) m (j w), s)).1,
        (addHeight (r + 1) m (dropHeight (r + 1) m (j w), s)).2, ExtSimplex.vertex 0)) rfl rfl
    exact ⟨⟨_, _, hx, hv, hb, Prod.ext rfl ht.symm⟩,
      (h.mem w).2.2.trans_eq (firstCoord_apply (j w).1)⟩

end IsHalfSlice

end FurtherNotions
