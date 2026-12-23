/-
The boundary circles of the auxiliary surface in the surface of a closure.
-/
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureSides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Rims

/-!
# Rims in closures

The closed surface of a closure of a sutured manifold contains the auxiliary surface twice, at the
top and at the bottom of the product.  Both times all boundary circles run round it in one
direction, because the sutures are oriented as the boundary of `R₊`.

## Main results

* `InstantonKnot.preservesAt_of_det_pos`: the orientation of a collared surface in terms of frames.
* `InstantonKnot.hasLocalSign_closureBand`: the bands of a closure keep the orientation.
* `InstantonKnot.hasRims_top`, `InstantonKnot.hasRims_bottom`.
-/

open Set Topology Module Manifold
open _root_.Orientation (finSumFinrankEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The standard basis of the product of the plane and the line. -/
private def spaceBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod (Basis.singleton (Fin 1) ℝ)).reindex
    (finSumFinEquiv (m := 2) (n := 1))

private theorem spaceBasis_inl (i : Fin 2) :
    spaceBasis (finSumFinEquiv (m := 2) (n := 1) (.inl i)) = (EuclideanSpace.single i 1, 0) := by
  rw [spaceBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp

private theorem spaceBasis_inr (i : Fin 1) :
    spaceBasis (finSumFinEquiv (m := 2) (n := 1) (.inr i)) = (0, 1) := by
  rw [spaceBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp

private theorem finrank_space : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self]

private theorem orientation_space (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ((Manifold.Orientation.euclidean 2).prod lineOrientation).toFun q =
      (spaceBasis.reindex (finCongr finrank_space.symm)).orientation := by
  have h := _root_.Orientation.prod_basis_orientation
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
  rw [Basis.orientation_reindex] at h
  refine h.trans ?_
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply]
  rcases s with i | j
  · have h1 : (finCongr finrank_space.symm).symm
        (finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (.inl i)) =
          finSumFinEquiv (m := 2) (n := 1) (.inl (finCongr finrank_euclideanSpace_fin i)) :=
      Fin.ext (by simp [finSumFinrankEquiv]; rfl)
    rw [h1, spaceBasis_inl]
    simp
  · have h1 : (finCongr finrank_space.symm).symm
        (finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (.inr j)) =
          finSumFinEquiv (m := 2) (n := 1) (.inr (finCongr (finrank_self ℝ) j)) :=
      Fin.ext (by simp [finSumFinrankEquiv]; rfl)
    rw [h1, spaceBasis_inr]
    simp

section Collar

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {u : S × ℝ → Y} {θ : Y → ℂ}

/-- The dual map does not change along the surface. -/
theorem IsDual.mfderiv_inl (hd : IsDual θ u) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (p : S) (w : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (p, 0))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (p, 0) ((w, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) = 0 := by
  have h1 : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun p' : S => (p', (0 : ℝ))) p :=
    (contMDiff_id.prodMk contMDiff_const (n := ∞)).mdifferentiable (by simp) p
  have h2 := hs.contMDiff.mdifferentiable (by simp) (p, (0 : ℝ))
  have h3 := hθ.mdifferentiable (by simp) (u (p, 0))
  have h4 : θ ∘ u ∘ (fun p' : S => (p', (0 : ℝ))) = fun _ => 1 :=
    funext fun p' => (hd.eq_one_iff _).2 ⟨p', rfl⟩
  have h5 := mfderiv_comp_apply p h3 (h2.comp p h1) w
  rw [h4, mfderiv_comp_apply p h2 h1, mfderiv_prod_left, mfderiv_const] at h5
  exact h5.symm

/-- The dual map grows along the lines of the collar. -/
theorem IsDual.mfderiv_inr_pos (hd : IsDual θ u) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hr : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (p : S) :
    0 < (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (p, 0))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (p, 0) ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))).im := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun t : ℝ => (p, t)) 0 :=
    (contMDiff_const.prodMk contMDiff_id (n := ∞)).mdifferentiable (by simp) 0
  have h2 := hs.contMDiff.mdifferentiable (by simp) (p, (0 : ℝ))
  have h3 := hθ.mdifferentiable (by simp) (u (p, 0))
  have h0 : θ (u (p, 0)) = 1 := (hd.eq_one_iff _).2 ⟨p, rfl⟩
  refine lt_of_le_of_ne ?_ fun he => ?_
  · have h4 := h3.comp (0 : ℝ) (h2.comp (0 : ℝ) h1)
    have h5 := (mfderiv_comp_apply (0 : ℝ) h3 (h2.comp (0 : ℝ) h1) (1 : ℝ)).trans
      (congrArg _ ((mfderiv_comp_apply (0 : ℝ) h2 h1 (1 : ℝ)).trans
        (congrArg _ (DFunLike.congr_fun mfderiv_prod_right _))))
    have h6 : HasDerivAt (fun t : ℝ => (θ (u (p, t))).im)
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (p, 0)) (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (p, 0)
          ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))).im 0 := by
      have h7 := (mdifferentiableAt_iff_differentiableAt.1 h4).hasDerivAt
      have h8 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h7
      refine h8.congr_deriv (congrArg Complex.im ?_)
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact h5
    refine ge_of_tendsto h6.tendsto_slope_zero_right ?_
    filter_upwards [hd.im_pos p, self_mem_nhdsWithin] with t ht (h0' : 0 < t)
    simp only [zero_add, h0, Complex.one_im, sub_zero, smul_eq_mul]
    positivity
  · refine hr _ h0 (ContinuousAlternatingMap.ext fun v => ?_)
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
    obtain ⟨⟨w, a⟩, hw⟩ := ((hs (p, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective (v 0)
    have hw' : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (p, 0) (w, a) = v 0 := hw
    have h7 : ((w, a) : EuclideanSpace ℝ (Fin 2) × ℝ) = (w, 0) + a • (0, 1) := by simp
    let Λ : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℂ :=
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (p, 0))).comp
        (show EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (p, 0))
    have h8 : Λ (w, a) = a • Λ (0, 1) := by
      rw [h7, map_add, map_smul, show Λ (w, 0) = 0 from hd.mfderiv_inl hθ hs p w, zero_add]
    have h9 : (Λ (w, a)).im = 0 := by
      rw [h8, Complex.smul_im, show (Λ (0, 1)).im = 0 from he.symm, smul_zero]
    rw [hv, angularForm_eq_im h0, ← hw']
    exact mul_eq_zero_of_right _ h9

/-- The derivative of a map of the plane to the surface at the standard frame, with the line. -/
private theorem mfderiv_prodMap_spaceBasis {K : EuclideanSpace ℝ (Fin 2) → S}
    {x : EuclideanSpace ℝ (Fin 2)} (hK : MDifferentiableAt (𝓡 2) (𝓡 2) K x) (i : Fin 3) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map K id) (x, (0 : ℝ)) (spaceBasis i) =
      (![(mfderiv (𝓡 2) (𝓡 2) K x (EuclideanSpace.single 0 1), 0),
        (mfderiv (𝓡 2) (𝓡 2) K x (EuclideanSpace.single 1 1), 0), (0, 1)] :
          Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) i := by
  have h1 := mfderiv_prodMap (p := (x, (0 : ℝ))) hK (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)))
  rw [h1, mfderiv_id]
  fin_cases i
  · exact (congrArg _ (spaceBasis_inl 0)).trans rfl
  · exact (congrArg _ (spaceBasis_inl 1)).trans rfl
  · refine (congrArg _ (spaceBasis_inr 0)).trans (Prod.ext ?_ rfl)
    exact map_zero (mfderiv (𝓡 2) (𝓡 2) K x)

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ Y] {oS : Manifold.Orientation (𝓡 2) S}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- A map of the plane to the surface keeps the orientation if its standard frame, followed by the
direction of the collar, is positive. -/
theorem preservesAt_of_det_pos {K : EuclideanSpace ℝ (Fin 2) → S} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod lineOrientation).Preserves oY u) (hK : MDifferentiableAt (𝓡 2) (𝓡 2) K x)
    (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (u (K x, 0))))
    (hb : oY.toFun (u (K x, 0)) =
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation)
    (hdet : 0 < b.det fun i => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (K x, 0)
      ((![(mfderiv (𝓡 2) (𝓡 2) K x (EuclideanSpace.single 0 1), 0),
        (mfderiv (𝓡 2) (𝓡 2) K x (EuclideanSpace.single 1 1), 0), (0, 1)] :
          Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) i)) :
    (Manifold.Orientation.euclidean 2).PreservesAt oS K x := by
  have h1 : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map K id) (x, (0 : ℝ)) :=
    hK.prodMap mdifferentiableAt_id
  have h2 := hs.contMDiff.mdifferentiable (by simp) (Prod.map K id (x, (0 : ℝ)))
  have h3 : ((Manifold.Orientation.euclidean 2).prod lineOrientation).PreservesAt oY
      (u ∘ Prod.map K id) (x, (0 : ℝ)) := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_space
      finrank_euclideanSpace_fin spaceBasis b (orientation_space _) hb ?_
    refine hdet.trans_eq (congrArg b.det (funext fun i => ?_))
    exact ((mfderiv_comp_apply (x, (0 : ℝ)) h2 h1 (spaceBasis i)).trans
      (congrArg _ (mfderiv_prodMap_spaceBasis hK i))).symm
  have h4 := Manifold.Orientation.PreservesAt.of_comp_left (ho _) h3 h2 h1
  obtain ⟨A, hA, -⟩ := id h4
  let A' : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := A
  have h5 (v : EuclideanSpace ℝ (Fin 2) × ℝ) : A' v = (mfderiv (𝓡 2) (𝓡 2) K x v.1, v.2) := by
    refine (hA v).trans ?_
    rw [mfderiv_prodMap (p := (x, (0 : ℝ))) hK mdifferentiableAt_id, mfderiv_id]
    rfl
  refine h4.fst_of_prodMap (Manifold.Orientation.preservesAt_id _ _)
    ⟨(injective_iff_map_eq_zero (mfderiv (𝓡 2) (𝓡 2) K x)).2 fun v hv => ?_, fun w => ?_⟩ hK
    mdifferentiableAt_id
  · exact (Prod.mk.inj ((A'.map_eq_zero_iff (x := (v, 0))).1 ((h5 _).trans (Prod.ext hv rfl)))).1
  · obtain ⟨v, hv⟩ := A'.surjective (w, 0)
    exact ⟨_, (Prod.mk.inj ((h5 v).symm.trans hv)).1⟩

end Collar

section Closure

open Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- Off the corners a positive frame of a sutured manifold is one of its closures. -/
theorem exists_closureBasis (C : γ.Closure oY) {m : M} (hm : m ∉ γ.corners)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) m} (hv : IsPositiveFrame o m v) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (C.inclM m)),
      (∀ i, b i = mfderiv (𝓡∂ 3) (𝓡 3) C.inclM m (v i)) ∧ oY.toFun (C.inclM m) =
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
  obtain ⟨c, hc, hco⟩ := hv
  obtain ⟨b, b', hb, hb', hbb⟩ := C.positive m hm
  let A := b.equiv b' (Equiv.refl _)
  have hA : ∀ w, A w = mfderiv (𝓡∂ 3) (𝓡 3) C.inclM m w := fun w => by
    have h : (A : _ →ₗ[ℝ] _) = (mfderiv (𝓡∂ 3) (𝓡 3) C.inclM m : _ →ₗ[ℝ] _) :=
      b.ext fun i => by
        show A (b i) = _
        rw [Basis.equiv_apply]
        exact hbb i
    exact DFunLike.congr_fun h w
  refine ⟨(c.map A).reindex (finCongr finrank_euclideanSpace_fin), fun i => ?_, ?_⟩
  · rw [Basis.reindex_apply, Basis.map_apply, hA, hc]
    rfl
  · rw [← hb', show b' = b.map A from Basis.eq_of_apply_eq fun i => by simp [A]]
    rw [Basis.orientation_map, hb, ← hco, ← Basis.orientation_map]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp

/-- A map that becomes smooth after a local diffeomorphism. -/
private theorem contMDiffAt_of_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H G N P : Type*} [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace P] [ChartedSpace G P]
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {K : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q] {j : N → P} {f : Q → N}
    {q : Q} (hj : IsLocalDiffeomorphAt I J ∞ j (f q)) (hf : ContinuousAt f q)
    (h : ContMDiffAt K J ∞ (j ∘ f) q) : ContMDiffAt K I ∞ f q := by
  refine (ContMDiffAt.comp q hj.localInverse_contMDiffAt h).congr_of_eventuallyEq ?_
  filter_upwards [hf.preimage_mem_nhds
    (hj.localInverse.open_target.mem_nhds hj.localInverse_mem_target)] with y hy
  exact (hj.localInverse_left_inv hy).symm

variable {S : Type} [TopologicalSpace S] {u : S × ℝ → Y} {i : Fin γ.numAnnuli}
  {κ : Circle × ℝ → S} {ε : ℝ}

/-- The band is continuous. -/
theorem continuousOn_closureBand (C : γ.Closure oY) (hu : IsOpenEmbedding u)
    (hκ : ∀ z, ∀ t ≥ 0, u (κ (z, t), 0) = C.inclM (γ.collar i (z, ε * (1 + t)))) :
    ContinuousOn κ {p | 0 ≤ p.2} := by
  have h0 : IsInducing fun p : S => u (p, 0) :=
    hu.isInducing.comp (IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst
      (by fun_prop)).isInducing
  refine h0.continuousOn_iff.2 (ContinuousOn.congr (f := fun p : Circle × ℝ =>
    C.inclM (γ.collar i (p.1, ε * (1 + p.2)))) ?_ fun p hp => hκ p.1 p.2 hp)
  exact (C.inclM.continuous.comp ((γ.collar i).contMDiff.continuous.comp
    (by fun_prop))).continuousOn

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {oS : Manifold.Orientation (𝓡 2) S}

/-- The determinant of a frame that is turned. -/
private theorem det_turned {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 3) ℝ V)
    (ε : ℝ) (n : V) : b.det ![b 1, ε • b 2, n] = ε * b.repr n 0 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  ring

/-- The velocity of the image of a curve in a vector space. -/
private theorem mfderiv_comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H N : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] {P : E → N} {g : ℝ → E}
    {f : ℝ → N} {v x : E} {s : ℝ} (hP : MDifferentiableAt 𝓘(ℝ, E) J P x) (hg : HasDerivAt g v s)
    (hx : g s = x) (hf : P ∘ g = f) :
    (show F from mfderiv 𝓘(ℝ, ℝ) J f s (1 : ℝ)) = mfderiv 𝓘(ℝ, E) J P x v := by
  subst hx hf
  refine (mfderiv_comp_apply s hP hg.differentiableAt.mdifferentiableAt (1 : ℝ)).trans
    (congrArg (mfderiv 𝓘(ℝ, E) J P (g s)) ?_)
  rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  exact one_smul ℝ v

/-- **The band keeps the orientation.** -/
theorem hasLocalSign_closureBand (C : γ.Closure oY) (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod lineOrientation).Preserves oY u) (hd : IsDual C.dual u) (hε : ε = 1 ∨ ε = -1)
    (hκ : ∀ z, ∀ t ≥ 0, u (κ (z, t), 0) = C.inclM (γ.collar i (z, ε * (1 + t))))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1)
    {ν : TangentSpace (𝓡∂ 3) (γ.collar i (Circle.exp (x 0), ε * (1 + x 1)))}
    (hν : Manifold.IsOutwardPointing (𝓡∂ 3) (γ.collar i (Circle.exp (x 0), ε * (1 + x 1))) ν)
    (hν' : 0 ≤ ε * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) C.dual
      (C.inclM (γ.collar i (Circle.exp (x 0), ε * (1 + x 1))))
        (mfderiv (𝓡∂ 3) (𝓡 3) C.inclM (γ.collar i (Circle.exp (x 0), ε * (1 + x 1))) ν)).im) :
    oS.HasLocalSign (fun x => κ (Circle.exp (x 0), x 1)) x 1 := by
  set K : EuclideanSpace ℝ (Fin 2) → S := fun x => κ (Circle.exp (x 0), x 1)
  let P : EuclideanSpace ℝ (Fin 2) → M := fun x => γ.collar i (Circle.exp (x 0), ε * (1 + x 1))
  have hP : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ P := by
    refine (γ.collar i).contMDiff.comp (ContMDiff.prodMk (contMDiff_circleExp.comp
      (ContDiff.contMDiff ?_)) (ContDiff.contMDiff ?_)) <;> fun_prop
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hKc : ContinuousOn K {x | 0 < x 1} := (continuousOn_closureBand C hu hκ).comp (by fun_prop)
    fun x (hx : 0 < x 1) => hx.le
  have he : ∀ x, 0 < x 1 → u (K x, 0) = C.inclM (P x) := fun x hx => hκ _ _ hx.le
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hc : P x ∉ γ.corners := fun h => collar_notMem_annuli i
    (by rw [abs_mul, hε1, one_mul, abs_of_pos (by linarith)]; linarith) (corners_subset_annuli h)
  have hi := contMDiffAt_inclM C hc
  have hG : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ (fun x => (K x, (0 : ℝ))) x := by
    refine contMDiffAt_of_comp (hs _) ((hKc.continuousAt (hU.mem_nhds hx)).prodMk
      continuousAt_const) ((hi.comp x (hP x)).congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds hx] with x' hx' using he x' hx'
  have hK : ContMDiffAt (𝓡 2) (𝓡 2) ∞ K x := contMDiffAt_fst.comp x hG
  have hKd := hK.mdifferentiableAt (by simp)
  have hPd := hP.mdifferentiable (by simp) x
  have hid := hi.mdifferentiableAt (by simp)
  have hud := hs.contMDiff.mdifferentiable (by simp) (K x, (0 : ℝ))
  -- the differentials of the two maps to the closure
  have hdu : ∀ v : EuclideanSpace ℝ (Fin 2), mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (K x, 0)
      ((mfderiv (𝓡 2) (𝓡 2) K x v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv (𝓡∂ 3) (𝓡 3) C.inclM (P x) (mfderiv (𝓡 2) (𝓡∂ 3) P x v) := fun v => by
    have h1 := mfderiv_comp_apply x hid hPd v
    have h2 : C.inclM ∘ P =ᶠ[𝓝 x] u ∘ fun x => (K x, (0 : ℝ)) := by
      filter_upwards [hU.mem_nhds hx] with x' hx' using (he x' hx').symm
    have h3 := mfderiv_comp_apply x hud (hKd.prodMk mdifferentiableAt_const) v
    rw [h2.mfderiv_eq] at h1
    rw [mfderiv_prodMk hKd mdifferentiableAt_const, mfderiv_const] at h3
    exact h3.symm.trans h1
  have hθ1 : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun s : ℝ => γ.collar i (Circle.exp (x 0) * Circle.exp s, ε * (1 + x 1))) 0 (1 : ℝ)) =
        mfderiv (𝓡 2) (𝓡∂ 3) P x (EuclideanSpace.single 0 1) := by
    refine mfderiv_comp_curve hPd (g := fun s : ℝ => x + s • EuclideanSpace.single 0 1)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x) (by simp)
      (funext fun s => ?_)
    simp [P, Circle.exp_add]
  have hθ2 : ε • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun s : ℝ => γ.collar i (Circle.exp (x 0), s)) (ε * (1 + x 1)) (1 : ℝ)) =
        mfderiv (𝓡 2) (𝓡∂ 3) P x (EuclideanSpace.single 1 1) := by
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [mfderiv_comp_curve hPd (v := ε • EuclideanSpace.single 1 1)
      (g := fun s : ℝ => x + (ε * s - (1 + x 1)) • EuclideanSpace.single 1 1) ?_ ?_
      (funext fun s => ?_)]
    · exact (congrArg (ε • ·) (map_smul (mfderiv (𝓡 2) (𝓡∂ 3) P x) ε _)).trans
        ((smul_smul ε ε _).trans ((congrArg (· • _) hε2).trans (one_smul ℝ _)))
    · simpa using ((((hasDerivAt_id (ε * (1 + x 1))).const_mul ε).sub_const (1 + x 1)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add x
    · rw [← mul_assoc, hε2, one_mul, sub_self, zero_smul, add_zero]
    · have h1 : ε * (1 + (x 1 + (ε * s - (1 + x 1)))) = s := by linear_combination s * hε2
      simp [P, h1]
  -- the frame of the closure
  obtain ⟨b, hb, hbo⟩ := exists_closureBasis C hc (γ.positive i _ _ ν hν)
  have hb1 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (K x, 0) ((mfderiv (𝓡 2) (𝓡 2) K x
      (EuclideanSpace.single 0 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = b 1 := by
    rw [hdu, hb]
    exact congrArg _ hθ1.symm
  have hb2 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (K x, 0) ((mfderiv (𝓡 2) (𝓡 2) K x
      (EuclideanSpace.single 1 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = ε • b 2 := by
    rw [hdu, hb]
    exact (congrArg _ hθ2.symm).trans (map_smul (mfderiv (𝓡∂ 3) (𝓡 3) C.inclM (P x)) ε _)
  let b' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b
  have hbo' : oY.toFun (u (K x, 0)) =
      (b'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation :=
    (congrArg (fun y => show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from oY.toFun y) (he x hx)).trans hbo
  -- the direction of the collar in this frame
  set n : EuclideanSpace ℝ (Fin 3) := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (K x, 0)
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  let Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := Complex.imCLM.comp
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) C.dual (u (K x, 0)))
  have hΛn : 0 < Λ n := hd.mfderiv_inr_pos C.contMDiff_dual C.dual_regular hs (K x)
  have hΛ0 : 0 ≤ ε * Λ (b' 0) := by
    refine hν'.trans_eq (congrArg (ε * ·) ?_)
    refine (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (show ℂ from
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) C.dual (C.inclM (P x)))
        w).im) (hb 0).symm).trans ?_
    exact congrArg (fun y => (show ℂ from (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) C.dual y) (b 0)).im) (he x hx).symm
  have hΛ1 : Λ (b' 1) = 0 := by
    rw [show b' 1 = _ from hb1.symm]
    exact congrArg Complex.im (hd.mfderiv_inl C.contMDiff_dual hs (K x) _)
  have hΛ2 : Λ (b' 2) = 0 := by
    have h1 : ε * Λ (b' 2) = 0 := by
      rw [← smul_eq_mul, ← map_smul, show ε • b' 2 = _ from hb2.symm]
      exact congrArg Complex.im (hd.mfderiv_inl C.contMDiff_dual hs (K x) _)
    exact (mul_eq_zero.1 h1).resolve_left (by rcases hε with rfl | rfl <;> norm_num)
  have hdet : 0 < ε * b'.repr n 0 := by
    have h1 : Λ n = b'.repr n 0 * Λ (b' 0) := by
      conv_lhs => rw [← b'.sum_repr n, map_sum, Fin.sum_univ_three]
      simp only [map_smul, smul_eq_mul, hΛ1, hΛ2, mul_zero, add_zero]
    rw [h1] at hΛn
    rcases hε with rfl | rfl
    · rw [one_mul] at hΛ0 ⊢
      exact (pos_iff_pos_of_mul_pos hΛn).2 (hΛ0.lt_of_ne' (right_ne_zero_of_mul hΛn.ne'))
    · rw [neg_one_mul, neg_nonneg] at hΛ0
      rw [neg_one_mul, neg_pos]
      exact (neg_iff_neg_of_mul_pos hΛn).2 (hΛ0.lt_of_ne (right_ne_zero_of_mul hΛn.ne'))
  have hKo : (Manifold.Orientation.euclidean 2).PreservesAt oS K x := by
    refine preservesAt_of_det_pos hs ho hKd b' hbo' (hdet.trans_eq ((det_turned b' ε n).symm.trans
      (congrArg b'.det (funext fun j => ?_))))
    fin_cases j
    exacts [hb1.symm, hb2.symm, rfl]
  refine Manifold.Orientation.HasLocalSign.comp_differentiable (f := id) (φ := K) continuousAt_id
    BoundarylessManifold.isInteriorPoint hKd ?_ hKo
    (Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) x (by simp))
  have hS : ∀ᶠ w in 𝓝 x, K w ∈ (extChartAt (𝓡 2) (K x)).source :=
    (hKc.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (extChartAt_source_mem_nhds (K x))
  show ∀ᶠ w in 𝓝 x, ContinuousAt (fun w => extChartAt (𝓡 2) (K x) (K w)) w
  filter_upwards [hS, hU.mem_nhds hx] with w hw hw'
  exact ((continuousOn_extChartAt _).continuousAt ((isOpen_extChartAt_source _).mem_nhds hw)).comp
    (hKc.continuousAt (hU.mem_nhds hw'))

/-- The bands of a closure at the height `ε` are rims. -/
private theorem hasRims_of_hasLocalSign (C : γ.Closure oY) (hu : IsOpenEmbedding u)
    (hε : ε = 1 ∨ ε = -1) {h : Icc (-1 : ℝ) 1} (hh : (h : ℝ) = ε) {j : C.T → S}
    {κ : Fin γ.numAnnuli → Circle × ℝ → S} (hj : ∀ y, u (j y, 0) = C.inclT (h, y))
    (hκ : ∀ i z, ∀ t ≥ 0, u (κ i (z, t), 0) = C.inclM (γ.collar i (z, ε * (1 + t))))
    (hs : ∀ i (x : EuclideanSpace ℝ (Fin 2)), 0 < x 1 →
      oS.HasLocalSign (fun x => κ i (Circle.exp (x 0), x 1)) x 1) :
    HasRims oS j C.edge κ := by
  have hu0 : IsEmbedding fun p : S => u (p, 0) :=
    hu.isEmbedding.comp (IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst
      (by fun_prop))
  have h1 : (∀ i z, ∀ t ≥ (0 : ℝ), ∀ i' z', ∀ t' ≥ (0 : ℝ),
      C.inclM (γ.collar i (z, ε * (1 + t))) = C.inclM (γ.collar i' (z', ε * (1 + t'))) →
        γ.collar i (z, ε * (1 + t)) = γ.collar i' (z', ε * (1 + t'))) ∧
      (Function.Injective fun y => C.inclT (h, y)) ∧ ∀ i z, ∀ t ≥ (0 : ℝ), ∀ y,
        C.inclM (γ.collar i (z, ε * (1 + t))) = C.inclT (h, y) →
          ∃ i' z', y = C.edge i' z' ∧ γ.collar i (z, ε * (1 + t)) = γ.collar i' (z', ε) := by
    rcases hε with rfl | rfl
    · have h2 : ∀ i z, ∀ t ≥ (0 : ℝ), γ.collar i (z, 1 * (1 + t)) ∉ γ.rMinus := fun i z t ht =>
        (γ.mem_rMinus_iff i _).not.2 (by simp only [not_le]; linarith)
      refine ⟨fun i z t ht i' z' t' ht' he =>
          C.injOn_inclM_plus (h2 i z t ht) (h2 i' z' t' ht') he,
        fun y y' he => (Prod.mk.inj (C.injOn_inclT_plus (x₁ := (h, y)) (x₂ := (h, y'))
          (by simp [hh]; norm_num) (by simp [hh]; norm_num) he)).2, fun i z t ht y he => ?_⟩
      obtain ⟨i', z', hy, hx⟩ := C.meet_plus _ (h2 i z t ht) h (by rw [hh]; norm_num) y he
      exact ⟨i', z', hy, hx.trans (by rw [hh])⟩
    · have h2 : ∀ i z, ∀ t ≥ (0 : ℝ), γ.collar i (z, -1 * (1 + t)) ∉ γ.rPlus := fun i z t ht =>
        (γ.mem_rPlus_iff i _).not.2 (by simp only [not_le]; linarith)
      refine ⟨fun i z t ht i' z' t' ht' he =>
          C.injOn_inclM_minus (h2 i z t ht) (h2 i' z' t' ht') he,
        fun y y' he => (Prod.mk.inj (C.injOn_inclT_minus (x₁ := (h, y)) (x₂ := (h, y'))
          (by simp [hh]; norm_num) (by simp [hh]; norm_num) he)).2, fun i z t ht y he => ?_⟩
      obtain ⟨i', z', hy, hx⟩ := C.meet_minus _ (h2 i z t ht) h (by rw [hh]; norm_num) y he
      exact ⟨i', z', hy, hx.trans (by rw [hh])⟩
  obtain ⟨hM, hT, hMT⟩ := h1
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hc : ∀ {i i'} {p p' : Circle × ℝ}, γ.collar i p = γ.collar i' p' → p = p' :=
    fun {i i' p p'} he => by
      obtain rfl : i = i' := by_contra fun hi => disjoint_left.1 (γ.collar_disjoint hi)
        (mem_range_self p) (he ▸ mem_range_self p')
      exact (γ.collar_isEmbedding i).injective he
  refine ⟨hu0.continuous_iff.2 ?_, fun y => ⟨univ, Filter.univ_mem, ?_⟩,
    fun i => continuousOn_closureBand C hu (hκ i), fun i => ?_, fun i z => ?_,
    fun i z => .of_forall ?_, hs⟩
  · exact (C.inclT.continuous.comp (by fun_prop : Continuous fun y => (h, y))).congr
      fun y => (hj y).symm
  · exact fun y _ y' _ he =>
      hT ((hj y).symm.trans ((congrArg (fun p => u (p, 0)) he).trans (hj y')))
  · rintro ⟨z, t⟩ ht ⟨z', t'⟩ ht' he
    have h2 := Prod.mk.inj (hc (hM i z t ht i z' t' ht' ((hκ i z t ht).symm.trans
      ((congrArg (fun p => u (p, 0)) he).trans (hκ i z' t' ht')))))
    exact Prod.ext h2.1 (add_left_cancel (mul_left_cancel₀ hε0 h2.2))
  · refine hu0.injective ((hκ i z 0 le_rfl).trans (Eq.trans ?_ (hj _).symm))
    rw [C.glue, hh, add_zero, mul_one]
  · rintro y ⟨z', t⟩ ht he
    obtain ⟨i', z'', -, hx⟩ := hMT i z' t (le_of_lt ht) y ((hκ i z' t (le_of_lt ht)).symm.trans
      ((congrArg (fun p => u (p, 0)) he).trans (hj y)))
    have h2 := (Prod.mk.inj (hc hx)).2
    have h3 : 1 + t = 1 := mul_left_cancel₀ hε0 (h2.trans (mul_one ε).symm)
    exact (show 0 < t from ht).ne' (by linarith)

/-- In the surface of a closure, the boundary circles of the auxiliary surface at the top run round
it in one direction. -/
theorem hasRims_top (C : γ.Closure oY) (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod Manifold.lineOrientation).Preserves oY u) (hd : IsDual C.dual u)
    {j : C.T → S} {κ : Fin γ.numAnnuli → Circle × ℝ → S}
    (hj : ∀ y, u (j y, 0) = C.inclT (⟨1, by norm_num⟩, y))
    (hκ : ∀ i z, ∀ t ≥ 0, u (κ i (z, t), 0) = C.inclM (γ.collar i (z, 1 + t))) :
    HasRims oS j C.edge κ := by
  have hκ' : ∀ i z, ∀ t ≥ 0, u (κ i (z, t), 0) = C.inclM (γ.collar i (z, 1 * (1 + t))) :=
    fun i z t ht => by rw [one_mul]; exact hκ i z t ht
  refine hasRims_of_hasLocalSign C hu (.inl rfl) rfl hj hκ' fun i x hx => ?_
  set m := γ.collar i (Circle.exp (x 0), 1 * (1 + x 1))
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
    (show (𝓡∂ 3).IsBoundaryPoint m from γ.collar_subset i (mem_range_self _))
  have hm : m ∈ γ.rPlus := (γ.mem_rPlus_iff i _).2 (by simp only; linarith)
  have hout := C.dual_outward m ⟨hm, collar_notMem_annuli i
    (by rw [one_mul, abs_of_pos] <;> linarith)⟩ ν hν
  rw [angularForm_eq_im ((C.dual_eq_one _).2 (.inl ⟨m, hm, rfl⟩))] at hout
  refine hasLocalSign_closureBand C hu hs ho hd (.inl rfl) (hκ' i) hx hν ?_
  rw [one_mul]
  exact ((pos_iff_pos_of_mul_pos hout).1 (by positivity)).le

/-- The same at the bottom. -/
theorem hasRims_bottom [T2Space Y] [CompactSpace S] [ConnectedSpace S] (hT : γ.tori = ∅)
    (C : γ.Closure oY)
    (hu : IsOpenEmbedding u) (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod Manifold.lineOrientation).Preserves oY u) (hd : IsDual C.dual u)
    {j : C.T → S} {κ : Fin γ.numAnnuli → Circle × ℝ → S}
    (hj : ∀ y, u (j y, 0) = C.inclT (⟨-1, by norm_num⟩, y))
    (hκ : ∀ i z, ∀ t ≥ 0, u (κ i (z, t), 0) = C.inclM (γ.collar i (z, -1 - t))) :
    HasRims oS j C.edge κ := by
  have hκ' : ∀ i z, ∀ t ≥ 0, u (κ i (z, t), 0) = C.inclM (γ.collar i (z, -1 * (1 + t))) :=
    fun i z t ht => by rw [neg_one_mul, neg_add']; exact hκ i z t ht
  refine hasRims_of_hasLocalSign C hu (.inr rfl) rfl hj hκ' fun i x hx => ?_
  set m := γ.collar i (Circle.exp (x 0), -1 * (1 + x 1))
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
    (show (𝓡∂ 3).IsBoundaryPoint m from γ.collar_subset i (mem_range_self _))
  have hmem : ∀ {m'}, m' ∈ γ.rMinus → C.dual (C.inclM m') = 1 := fun {m'} h =>
    (C.dual_eq_one _).2 (C.top_eq_bottom.superset (.inl ⟨m', h, rfl⟩))
  have hm : m ∈ γ.rMinus := (γ.mem_rMinus_iff i _).2 (by simp only; linarith)
  have hi := (contMDiffAt_inclM C fun h => collar_notMem_annuli i
    (p := (Circle.exp (x 0), -1 * (1 + x 1)))
    (by rw [neg_one_mul, abs_neg, abs_of_pos] <;> linarith)
    (corners_subset_annuli h)).mdifferentiableAt (by simp)
  have hθ := C.contMDiff_dual.mdifferentiable (by simp) (C.inclM m)
  refine hasLocalSign_closureBand C hu hs ho hd (.inr rfl) (hκ' i) hx hν ?_
  rw [neg_one_mul, neg_nonneg]
  by_contra hpos
  obtain ⟨f, g, h⟩ := exists_isHeight hT
  let F : M → ℝ := fun x => (C.dual (C.inclM x)).im
  have hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F m :=
    (Complex.imCLM.differentiableAt.mdifferentiableAt).comp m (hθ.comp m hi)
  have hFν : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F m ν) = (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) C.dual (C.inclM m) (mfderiv (𝓡∂ 3) (𝓡 3) C.inclM m ν)).im :=
    (mfderiv_im (hθ.comp m hi) ν).trans (congrArg Complex.im (mfderiv_comp_apply m hθ hi ν))
  have h1 := frequently_lt_of_isOutwardPointing hF hν ((not_le.1 hpos).trans_eq hFν.symm)
  have h2 := eventually_im_dual h i C (.refl C.T) hu hd (y := C.inclM m)
    (C.top_eq_bottom.superset (.inl ⟨m, hm, rfl⟩))
  obtain ⟨m', hlt, him, hf⟩ := (h1.and_eventually
    ((C.inclM.continuous.continuousAt.eventually h2).and
      (h.continuous.continuousAt.eventually (gt_mem_nhds (show f m < 0 by
        rw [(h.eq_neg_one_iff m).2 hm]; norm_num))))).exists
  have hF0 : F m = 0 := by rw [show F m = _ from congrArg Complex.im (hmem hm), Complex.one_im]
  rw [hF0] at hlt
  by_cases h3 : m' ∈ γ.rMinus
  · exact hlt.ne (by rw [show F m' = _ from congrArg Complex.im (hmem h3), Complex.one_im])
  · exact hlt.not_gt ((him (.inl m') rfl).2 hf fun h4 => h3 ((h.eq_neg_one_iff m').1 h4))

end Closure

end FurtherProofs.InstantonKnot
