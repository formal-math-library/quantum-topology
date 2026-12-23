/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.FHT.SplitClass
import Canon.Lemmas.KTheory.Sections.Fibre
import Mathlib.Analysis.Complex.Circle

/-!
# The class of a representation at a point

Over a point an idempotent matrix of compact operators at a frame, with a unitary representation
that moves the frame as the group does, has the image with the tensor product action.  Two
idempotents with images isomorphic to one representation are equivalent; so where the group has
no non-trivial continuous characters a representation has at most one class.

## Main results

* `KTheory.CompactOperatorBundle.equivalent_of_realisation`: equivalent idempotents.
* `KTheory.CompactOperatorBundle.IsSplitRepresentationClass.unique`: uniqueness of the class.
* `KTheory.CompactOperatorBundle.exists_isSplitRepresentationClass`: existence of the class.
* `KTheory.CompactOperatorBundle.existsUnique_isSplitRepresentationClass`: both, for a simply
  connected group.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] (σ : CompactOperatorBundle G Y H Q)

/-- The operator at a frame of a section with a unit adjoined. -/
def operatorAt (p : Q) : Unitization ℂ σ.sectionAlgebra →ₐ[ℂ] (H →L[ℂ] H) :=
  Unitization.lift
    { toFun := fun s => s.1 p
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

/-- The operator at a frame is the scalar plus the value. -/
theorem operatorAt_apply (p : Q) (x : Unitization ℂ σ.sectionAlgebra) :
    σ.operatorAt p x = algebraMap ℂ (H →L[ℂ] H) x.fst + x.snd.1 p := by
  simp [operatorAt, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]

/-- The operator of a section is its value. -/
theorem operatorAt_inr (p : Q) (s : σ.sectionAlgebra) :
    σ.operatorAt p (s : Unitization ℂ σ.sectionAlgebra) = s.1 p := by
  simp [operatorAt_apply]

/-- An element with a unit adjoined is determined, over a point, by its scalar and its operator. -/
theorem eq_of_operatorAt_eq [Subsingleton Y] (p : Q) {x y : Unitization ℂ σ.sectionAlgebra}
    (h₀ : x.fst = y.fst) (h : σ.operatorAt p x = σ.operatorAt p y) : x = y := by
  simp only [operatorAt_apply, h₀, add_right_inj] at h
  refine Unitization.ext h₀ (Subtype.ext (funext fun q => ?_))
  obtain ⟨u, rfl⟩ := σ.exists_act_eq p q (Subsingleton.elim _ _)
  rw [x.snd.2.2.2.1, y.snd.2.2.2.1, h]

/-- A unitary operator that moves a frame as a group element does conjugates the operator at the
frame of a translate. -/
theorem operatorAt_action {p : Q} {g : G} {u : unitary (H →L[ℂ] H)}
    (h : g • p = σ.act p u) (x : Unitization ℂ σ.sectionAlgebra) :
    σ.operatorAt p (σ.action g x) =
      (u : H →L[ℂ] H) * σ.operatorAt p x * star (u : H →L[ℂ] H) := by
  have hinv : g⁻¹ • p = σ.act p (star u) := by
    rw [inv_smul_eq_iff, σ.smul_act, h, σ.act_mul, Unitary.mul_star_self, σ.act_one]
  have hu : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem u.2
  induction x using Unitization.ind with
  | inl_add_inr c s =>
    have hc : σ.action g (Unitization.inl c + (s : Unitization ℂ σ.sectionAlgebra)) =
        Unitization.inl c + (σ.translate g s : Unitization ℂ σ.sectionAlgebra) := by
      simp [action, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
        Unitization.algebraMap_eq_inl]
    rw [hc, map_add, map_add, operatorAt_inr, operatorAt_inr,
      show σ.operatorAt p (Unitization.inl c) = algebraMap ℂ (H →L[ℂ] H) c from
        (σ.operatorAt p).commutes c, mul_add, add_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Algebra.commutes, mul_assoc, hu, mul_one]
    · show s.1 (g⁻¹ • p) = _
      rw [hinv, s.2.2.2.1, Unitary.coe_star, star_star]

variable {σ}

/-- Two representations that move one frame as the group does are equal, if the group has no
non-trivial continuous characters. -/
theorem eq_of_smul_eq_act (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) {p : Q}
    {π π' : G →* unitary (H →L[ℂ] H)} (hc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hc' : ∀ v : H, Continuous fun g => (π' g : H →L[ℂ] H) v)
    (hp : ∀ g, g • p = σ.act p (π g)) (hp' : ∀ g, g • p = σ.act p (π' g)) : π = π' := by
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have hz : ∀ g, ∃ z : ℂ, (π g : H →L[ℂ] H) = z • (π' g : H →L[ℂ] H) := fun g =>
    (σ.act_eq_act_iff p _ _).1 ((hp g).symm.trans (hp' g))
  choose z hz using hz
  have hzi : ∀ g, z g = inner ℂ ((π' g : H →L[ℂ] H) v) ((π g : H →L[ℂ] H) v) := fun g => by
    rw [hz, smul_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, Unitary.norm_map, hv]
    simp
  have hz1 : ∀ g, ‖z g‖ = 1 := fun g => by
    have h := congrArg (fun A : H →L[ℂ] H => ‖A v‖) (hz g)
    simpa [Unitary.norm_map, hv, norm_smul] using h.symm
  have hv0 : ∀ g, (π' g : H →L[ℂ] H) v ≠ 0 := fun g h => by
    have := Unitary.norm_map (π' g) v
    rw [h, hv, norm_zero] at this
    norm_num at this
  let χ : G →* Circle :=
    { toFun := fun g => ⟨z g, mem_sphere_zero_iff_norm.2 (hz1 g)⟩
      map_one' := Subtype.ext (by
        rw [Circle.coe_one]
        show z 1 = 1
        rw [hzi]
        simp [inner_self_eq_norm_sq_to_K, hv])
      map_mul' := fun g g' => Subtype.ext (smul_left_injective ℂ (hv0 (g * g')) (by
        show z (g * g') • _ = (z g * z g') • _
        have h1 : z (g * g') • (π' (g * g') : H →L[ℂ] H) v =
            (π g : H →L[ℂ] H) ((π g' : H →L[ℂ] H) v) := by
          rw [← smul_apply, ← hz, map_mul]
          rfl
        rw [h1, hz g, hz g', smul_apply, smul_apply, map_smul, smul_smul, map_mul]
        rfl)) }
  have hχ : Continuous χ :=
    (((hc' v).inner (hc v)).congr fun g => (hzi g).symm).subtype_mk _
  refine MonoidHom.ext fun g => Subtype.ext ?_
  have h1 : z g = 1 := congrArg Subtype.val (DFunLike.congr_fun (hchar χ hχ) g)
  rw [hz, h1, one_smul]


/-- The operator on `H^N` of a matrix with unit adjoined at a frame. -/
def matrixOperator {ι κ : Type*} [Fintype ι] (p : Q)
    (M : Matrix κ ι (Unitization ℂ σ.sectionAlgebra)) : (ι → H) →L[ℂ] (κ → H) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, (σ.operatorAt p (M i j)).comp (ContinuousLinearMap.proj j)

/-- The values of the operator of a matrix. -/
theorem matrixOperator_apply {ι κ : Type*} [Fintype ι] (p : Q)
    (M : Matrix κ ι (Unitization ℂ σ.sectionAlgebra)) (x : ι → H) (i : κ) :
    matrixOperator p M x i = ∑ j, σ.operatorAt p (M i j) (x j) := by
  simp [matrixOperator]

/-- The operator of a product of matrices is the composite. -/
theorem matrixOperator_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] (p : Q)
    (M : Matrix μ κ (Unitization ℂ σ.sectionAlgebra))
    (N : Matrix κ ι (Unitization ℂ σ.sectionAlgebra)) (x : ι → H) :
    matrixOperator p (M * N) x = matrixOperator p M (matrixOperator p N x) := by
  ext i
  simp only [matrixOperator_apply, Matrix.mul_apply, map_sum, map_mul, sum_apply,
    mul_apply_eq_comp]
  exact Finset.sum_comm

/-- A matrix without scalar part is determined, over a point, by its operator. -/
theorem eq_of_matrixOperator_eq [Subsingleton Y] {ι κ : Type*} [Fintype ι] [DecidableEq ι] (p : Q)
    {M N : Matrix κ ι (Unitization ℂ σ.sectionAlgebra)} (h₀ : ∀ i j, (M i j).fst = (N i j).fst)
    (h : ∀ x, matrixOperator p M x = matrixOperator p N x) : M = N := by
  refine Matrix.ext fun i j =>
    σ.eq_of_operatorAt_eq p (h₀ i j) (ContinuousLinearMap.ext fun v => ?_)
  have h' := congrFun (h (Pi.single j v)) i
  simp only [matrixOperator_apply] at h'
  rwa [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same] at h'

/-- The action `ρ ⊗ π` of the group on `H^N`. -/
def tensorAction {N : ℕ} (ρ : G →* Matrix (Fin N) (Fin N) ℂ) (π : G →* unitary (H →L[ℂ] H))
    (g : G) : (Fin N → H) →L[ℂ] (Fin N → H) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, ρ g i j • (π g : H →L[ℂ] H).comp (ContinuousLinearMap.proj j)

omit [TopologicalSpace G] [Nontrivial H] in
/-- The values of the action. -/
theorem tensorAction_apply {N : ℕ} (ρ : G →* Matrix (Fin N) (Fin N) ℂ)
    (π : G →* unitary (H →L[ℂ] H)) (g : G) (x : Fin N → H) (i : Fin N) :
    tensorAction ρ π g x i = ∑ j, ρ g i j • (π g : H →L[ℂ] H) (x j) := by
  simp [tensorAction]

/-- A matrix without scalar part intertwines exactly when its operator does. -/
theorem intertwines_iff [Subsingleton Y] {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = σ.act p (π g)) {N N' : ℕ} (ρ : G →* Matrix (Fin N) (Fin N) ℂ)
    (ρ' : G →* Matrix (Fin N') (Fin N') ℂ)
    {M : Matrix (Fin N') (Fin N) (Unitization ℂ σ.sectionAlgebra)} (h₀ : ∀ i j, (M i j).fst = 0) :
    (∀ g, (ρ' g).map (algebraMap ℂ (Unitization ℂ σ.sectionAlgebra)) * M.map (σ.action g) =
        M * (ρ g).map (algebraMap ℂ (Unitization ℂ σ.sectionAlgebra))) ↔
      ∀ g x, tensorAction ρ' π g (matrixOperator p M x) =
        matrixOperator p M (tensorAction ρ π g x) := by
  have hl : ∀ g x, matrixOperator p
      ((ρ' g).map (algebraMap ℂ (Unitization ℂ σ.sectionAlgebra)) * M.map (σ.action g))
      (fun i => (π g : H →L[ℂ] H) (x i)) = tensorAction ρ' π g (matrixOperator p M x) :=
      fun g x => by
    rw [matrixOperator_mul]
    ext i
    simp only [matrixOperator_apply, tensorAction_apply, Matrix.map_apply,
      σ.operatorAt_action (hπ g), mul_apply_eq_comp, star_apply_apply, map_sum,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply, one_apply_eq_self,
      Finset.smul_sum]
  have hr : ∀ g x, matrixOperator p (M * (ρ g).map (algebraMap ℂ (Unitization ℂ σ.sectionAlgebra)))
      (fun i => (π g : H →L[ℂ] H) (x i)) = matrixOperator p M (tensorAction ρ π g x) :=
      fun g x => by
    rw [matrixOperator_mul]
    congr 1
    ext i
    simp only [matrixOperator_apply, tensorAction_apply, Matrix.map_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply, one_apply_eq_self]
  refine ⟨fun h g x => by rw [← hl, h g, hr], fun h g => eq_of_matrixOperator_eq p (fun i j => ?_)
    fun x => ?_⟩
  · rw [← Unitization.fstHom_apply (R := ℂ), ← Unitization.fstHom_apply (R := ℂ),
      Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum, Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro b _
      simp [h₀]
    · intro b _
      rw [Matrix.map_apply (f := σ.action g), map_mul, σ.fstHom_action g (M b j)]
      simp [h₀]
  · have hx : x = fun i => (π g : H →L[ℂ] H) (star (π g : H →L[ℂ] H) (x i)) :=
      funext fun i => (apply_star_apply _ _).symm
    rw [hx, hl, hr, h]

/-- The idempotent of a class realises the representation. -/
theorem matrixOperator_idempotent (e : EquivariantIdempotent σ.action) (p : Q)
    (he : ∀ i j, (e.matrix i j).fst = 0) :
    (fun (x : Fin e.rank → H) i => ∑ j, (e.matrix i j).snd.1 p (x j)) =
      ⇑(matrixOperator p e.matrix) := by
  ext x i
  simp [matrixOperator_apply, operatorAt_apply, he]

/-- A map through a finite-dimensional space is the operator of a matrix of sections. -/
theorem exists_matrixOperator_eq [Subsingleton Y] {k : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (p : Q) (S : (ι → H) →L[ℂ] (Fin k → ℂ)) (T : (Fin k → ℂ) →L[ℂ] (κ → H)) :
    ∃ M : Matrix κ ι (Unitization ℂ σ.sectionAlgebra), (∀ i j, (M i j).fst = 0) ∧
      ∀ x, matrixOperator p M x = T (S x) := by
  have hex : ∀ i j, ∃ f : σ.Sections, σ.frameEval p f = ((ContinuousLinearMap.proj i).comp T).comp
      (S.comp (ContinuousLinearMap.single ℂ (fun _ : ι => H) j)) := fun i j =>
    σ.exists_frameEval_eq p ((isCompactOperator_of_locallyCompactSpace_dom
      (S.comp (ContinuousLinearMap.single ℂ (fun _ : ι => H) j))).clm_comp
        ((ContinuousLinearMap.proj i).comp T))
  choose f hf using hex
  refine ⟨Matrix.of fun i j => ((⟨⇑(f i j), (f i j).isSection⟩ : σ.sectionAlgebra) :
    Unitization ℂ σ.sectionAlgebra), fun _ _ => Unitization.fst_inr ℂ _,
    fun x => funext fun i => ?_⟩
  have h : ∀ j, (f i j) p (x j) = T (S (Pi.single j (x j))) i := fun j => by
    rw [show (f i j) p = _ from hf i j]
    simp
  simp only [matrixOperator_apply, Matrix.of_apply, operatorAt_inr]
  calc ∑ j, (f i j) p (x j) = T (S (∑ j, Pi.single j (x j))) i := by
        simp only [h, map_sum, Finset.sum_apply]
    _ = T (S x) i := by rw [Finset.univ_sum_single]

omit [CompleteSpace H] [Nontrivial H] in
/-- A linear map onto the range of an idempotent has a continuous left inverse on all of `H^N`. -/
theorem exists_coordinates {N k : ℕ} (E : (Fin N → H) →L[ℂ] (Fin N → H))
    (T : (Fin k → ℂ) →ₗ[ℂ] (Fin N → H)) (hT : Function.Injective T)
    (hr : Set.range T = Set.range E) :
    ∃ S : (Fin N → H) →L[ℂ] (Fin k → ℂ), ∀ x, T (S x) = E x := by
  let e := LinearEquiv.ofInjective T hT
  have hm : ∀ x, E x ∈ LinearMap.range T := fun x => by
    rw [← SetLike.mem_coe, LinearMap.coe_range, hr]
    exact ⟨x, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range T) := e.finiteDimensional
  refine ⟨(LinearMap.toContinuousLinearMap e.symm.toLinearMap).comp (E.codRestrict _ hm),
    fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨E x, hm x⟩)

/-- **Idempotents with images isomorphic to one representation are equivalent.** -/
theorem equivalent_of_realisation [Subsingleton Y] {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = σ.act p (π g)) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {e e' : EquivariantIdempotent σ.action}
    {T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)} {T' : (Fin k → ℂ) →ₗ[ℂ] (Fin e'.rank → H)}
    (he : ∀ i j, (e.matrix i j).fst = 0) (he' : ∀ i j, (e'.matrix i j).fst = 0)
    (hT : Function.Injective T) (hT' : Function.Injective T')
    (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hr' : Set.range T' = Set.range (matrixOperator p e'.matrix))
    (hV : ∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w))
    (hV' : ∀ g w, T' ((V g).mulVec w) = tensorAction e'.rep π g (T' w)) :
    e.Equivalent e' := by
  obtain ⟨S, hS⟩ := exists_coordinates _ T hT hr
  obtain ⟨S', hS'⟩ := exists_coordinates _ T' hT' hr'
  obtain ⟨u, hu0, hu⟩ := exists_matrixOperator_eq (σ := σ) p S (LinearMap.toContinuousLinearMap T')
  obtain ⟨v, hv0, hv⟩ := exists_matrixOperator_eq (σ := σ) p S' (LinearMap.toContinuousLinearMap T)
  simp only [LinearMap.coe_toContinuousLinearMap'] at hu hv
  have hfix : ∀ {N : ℕ} {M : Matrix (Fin N) (Fin N) (Unitization ℂ σ.sectionAlgebra)}
      {T : (Fin k → ℂ) →ₗ[ℂ] (Fin N → H)} {S : (Fin N → H) →L[ℂ] (Fin k → ℂ)},
      IsIdempotentElem M → Function.Injective T → Set.range T = Set.range (matrixOperator p M) →
      (∀ x, T (S x) = matrixOperator p M x) → ∀ w, S (T w) = w := by
    intro N M T S hM hT hr hS w
    refine hT ?_
    obtain ⟨x, hx⟩ : T w ∈ Set.range (matrixOperator p M) := hr ▸ ⟨w, rfl⟩
    rw [hS, ← hx, ← matrixOperator_mul, hM.eq]
  have hfst : ∀ {N N' N'' : ℕ} {M : Matrix (Fin N) (Fin N') (Unitization ℂ σ.sectionAlgebra)}
      {M' : Matrix (Fin N') (Fin N'') (Unitization ℂ σ.sectionAlgebra)},
      (∀ i j, (M i j).fst = 0) → ∀ i j, ((M * M') i j).fst = 0 := by
    intro N N' N'' M M' h i j
    rw [← Unitization.fstHom_apply (R := ℂ), Matrix.mul_apply, map_sum, Finset.sum_eq_zero]
    intro b _
    simp [h]
  have hequiv : ∀ {N N' : ℕ} {M : Matrix (Fin N) (Fin N) (Unitization ℂ σ.sectionAlgebra)}
      {ρ : G →* Matrix (Fin N) (Fin N) ℂ} {ρ' : G →* Matrix (Fin N') (Fin N') ℂ}
      {T : (Fin k → ℂ) →ₗ[ℂ] (Fin N → H)} {T' : (Fin k → ℂ) →ₗ[ℂ] (Fin N' → H)}
      {S : (Fin N → H) →L[ℂ] (Fin k → ℂ)},
      (∀ i j, (M i j).fst = 0) →
      (∀ g, (ρ g).map (algebraMap ℂ (Unitization ℂ σ.sectionAlgebra)) * M.map (σ.action g) =
        M * (ρ g).map (algebraMap ℂ (Unitization ℂ σ.sectionAlgebra))) →
      Function.Injective T → (∀ x, T (S x) = matrixOperator p M x) →
      (∀ g w, T ((V g).mulVec w) = tensorAction ρ π g (T w)) →
      (∀ g w, T' ((V g).mulVec w) = tensorAction ρ' π g (T' w)) →
      ∀ g x, tensorAction ρ' π g (T' (S x)) = T' (S (tensorAction ρ π g x)) := by
    intro N N' M ρ ρ' T T' S hM hMe hT hS hV hV' g x
    rw [← hV']
    refine congrArg T' (hT ?_)
    rw [hV, hS, hS, (intertwines_iff hπ ρ ρ hM).1 hMe]
  refine ⟨u, v, eq_of_matrixOperator_eq (σ := σ) p (fun i j => ((hfst hv0) i j).trans (he i j).symm)
    (fun x => ?_), eq_of_matrixOperator_eq (σ := σ) p
      (fun i j => ((hfst hu0) i j).trans (he' i j).symm)
    (fun x => ?_), (intertwines_iff hπ e.rep e'.rep hu0).2 fun g x => ?_,
    (intertwines_iff hπ e'.rep e.rep hv0).2 fun g x => ?_⟩
  · rw [matrixOperator_mul, hv, hu, hfix e'.isIdempotentElem hT' hr' hS', hS]
  · rw [matrixOperator_mul, hu, hv, hfix e.isIdempotentElem hT hr hS, hS']
  · rw [hu, hu]
    exact hequiv he e.equivariant hT hS hV hV' g x
  · rw [hv, hv]
    exact hequiv he' e'.equivariant hT' hS' hV' hV g x

/-- A class of a representation is realised at every frame, by every representation that moves
that frame as the group does, if the group has no non-trivial continuous characters. -/
theorem IsSplitRepresentationClass.exists_realisation {Z : Type*} [TopologicalSpace Z] [Unique Z]
    [MulAction G Z] [ContinuousSMul G Z] {σ : CompactOperatorBundle G Z H Q}
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {c : equivariantK0 σ.action}
    (h : σ.IsSplitRepresentationClass V c) {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g)) :
    ∃ (e : EquivariantIdempotent σ.action) (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)),
      (∀ i j, (e.matrix i j).fst = 0) ∧ c = equivariantK0.of e ∧ Function.Injective T ∧
      Set.range T = Set.range (matrixOperator p e.matrix) ∧
      ∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w) := by
  obtain ⟨p', π', e', T', hπc', hπ', he', rfl, hT', hr', hV'⟩ := h
  obtain ⟨w, rfl⟩ := σ.exists_act_eq p p' (Subsingleton.elim _ _)
  -- the second representation moves `p` as the first one does, up to a character, which is trivial
  let π₂ : G →* unitary (H →L[ℂ] H) :=
    { toFun := fun g => w * π' g * w⁻¹
      map_one' := by simp
      map_mul' := fun g g' => by simp [mul_assoc] }
  have hπ₂ : ∀ g, g • p = σ.act p (π₂ g) := fun g => by
    have h := congrArg (fun q => σ.act q w⁻¹) (hπ' g)
    simp only [σ.smul_act, σ.act_mul, mul_inv_cancel, σ.act_one] at h
    exact h
  have hπ₂c : ∀ v : H, Continuous fun g => (π₂ g : H →L[ℂ] H) v := fun v =>
    (w : H →L[ℂ] H).continuous.comp (hπc' _)
  have hsame : π₂ = π := eq_of_smul_eq_act hchar hπ₂c hπc hπ₂ hπ
  have hw : ∀ g, (π g : H →L[ℂ] H) * w = w * π' g := fun g => by
    rw [← hsame, ← Submonoid.coe_mul, ← Submonoid.coe_mul]
    exact congrArg Subtype.val (inv_mul_cancel_right _ _)
  have hop : ∀ (x : Fin e'.rank → H) i, matrixOperator (σ.act p w) e'.matrix x i =
      star (w : H →L[ℂ] H) (matrixOperator p e'.matrix (fun j => (w : H →L[ℂ] H) (x j)) i) :=
    fun x i => by
      simp only [matrixOperator_apply, operatorAt_apply, he', map_zero, zero_add, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(e'.matrix i j).snd.2.2.2.1]; rfl
  let T₂ : (Fin k → ℂ) →ₗ[ℂ] (Fin e'.rank → H) :=
    LinearMap.pi fun i => ((w : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ LinearMap.proj i ∘ₗ T'
  refine ⟨e', T₂, he', rfl, fun a b hab => hT' (funext fun i => ?_), ?_,
    fun g v => funext fun i => ?_⟩
  · have h := congrFun hab i
    have h' := congrArg (fun v => star (w : H →L[ℂ] H) v) h
    exact (star_apply_apply w _).symm.trans (h'.trans (star_apply_apply w _))
  · rw [matrixOperator_idempotent e' (σ.act p w) he'] at hr'
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨x, hx⟩ : T' v ∈ Set.range (matrixOperator (σ.act p w) e'.matrix) := hr' ▸ ⟨v, rfl⟩
      refine ⟨fun j => (w : H →L[ℂ] H) (x j), funext fun i => ?_⟩
      show _ = (w : H →L[ℂ] H) (T' v i)
      rw [← hx, hop, apply_star_apply]
    · rintro ⟨x, rfl⟩
      obtain ⟨v, hv⟩ : matrixOperator (σ.act p w) e'.matrix
          (fun j => star (w : H →L[ℂ] H) (x j)) ∈ Set.range T' := hr' ▸ ⟨_, rfl⟩
      refine ⟨v, funext fun i => ?_⟩
      show (w : H →L[ℂ] H) (T' v i) = _
      rw [hv, hop, apply_star_apply]
      simp only [apply_star_apply]
  · show (w : H →L[ℂ] H) (T' ((V g).mulVec v) i) = _
    rw [hV', tensorAction_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← mul_apply_eq_comp, ← hw]
    rfl

/-- **A representation has one class** over a point of a group without non-trivial continuous
characters. -/
theorem IsSplitRepresentationClass.unique {Z : Type*} [TopologicalSpace Z] [Unique Z]
    [MulAction G Z] [ContinuousSMul G Z] {σ : CompactOperatorBundle G Z H Q}
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {c c' : equivariantK0 σ.action}
    (h : σ.IsSplitRepresentationClass V c) (h' : σ.IsSplitRepresentationClass V c') : c = c' := by
  obtain ⟨p, π, e, T, hπc, hπ, he, rfl, hT, hr, hV⟩ := h
  obtain ⟨e', T', he', rfl, hT', hr', hV'⟩ := h'.exists_realisation hchar hπc hπ
  exact equivariantK0.of_eq_of_equivalent (equivalent_of_realisation hπ he he' hT hT'
    (hr.trans (congrArg Set.range (matrixOperator_idempotent e p he))) hr'
    (fun g v => funext fun i => (hV g v i).trans (tensorAction_apply _ _ _ _ _).symm) hV')

/-- A strongly continuous unitary representation of a compact group has orthonormal vectors
`b a` with `π g b c = ∑ d, ω g d c • b d` for a unitary continuous matrix representation `ω`. -/
theorem exists_orthonormal_invariant [IsTopologicalGroup G] [CompactSpace G]
    {π : G →* unitary (H →L[ℂ] H)} (hπ : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) :
    ∃ (m : ℕ) (b : Fin m → H) (ω : G →* Matrix (Fin m) (Fin m) ℂ),
      0 < m ∧ Orthonormal ℂ b ∧ Continuous ω ∧ (∀ g, ω g * star (ω g) = 1) ∧
        ∀ g c, (π g : H →L[ℂ] H) (b c) = ∑ d, ω g d c • b d := by
  let W : G →* (H →L[ℂ] H) := (Submonoid.subtype (unitary (H →L[ℂ] H))).comp π
  have hiso : ∀ g v, ‖W g v‖ = ‖v‖ := fun g v => Unitary.norm_map (π g) v
  obtain ⟨U, hU⟩ : ∃ U : FiniteInvariant W, U.1 ≠ ⊥ := by
    by_contra hno
    push Not at hno
    obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
    have h := topologicalClosure_iSup_finiteInvariant (W := W) hπ hiso
    simp only [hno, iSup_bot] at h
    have hz : f ∈ ((⊥ : Submodule ℂ H).topologicalClosure : Submodule ℂ H) := by rw [h]; trivial
    rw [(Submodule.closed_of_finiteDimensional (⊥ : Submodule ℂ H)).submodule_topologicalClosure_eq,
      Submodule.mem_bot] at hz
    simp [hz] at hf
  have : Nontrivial U.1 := Submodule.nontrivial_iff_ne_bot.2 hU
  let o := stdOrthonormalBasis ℂ U.1
  let R : G → U.1 →ₗ[ℂ] U.1 := fun g =>
    (W g : H →ₗ[ℂ] H).restrict fun v hv => U.2.2 g v hv
  let ω : G →* Matrix _ _ ℂ :=
    { toFun := fun g => LinearMap.toMatrix o.toBasis o.toBasis (R g)
      map_one' := by
        rw [show R 1 = LinearMap.id from LinearMap.ext fun v => Subtype.ext (by simp [R]),
          LinearMap.toMatrix_id]
      map_mul' := fun g g' => by
        rw [show R (g * g') = R g ∘ₗ R g' from LinearMap.ext fun v => Subtype.ext (by simp [R]),
          LinearMap.toMatrix_comp o.toBasis o.toBasis o.toBasis] }
  have hωe : ∀ g i j, ω g i j = inner ℂ (o i : H) (W g (o j : H)) := fun g i j => by
    show LinearMap.toMatrix o.toBasis o.toBasis (R g) i j = _
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hsum : ∀ g c, W g (o c : H) = ∑ d, ω g d c • (o d : H) := fun g c => by
    have h := congrArg Subtype.val (o.sum_repr' (R g (o c)))
    rw [Submodule.coe_sum] at h
    refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun d _ => ?_))
    · rfl
    · rw [Submodule.coe_smul, hωe]
      rfl
  have hon : Orthonormal ℂ fun a => (o a : H) := o.orthonormal.comp_linearIsometry U.1.subtypeₗᵢ
  refine ⟨Module.finrank ℂ U.1, fun a => (o a : H), ω, Module.finrank_pos, hon, ?_, fun g => ?_,
    hsum⟩
  · refine continuous_matrix fun i j => ?_
    simp only [hωe]
    exact continuous_const.inner (hπ _)
  · refine mul_eq_one_comm.1 (Matrix.ext fun i j => ?_)
    have h := orthonormal_iff_ite.1 hon i j
    rw [← inner_apply_apply hiso g, hsum, hsum, hon.inner_sum] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h

/-- **A continuous representation is the image of an idempotent** of the compact operators at a
frame.  Elements of the group that act by the same scalar on it and on the Hilbert space act
trivially on the index space. -/
theorem exists_equivariantIdempotent [IsTopologicalGroup G] [CompactSpace G] {Z : Type*}
    [TopologicalSpace Z] [Unique Z] [MulAction G Z] [ContinuousSMul G Z]
    {σ : CompactOperatorBundle G Z H Q} {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V) :
    ∃ (e : EquivariantIdempotent σ.action) (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)),
      (∀ i j, (e.matrix i j).fst = 0) ∧ Function.Injective T ∧
      Set.range T = Set.range (matrixOperator p e.matrix) ∧
      (∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w)) ∧
      ∀ g (z : ℂ), (π g : H →L[ℂ] H) = z • 1 → V g = z • 1 → e.rep g = 1 := by
  obtain ⟨m, b, ω, hm, hb, hωc, hωu, hωb⟩ := exists_orthonormal_invariant hπc
  let ix := (finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m))
  have hωs : ∀ g, star (ω g) * ω g = 1 := fun g => mul_eq_one_comm.1 (hωu g)
  let rep : G →* Matrix (Fin (k * m)) (Fin (k * m)) ℂ :=
    { toFun := fun g => Matrix.of fun x y =>
        V g (ix.symm x).1 (ix.symm y).1 * starRingEnd ℂ (ω g (ix.symm x).2 (ix.symm y).2)
      map_one' := Matrix.ext fun x y => by
        obtain ⟨⟨i, a⟩, rfl⟩ := ix.surjective x
        obtain ⟨⟨j, c⟩, rfl⟩ := ix.surjective y
        simp only [map_one, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.one_apply,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
        split_ifs <;> simp_all
      map_mul' := fun g g' => Matrix.ext fun x y => by
        obtain ⟨⟨i, a⟩, rfl⟩ := ix.surjective x
        obtain ⟨⟨j, c⟩, rfl⟩ := ix.surjective y
        simp only [map_mul, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply, map_sum]
        rw [← Equiv.sum_comp ix, Fintype.sum_prod_type, Finset.sum_mul_sum]
        simp only [Equiv.symm_apply_apply]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  have hex : ∀ x y : Fin (k * m), ∃ f : σ.Sections, σ.frameEval p f =
      (if (ix.symm x).1 = (ix.symm y).1 then (m : ℂ)⁻¹ else 0) •
        InnerProductSpace.rankOne ℂ (b (ix.symm x).2) (b (ix.symm y).2) := fun x y =>
    σ.exists_frameEval_eq p ((isCompactOperator_rankOne_apply _ _).smul _)
  choose f hf using hex
  let E : Matrix (Fin (k * m)) (Fin (k * m)) (Unitization ℂ σ.sectionAlgebra) :=
    Matrix.of fun x y => ((⟨⇑(f x y), (f x y).isSection⟩ : σ.sectionAlgebra) :
      Unitization ℂ σ.sectionAlgebra)
  have hE0 : ∀ x y, (E x y).fst = 0 := fun _ _ => Unitization.fst_inr ℂ _
  let coef : (Fin (k * m) → H) → Fin k → ℂ := fun v i => ∑ c, inner ℂ (b c) (v (ix (i, c)))
  let T : (Fin k → ℂ) →ₗ[ℂ] (Fin (k * m) → H) :=
    { toFun := fun w x => w (ix.symm x).1 • b (ix.symm x).2
      map_add' := fun w w' => funext fun x => add_smul _ _ _
      map_smul' := fun z w => funext fun x => mul_smul _ _ _ }
  have hEv : ∀ v, matrixOperator p E v = T ((m : ℂ)⁻¹ • coef v) := fun v => funext fun x => by
    obtain ⟨⟨i, a⟩, rfl⟩ := ix.surjective x
    rw [matrixOperator_apply, ← Equiv.sum_comp ix, Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun c _ => ?_) (by simp)]
    · simp only [E, Matrix.of_apply, operatorAt_inr]
      show ∑ c, σ.frameEval p (f (ix (i, a)) (ix (i, c))) (v (ix (i, c))) =
        ((m : ℂ)⁻¹ • coef v) (ix.symm (ix (i, a))).1 • b (ix.symm (ix (i, a))).2
      simp [hf, coef, Finset.mul_sum, Finset.sum_smul, smul_smul]
    · simp only [E, Matrix.of_apply, operatorAt_inr]
      show σ.frameEval p (f (ix (i, a)) (ix (j, c))) (v (ix (j, c))) = 0
      simp [hf, Ne.symm hj]
  have hT : Function.Injective T := fun w w' h => funext fun i => by
    have h' := congrFun h (ix (i, ⟨0, hm⟩))
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] at h'
    exact smul_left_injective ℂ (hb.ne_zero _) h'
  have hcT : ∀ w, (m : ℂ)⁻¹ • coef (T w) = w := fun w => funext fun i => by
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    simp only [coef, T, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, inner_smul_right,
      orthonormal_iff_ite.1 hb, if_true, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hTg : ∀ g w, T ((V g).mulVec w) = tensorAction rep π g (T w) := fun g w => funext fun x => by
    obtain ⟨⟨i, a⟩, rfl⟩ := ix.surjective x
    rw [tensorAction_apply, ← Equiv.sum_comp ix, Fintype.sum_prod_type]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, rep, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, Equiv.symm_apply_apply, map_smul, hωb, Finset.smul_sum, smul_smul,
      Matrix.mulVec, dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu : ∀ d, ∑ c, ω g d c * starRingEnd ℂ (ω g a c) = if d = a then 1 else 0 := fun d => by
      have h := congrFun (congrFun (hωu g) d) a
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [Finset.sum_comm]
    have h1 : ∀ d, ∑ c, (V g i j * starRingEnd ℂ (ω g a c) * (w j * ω g d c)) • b d =
        (V g i j * w j * if d = a then 1 else 0) • b d := fun d => by
      rw [← Finset.sum_smul, ← hu d, Finset.mul_sum]
      exact congrArg (fun z : ℂ => z • b d) (Finset.sum_congr rfl fun c _ => by ring)
    simp [h1]
  have hLg : ∀ g v, coef (tensorAction rep π g v) = (V g).mulVec (coef v) :=
      fun g v => funext fun i => by
    have hstar : ∀ c u, inner ℂ (b c) ((π g : H →L[ℂ] H) u) = ∑ e, ω g c e * inner ℂ (b e) u :=
      fun c u => by
        have hinv : star (π g : H →L[ℂ] H) (b c) = ∑ e, starRingEnd ℂ (ω g c e) • b e := by
          have h : ∑ e, starRingEnd ℂ (ω g c e) • (π g : H →L[ℂ] H) (b e) = b c := by
            simp only [hωb, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            have hu : ∀ d, ∑ e, starRingEnd ℂ (ω g c e) * ω g d e = if d = c then 1 else 0 :=
              fun d => by
                have h := congrFun (congrFun (hωu g) d) c
                simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
            simp [← Finset.sum_smul, hu]
          conv_lhs => rw [← h]
          simp only [map_sum, map_smul, star_apply_apply]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hinv,
          sum_inner]
        simp [inner_smul_left]
    simp only [coef, tensorAction_apply, inner_sum, inner_smul_right, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    rw [Finset.sum_comm, ← Equiv.sum_comp ix, Fintype.sum_prod_type]
    simp only [rep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Equiv.symm_apply_apply, hstar,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    have hu : ∀ e, ∑ c, starRingEnd ℂ (ω g c d) * ω g c e = if d = e then 1 else 0 := fun e => by
      have h := congrFun (congrFun (hωs g) d) e
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have h1 : ∀ e, ∑ c, V g i j * starRingEnd ℂ (ω g c d) *
        (ω g c e * inner ℂ (b e) (v (ix (j, d)))) =
        V g i j * inner ℂ (b e) (v (ix (j, d))) * if d = e then 1 else 0 := fun e => by
      rw [← hu e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp [h1]
  let e : EquivariantIdempotent σ.action :=
    { rank := k * m
      rep := rep
      continuous_rep := continuous_matrix fun x y =>
        (hV.matrix_elem _ _).mul (Complex.continuous_conj.comp (hωc.matrix_elem _ _))
      matrix := E
      isIdempotentElem := eq_of_matrixOperator_eq (σ := σ) p (fun x y => by
          rw [← Unitization.fstHom_apply (R := ℂ), Matrix.mul_apply, map_sum,
            Finset.sum_eq_zero fun z _ => by simp [hE0], hE0])
        fun v => by rw [matrixOperator_mul, hEv, hEv, hcT]
      equivariant := (intertwines_iff hπ rep rep hE0).2 fun g v => by
        rw [hEv, hEv, hLg, ← hTg, Matrix.mulVec_smul] }
  have hr : Set.range T = Set.range (matrixOperator p E) :=
    Set.ext fun y => ⟨fun ⟨w, hw⟩ => ⟨T w, by rw [hEv, hcT]; exact hw⟩,
      fun ⟨v, hv⟩ => ⟨_, (hEv v).symm.trans hv⟩⟩
  have htriv : ∀ g (z : ℂ), (π g : H →L[ℂ] H) = z • 1 → V g = z • 1 → rep g = 1 :=
      fun g z hz hz' => by
    have hω : ω g = z • 1 := Matrix.ext fun a c => by
      have h := congrArg (inner ℂ (b a)) (hωb g c)
      rw [hz, hb.inner_right_fintype, smul_apply, one_apply_eq_self, inner_smul_right,
        orthonormal_iff_ite.1 hb] at h
      rw [← h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hzz : starRingEnd ℂ z * z = 1 := by
      have h := congrFun (congrFun (hωu g) ⟨0, hm⟩) ⟨0, hm⟩
      simpa [hω] using h
    refine Matrix.ext fun x y => ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := ix.surjective x
    obtain ⟨⟨j, c⟩, rfl⟩ := ix.surjective y
    simp only [rep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Equiv.symm_apply_apply,
      hω, hz', Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all [mul_comm]
  exact ⟨e, T, hE0, hT, hr, hTg, htriv⟩

/-- The class of a continuous representation exists. -/
theorem exists_isSplitRepresentationClass [IsTopologicalGroup G] [CompactSpace G] {Z : Type*}
    [TopologicalSpace Z] [Unique Z] [MulAction G Z] [ContinuousSMul G Z]
    {σ : CompactOperatorBundle G Z H Q} {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V) :
    ∃ c, σ.IsSplitRepresentationClass V c := by
  obtain ⟨e, T, he, hT, hr, hVT, -⟩ := exists_equivariantIdempotent hπc hπ V hV
  exact ⟨_, p, π, e, T, hπc, hπ, he, rfl, hT,
    hr.trans (congrArg Set.range (matrixOperator_idempotent e p he)).symm,
    fun g w x => (congrFun (hVT g w) x).trans (tensorAction_apply e.rep π g (T w) x)⟩

/-- **A continuous representation of a simply connected compact group has exactly one class** at
a point. -/
theorem existsUnique_isSplitRepresentationClass [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] {Z : Type*}
    [TopologicalSpace Z] [Unique Z] [MulAction G Z] [ContinuousSMul G Z]
    (σ : CompactOperatorBundle G Z H Q) {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ)
    (hV : Continuous V) : ∃! c, σ.IsSplitRepresentationClass V c := by
  obtain ⟨p, -⟩ := σ.surjective_proj default
  obtain ⟨π, hπc, hπ⟩ := σ.exists_splitting p fun _ => Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := exists_isSplitRepresentationClass hπc hπ V hV
  exact ⟨c, hc, fun c' hc' => hc'.unique (fun _ hχ => monoidHom_circle_eq_one hχ) hc⟩

end KTheory.CompactOperatorBundle
