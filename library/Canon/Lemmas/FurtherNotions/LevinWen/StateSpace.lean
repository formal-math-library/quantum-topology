import Canon.Lemmas.FurtherNotions.LevinWen.FixedStates
import Canon.StringNet.KirillovComparison

/-!
# The string nets of the states of the Levin–Wen model

A state of the Levin–Wen model is a combination of string nets on the 1-skeleton, where
configurations with defects count as zero. On these string nets the Hamiltonian is the sum of the
`1 - B_p`, for the plaquette operators `B_p` of string nets. So the model without defects is the
Levin–Wen model on the state space of the dual map.

## Main definitions

* `FurtherNotions.LevinWen.netMap`: the string net of a state.

## Main results

* `FurtherNotions.LevinWen.netMap_latticeHamiltonian`: the Hamiltonian on string nets.
* `FurtherNotions.LevinWen.bijective_toClosed_netMap`: the states of energy zero.
* `FurtherNotions.LevinWen.exists_intertwiner_levinWenHamiltonian`: the Hamiltonian on the state space.
-/

universe v u

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat StringNet FurtherTheory.StringNet
  Supplements.LevinWen
open scoped Classical Matrix

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The string net of a state: configurations with defects count as zero. -/
noncomputable def netMap : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) →ₗ[ℂ]
    space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) :=
  Fintype.linearCombination ℂ (fun c => netState Γ o first B.1 (halfConfig false c)) ∘ₗ
    (WithLp.linearEquiv 2 ℂ ((∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) → ℂ)).toLinearMap

omit [Fintype F] [IsUnitarySphericalFusion C] in
theorem netMap_apply (ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)) :
    netMap B ψ = ∑ c, ψ c • netState Γ o first B.1 (halfConfig false c) := rfl

omit [Fintype F] in
/-- **A plaquette operator acts on string nets.** -/
theorem netMap_constraint (p : F)
    (ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)) :
    netMap B (WithLp.toLp 2 (constraint B (Sum.inr p) *ᵥ ψ)) =
      plaquette ℂ Γ.dual o _ p (netMap B ψ) := by
  have key : ∀ c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s,
      ∑ c', plaquetteEntry B p c c' • netState Γ o first B.1 (halfConfig false c') =
        plaquette ℂ Γ.dual o _ p (netState Γ o first B.1 (halfConfig false c)) := fun c => by
    by_cases hc : ∀ v, IsStable c v
    · rw [← (sum_plaquetteColumn_smul_netState B.1
        (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p _).2,
        ← sum_halfConfig _ fun d hd => by rw [netState, dif_neg hd, smul_zero]]
      exact Finset.sum_congr rfl fun d _ => by rw [plaquetteEntry_of_isStable B hc]
    · rw [netState, dif_neg (mt isNet_halfConfig_iff.1 hc), map_zero]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hd : ∀ v, IsStable d v
      · by_cases h : plaquetteEntry B p c d = 0
        · rw [h, zero_smul]
        · exact absurd (fun v => (isStable_iff_of_locallyRelated
            (locallyRelated_of_ne_zero B h) v).1 (hd v)) hc
      · rw [netState, dif_neg (mt isNet_halfConfig_iff.1 hd), smul_zero]
  rw [netMap_apply, netMap_apply, map_sum]
  simp only [map_smul, ← key, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • _) (Finset.sum_congr rfl fun c _ => mul_comm _ _)

/-- **The Hamiltonian on string nets.** -/
theorem netMap_latticeHamiltonian
    (ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)) :
    netMap B (latticeHamiltonian Γ o first B false ψ) =
      ∑ p, (netMap B ψ - plaquette ℂ Γ.dual o _ p (netMap B ψ)) := by
  have h : latticeHamiltonian Γ o first B false ψ =
      ∑ i, (ψ - WithLp.toLp 2 (constraint B i *ᵥ ψ)) := by
    refine WithLp.ofLp_injective 2 ?_
    rw [latticeHamiltonian_apply, hamiltonianMatrix_eq, Matrix.sum_mulVec, WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  rw [h, map_sum, Fintype.sum_sum_type, Finset.sum_eq_zero fun v _ => ?_, zero_add]
  · exact Finset.sum_congr rfl fun p _ => by rw [map_sub, netMap_constraint]
  · rw [map_sub, sub_eq_zero, netMap_apply, netMap_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : IsNet (halfConfig false c)
    · refine congrArg (· • _) (Eq.symm ((Matrix.mulVec_diagonal _ _ c).trans ?_))
      rw [if_pos (isNet_halfConfig_iff.1 hc v), one_mul]
    · rw [netState, dif_neg hc, smul_zero, smul_zero]

/-- **The states of energy zero are the string nets of the closed surface.** -/
theorem bijective_toClosed_netMap : Function.Bijective
    (toClosed ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) ∘ₗ netMap B ∘ₗ
      (LinearMap.ker (latticeHamiltonian Γ o first B false).toLinearMap).subtype) := by
  have hker : ∀ ψ : LinearMap.ker (latticeHamiltonian Γ o first B false).toLinearMap,
      ∃ χ : {χ // IsFixed (o := o) (first := first) B χ}, ∀ c, ψ.1 c = χ.1 (halfConfig false c) :=
        fun ψ => by
    obtain ⟨χ, hχ, h⟩ := (exists_isFixed_iff B ψ.1).2 (congrArg WithLp.ofLp ψ.2)
    exact ⟨⟨χ, hχ⟩, h⟩
  choose g hg using hker
  have hnet : ∀ (χ : {χ // IsFixed (o := o) (first := first) B χ})
      (ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)),
      (∀ c, ψ c = χ.1 (halfConfig false c)) →
        netMap B ψ = ∑ c, χ.1 c • netState Γ o first B.1 c :=
    fun χ ψ h => (Finset.sum_congr rfl fun d _ => congrArg (· • _) (h d)).trans (sum_halfConfig
      (fun c => χ.1 c • netState Γ o first B.1 c) fun c hc => by rw [χ.2.1 c hc, zero_smul])
  have hbij := bijective_toClosed_netState (Γ := Γ) (o := o) (first := first) B
  constructor
  · intro ψ ψ' h
    have e : g ψ = g ψ' := hbij.1 (by
      change toClosed _ _ _ _ _ _ = toClosed _ _ _ _ _ _
      rw [← hnet _ _ (hg ψ), ← hnet _ _ (hg ψ')]
      exact h)
    exact Subtype.ext (PiLp.ext fun d => by rw [hg ψ, e, ← hg ψ'])
  · intro y
    obtain ⟨χ, rfl⟩ := hbij.2 y
    refine ⟨⟨WithLp.toLp 2 fun d => χ.1 (halfConfig false d),
      WithLp.ofLp_injective 2 ((exists_isFixed_iff B _).1 ⟨χ.1, χ.2, fun _ => rfl⟩)⟩, ?_⟩
    exact congrArg (toClosed _ _ _ _ _) (hnet χ _ fun _ => rfl)

/-- **The Hamiltonian on the state space.** The Levin–Wen model is that whose Hilbert space is the
state space of the dual map: a configuration without defects is read as the tensor product of the
morphisms at the vertices, and any other as zero. -/
theorem exists_intertwiner_levinWenHamiltonian
    (r : {r : SimpleClass C → ℂ // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      r (SimpleClass.unit ℂ C) = 1 ∧ ∀ i, r (SimpleClass.dual ℂ i) = r i})
    (hr : ∀ i, ∃ x : ℝ, 0 < x ∧ r.1 i = x) :
    ∃ Ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) →ₗ[ℂ]
        stateSpace ℂ C Γ.dual o ⟨fun v => Γ.flip (first.1 v), dual_face_first⟩,
      Function.Surjective Ψ ∧
      (∀ c (h : IsNet (halfConfig false c)), Ψ (EuclideanSpace.single c 1) =
        labelIncl ℂ C Γ.dual o _ (linkLabel (halfConfig false c))
          (labelTprod ℂ Γ.dual o _ _ fun v =>
            B.1 _ (halfConfig false c (Sum.inr v)).2 ≫ eqToHom (vertexWord_eq_boundaryWord h v))) ∧
      (∀ c, ¬ IsNet (halfConfig false c) → Ψ (EuclideanSpace.single c 1) = 0) ∧
      ∀ ψ, Ψ (latticeHamiltonian Γ o first B false ψ) =
        levinWenHamiltonian ℂ Γ o _ r dual_face_first (Ψ ψ) := by
  have hd := scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal
  have hB := fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)
  let e := LinearEquiv.ofBijective (puncturedDualGraphMap ℂ Γ.dual o
    ⟨fun v => Γ.flip (first.1 v), dual_face_first⟩ ⟨r.1, r.2.1, r.2.2.2⟩)
      (bijective_weightedDualGraphMap ℂ Γ.dual o _ dual_face_first r.1
        fun i => ne_zero_of_sq_smul_id_eq_dim ℂ (r.2.1 i))
  have hsingle (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :
      netMap B (EuclideanSpace.single c 1) = netState Γ o first B.1 (halfConfig false c) := by
    rw [netMap_apply, Finset.sum_eq_single c (fun c' _ h => by simp [h]) (by simp)]
    simp
  refine ⟨e.symm.toLinearMap ∘ₗ netMap B, e.symm.surjective.comp fun x => ?_, fun c h => ?_,
    fun c hc => ?_, fun ψ => ?_⟩
  · obtain ⟨a, ⟨h0, ha⟩, -⟩ := existsUnique_netState B.1 hd hB x
    refine ⟨WithLp.toLp 2 fun c => a (halfConfig false c), (sum_halfConfig
      (fun d => a d • netState Γ o first B.1 d) fun d hd => by rw [h0 d hd, zero_smul]).trans ha⟩
  · have hroot : r.1 = rootDim := funext fun i => by
      obtain ⟨x, hx, hrx⟩ := hr i
      have := IsFusion.simple_unit ℂ C
      have h : r.1 i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out := smul_id_injective ℂ
        (id_nonzero (𝟙_ C)) ((r.2.1 i).trans (_root_.StringNet.scalarDim_smul_id ℂ _).symm)
      rw [rootDim, ← h, hrx, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hx.le]
    have h' := netBasis_apply B.1 hd hB ⟨halfConfig false c, h⟩
    rw [netBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, stateBasis_apply] at h'
    refine e.symm_apply_eq.2 ((hsingle c).trans (h'.symm.trans
      ((congrArg (fun q => weightedDualGraphMap ℂ Γ.dual o _ q _) hroot.symm).trans
        (congrArg e ?_))))
    exact congrArg (fun ψ => labelIncl ℂ C Γ.dual o _ _ (labelTprod ℂ Γ.dual o _ _ ψ))
      (funext fun v => (frame_comp_eqToHom B.1 _ _).symm)
  · exact (congrArg e.symm ((hsingle c).trans (dif_neg hc))).trans (map_zero _)
  · let X : Module.End ℂ (space ℂ C Γ.dual o fun v => Γ.flip (first.1 v)) :=
      ∑ᶠ p : F, (1 - plaquette ℂ Γ.dual o _ p)
    have hX : ∀ x, X x = ∑ p, (x - plaquette ℂ Γ.dual o _ p x) := fun x => by
      simp only [X, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
      rfl
    have h : netMap B (latticeHamiltonian Γ o first B false ψ) =
        X (e (e.symm (netMap B ψ))) := by
      rw [e.apply_symm_apply, hX]
      exact netMap_latticeHamiltonian B ψ
    exact congrArg e.symm h

end FurtherNotions.LevinWen
