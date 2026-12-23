/-
Morita's function d: the one on the stabiliser of the surface word and the official one.
-/
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.PositiveFrame
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.RationalCore
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.RationalExtension

/-!
# Morita's function `d` on the automorphisms that fix the surface word

A frame of a surface with one boundary circle identifies its mapping class group with the group of
the automorphisms of a free group that fix the surface word.  The proofs work with functions on this
group, `FiniteTypeFoundations.MoritaCore.IsCoreFun 3`.  Read on the mapping classes they are the
official functions of Morita, `FiniteTypeFoundations.IsMoritaCore`, for an extension of the Johnson
homomorphism whose contraction is, up to sign, the crossed homomorphism of the words.

## Main results

* `Published2.Links.MoritaCore.exists_extension_contraction_eq`: there is such an extension.
* `Published2.Links.MoritaCore.isCoreFun_iff`: the equation of the proofs, with any coefficient of
  the signature, is the equation on the mapping classes.
* `Published2.Links.MoritaCore.exists_mulEquiv_isCoreFun_iff`: the two notions agree.
-/

open AlgebraicTopology Function Matrix
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Published2.Links.MoritaCore

open FiniteTypeFoundations FiniteTypeFoundations.MoritaCore
open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

/-- The contraction `Λ³ (ℚ ⊗ M) → ℚ ⊗ M` by a form which is, up to sign, the symplectic form of
genus at least two is onto. -/
theorem tripleContraction_surjective {M : Type*} [AddCommGroup M] [hM : Module ℤ M]
    {F : Vec g →ₗ[ℤ] M} (hF : Surjective F) {Q : LinearMap.BilinForm ℤ M} {ε : ℤ}
    (hε : ε * ε = 1) (hQ : ∀ u v, Q (F u) (F v) = ε * omega u v) (hg : 2 ≤ g) :
    Surjective (exteriorPower.tripleContraction (Q.baseChange ℚ)) := by
  obtain rfl : hM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have hε' : (ε : ℚ) * ε = 1 := by exact_mod_cast hε
  have hmem : ∀ a, (1 : ℚ) ⊗ₜ[ℤ] F (Pi.single a 1) ∈
      LinearMap.range (exteriorPower.tripleContraction (Q.baseChange ℚ)) := fun a => by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    obtain ⟨j, hj⟩ := exists_ne (a.elim id id)
    have hl : a ≠ .inl j := by rintro rfl; exact hj rfl
    have hr : a ≠ .inr j := by rintro rfl; exact hj rfl
    refine ⟨((ε : ℚ) / 2) • toRationalExterior 3 M (exteriorPower.ιMulti ℤ 3
      ![F (Pi.single (.inl j) 1), F (Pi.single (.inr j) 1), F (Pi.single a 1)]), ?_⟩
    rw [map_smul, tripleContraction_toRationalExterior, exteriorPower.tripleContraction,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, exteriorPower.tripleContractionMap]
    simp [hQ, omega_swap (Pi.single a 1), Pi.single_eq_of_ne hl.symm, Pi.single_eq_of_ne hr.symm]
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul,
      show (ε : ℚ) / 2 * ((ε + ε : ℤ) : ℚ) = 1 by push_cast; linear_combination hε', one_smul]
  intro w
  rw [← LinearMap.mem_range]
  induction w using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul q x =>
    obtain ⟨u, rfl⟩ := hF x
    have hu : q ⊗ₜ[ℤ] F u = ∑ a, (q * u a) • ((1 : ℚ) ⊗ₜ[ℤ] F (Pi.single a 1)) := by
      conv_lhs => rw [← Finset.univ_sum_single u, map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show (Pi.single a (u a) : Vec g) = u a • Pi.single a 1 by simp [← Pi.single_smul],
        map_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      simp [mul_comm]
    rw [hu]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (hmem a)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
  [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {ε : ℤ} (hε : ε * ε = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = ε * omega u v)

include hε hQv in
/-- When the Johnson homomorphism has an extension to a crossed homomorphism, it has one whose
contraction is minus the crossed homomorphism of the words: the contraction is onto, so a principal
crossed homomorphism corrects the difference. -/
theorem exists_extension_contraction_eq (hg : 2 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) :
    ∃ k', IsExtendedJohnsonHomomorphism o x₀ hx₀ k' ∧ ∀ φ : Surface.Mod o (∅ : Set S),
      exteriorPower.tripleContraction (Q.baseChange ℚ) (k' φ) =
        -((1 : ℚ) ⊗ₜ[ℤ] frameVec E (crossed (frameHom o hx₀ E γ hγ hE φ : Aut g))) := by
  obtain ⟨v, hv⟩ := exists_contraction_eq_crossed_add hx₀ E γ hγ hE hε hQv hbij huniq hk
  obtain ⟨t, rfl⟩ := tripleContraction_surjective (frameVec_surjective E) hε hQv hg v
  let A := fun φ : Surface.Mod o (∅ : Set S) =>
    (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ
  let k' : groupCohomology.cocycles₁ (rationalTripleModule o) :=
    k - ⟨_, groupCohomology.d₀₁_apply_mem_cocycles₁ (A := rationalTripleModule o) t⟩
  have hk' : ∀ φ, k' φ = k φ - (exteriorPower.map 3 (A φ) t - t) := fun φ => rfl
  refine ⟨k', ?_, fun φ => ?_⟩
  · obtain ⟨τ, hτ, hkτ⟩ := hk
    refine ⟨τ, hτ, fun φ => ?_⟩
    have hA : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) = LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨u, rfl⟩ := frameVec_surjective E z
      rw [homologyAction_frameVec hx₀ E γ hγ hE,
        (mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hε hQv φ.1).1 φ.2, one_mulVec]
      rfl
    rw [hk', hkτ φ]
    simp only [A, hA, LinearMap.baseChange_id, exteriorPower.map_id, LinearMap.id_apply, sub_self,
      sub_zero]
  · rw [hk', map_sub, map_sub, hv, tripleContraction_map_of_preserves
      (baseChange_preserves (homologyAction_preserves hx₀ E γ hγ hE hQv φ))]
    exact add_sub_cancel_right _ _

include hε hQv in
/-- **The equation of the core.** Let the contraction of `k` be minus the crossed homomorphism of
the words, in a frame in which the intersection form has the sign `ε`. Then the coboundary of `d` is
the cocycle of the words plus `r` times Meyer's signature exactly when the coboundary of `ε d`, read
on the mapping classes, is the contraction cocycle of `k` plus `r` times Meyer's signature in a
symplectic basis. -/
theorem isCoreFun_iff (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : ∀ φ, exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ) =
      -((1 : ℚ) ⊗ₜ[ℤ] frameVec E (crossed (frameHom o hx₀ E γ hγ hE φ : Aut g))))
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : Surface.IsSymplecticBasis o b) (r : ℚ) (d : wordStabilizer g → ℚ) :
    IsCoreFun r d ↔ ∀ φ ψ : Surface.Mod o (∅ : Set S),
      ε * d (frameHom o hx₀ E γ hγ hE φ) + ε * d (frameHom o hx₀ E γ hγ hE ψ) -
          ε * d (frameHom o hx₀ E γ hγ hE (φ * ψ)) =
        contractionCocycle o Q k (φ, ψ) + r * (Surface.HomeoMod.homologySignature o b
          (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) : ℚ) := by
  have hε' : (ε : ℚ) ≠ 0 := by
    rintro h
    simp [Int.cast_eq_zero.1 h] at hε
  have key : ∀ φ ψ, contractionCocycle o Q k (φ, ψ) =
      ε * (pairCocycle (frameHom o hx₀ E γ hγ hE φ) (frameHom o hx₀ E γ hγ hE ψ) : ℚ) :=
    fun φ ψ => by
      rw [contractionCocycle, hk, hk]
      simp [hQv, pairCocycle]
  simp only [key, meyerSignature_frameHom hx₀ E γ hγ hE hε hQv huniq hb]
  constructor
  · intro h φ ψ
    have := h (frameHom o hx₀ E γ hγ hE φ) (frameHom o hx₀ E γ hγ hE ψ)
    rw [map_mul]
    push_cast
    linear_combination (ε : ℚ) * this
  · intro h α β
    obtain ⟨φ, rfl⟩ := hbij.2 α
    obtain ⟨ψ, rfl⟩ := hbij.2 β
    have := h φ ψ
    rw [map_mul] at this
    push_cast at this
    refine mul_left_cancel₀ hε' ?_
    linear_combination this

include hε hQv in
/-- **Morita's function in a frame.** For a surface of genus at least two with one boundary circle
and a frame in which the intersection form has the sign `ε`, some extension `k` of the Johnson
homomorphism has this property: `d` is a core function in the sense of the proofs exactly when
`ε d`, read on the mapping classes, is Morita's function for `k` in the official sense. -/
theorem exists_extension_isCoreFun_iff [T2Space S] (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q) :
    ∃ k, ∀ d : wordStabilizer g → ℚ, IsCoreFun 3 d ↔
      IsMoritaCore o x₀ hx₀ k fun φ => ε * d (frameHom o hx₀ E γ hγ hE φ) := by
  obtain ⟨k₀, hk₀⟩ := exists_isExtendedJohnsonHomomorphism (o := o) hS hg hx₀
  obtain ⟨k, hk, hkC⟩ := exists_extension_contraction_eq hx₀ E γ hγ hE hε hQv hg hbij huniq hk₀
  obtain ⟨b₀, hb₀⟩ := exists_basis_form E hε hQv
  have hb : Surface.IsSymplecticBasis o b₀ := ⟨Q, hQ, hb₀⟩
  refine ⟨k, fun d => ⟨fun h => ⟨hk, g, hS, Q, b₀, hQ, hb,
    (isCoreFun_iff hx₀ E γ hγ hE hε hQv hbij huniq hkC hb 3 d).1 h⟩, ?_⟩⟩
  rintro ⟨-, g', -, Q', b, hQ', hb', h⟩
  obtain rfl : g' = g := by
    have h := Fintype.card_congr (b.indexEquiv b₀)
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  obtain rfl := huniq Q' hQ'
  exact (isCoreFun_iff hx₀ E γ hγ hE hε hQv hbij huniq hkC hb' 3 d).2 h

omit [PathConnectedSpace S] in
/-- **Morita's function.**  The mapping class group of a surface of genus at least two with one
boundary circle is isomorphic to the group of automorphisms that fix the surface word, in such a way
that the core functions of the proofs are exactly Morita's functions, in the official sense, for one
extension `k` of the Johnson homomorphism. -/
theorem exists_mulEquiv_isCoreFun_iff [T2Space S] (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (e : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
      (k : groupCohomology.cocycles₁ (rationalTripleModule o)),
      ∀ d : wordStabilizer g → ℚ, IsCoreFun 3 d ↔ IsMoritaCore o x₀ hx₀ k (d ∘ e) := by
  have := hS.pathConnectedSpace
  obtain ⟨E, c, rfl, hci, hcr, hE, Q, hQ, huniq, hQv⟩ :=
    exists_positiveFrame o hS (by omega) hx₀
  have hγ : ∀ t, FundamentalGroup.circleLoop c t ∈ (𝓡∂ 2).boundary S := fun t =>
    hcr ▸ Set.mem_range_self _
  have hbij := bijective_frameHom (o := o) hS hg hx₀ c rfl hci hcr E
    (FundamentalGroup.circleLoop c) hγ rfl hE
  obtain ⟨k, hk⟩ := exists_extension_isCoreFun_iff hx₀ E _ hγ hE (one_mul 1)
    (form_frameVec E fun a b => by rw [one_mul]; exact hQv a b) hS hg hbij hQ huniq
  refine ⟨MulEquiv.ofBijective _ hbij, k, fun d => (hk d).trans ?_⟩
  simp only [Int.cast_one, one_mul]
  rfl

end Published2.Links.MoritaCore
