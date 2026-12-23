/-
The tensor of an automorphism that fixes the surface word and the official extensions of the Johnson
homomorphism.
-/
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.PositiveFrame
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.RationalCore
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.RationalExtension

/-!
# The extensions of the Johnson homomorphism in words

The proofs give every automorphism of a free group that fixes the surface word a triple tensor.  For
a surface with one boundary circle these automorphisms are the mapping classes, and the class of the
tensor in the third exterior power of the homology is twelve times an extension of the Johnson
homomorphism.  All others differ from it by principal crossed homomorphisms.

## Main results

* `Published2.Links.MoritaCore.isExtendedJohnsonHomomorphism_iff`: the extensions, in a frame.
* `Published2.Links.MoritaCore.exists_mulEquiv_isExtendedJohnsonHomomorphism_iff`: the extensions.
-/

open AlgebraicTopology Function Matrix
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Published2.Links.MoritaCore

open FiniteTypeFoundations FiniteTypeFoundations.MoritaCore
open Surface.Johnson (wordStabilizer)

/-- A crossed homomorphism to a rational vector space is principal if some element acts as minus one
and it vanishes at the commutators with this element. -/
theorem exists_eq_sub_of_neg {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) {δ : G → V} (hδ : ∀ φ ψ, δ (φ * ψ) = ρ φ (δ ψ) + δ φ) {ι : G}
    (hι : ∀ v, ρ ι v = -v) (h0 : ∀ φ, δ (φ * ι * φ⁻¹ * ι⁻¹) = 0) : ∃ v, ∀ φ, δ φ = ρ φ v - v := by
  have hι' : ∀ v, ρ ι⁻¹ v = -v := fun v => by
    have h := hι (ρ ι⁻¹ v)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
    exact neg_eq_iff_eq_neg.1 h.symm
  refine ⟨(-(1 / 2) : ℚ) • δ ι, fun φ => ?_⟩
  have hc : ∀ v, ρ (φ * ι * φ⁻¹ * ι⁻¹) v = v := fun v => by
    simp only [map_mul, Module.End.mul_apply, hι, hι', map_neg, neg_neg]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have e : δ (φ * ι) = δ (ι * φ) := by
    rw [show φ * ι = φ * ι * φ⁻¹ * ι⁻¹ * (ι * φ) by group, hδ, h0, hc, add_zero]
  rw [hδ, hδ, hι] at e
  rw [map_smul]
  linear_combination (norm := module) (1 / 2 : ℚ) • e

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- The class in the third exterior power of the tensor of a mapping class. -/
def tensorClass (φ : Surface.Mod o (∅ : Set S)) : rationalTripleModule o :=
  toRationalExterior 3 _ (tensorWedge (fun a => frameClass E (FreeGroup.of a))
    (tensor (frameHom o hx₀ E γ hγ hE φ : Aut g)))

/-- The class of the tensor is a crossed homomorphism. -/
theorem tensorClass_mul (φ ψ : Surface.Mod o (∅ : Set S)) :
    tensorClass hx₀ E γ hγ hE (φ * ψ) =
      (rationalTripleModule o).ρ φ (tensorClass hx₀ E γ hγ hE ψ) + tensorClass hx₀ E γ hγ hE φ := by
  set α := frameHom o hx₀ E γ hγ hE with hα
  have hact : ∀ s, Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)
      (frameClass E (FreeGroup.of s)) =
        ∑ r, classMatrix (α φ : Aut g) r s • frameClass E (FreeGroup.of r) := fun s => by
    simp only [← frameVec_single]
    rw [homologyAction_frameVec hx₀ E γ hγ hE, ← hα, Matrix.mulVec_single_one,
      pi_eq_sum_univ' ((classMatrix (α φ : Aut g)).col s), map_sum]
    simp only [map_zsmul]
    rfl
  change toRationalExterior 3 _ _ = exteriorPower.map 3
    ((Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ) _ + _
  rw [tensorClass, ← toRationalExterior_map, ← tensorWedge_act _ _ hact, map_mul, tensor_mul,
    tensorWedge_add, map_add, add_comm]
  rfl

variable [PathConnectedSpace S] (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = 1 * omega u v)
  (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)

include hQv huniq in
/-- On the Torelli group the class of the tensor is twelve times the Johnson homomorphism. -/
theorem tensorClass_torelli
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) (φ : Surface.torelliGroup o) :
    (1 / 12 : ℚ) • tensorClass hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) =
      toRationalExterior 3 _ (Multiplicative.toAdd (τ φ)) := by
  have h : tensorClass hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) =
      ((12 * 1 : ℤ) : ℚ) • toRationalExterior 3 _ (Multiplicative.toAdd (τ φ)) :=
    (congrArg (toRationalExterior 3 _)
      (tensorWedge_tensor_torelli hx₀ E γ hγ hE (one_mul 1) hQv hτ huniq φ)).trans
      (toRationalExterior_zsmul (12 * 1) _)
  rw [h, smul_smul]
  norm_num

/-- A linear map that is minus the identity acts as minus one on the third exterior power. -/
theorem map_three_neg {V : Type*} [AddCommGroup V] [Module ℚ V] (v : ⋀[ℚ]^3 V) :
    exteriorPower.map 3 (-LinearMap.id : V →ₗ[ℚ] V) v = -v := by
  refine LinearMap.congr_fun (f := exteriorPower.map 3 (-LinearMap.id : V →ₗ[ℚ] V))
    (g := -LinearMap.id) (exteriorPower.linearMap_ext (AlternatingMap.ext fun w => ?_)) v
  have h := (exteriorPower.ιMulti ℚ 3 (M := V)).toMultilinearMap.map_smul_univ (fun _ => -1) w
  change exteriorPower.map 3 (-LinearMap.id) (exteriorPower.ιMulti ℚ 3 w) =
    -exteriorPower.ιMulti ℚ 3 w
  rw [exteriorPower.map_apply_ιMulti]
  rw [show (∏ _i : Fin 3, (-1 : ℚ)) = -1 by norm_num] at h
  exact (congrArg (exteriorPower.ιMulti ℚ 3) (funext fun i => (neg_one_smul ℚ (w i)).symm)).trans
    (h.trans (neg_one_smul ℚ _))

include hQv huniq in
/-- **The extensions of the Johnson homomorphism in a frame.** A crossed homomorphism extends the
Johnson homomorphism exactly when it is one twelfth of the class of the tensor, up to a principal
crossed homomorphism. -/
theorem isExtendedJohnsonHomomorphism_iff [T2Space S] (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (k : groupCohomology.cocycles₁ (rationalTripleModule o)) :
    IsExtendedJohnsonHomomorphism o x₀ hx₀ k ↔ ∃ t, ∀ φ : Surface.Mod o (∅ : Set S),
      k φ = (1 / 12 : ℚ) • tensorClass hx₀ E γ hγ hE φ + ((rationalTripleModule o).ρ φ t - t) := by
  set α := frameHom o hx₀ E γ hγ hE with hα
  have hact : ∀ φ v, Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)
      (frameVec E v) = frameVec E (classMatrix (α φ : Aut g) *ᵥ v) :=
    homologyAction_frameVec hx₀ E γ hγ hE
  constructor
  · rintro ⟨τ, hτ, hk⟩
    obtain ⟨ι₀, hι₀⟩ := exists_classMatrix_eq_neg_one (g := g)
    obtain ⟨ι, hι⟩ := hbij.2 ι₀
    have h1 (v : rationalTripleModule o) : (rationalTripleModule o).ρ ι v = -v := by
      have h : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ ι) =
          -LinearMap.id := LinearMap.ext fun z => by
        obtain ⟨u, rfl⟩ := frameVec_surjective E z
        rw [hact, hι, hι₀, neg_mulVec, one_mulVec, map_neg]
        rfl
      change exteriorPower.map 3 ((Surface.HomeoMod.homologyAction o
        (Surface.Mod.toHomeoMod o ∅ ι)).baseChange ℚ) v = _
      rw [h, LinearMap.baseChange_neg, LinearMap.baseChange_id]
      exact map_three_neg v
    have h2 (φ : Surface.Mod o (∅ : Set S)) : φ * ι * φ⁻¹ * ι⁻¹ ∈ Surface.torelliGroup o := by
      rw [mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE (one_mul 1) hQv, ← hα]
      simp only [map_mul, map_inv, Subgroup.coe_mul, classMatrix_mul, hι, hι₀, InvMemClass.coe_inv]
      have h3 := classMatrix_mul (α φ : Aut g) (α φ : Aut g)⁻¹
      have h4 := classMatrix_mul (ι₀ : Aut g) (ι₀ : Aut g)⁻¹
      rw [mul_inv_cancel, classMatrix_one] at h3 h4
      rw [hι₀] at h4
      rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, ← h3]
      simpa using h4.symm
    obtain ⟨t, ht⟩ := exists_eq_sub_of_neg (rationalTripleModule o).ρ
      (δ := fun φ => k φ - (1 / 12 : ℚ) • tensorClass hx₀ E γ hγ hE φ)
      (fun φ ψ => by
        rw [tensorClass_mul, (groupCohomology.mem_cocycles₁_iff (k : _ → _)).1 k.2, map_sub,
          smul_add, map_smul]
        abel)
      h1 fun φ => by
        rw [tensorClass_torelli hx₀ E γ hγ hE hQv huniq hτ ⟨_, h2 φ⟩, hk ⟨_, h2 φ⟩, sub_self]
    exact ⟨t, fun φ => by rw [← ht]; abel⟩
  · rintro ⟨t, ht⟩
    obtain ⟨τ, hτ, -⟩ := JohnsonKernel.existsUnique_isJohnsonHomomorphism (o := o) hS hg hx₀
    refine ⟨τ, hτ, fun φ => ?_⟩
    have h : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) = LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨u, rfl⟩ := frameVec_surjective E z
      rw [hact, (mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE (one_mul 1) hQv φ.1).1 φ.2,
        one_mulVec]
      rfl
    have h : (rationalTripleModule o).ρ φ t = t := by
      change exteriorPower.map 3 ((Surface.HomeoMod.homologyAction o
        (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ) t = t
      rw [h, LinearMap.baseChange_id, exteriorPower.map_id, LinearMap.id_apply]
    rw [ht, h, sub_self, add_zero, tensorClass_torelli hx₀ E γ hγ hE hQv huniq hτ]

omit [PathConnectedSpace S] in
/-- **The extensions of the Johnson homomorphism.** The mapping class group of a surface of genus at
least two with one boundary circle is isomorphic to the group of automorphisms that fix the surface
word, and the first homology group has a symplectic basis in which the mapping classes act by the
matrices of the words, such that the official extensions of the Johnson homomorphism are exactly one
twelfth of the class of the tensor of the proofs, up to principal crossed homomorphisms. -/
theorem exists_mulEquiv_isExtendedJohnsonHomomorphism_iff [T2Space S]
    (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) :
    ∃ (e : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
      (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))),
      Surface.IsSymplecticBasis o b ∧
      (∀ φ, LinearMap.toMatrix b b (Surface.HomeoMod.homologyAction o
        (Surface.Mod.toHomeoMod o ∅ φ)) = classMatrix (e φ : Aut g)) ∧
      ∀ k : groupCohomology.cocycles₁ (rationalTripleModule o),
        IsExtendedJohnsonHomomorphism o x₀ hx₀ k ↔ ∃ t, ∀ φ : Surface.Mod o (∅ : Set S),
          k φ = (1 / 12 : ℚ) • toRationalExterior 3 _ (tensorWedge b (tensor (e φ : Aut g))) +
            ((rationalTripleModule o).ρ φ t - t) := by
  have := hS.pathConnectedSpace
  obtain ⟨E, c, rfl, hci, hcr, hE, Q, hQ, huniq, hQv⟩ :=
    exists_positiveFrame o hS (by omega) hx₀
  have hγ : ∀ t, FundamentalGroup.circleLoop c t ∈ (𝓡∂ 2).boundary S := fun t =>
    hcr ▸ Set.mem_range_self _
  have hbij := bijective_frameHom (o := o) hS hg hx₀ c rfl hci hcr E
    (FundamentalGroup.circleLoop c) hγ rfl hE
  have hQv' := form_frameVec (k := 1) E fun a b => by rw [one_mul]; exact hQv a b
  let F := LinearEquiv.ofBijective (frameVec E)
    ⟨frameVec_injective E (one_mul 1) hQv', frameVec_surjective E⟩
  let b := (Pi.basisFun ℤ (Fin g ⊕ Fin g)).map F
  have hb (r) : b r = frameVec E (Pi.single r 1) := by
    simp [b]
    rfl
  refine ⟨MulEquiv.ofBijective _ hbij, b, ⟨Q, hQ, fun i j => ?_⟩, fun φ => ?_, fun k => ?_⟩
  · rw [hb, hb, hQv', omega_eq_dotProduct]
    simp [omegaMatrix]
  · ext r s
    rw [LinearMap.toMatrix_apply, hb, homologyAction_frameVec hx₀ E _ hγ hE, mulVec_single_one]
    exact congrFun (F.symm_apply_apply _) r
  · rw [isExtendedJohnsonHomomorphism_iff hx₀ E _ hγ hE hQv' huniq hS (by omega) hbij]
    have h : ⇑b = fun a => frameClass E (FreeGroup.of a) := funext fun a => by
      rw [hb, frameVec_single]
    rw [h]
    rfl

end Published2.Links.MoritaCore
