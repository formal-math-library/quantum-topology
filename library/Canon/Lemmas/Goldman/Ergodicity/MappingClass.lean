/-
Outer automorphisms acting on representation spaces.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain

/-!
# Outer automorphisms acting on representation spaces

Composition with automorphisms of `π` is continuous on `Hom(π, G)/G`, so outer automorphisms act
by homeomorphisms, and it keeps the representations of minimal infinitesimal centraliser. An
automorphism that fixes the class of a 2-chain of the bar complex preserves the cup pairing of
cocycles on this chain.

## Main results

* `Goldman.isHomeomorph_outAction`: the action is by homeomorphisms.
* `Goldman.mapsTo_outAction_minimalInfinitesimalCentralizer`: it keeps the minimal locus.
* `Goldman.cupPairing_comp_symm`: it keeps the pairing.
-/

open CharacterVariety (HomConj outAction)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Goldman

section Action

variable {π G : Type*} [Group π] [Group G]

/-- The class of an automorphism acts as composition with its inverse. -/
theorem outAction_mk (α : MulAut π) (φ : π →* G) :
    outAction (QuotientGroup.mk α : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range)
        (HomConj.mk φ) = HomConj.mk (φ.comp (α⁻¹ : MulAut π).toMonoidHom) :=
  rfl

/-- Composition with an automorphism is continuous on the classes of representations. -/
theorem continuous_outAction [TopologicalSpace G]
    (σ : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range) :
    @Continuous (HomConj π G) (HomConj π G) (homConjTopology π G) (homConjTopology π G)
      (outAction σ) := by
  induction σ using QuotientGroup.induction_on with
  | H α =>
    let := homTopology π G
    let := homConjTopology π G
    rw [continuous_coinduced_dom]
    show Continuous fun φ : π →* G => HomConj.mk (φ.comp (α⁻¹ : MulAut π).toMonoidHom)
    refine continuous_coinduced_rng.comp (continuous_induced_rng.2 (continuous_pi fun γ => ?_))
    exact (continuous_apply ((α⁻¹ : MulAut π) γ)).comp
      (continuous_induced_dom (f := fun ψ : π →* G => (ψ : π → G)))

/-- Outer automorphisms act on the classes of representations by homeomorphisms. -/
theorem isHomeomorph_outAction [TopologicalSpace G]
    (σ : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range) :
    @IsHomeomorph (HomConj π G) (HomConj π G) (homConjTopology π G) (homConjTopology π G)
      (outAction σ) := by
  let := homConjTopology π G
  have hinv : ∀ τ : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range,
      Function.LeftInverse (outAction (G := G) τ⁻¹) (outAction τ) := fun τ y => by
    induction τ using QuotientGroup.induction_on with
    | H α =>
      obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = y := ⟨_, Quotient.out_eq y⟩
      rw [← QuotientGroup.mk_inv, outAction_mk, outAction_mk]
      exact congrArg HomConj.mk (MonoidHom.ext fun γ => by simp)
  refine Homeomorph.isHomeomorph ⟨⟨outAction σ, outAction σ⁻¹, hinv σ, ?_⟩,
    continuous_outAction σ, continuous_outAction σ⁻¹⟩
  have h := hinv σ⁻¹
  rw [inv_inv] at h
  exact h

end Action

section Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type} [Group π]

/-- Composition with an automorphism keeps minimal infinitesimal centralisers. -/
theorem comp_mem_minimalInfinitesimalCentralizer {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer I G π) (α : MulAut π) :
    φ.comp α.toMonoidHom ∈ minimalInfinitesimalCentralizer I G π := fun X => by
  rw [← hφ X]
  exact α.surjective.forall (p := fun γ => LieGroup.adRepresentation I G (φ γ) X = X) |>.symm

/-- Outer automorphisms keep the classes with minimal infinitesimal centraliser. -/
theorem mapsTo_outAction_minimalInfinitesimalCentralizer
    (σ : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range) :
    Set.MapsTo (outAction (G := G) σ) (HomConj.mk '' minimalInfinitesimalCentralizer I G π)
      (HomConj.mk '' minimalInfinitesimalCentralizer I G π) := by
  induction σ using QuotientGroup.induction_on with
  | H α =>
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨_, comp_mem_minimalInfinitesimalCentralizer I hφ α⁻¹, (outAction_mk α φ).symm⟩

variable {B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)} {φ : π →* G}

/-- The cup pairing is the evaluation of the cup product on the chain. -/
theorem cupPairing_eq_linearCombination (c : π × π →₀ ℤ) (u v : π → GroupLieAlgebra I G) :
    cupPairing I B φ c u v = Finsupp.linearCombination ℤ
      (fun ab => B (u ab.1) (LieGroup.adRepresentation I G (φ ab.1) (v ab.2))) c :=
  (Finsupp.linearCombination_apply ℤ c).symm

/-- **An automorphism that fixes the class of a chain preserves the cup pairing of cocycles on
it.** -/
theorem cupPairing_comp_symm
    (hB : ∀ (h : G) X Y, B (LieGroup.adRepresentation I G h X)
      (LieGroup.adRepresentation I G h Y) = B X Y)
    (α : MulAut π) {c : π × π →₀ ℤ}
    (hc : Finsupp.mapDomain (fun ab => (α ab.1, α ab.2)) c - c ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ π ℤ))
    {u v : π → GroupLieAlgebra I G}
    (hu : ∀ a b, u (a * b) = LieGroup.adRepresentation I G (φ a) (u b) + u a)
    (hv : ∀ a b, v (a * b) = LieGroup.adRepresentation I G (φ a) (v b) + v a) :
    cupPairing I B (φ.comp (α⁻¹ : MulAut π).toMonoidHom) c (fun γ => u ((α⁻¹ : MulAut π) γ))
        (fun γ => v ((α⁻¹ : MulAut π) γ)) = cupPairing I B φ c u v := by
  have hf : ∀ a b d : π, B (u b) (LieGroup.adRepresentation I G (φ b) (v d)) +
      B (u a) (LieGroup.adRepresentation I G (φ a) (v (b * d))) =
      B (u (a * b)) (LieGroup.adRepresentation I G (φ (a * b)) (v d)) +
        B (u a) (LieGroup.adRepresentation I G (φ a) (v b)) := fun a b d => by
    simp only [hu a b, hv b d, map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, hB]
    ring
  let f : π → π → 𝕜 := fun a b => B (u (α⁻¹ a))
    (LieGroup.adRepresentation I G (φ (α⁻¹ a)) (v (α⁻¹ b)))
  have h := linearCombination_eq_zero_of_mem_boundaries₂ (f := f)
    (fun a b d => by simpa [f] using hf (α⁻¹ a) (α⁻¹ b) (α⁻¹ d)) hc
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_mapDomain] at h
  rw [cupPairing_eq_linearCombination, cupPairing_eq_linearCombination]
  refine h.symm.trans ?_
  congr 2
  funext ab
  simp [f]

end Lie

end Goldman
