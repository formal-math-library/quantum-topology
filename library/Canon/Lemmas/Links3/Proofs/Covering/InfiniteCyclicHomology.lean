import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Lemmas.Links3.Covering.TorusCover
import Canon.Lemmas.Links3.Proofs.Alexander.GroupModule
import Canon.Lemmas.Links3.Proofs.Cohomology.KroneckerOne
import Canon.Lemmas.Links3.Proofs.Covering.InfiniteCyclicGroup
import Canon.Published3.Topology.InfiniteCyclicCoverHomology

/-!
# The homology of an infinite cyclic covering

Let the base of an infinite cyclic covering have a cyclic abelianised fundamental group.  A proof
identifies the Alexander module of the base, made from the inverse of the loop below the deck
transformation, with the first homology of the covering, by `IsInfiniteCyclicCover.homologyEquiv`.
This is the official isomorphism `Published3.infiniteCyclicCoverHomologyEquiv`, once the two
Alexander modules and the two homology groups are identified.

## Main results

* `homologyEquiv_eq`
-/

open AlgebraicTopology CategoryTheory LaurentPolynomial
open scoped unitInterval

namespace Published3.Links.InfiniteCyclicHomology

/-- The two versions of the Hurewicz map send a loop to the same class. -/
theorem otherHomologyEquiv_cycleClass_loop {E : Type} [TopologicalSpace E] {e : E} (γ : Path e e) :
    otherHomologyEquiv 1 E (cycleClass ℤ (singularChainComplexB ℤ E) 1
        (singularChainComplexB.ofSimplex ℤ 1
          ((γ : C(I, E)).comp stdSimplexHomeomorphUnitInterval))) =
      (Canon.Hurewicz.toHomology e).hom
        (Canon.abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  rw [cycleClass_comp_eq_loopClass, Canon.toHomology_eq_loopClass]
  apply (ModuleCat.mono_iff_injective ((Canon.singularChainComplex E).homologyι 1)).1 inferInstance
  refine Eq.trans ?_ (Hurewicz.homologyι_loopClass_mk (A₀ := ModuleCat.of ℤ ℤ)
    (LinearEquiv.refl ℤ ℤ) γ).symm
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality
    (KroneckerOne.intChainMap E) 1) _).trans ?_
  refine (congrArg (HomologicalComplex.opcyclesMap (KroneckerOne.intChainMap E) 1).hom
    (Hurewicz.homologyι_loopClass_mk (coeffEquiv.{0} ℤ) γ)).trans ?_
  refine (ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap
    (KroneckerOne.intChainMap E) 1) _).trans ?_
  exact congrArg ((Canon.singularChainComplex E).pOpcycles 1).hom
    (KroneckerOne.intChainMap_ofSimplex _)

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {τ : E ≃ₜ E}
  (hp : Canon.IsInfiniteCyclicCover p τ) {e : E}
  (hgen : ∃ g : FundamentalGroup X (p e), Subgroup.zpowers (Abelianization.of g) = ⊤)
  {φ : FundamentalGroup X (p e) →* Multiplicative ℤ} (hφ : Function.Surjective φ)
  (hm : ∀ γ, (hp.isCoveringMap.monodromy γ ⟨e, rfl⟩ : E) = (τ ^ (-Multiplicative.toAdd (φ γ))) e)

include hm in
/-- The homomorphism that belongs to the covering has the value `1` on the inverse of the loop below
the deck transformation. -/
theorem apply_inv_deckLoop : φ (hp.deckLoop e)⁻¹ = Multiplicative.ofAdd 1 := by
  have := hp.pathConnected
  have h1 : (hp.isCoveringMap.monodromy (hp.deckLoop e) ⟨e, rfl⟩ : E) = τ e := by
    rw [hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩) (ey := ⟨τ e, hp.comp_eq e⟩)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e (τ e))) ?_]
    exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _) |>.symm
  have h2 := (hm (hp.deckLoop e)).symm.trans h1
  have h3 : (τ ^ (-Multiplicative.toAdd (φ (hp.deckLoop e)) - 1)) (τ e) = τ e := by
    rw [← Homeomorph.mul_apply, zpow_sub_one, inv_mul_cancel_right]
    exact h2
  have h4 := hp.free _ _ h3
  rw [map_inv]
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_inv, toAdd_ofAdd]
  omega

include hgen hm in
/-- The kernel of the homomorphism that belongs to the covering is the commutator subgroup. -/
theorem ker_eq_commutator : φ.ker = commutator (FundamentalGroup X (p e)) := by
  obtain ⟨ψ, -, hker, hψ⟩ :=
    exists_deckCharacter ((InfiniteCyclic.isInfiniteCyclicCover_iff p τ).1 hp) e
  obtain rfl : φ = ψ := by
    refine MonoidHom.ext fun γ => Multiplicative.toAdd.injective ?_
    have h1 := (hm γ).symm.trans (hψ γ)
    have h2 := hp.free (Multiplicative.toAdd (φ γ) - Multiplicative.toAdd (ψ γ)) e (by
      rw [sub_eq_add_neg, zpow_add, Homeomorph.mul_apply, ← h1, ← Homeomorph.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero]
      rfl)
    exact sub_eq_zero.1 h2
  exact hker.trans (hp.range_map_eq_commutator hgen)

/-- **The isomorphism with the first homology is the official one.**  Let `φ` be the homomorphism of
the fundamental group of the base onto the integers that belongs to the covering; there is one by
`Published3.exists_deckCharacter`.  The Alexander module of the proof is the official one of `φ`,
the class of an element of the kernel going to the class of the same element, and the isomorphism of
the proof is the official one of `φ`. -/
theorem homologyEquiv_eq :
    ∃ f : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule (hp.deckLoop e)⁻¹,
      (∀ (k : φ.ker) (c : commutator (FundamentalGroup X (p e))),
        (k : FundamentalGroup X (p e)) = c →
          f (Alexander.Module.mk φ hφ k) = Canon.AlexanderModule.mk _ c) ∧
      ∀ m, hp.homologyEquiv hgen (f m) = otherHomologyEquiv 1 E (infiniteCyclicCoverHomologyEquiv
        ((InfiniteCyclic.isInfiniteCyclicCover_iff p τ).1 hp) hφ hm m) := by
  obtain ⟨f, hf⟩ := AlexanderModule.exists_linearEquiv φ hφ (ker_eq_commutator hp hgen hm)
    (hp.deckLoop e)⁻¹ (apply_inv_deckLoop hp hm)
  refine ⟨f, fun k c hk => (hf k).trans (congrArg (Canon.AlexanderModule.mk _) (Subtype.ext hk)),
    fun m => ?_⟩
  obtain ⟨k, rfl⟩ := Alexander.Module.mk_surjective φ hφ m
  rw [hf]
  obtain ⟨g, hg⟩ := (hp.equivCommutator hgen).surjective
    ⟨k, ker_eq_commutator hp hgen hm ▸ k.2⟩
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  refine (congrArg (fun c => (Canon.Hurewicz.toHomology e).hom (Canon.abelianizedClass c))
    ((hp.equivCommutator hgen).symm_apply_eq.2 hg.symm)).trans ?_
  refine (otherHomologyEquiv_cycleClass_loop γ).symm.trans (congrArg _ ?_)
  exact (Classical.choose_spec (existsUnique_linearEquiv_deckHomology
    ((InfiniteCyclic.isInfiniteCyclicCover_iff p τ).1 hp) hφ hm).exists γ k
      (congrArg Subtype.val hg).symm).symm

end Published3.Links.InfiniteCyclicHomology
