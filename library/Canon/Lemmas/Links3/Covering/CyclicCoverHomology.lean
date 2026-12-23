/-
The first homology of an infinite cyclic covering as an Alexander module, on the classes of loops.
-/
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Knot.Blanchfield.Covering

/-!
# The homology of an infinite cyclic covering

For an infinite cyclic covering `p : E → X` the first homology of `E` is the Alexander module of the
homomorphism of the fundamental group of `X` onto the integers that belongs to the covering.  The
isomorphism sends the class of the image of a loop of `E` to the homology class of the loop, and
this determines it.

## Main results

* `Published3.existsUnique_linearEquiv_deckHomology`: there is exactly one such isomorphism.
-/

open AlgebraicTopology LaurentPolynomial CategoryTheory
open scoped unitInterval TensorProduct

namespace Published3

/-- The homology class of a loop is the class of its singular simplex. -/
theorem cycleClass_comp_eq_loopClass {E : Type} [TopologicalSpace E] {e : E} (γ : Path e e) :
    cycleClass ℤ (singularChainComplexB ℤ E) 1 (singularChainComplexB.ofSimplex ℤ 1
        ((γ : C(I, E)).comp stdSimplexHomeomorphUnitInterval)) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) e
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  refine (cycleClass_ofSimplex_one ℤ _ ?_).trans ?_
  · exact (congrArg γ stdSimplexHomeomorphUnitInterval_one).trans (γ.target.trans
      (γ.source.symm.trans (congrArg γ stdSimplexHomeomorphUnitInterval_zero).symm))
  · apply (ModuleCat.mono_iff_injective ((Hurewicz.chains E
      (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyι 1)).1 inferInstance
    rw [Hurewicz.homologyι_loopClass_mk, Hurewicz.homologyι_loopClass_mk]
    congr 4

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

/-- Let `φ` be the homomorphism of the fundamental group of the base onto the integers that belongs
to an infinite cyclic covering: the lift of a loop of class `γ` that starts at `e` ends at
`t ^ (-φ γ) e`.  There is exactly one isomorphism of the Alexander module of `φ` with the first
homology of the covering that sends the class of the image of a loop to the homology class of the
loop. -/
theorem existsUnique_linearEquiv_deckHomology (h : IsInfiniteCyclicCovering p t) {e : E}
    {φ : FundamentalGroup X (p e) →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hm : ∀ γ, (h.1.monodromy γ ⟨e, rfl⟩ : E) = (t ^ (-Multiplicative.toAdd (φ γ))) e) :
    ∃! Φ : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Homeomorph.DeckHomology t h,
      ∀ (γ : Path e e) (k : φ.ker), (k : FundamentalGroup X (p e)) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map h.1.continuous)) →
        Φ (Alexander.Module.mk φ hφ k) = cycleClass ℤ (singularChainComplexB ℤ E) 1
          (singularChainComplexB.ofSimplex ℤ 1
            ((γ : C(I, E)).comp stdSimplexHomeomorphUnitInterval)) := by
  have := h.2.2.1
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ :=
    h.1.isAddQuotientCoveringMap_zpow h.2.1 h.2.2.2.1 fun n hn => h.2.2.2.2 n e (by rw [hn]; rfl)
  obtain rfl : φ = (Hurewicz.monodromyInt hq e)⁻¹ := by
    refine MonoidHom.ext fun γ => ?_
    have h1 := (Hurewicz.monodromyInt_eq_iff hq e γ (-Multiplicative.toAdd (φ γ))).2
      (hq.fundamentalGroupToMulOpposite_apply_eq_Iff.2 (hm γ).symm)
    rw [MonoidHom.inv_apply, h1, ofAdd_neg, inv_inv]
    rfl
  set ψ := (Hurewicz.monodromyInt hq e)⁻¹ with hψdef
  have hN : (FundamentalGroup.map ⟨p, hq.continuous⟩ e).range = ψ.ker :=
    ((Alexander.ker_inv _).trans (Hurewicz.ker_monodromyInt hq e)).symm
  let Ψ := Hurewicz.coveringHomologyEquiv (coeffEquiv.{0} ℤ) hq.toMultiplicative e ψ.ker hN
  let Φ₀ : Additive (Abelianization ψ.ker) ≃+ t.homologyModule :=
    (TensorProduct.lid ℤ (Additive (Abelianization ψ.ker))).symm.toAddEquiv.trans
      Ψ.symm.toAddEquiv
  have hΦ₀ : ∀ k : ψ.ker, Φ₀ (Additive.ofMul (Abelianization.of k)) =
      Ψ.symm ((1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of k)) := fun _ => rfl
  obtain ⟨γ₀, hγ₀⟩ := Hurewicz.monodromyInt_surjective hq e (Multiplicative.ofAdd 1)
  have hγ : ψ γ₀⁻¹ = Multiplicative.ofAdd 1 := by
    rw [hψdef, MonoidHom.inv_apply, map_inv, inv_inv, hγ₀]
  obtain ⟨Φ, hΦ⟩ := LaurentPolynomial.exists_linearEquiv_of_addEquiv
    (show Alexander.Module ψ hφ ≃+ t.homologyModule from Φ₀) fun m => by
    induction m using Alexander.Module.induction_on with
    | h k =>
      rw [Alexander.T_one_smul_mk ψ hφ γ₀⁻¹ hγ k, Homeomorph.T_smul]
      change Φ₀ (Additive.ofMul (Abelianization.of _)) =
        (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩)).hom
          (Φ₀ (Additive.ofMul (Abelianization.of k)))
      rw [hΦ₀, hΦ₀]
      apply Ψ.injective
      rw [LinearEquiv.apply_symm_apply]
      have h1 := Hurewicz.coveringHomologyEquiv_vadd (coeffEquiv.{0} ℤ) hq e ψ.ker hN 1 γ₀
        ((Hurewicz.monodromyInt_eq_iff hq e γ₀ 1).1 hγ₀)
        (Ψ.symm ((1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of k)))
      refine Eq.trans ?_ h1.symm
      rw [LinearEquiv.apply_symm_apply, LinearMap.baseChange_tmul]
      rfl
  have hcls : ∀ (γ : Path e e) (k : ψ.ker), (k : FundamentalGroup X (p e)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map h.1.continuous)) →
        Φ (Alexander.Module.mk ψ hφ k) = cycleClass ℤ (singularChainComplexB ℤ E) 1
          (singularChainComplexB.ofSimplex ℤ 1
            ((γ : C(I, E)).comp stdSimplexHomeomorphUnitInterval)) := by
    intro γ k hk
    rw [cycleClass_comp_eq_loopClass, hΦ]
    refine (hΦ₀ k).trans (Ψ.symm_apply_eq.2 ?_)
    refine Eq.trans ?_ (Hurewicz.coveringHomologyEquiv_loopClass (coeffEquiv.{0} ℤ)
      hq.toMultiplicative e ψ.ker hN
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).symm
    have hk' : k = Hurewicz.rangeEquiv hq.toMultiplicative e ψ.ker hN
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := Subtype.ext hk
    rw [← hk']
  refine ⟨Φ, hcls, fun Φ' hΦ' => ?_⟩
  ext m
  induction m using Alexander.Module.induction_on with
  | h k =>
    obtain ⟨g, hg⟩ : (k : FundamentalGroup X (p e)) ∈
      (FundamentalGroup.map ⟨p, hq.continuous⟩ e).range := hN.ge k.2
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ => exact (hΦ' γ k hg.symm).trans (hcls γ k hg.symm).symm

end Published3
