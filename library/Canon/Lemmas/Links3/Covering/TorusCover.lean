/-
The infinite cyclic covering of the torus by a cylinder.
-/
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Links3.Covering.CyclicCoverHomology
import Canon.Topology.InfiniteCyclicCovering

/-!
# The infinite cyclic covering of the torus by a cylinder

An infinite cyclic covering whose total space is not simply connected, for use in tests.

## Main results

* `Published3.isInfiniteCyclicCovering_prodMap_id`: products with a path connected space.
* `Published3.isInfiniteCyclicCovering_torus`: the cylinder `ℝ × S¹` covers the torus.
* `Published3.exists_deckCharacter`: the homomorphism onto the integers that belongs to a covering.
* `Published3.exists_cycleClass_ne_neg`: a loop of the cylinder whose class is not of order two.
-/

open AlgebraicTopology
open scoped unitInterval

namespace Published3

section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

/-- The product of an infinite cyclic covering with a path connected space. -/
theorem isInfiniteCyclicCovering_prodMap_id {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (h : IsInfiniteCyclicCovering p t) :
    IsInfiniteCyclicCovering (Prod.map p id : E × Y → X × Y)
      (t.prodCongr (Homeomorph.refl Y)) := by
  have := h.2.2.1
  have hpow : ∀ (n : ℤ) (a : E × Y),
      (t.prodCongr (Homeomorph.refl Y) ^ n) a = ((t ^ n) a.1, a.2) := by
    intro n
    induction n with
    | zero => exact fun a => rfl
    | succ n ih =>
      intro a
      rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
      rfl
    | pred n ih =>
      intro a
      rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
      rfl
  refine ⟨h.1.prodMap IsCoveringMap.id, h.2.1.prodMap Function.surjective_id, inferInstance,
    fun a b => ?_, fun n a ha => ?_⟩
  · rw [Prod.ext_iff]
    change p a.1 = p b.1 ∧ a.2 = b.2 ↔ _
    rw [h.2.2.2.1]
    constructor
    · rintro ⟨⟨n, hn⟩, h2⟩
      exact ⟨n, (hpow n a).trans (Prod.ext hn h2)⟩
    · rintro ⟨n, hn⟩
      obtain rfl := (hpow n a).symm.trans hn
      exact ⟨⟨n, rfl⟩, rfl⟩
  · rw [hpow] at ha
    exact h.2.2.2.2 n a.1 (congrArg Prod.fst ha)

end

/-- The cylinder `ℝ × S¹` covers the torus `S¹ × S¹`. -/
theorem isInfiniteCyclicCovering_torus :
    IsInfiniteCyclicCovering (Prod.map Circle.exp id : ℝ × Circle → Circle × Circle)
      ((Homeomorph.addRight (2 * Real.pi)).prodCongr (Homeomorph.refl Circle)) := by
  refine isInfiniteCyclicCovering_prodMap_id ⟨Circle.isCoveringMap_exp, Circle.exp_surjective,
    inferInstance, Circle.exp_eq_exp_iff_exists_zpow_addRight, fun n e he => ?_⟩
  rw [Homeomorph.zpow_addRight_apply, add_eq_left, zsmul_eq_mul, mul_eq_zero] at he
  exact Int.cast_eq_zero.1 (he.resolve_right (by positivity))

/-- The homomorphism of the fundamental group of the base onto the integers that belongs to an
infinite cyclic covering; its kernel consists of the classes of the images of loops. -/
theorem exists_deckCharacter {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    {t : E ≃ₜ E} (h : IsInfiniteCyclicCovering p t) (e : E) :
    ∃ φ : FundamentalGroup X (p e) →* Multiplicative ℤ, Function.Surjective φ ∧
      φ.ker = (FundamentalGroup.map ⟨p, h.1.continuous⟩ e).range ∧
      ∀ γ, (h.1.monodromy γ ⟨e, rfl⟩ : E) = (t ^ (-Multiplicative.toAdd (φ γ))) e := by
  have := h.2.2.1
  obtain ⟨ψ, hψ, hker, hm⟩ := h.1.exists_monodromy_eq_zpow h.2.1 h.2.2.2.1
    (fun n hn => h.2.2.2.2 n e (by rw [hn]; rfl)) e
  refine ⟨ψ⁻¹, Alexander.surjective_inv hψ, (Alexander.ker_inv ψ).trans hker, fun γ => ?_⟩
  rw [MonoidHom.inv_apply, toAdd_inv, neg_neg]
  exact hm γ

/-- The homology class of a loop that runs once around the cylinder is not its own inverse. -/
theorem exists_cycleClass_ne_neg : ∃ γ : Path ((0 : ℝ), (1 : Circle)) (0, 1),
    cycleClass ℤ (singularChainComplexB ℤ (ℝ × Circle)) 1 (singularChainComplexB.ofSimplex ℤ 1
      ((γ : C(I, ℝ × Circle)).comp stdSimplexHomeomorphUnitInterval)) ≠
        -cycleClass ℤ (singularChainComplexB ℤ (ℝ × Circle)) 1
          (singularChainComplexB.ofSimplex ℤ 1
            ((γ : C(I, ℝ × Circle)).comp stdSimplexHomeomorphUnitInterval)) := by
  obtain ⟨b, hb⟩ := (Circle.fundamentalGroupEquiv 1).surjective (Multiplicative.ofAdd 1)
  induction b using Path.Homotopic.Quotient.ind with | mk β => ?_
  refine ⟨(Path.refl (0 : ℝ)).prod β, fun h => ?_⟩
  rw [cycleClass_comp_eq_loopClass] at h
  -- the winding number around the circle
  let F : ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (ℝ × Circle)) →ₗ[ℤ] ℤ :=
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap ∘ₗ
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.snd : C(ℝ × Circle, Circle)))).hom
  have hF : F (Hurewicz.loopClass (coeffEquiv.{0} ℤ) ((0 : ℝ), (1 : Circle)) (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Path.refl (0 : ℝ)).prod β))))) =
        1 := by
    refine (congrArg (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ))
      (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) ContinuousMap.snd _ _)).trans ?_
    refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) (1 : Circle)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β))).trans ?_
    rw [hb]
    rfl
  have h2 := hF.symm.trans (((congrArg F h).trans (F.map_neg _)).trans (congrArg Neg.neg hF))
  norm_num at h2

end Published3
