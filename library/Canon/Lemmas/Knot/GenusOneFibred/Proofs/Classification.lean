/-
Genus one fibred knots are the trefoils and the figure-eight knot.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Lemmas.Knot.CableRoot
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.FigureEightModel
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Rigidity
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Knot.TrefoilMirror
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph

/-!
# Genus one fibred knots

A knot with a fibre surface of genus one is the right-handed trefoil, the left-handed trefoil or
the figure-eight knot: its group with the peripheral subgroup is that of one of the two
monodromies, so by rigidity a homeomorphism of the sphere carries it to the trefoil or to the
figure-eight knot, and homeomorphisms of the sphere are isotopic to the identity or to a
reflection.

## Main results

* `Knot.GenusOneFibred.isotopicB_of_coarseEquivalent`: knots up to homeomorphisms of the sphere.
* `Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight`: the classification.
-/

open scoped Manifold
open Metric Set

noncomputable section

namespace Knot.GenusOneFibred

open SemidirectProduct

variable {K M : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot carried to a knot of space by a homeomorphism of the sphere is isotopic to it or to
its mirror image, when both are invertible. -/
theorem isotopicB_of_coarseEquivalent {k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1}
    (hrev : k.IsotopicB k.reverse) (h : CoarseEquivalent K.carrier k.toSphere.carrier) :
    K.IsotopicB k.toSphere ∨ K.IsotopicB k.mirror.toSphere := by
  have key : ∀ {j : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1},
      j.IsotopicB j.reverse → AmbientIsotopic K.carrier j.toSphere.carrier →
        K.IsotopicB j.toSphere := by
    intro j hj ha
    rcases Link.isotopicB_or_reverse_of_ambientIsotopic_carrier ha with h₁ | h₁
    · exact h₁
    · have h₂ := h₁.reverse
      rw [Link.reverse_reverse, ← Link.toSphere_reverse] at h₂
      exact h₂.trans hj.toSphere.symm
  obtain ⟨H, hH⟩ := h
  rcases Canon.areIsotopic_refl_or_trans_sphereFlip H with hi | hi
  · exact Or.inl (key hrev (Canon.AreAmbientIsotopic.ambientIsotopic ⟨H, hi, hH⟩))
  · refine Or.inr (key hrev.mirror (Canon.AreAmbientIsotopic.ambientIsotopic ⟨_, hi, ?_⟩))
    refine (image_comp Canon.sphereFlip H K.carrier).trans ?_
    rw [hH]
    simp only [Link.toSphere, Link.mirror, Link.carrier_map, Set.image_image]
    refine Set.image_congr fun p _ => ?_
    rw [← sphereReflect_stereoInv]
    exact Subtype.ext (sphereReflect_coe _).symm

/-- In a group isomorphic to a mapping torus group by an isomorphism onto whose pair the
peripheral subgroup goes, the second element of the pair has infinite order. -/
theorem eq_zero_of_zpow_eq_one {ψ : MulAut (FreeGroup (Fin 2))} {G : Type*} [Group G]
    (e : MappingTorusGroup ψ ≃* G) {μ ℓ : G} (hc : Commute μ ℓ)
    (he : (peripheral ψ).map e.toMonoidHom = Subgroup.closure {μ, ℓ}) (j : ℤ) (hj : ℓ ^ j = 1) :
    j = 0 := by
  have hpow : ∀ p ∈ peripheral ψ, ∃ i : ℤ, e p ^ j = μ ^ i := fun p hp => by
    obtain ⟨i, k, hik⟩ := Subgroup.exists_zpow_mul_zpow_of_mem_closure_pair hc
      (he ▸ Subgroup.mem_map_of_mem e.toMonoidHom hp)
    refine ⟨i * j, ?_⟩
    rw [show e p = μ ^ i * ℓ ^ k from hik, (hc.zpow_zpow i k).mul_zpow, ← zpow_mul, ← zpow_mul,
      mul_comm k, zpow_mul ℓ, hj, one_zpow, mul_one]
  obtain ⟨p, hp⟩ := hpow _ (Subgroup.subset_closure (Or.inl rfl) : inl boundaryWord ∈ _)
  obtain ⟨q, hq⟩ := hpow _ stableLetter_mem
  by_contra hj0
  have h : (inl boundaryWord : MappingTorusGroup ψ) ^ (j * q) = stableLetter ψ ^ (j * p) := by
    refine e.injective ?_
    rw [map_zpow, map_zpow, zpow_mul, zpow_mul, hp, hq, ← zpow_mul, ← zpow_mul, mul_comm]
  have hright := congrArg (fun z => (rightHom z).toAdd) h
  simp only [map_zpow, rightHom_inl, stableLetter, rightHom_inr, one_zpow, toAdd_one,
    toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at hright
  rw [← hright, zpow_zero, ← map_zpow, map_eq_one_iff _ inl_injective,
    IsMulTorsionFree.zpow_eq_one_iff_right (show boundaryWord ≠ 1 by decide)] at h
  rcases mul_eq_zero.1 h with h | h
  · exact hj0 h
  · subst h
    have ht : stableLetter ψ ^ j = 1 := e.injective (by rw [map_zpow, hq, zpow_zero, map_one])
    have := congrArg (fun z => (rightHom z).toAdd) ht
    simp only [map_zpow, map_one, stableLetter, rightHom_inr, toAdd_one, toAdd_zpow, toAdd_ofAdd,
      smul_eq_mul, mul_one] at this
    exact hj0 this

/-- Knots with the same monodromy are carried onto each other by a homeomorphism of the sphere. -/
theorem coarseEquivalent_of_monodromy {x : K.complement} {x' : M.complement}
    {μ ℓ : FundamentalGroup K.complement x} {μ' ℓ' : FundamentalGroup M.complement x'}
    {ψ : MulAut (FreeGroup (Fin 2))} (hp : IsPeripheralPair K μ ℓ)
    (hp' : IsPeripheralPair M μ' ℓ') (e : MappingTorusGroup ψ ≃* FundamentalGroup K.complement x)
    (he : (peripheral ψ).map e.toMonoidHom = Subgroup.closure {μ, ℓ})
    (e' : MappingTorusGroup ψ ≃* FundamentalGroup M.complement x')
    (he' : (peripheral ψ).map e'.toMonoidHom = Subgroup.closure {μ', ℓ'}) :
    CoarseEquivalent K.carrier M.carrier := by
  refine coarseEquivalent_of_peripheral_mulEquiv hp hp'
    (eq_zero_of_zpow_eq_one e' (commute_of_isPeripheralPair hp') he') (e.symm.trans e') ?_
  rw [← he, ← he', Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun z => congrArg e' (e.symm_apply_apply z)

/-- The torus knot `T(3, 2)` is not isotopic to the figure-eight knot, which is no cable. -/
theorem not_isotopicB_figureEight_torusKnot (h : Int.gcd 3 2 = 1) :
    ¬ figureEight.toSphere.IsotopicB (torusKnot 3 2 h) := fun hiso =>
  not_isCable_figureEight (p := 3) (q := 2) (by decide)
    ⟨SphereTube.tube 0, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
      SphereTube.preservesOrientation_tube 0, torusKnot 3 2 h,
      SphereTube.torusKnot_apply_eq_tube 3 2 h, hiso⟩

/-- **Genus one fibred knots are the trefoils and the figure-eight knot.**  A knot in the 3-sphere
with a fibre surface of genus one is isotopic to the right-handed trefoil, to the left-handed
trefoil or to the figure-eight knot. -/
theorem isotopicB_trefoil_or_figureEight {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : IsFibreSurface K F) (hg : Surface.IsOfType F 1 1 0) :
    K.IsotopicB rightTrefoil.toSphere ∨ K.IsotopicB leftTrefoil.toSphere ∨
      K.IsotopicB figureEight.toSphere := by
  have h32 : Int.gcd 3 2 = 1 := by decide
  obtain ⟨x₈, μ₈, ℓ₈, e₈, hp₈, he₈⟩ := exists_mulEquiv_figureEight
  obtain ⟨xT, μT, ℓT, ψT, hpT, hψT, eT, heT⟩ := exists_mulEquiv_of_isFibreSurface
    (TrefoilFibre.isFibreSurface_closedFibre h32 1) (Milnor.isOfType_closedFibre 1)
  have hmirror : figureEight.mirror.toSphere.IsotopicB figureEight.toSphere :=
    figureEight_isotopic_mirror.toSphere.symm
  have hT : ψT = trefoilMonodromy := by
    refine hψT.resolve_right fun h => ?_
    subst h
    refine not_isotopicB_figureEight_torusKnot h32 ?_
    rcases isotopicB_of_coarseEquivalent figureEight_isotopic_reverse
      (coarseEquivalent_of_monodromy hpT hp₈ eT heT e₈ he₈) with h | h
    · exact h.symm
    · exact (h.trans hmirror).symm
  subst hT
  obtain ⟨x, μ, ℓ, ψ, hp, rfl | rfl, e, he⟩ := exists_mulEquiv_of_isFibreSurface hF hg
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hc : CoarseEquivalent K.carrier rightTrefoil.toSphere.carrier := by
      obtain ⟨H, hH⟩ := coarseEquivalent_of_monodromy hp hpT e he eT heT
      obtain ⟨f, hf⟩ := (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot
        h32).symm.ambientIsotopic_carrier_sphere.exists_homeomorph
      exact ⟨H.trans f, (image_comp f H _).trans (by rw [hH, hf])⟩
    rcases isotopicB_of_coarseEquivalent rightTrefoil_isotopic_reverse hc with h | h
    · exact Or.inl h
    · rw [show rightTrefoil.mirror = leftTrefoil from Link.ext fun i t => by
        show mirrorMap (mirrorMap (leftTrefoil i t)) = _
        rw [mirrorMap_apply, mirrorMap_apply]
        ext r
        fin_cases r <;> simp] at h
      exact Or.inr (Or.inl h)
  · rcases isotopicB_of_coarseEquivalent figureEight_isotopic_reverse
      (coarseEquivalent_of_monodromy hp hp₈ e he e₈ he₈) with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (h.trans hmirror))

end Knot.GenusOneFibred

end
