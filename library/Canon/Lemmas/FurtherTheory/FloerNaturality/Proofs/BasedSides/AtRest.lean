/-
Diffeomorphisms between sides that agree near the basepoint.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Composites
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.NaturalFunctor
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.PointSide

/-!
# Diffeomorphisms between sides that agree near the basepoint

For a natural functor of steps a diffeomorphism from a side to one that agrees with it near the
basepoint acts as the end of an isotopy at rest near the basepoint.

## Main results

* `FurtherTheory.FloerNaturality.SideFunctor.IsNatural.exists_carry_eq`.
-/

noncomputable section

open CategoryTheory Set Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {U V : BasedSide X}

/-- Near the basepoint a side is the lower side of a level without critical point. -/
theorem BasedSide.exists_function (U : BasedSide X) :
    ∃ f : X.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ f X.basepoint = 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f X.basepoint ≠ 0 ∧ ∀ x, x ∈ U.carrier ↔ f x < 0 := by
  obtain ⟨g, -, Z, f, hs, hf⟩ := U.exists_isSplittingSet
  have hfw : f X.basepoint = 0 := by
    have h := frontier_lt_subset_eq hs.cut.contMDiff.continuous continuous_const
      (hf ▸ U.mem_frontier)
    exact h
  refine ⟨f, hs.cut.contMDiff, hfw, fun h => ?_, fun x => by rw [← hf]; exact Iff.rfl⟩
  have h1 := hs.cut.pos _ hfw
  rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f X.basepoint = 0 from h] at h1
  exact lt_irrefl _ h1

/-- **A diffeomorphism between sides which agree near the basepoint** acts as the end of an isotopy
at rest near the basepoint. -/
theorem SideFunctor.IsNatural.exists_carry_eq (hn : S.IsNatural)
    (hUV : ∀ᶠ x in 𝓝 X.basepoint, (x ∈ U.carrier ↔ x ∈ V.carrier)) (d : BasedDiffeomorphism X X)
    (hd : d.IsIsotopicToId) (h : d.toDiffeomorph '' U.carrier = V.carrier) :
    ∃ (a : BasedDiffeomorphism X X) (ha : a.IsIsotopicToId)
      (h' : a.toDiffeomorph '' U.carrier = V.carrier)
      (A : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (P : Set X.carrier), IsIsotopyOn univ P A ∧
        P ∈ 𝓝 X.basepoint ∧ (∀ x, a x = A 1 x) ∧ S.carry d hd h = S.carry a ha h' := by
  obtain ⟨i, hi, Ψ, hΨ, h0, h1⟩ := id hd
  obtain ⟨f, hf, hf0, hfw, hfV⟩ := V.exists_function
  have hΨ' : IsIsotopyOn univ {X.basepoint} fun t => (Ψ t).toDiffeomorph :=
    ⟨hΨ, fun x => (h0 x).trans (hi x), fun _ x hx => absurd (mem_univ x) hx, fun t x hx => by
      rw [mem_singleton_iff.1 hx]; exact (Ψ t).map_basepoint⟩
  have hUV' : (Ψ 1).toDiffeomorph '' U.carrier = V.carrier := by
    rw [← h]
    exact image_congr fun x _ => h1 x
  obtain ⟨A, B, hA, hAw, ⟨L, -, -, hB⟩, hBV, hAB⟩ := hΨ'.exists_factor_of_side hf hf0 hfw
    (mem_singleton _)
    (Eventually.of_forall fun x hx => hx) hUV' (by
      filter_upwards [hUV] with x hx using hx.trans (hfV x)) (Eventually.of_forall hfV) univ_mem
  have hdAB : ∀ x, d x = hB.based 1 (hA.based 1 x) := fun x => (h1 x).symm.trans (hAB x)
  have hAU : (hA.based 1).toDiffeomorph '' U.carrier = V.carrier := by
    have h2 : (hB.based 1).toDiffeomorph '' ((hA.based 1).toDiffeomorph '' U.carrier) =
        (hB.based 1).toDiffeomorph '' V.carrier := by
      rw [image_image, show (hB.based 1).toDiffeomorph '' V.carrier = V.carrier from hBV 1, ← h]
      exact image_congr fun x _ => (hdAB x).symm
    exact (hB.based 1).toDiffeomorph.injective.image_injective h2
  refine ⟨hA.based 1, hA.isIsotopicToId 1, hAU, A, {x | ∀ t, A t x = x},
    ⟨hA.contMDiff, hA.apply_zero, hA.eq_of_notMem, fun t x hx => hx t⟩, hAw, fun _ => rfl, ?_⟩
  rw [← S.carry_trans (hA.based 1) (hB.based 1) d (hA.isIsotopicToId 1) (hB.isIsotopicToId 1) hd hAU
    (hBV 1) hdAB h, hn.carry_of_keep (Ψ := hB.based) hB.contMDiff hB.apply_zero hBV, Iso.trans_refl]

end FurtherTheory.FloerNaturality

end
