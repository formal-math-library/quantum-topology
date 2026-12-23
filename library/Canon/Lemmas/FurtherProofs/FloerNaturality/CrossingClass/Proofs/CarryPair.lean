/-
Pairs of circles that meet once are carried to one another inside a connected open set.
-/
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs

/-!
# Carrying a pair of circles inside an open set

Let two pairs of circles that meet once lie in a connected open set of an oriented surface.  A
product of twists inside the set carries the second circle of one pair to that of the other, and a
product which keeps this circle then carries the first one.  So a diffeomorphism which moves no
point outside the set carries one pair to the other.

## Main results

* `FurtherProofs.CrossingClass.exists_diffeomorph_carry_pair`.
-/

open Set Function
open scoped Manifold ContDiff

namespace FurtherProofs.CrossingClass

open Canon

/-- **Pairs of circles that meet once** in a connected open set are carried to one another by a
diffeomorphism which moves no point outside the set. -/
theorem exists_diffeomorph_carry_pair {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y x₀ y₀ : SimpleClosedCurve (𝓡 2) F} (h : x.MeetsOnce y) (h₀ : x₀.MeetsOnce y₀)
    (hx : x.range ⊆ U) (hy : y.range ⊆ U) (hx₀ : x₀.range ⊆ U) (hy₀ : y₀.range ⊆ U) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, EqOn φ id Uᶜ ∧ φ '' x.range = x₀.range ∧ φ '' y.range = y₀.range := by
  have hodd : ∀ {u v : SimpleClosedCurve (𝓡 2) F}, u.MeetsOnce v → u.range ⊆ U → v.range ⊆ U →
      IsPreconnected (U \ v.range) := fun huv hu hv =>
    isPreconnected_diff_of_odd o hU hc hv hu huv.symm.1 (huv.symm.2 ▸ odd_one)
  obtain ⟨T, hT, hTU, hTy⟩ := isTwistEquivalentIn_of_isPreconnected_diff o hU hc hy hy₀
    (hodd h hx hy) (hodd h₀ hx₀ hy₀)
  obtain ⟨S, hS, hl, hr⟩ := hT.exists_inverse
  let s : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F := ⟨⟨T, S, hl, hr⟩, hT.contMDiff, hS.contMDiff⟩
  have hxs : (x.mapDiffeomorph s).range = T '' x.range := x.range_mapDiffeomorph s
  obtain ⟨u, hu, k, hk, hky, hkx⟩ := CarriedKeeping.of_meetsOnce o hU hy₀
    (hxs ▸ (image_mono hx).trans (image_eq_of_eqOn_compl hT.bijective hTU).subset) hx₀
    (SimpleClosedCurve.MeetsOnce.of_image h s hxs hTy.symm) h₀
  obtain ⟨d, rfl⟩ := hk.exists_diffeomorph
  obtain ⟨huU, huy⟩ := toDiffeomorph_keeps hu
  refine ⟨(s.trans (TwistWord.toDiffeomorph u)).trans d, fun p hp => ?_, ?_, ?_⟩
  · show d (TwistWord.toDiffeomorph u (T p)) = p
    rw [hTU hp, id, huU hp, id, hk.apply_of_notMem hp]
  · show (d ∘ TwistWord.toDiffeomorph u ∘ T) '' x.range = x₀.range
    rw [image_comp, image_comp, ← hxs, hkx]
  · show (d ∘ TwistWord.toDiffeomorph u ∘ T) '' y.range = y₀.range
    rw [image_comp, image_comp, hTy, huy, hky]

end FurtherProofs.CrossingClass
