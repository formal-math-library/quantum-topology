import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Lemmas.Braid.GammaGroup.Bridge
import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove.Proofs

/-!
# `γₙ`-equivalence of knots

In the proofs two knots are `γₙ`-equivalent when diagrams of them are read off, strand by strand,
from two pure braids on one odd number of strands that agree modulo the `n`-th term of the lower
central series. The official relation draws the short-circuit closure in space and compares the
braids in the union of the pure braid groups. Both relations say that the knots are not told apart
by the Vassiliev invariants of order less than `n`, so they agree.

## Main results

* `Published2.Links.GammaEquivalence.gammaEquiv_iff`: the two relations agree, for all knots and
  every `n`.
* `Published2.Links.GammaEquivalence.toPeriodOneKnot_bijective`: every knot of the proofs is an
  official one, by the change of the period.
-/

open scoped Manifold

namespace Published2.Links.GammaEquivalence

open Canon SlicedTangle

/-- In the proofs, `γₙ₊₁`-equivalent knots are not told apart by the invariants of order at most
`n`: a deep pure braid is removed from a presentation by moves which keep these invariants. -/
theorem isNEquivalent_of_gammaEquiv {n : ℕ} {K K' : Canon.Knot} (h : GammaEquiv (n + 1) K K') :
    IsNEquivalent n K K' := by
  obtain ⟨v, v', hv, hv', as, X, w, hX, ⟨g, hg, hgw⟩, i, i'⟩ := GammaEquiv.iff_gammaChange.1 h
  have hrem := BraidGroup.mem_of_mem_lowerCentralSeries
    (isFoldClosed_removableBraids n (Set.univ : Set (TangleEnd Unit)))
    (fun _ h _ hx => inclusion_treeWord_mem_removableBraids h hx) hg
  have hbox := (hrem.2 (pairEnds as) w (length_pairEnds as) (fun _ _ => trivial) hgw.symm).append
    (.refl (isPath_pairCaps as))
  obtain ⟨L, hL, e⟩ := exists_hasWord_eqvGen_brunnianMove (hv'.congr i') (hbox.appendLeft hX)
  have hKL : K.type = L.type := Knot.type_eq_iff.2 <| (hv.congr i).isIsotopic hL
    ((hv.congr i).plainIsotopic (hv.congr i) K.1.isIsotopic_refl)
  exact isNEquivalent_of_eqvGen_brunnianMove (hKL ▸ e.symm)

/-- The official `γₙ₊₁`-equivalent knots are those that no Vassiliev invariant of order at most `n`
tells apart. -/
theorem gammaEquivalent_succ_iff {n : ℕ}
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    Braid.GammaEquivalent (n + 1) K K' ↔
      ∀ (A : Type) [AddCommGroup A] (v : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → A),
        Knot.Link.IsVassilievOfOrderLE n v → v K = v K' :=
  ⟨fun h _ _ _ hv => h.eq_of_isVassilievOfOrderLE' hv,
    fun h => (Braid.ClosureGammaRel.of_forall_isVassilievOfOrderLE h).gammaEquivalent⟩

/-- **`γₙ`-equivalence of knots, as the proofs use it, is the official relation**, for all knots and
every `n`. The knots of the proofs have period one, the official ones period `2π`. -/
theorem gammaEquiv_iff (n : ℕ) (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    GammaEquiv n K.toPeriodOneKnot K'.toPeriodOneKnot ↔ Braid.GammaEquivalent n K K' := by
  have key : ∀ d : ℕ, GammaEquiv (d + 1) K.toPeriodOneKnot K'.toPeriodOneKnot ↔
      Braid.GammaEquivalent (d + 1) K K' := fun d => by
    rw [gammaEquivalent_succ_iff, Knot.Link.forall_isVassilievOfOrderLE_eq_iff_isNEquivalent]
    exact ⟨isNEquivalent_of_gammaEquiv, GammaEquiv.of_isNEquivalent⟩
  cases n with
  | zero => exact key 0
  | succ d => exact key d

/-- Every knot of the proofs is an official knot after the change of the period, and only one. -/
theorem toPeriodOneKnot_bijective :
    Function.Bijective (Knot.Link.toPeriodOneKnot) := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨fun K K' h => Knot.Link.ext fun i t => ?_, fun ⟨⟨c, γ, h₁, h₂, h₃, h₄⟩, hc⟩ => ?_⟩
  · have ht := congrArg (fun k : Canon.Knot => k.curve (t / (2 * Real.pi))) h
    rw [Subsingleton.elim i 0]
    simpa only [Knot.Link.toPeriodOneKnot_curve, mul_div_cancel₀ t hp] using ht
  · obtain rfl : c = 1 := hc
    refine ⟨Knot.Link.ofPeriodOne ⟨1, γ, h₁, h₂, h₃, h₄⟩ (Equiv.refl (Fin 1)), Subtype.ext ?_⟩
    have h : (fun (i : Fin 1) (t : ℝ) => γ i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))) = γ :=
      funext fun i => funext fun t => by rw [inv_mul_cancel_left₀ hp]
    show Link.mk 1 (fun i t => γ i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))) _ _ _ _ = _
    congr

end Published2.Links.GammaEquivalence
