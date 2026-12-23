/-
The official chain map of an excision cobordism is a chain map.
-/
import Canon.Lemmas.Supplements.Excision.Parity
import Canon.Lemmas.FurtherProofs.Excision.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Excision.InstantonCounts
import Canon.Lemmas.FurtherProofs.Excision.StandardBordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsForm
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitChainMap

/-!
# The chain map of an excision cobordism

The entries of the official chain map of an excision cobordism are numbers of solutions on a bordism
between slices, whose differentials are those of the two links.  So it commutes with the
differentials.  It also keeps the parity of the index, so it is a chain map.  The image of an
oriented critical point is the sum of the ends of the instantons of index zero which start at it.

## Main results

* `FarTopology.Excision.exists_chainMap_point_eq_sum`: **the image of a critical point.**
* `FarTopology.Excision.isChainMap_of_isGood`
-/

open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open InstantonWeb (MarkedConnection)

namespace FarTopology.Excision

open CobordismData

attribute [local instance] borel

variable {X X' : TwistedLink} {T : TorusExcision X X'} {S : T.StandardCobordism}
  {a : TwistedFloerData X (dualClasses T.tori)} {b : TwistedFloerData X' (dualClasses T.symm.tori)}

local instance : BorelSpace S.W := ⟨rfl⟩

variable (h : T.IsNonIntegralAway)
  (E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)) (hg : E.IsGood 1)
include h hg

/-- The instantons of index zero are counted by a matrix, which commutes with those of the
differentials. -/
private theorem exists_isCountedBy_of_isCounted {p O q τ} (hc : E.IsCounted p O q τ) :
    ∃ (C C' : Type) (_ : Fintype C) (_ : Fintype C') (cls : a.OrientedPoint → C)
      (cls' : b.OrientedPoint → C') (σ : a.OrientedPoint → ℤ) (σ' : b.OrientedPoint → ℤ)
      (d : C → C → ℤ) (d' : C' → C' → ℤ) (n : C → C' → ℤ),
      IsSignedBy TwistedFloerData.SamePoint cls σ ∧ IsSignedBy TwistedFloerData.SamePoint cls' σ' ∧
      (∃ target ε, IsCountedBy cls σ cls σ TwistedFloerData.IsIncidence target ε d) ∧
      (∃ target ε, IsCountedBy cls' σ' cls' σ' TwistedFloerData.IsIncidence target ε d') ∧
      (∃ target ε, IsCountedBy cls σ cls' σ' E.IsCounted target ε n) ∧
      ∀ s t, ∑ x, d s x * n x t = ∑ y, n s y * d' y t := by
  have : Nonempty X.Y := ⟨T.collar 0 ((1, 1), 0)⟩
  have : Nonempty X'.Y := ⟨T.symm.collar 0 ((1, 1), 0)⟩
  have : Nonempty a.OrientedPoint := ⟨p⟩
  have : Nonempty b.OrientedPoint := ⟨q⟩
  obtain ⟨c, hc, -⟩ := hc
  obtain ⟨Q, ι, _, _, D, hD⟩ := TwistedFloerData.exists_isReadBy h a E.convex_left p.connection
  obtain ⟨Q', κ, _, _, D', hD'⟩ :=
    TwistedFloerData.exists_isReadBy h.symm b E.convex_right q.connection
  have hr := Fin.val_injective.comp (Fintype.equivFin ι).injective
  have hr' := Fin.val_injective.comp (Fintype.equivFin κ).injective
  obtain ⟨cls, σ, hσ⟩ := hD _ hr
  obtain ⟨cls', σ', hσ'⟩ := hD' _ hr'
  obtain ⟨m⟩ : Nonempty ((E.bifoldEnds hc.1 hc.2.1).Model E.isOriented E.isConvex
      (sliceTerms Q Q') (1 / 2)) := BifoldEnds.nonempty_model c.isConnection (by norm_num)
  obtain ⟨w, hw, hn⟩ := exists_isOrbitCount hg (by norm_num) (by norm_num) hr hr' hσ hσ' m
  obtain ⟨V, hV⟩ := exists_isDivided m D D'
  obtain ⟨Y, j, hj⟩ := hV.exists_isRealisedBy
  obtain ⟨θ, hθ⟩ := hj.exists_isPartOf hw.isSmooth (hV.isAtEnds hw)
  obtain ⟨n, hn, hN⟩ := hn V hV Y j hj θ hθ
  refine ⟨_, _, inferInstance, inferInstance, cls, cls', σ, σ', _, _, n, hσ.isSignedBy,
    hσ'.isSignedBy, hσ.isCountedBy hr, hσ'.isCountedBy hr', hN, fun s t => ?_⟩
  have h2 := congrFun₂ hn.differentialRight_eq s t
  rw [OrbitEntries.differentialRight_eq_sum, OrbitEntries.differentialLeft_eq_sum] at h2
  simp only [mul_assoc, mul_left_comm (n s _), ← Finset.mul_sum]
  convert congrArg (-FurtherProofs.InstantonKnot.lineSign * ·) h2

/-- **The official chain map** of an excision takes an oriented critical point `p` to the sum of the
ends of the instantons of index zero which start at `p`, with their signs: up to isomorphism there
are finitely many of these instantons, and each has one end with its sign. -/
theorem exists_chainMap_point_eq_sum (p : a.OrientedPoint) :
    ∃ (s : Finset (Set (MarkedConnection E.atlas Set.univ S.curve)))
      (v : Set (MarkedConnection E.atlas Set.univ S.curve) → b.Chain),
      (∀ O, O ∈ s ↔ ∃ q σ, IsUnit σ ∧ E.IsCounted p O q σ) ∧
        (∀ O q σ, IsUnit σ → E.IsCounted p O q σ →
          σ • SignedQuotient.point TwistedFloerData.SamePoint q = v O) ∧
        E.chainMap (SignedQuotient.point TwistedFloerData.SamePoint p) = ∑ O ∈ s, v O := by
  by_cases hc : ∃ p O q τ, IsUnit τ ∧ E.IsCounted p O q τ
  · obtain ⟨p', O, q, τ, -, hc⟩ := hc
    obtain ⟨C, C', _, _, cls, cls', σ, σ', d, d', n, hσ, hσ', -, -, ⟨_, _, hn⟩, -⟩ :=
      exists_isCountedBy_of_isCounted h E hg hc
    exact hn.exists_countHom_point_eq_sum hσ hσ' p
  · have h0 : E.chainMap = 0 := countHom_eq_zero fun p O q τ h hτ => hc ⟨p, O, q, τ, hτ, h⟩
    refine ⟨∅, 0, fun O => ?_, fun O q τ hτ h => (hc ⟨p, O, q, τ, hτ, h⟩).elim, by simp [h0]⟩
    simpa using fun q τ hτ h => hc ⟨p, O, q, τ, hτ, h⟩

/-- **The official chain map** of an excision commutes with the differentials and keeps the
canonical mod 2 grading. -/
theorem isChainMap_of_isGood : CobordismData.IsChainMap E.chainMap := by
  refine ⟨?_, fun _ _ => Supplements.chainMap_mem_parityPart E⟩
  by_cases hc : ∃ p O q τ, IsUnit τ ∧ E.IsCounted p O q τ
  · obtain ⟨p, O, q, τ, -, hc⟩ := hc
    obtain ⟨C, C', _, _, cls, cls', σ, σ', d, d', n, hσ, hσ', ⟨_, _, h₀⟩, ⟨_, _, h₁⟩, ⟨_, _, hn⟩,
      hd⟩ := exists_isCountedBy_of_isCounted h E hg hc
    exact (hn.hasEntries hσ hσ').comp_eq hσ hσ' (h₀.hasEntries hσ hσ) (h₁.hasEntries hσ' hσ') hd
  · have h0 : E.chainMap = 0 := countHom_eq_zero fun p O q τ h hτ => hc ⟨p, O, q, τ, hτ, h⟩
    simp [h0]

end FarTopology.Excision
