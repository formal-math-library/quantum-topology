/-
The numbers of cobordisms with Spin^c structures: handles and gluings.
-/
import Canon.Lemmas.Bordism.Proofs.LinkTraceEnds
import Canon.Lemmas.Geometry.Manifold.CollapseHomotopy
import Canon.Lemmas.HeegaardFloer.CobordismMap.Degree
import Canon.Lemmas.Manifold.LinkTrace.Single
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.Manifold.SignatureUniqueBoundary

/-!
# The numbers of cobordisms

For a cobordism `W` with a `Spin^c` structure `s` which is torsion on the ends the number
`(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4` exists.  It is additive along gluings, and it is one half for a
one-handle and for a three-handle.

## Main results

* `FloerAnalysis.IsCobordismMap.exists_hasNumber`, `FloerAnalysis.IsCobordismMap.HasNumber.eq`: it
  exists and is unique.
* `FloerAnalysis.IsCobordismMap.hasNumber_of_isTraceWith`,
  `FloerAnalysis.IsCobordismMap.hasNumber_of_isTraceWith_reverse`: handles of index one and three.
* `FloerAnalysis.IsCobordismMap.HasNumber.add`: gluings.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Manifold

noncomputable section

namespace FloerAnalysis.IsCobordismMap

variable {M N P : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {s : SpinCStructure W.orientation}

/-- **A cobordism has one number.** -/
theorem HasNumber.eq {r r' : ℚ} (h : HasNumber W s r) (h' : HasNumber W s r') : r = r' := by
  obtain ⟨q, σ, hq, hσ, rfl⟩ := h
  obtain ⟨q', σ', hq', hσ', rfl⟩ := h'
  rw [hq.eq hq', hσ.eq_of_halfSpace hσ']

variable {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier}
  (ht : HasTorsionChernClass M.orientation t) (ht' : HasTorsionChernClass N.orientation t')
include ht ht'

/-- **The number of a cobordism exists** if the structure is torsion on the ends. -/
theorem exists_hasNumber (hs : HasEnds s t t') : ∃ r, HasNumber W s r := by
  obtain ⟨q, hq⟩ := exists_isChernSquare hs.1 ht hs.2 ht'
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  obtain ⟨σ, hσ⟩ := exists_isSignature_of_isFundamentalCycle (k := 1) hz
  exact ⟨_, q, σ, hq, hσ, rfl⟩

omit ht' in
/-- **The number of a link trace without two-handles.** -/
theorem hasNumber_of_isLinkTraceWith {k m n : ℕ}
    {T : Fin n → FramedSphere.Embedding M.orientation k m}
    {c : M.carrier × unitInterval → W.carrier}
    {h : Fin n → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W.carrier}
    (hW : FramedSphere.IsLinkTraceWith T N.orientation W.orientation
      (Sum.elim W.inEnd W.outEnd) c h) (hk : n ≠ 0 → k ≠ 1)
    (hs : RestrictsTo M.orientation W.inEnd s t) : HasNumber W s ((-1) ^ k * n / 2) := by
  refine ⟨0, 0, BordismB.isChernSquare_zero_of_isLinkTraceWith hW hk hs ht,
    BordismB.isSignature_zero_of_isLinkTraceWith hW hk, ?_⟩
  rw [BordismB.eulerCharacteristic_of_isLinkTraceWith hW]
  push_cast
  ring

omit ht' in
/-- **The number of the cobordism of a one-handle** is one half. -/
theorem hasNumber_of_isTraceWith {S : FramedSphere.Embedding M.orientation 0 3}
    {c : M.carrier × unitInterval → W.carrier}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → W.carrier}
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hs : HasEnds s t t') : HasNumber W s (1 / 2) := by
  simpa using hasNumber_of_isLinkTraceWith ht hS.isLinkTraceWith (by simp) hs.1

omit ht in
/-- **The number of the cobordism of a three-handle**, a one-handle turned around, is one half. -/
theorem hasNumber_of_isTraceWith_reverse {S : FramedSphere.Embedding N.orientation 0 3}
    {c : N.carrier × unitInterval → W.carrier}
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → W.carrier}
    (hS : S.IsTraceWith M.orientation W.reverse.orientation (Sum.elim W.outEnd W.inEnd) c h)
    (hs : HasEnds s t t') : HasNumber W s (1 / 2) := by
  have hS' := hS.isLinkTraceWith
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  obtain ⟨σ, hσ⟩ := exists_isSignature_of_isFundamentalCycle (k := 1) hz
  refine ⟨0, σ, BordismB.isChernSquare_zero_of_reverse hS' (by simp) hs.2 ht', hσ, ?_⟩
  have h1 : eulerCharacteristic W.carrier = (-1) ^ (0 + 1) * (1 : ℕ) :=
    BordismB.eulerCharacteristic_of_isLinkTraceWith (W := W.reverse) hS'
  rw [h1, neg_eq_zero.1 (hσ.neg_orientation.eq_of_halfSpace
    (BordismB.isSignature_zero_of_isLinkTraceWith hS' (by simp)))]
  norm_num

/-- **The number is additive along gluings**, and so are the ends. -/
theorem HasNumber.add {W₁ : BordismB M P} {W₂ : BordismB P N} {j₁ j₂}
    {s₁ : SpinCStructure W₁.orientation} {s₂ : SpinCStructure W₂.orientation}
    {t₁ : Manifold.VectorFieldClass (𝓡 3) P.carrier} {r₁ r₂ : ℚ}
    (h : BordismB.IsGluing W₁ W₂ W j₁ j₂) (hs : IsSpinUnion j₁ j₂ s s₁ s₂)
    (ht₁ : HasTorsionChernClass P.orientation t₁) (he₁ : HasEnds s₁ t t₁) (he₂ : HasEnds s₂ t₁ t')
    (h₁ : HasNumber W₁ s₁ r₁) (h₂ : HasNumber W₂ s₂ r₂) :
    HasNumber W s (r₁ + r₂) ∧ HasEnds s t t' := by
  obtain ⟨S, S₁, S₂, rfl, rfl, rfl, hi₁, hi₂⟩ := hs
  obtain ⟨q₁, σ₁, hq₁, hσ₁, rfl⟩ := h₁
  obtain ⟨q₂, σ₂, hq₂, hσ₂, rfl⟩ := h₂
  refine ⟨⟨q₁ + q₂, σ₁ + σ₂, .add h hi₁ hi₂ he₁.1 ht he₁.2 ht₁ he₂.2 ht' hq₁ hq₂,
    h.isSignature_add hσ₁ hσ₂, ?_⟩, (restrictsTo_inEnd_iff h hi₁).2 he₁.1,
    (restrictsTo_outEnd_iff h hi₂).2 he₂.2⟩
  have hχ := h.eulerCharacteristic_add
  rw [eulerCharacteristic_eq_zero_of_isOrientableB (I := 𝓡 3) ⟨P.orientation⟩
    finrank_euclideanSpace_fin (by decide), add_zero] at hχ
  rw [hχ]
  push_cast
  ring

end FloerAnalysis.IsCobordismMap

end
