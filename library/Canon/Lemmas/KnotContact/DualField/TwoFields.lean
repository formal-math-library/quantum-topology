/-
Weights of discs for two dual fields.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Rescale
import Canon.Lemmas.KnotContact.DualField.Comparison

/-!
# Weights for two dual fields

* `KnotContact.IsDualField.exists_hasWeight_eq`: the weights of all discs for two dual fields differ
  as for two choices of caps of the chords.
-/

open ContactCurves.ConormalDGA (exists_hasFramedWeight)

namespace KnotContact

variable {K : SpaceKnot}

/-- **The weights for two dual fields** have the same exponents of `λ` and `μ`, and those of `U`
differ by integers `k` of the chords, as for other caps of the chords. -/
theorem IsDualField.exists_hasWeight_eq {w w' : Space → Space} (hw : IsDualField K w)
    (hw' : IsDualField K w') {N : ℝ → Space} (hN : IsSeifertNormal K N)
    (path : ∀ c, CappingCoord K N c) :
    ∃ k : ReebChord K → ℤ, ∀ {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)
      {m m' : Fin 3 → ℤ}, D.HasWeight hN path hw m → D.HasWeight hN path hw' m' →
        m' = m + ![0, 0, k D.positive - ∑ i, k (D.negative i)] := by
  obtain ⟨framed, hf, h1⟩ := hw.exists_framedPaths hN path
  obtain ⟨framed', hf', h2⟩ := hw'.exists_framedPaths hN path
  obtain ⟨k, hk⟩ := exists_hasFramedWeight (hN := hN) fun c => (hf' c).trans (hf c).symm
  refine ⟨k, fun D m m' h h' => ?_⟩
  have e := hasFramedWeight_eq D ((h2 D m' h'.2.1).1 h') (hk D ((h1 D m h.2.1).1 h))
  have e0 : m' 0 = m 0 := by simpa using congrFun e 0
  have e1 : m' 1 = m 1 := by simpa using congrFun e 1
  have e2 : m' 2 = m 2 + (k D.positive - ∑ i, k (D.negative i)) := by simpa using congrFun e 2
  funext l
  fin_cases l
  · simpa using e0
  · simpa using e1
  · simpa using e2

end KnotContact
