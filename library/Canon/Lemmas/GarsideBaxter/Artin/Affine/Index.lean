import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot

/-!
# The index of a vertical reflection

For an ordering `l` of `N` letters with product `c`, the reflection in the root `c ^ m β_s` gets
the index `i + 1 + N m`, `i` the position of `s` in `l`. In irreducible affine type these are the
vertical reflections, those whose root has nonzero defect; the index is then well defined and
injective, it is positive exactly when the positive root has positive defect, and conjugation by
`c` shifts it by `N`.

* `GarsideBaxter.vertIndex`: the index.
* `GarsideBaxter.vertIndex_reflectionOf`, `GarsideBaxter.exists_vertIndex_eq`: its values.
* `GarsideBaxter.vertIndex_conj`: the shift.
-/

namespace GarsideBaxter

open CoxeterSystem Module

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

open Classical in
/-- The index of the reflection in a translate of a projective root. -/
noncomputable def vertIndex (l : List B) (t : M.Group) : Option ℤ :=
  if h : ∃ p : ℤ × B, reflectionOf M (orbitRoot M l p.1 p.2) = t then
    some (l.idxOf h.choose.2 + 1 + l.length * h.choose.1)
  else none

variable {M} {l : List B}
variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- Different translates have different reflections. -/
theorem orbitRoot_reflectionOf_inj {m m' : ℤ} {s s' : B}
    (h : reflectionOf M (orbitRoot M l m s) = reflectionOf M (orbitRoot M l m' s')) :
    m = m' ∧ s = s' := by
  rcases (reflectionOf_eq_iff (isRoot_orbitRoot M l m s) (isRoot_orbitRoot M l m' s')).1 h with
    h' | h'
  · exact orbitRoot_inj hM hl hmem h'.symm
  · have h1 := congrArg (eulerForm M l (nullVector M)) h'
    rw [map_neg] at h1
    linarith [defect_orbitRoot_pos hM hl hmem m s, defect_orbitRoot_pos hM hl hmem m' s']

include hM hl hmem in
/-- The index of the reflection in a translate. -/
theorem vertIndex_reflectionOf (m : ℤ) (s : B) :
    vertIndex M l (reflectionOf M (orbitRoot M l m s)) =
      some (l.idxOf s + 1 + l.length * m) := by
  have h : ∃ p : ℤ × B,
      reflectionOf M (orbitRoot M l p.1 p.2) = reflectionOf M (orbitRoot M l m s) :=
    ⟨(m, s), rfl⟩
  obtain ⟨h1, h2⟩ := orbitRoot_reflectionOf_inj hM hl hmem h.choose_spec
  rw [vertIndex, dif_pos h, h1, h2]

include hM hl hmem in
/-- An element with an index is the reflection in a translate. -/
theorem exists_of_vertIndex_eq {t : M.Group} {n : ℤ} (h : vertIndex M l t = some n) :
    ∃ m s, reflectionOf M (orbitRoot M l m s) = t ∧ n = l.idxOf s + 1 + l.length * m := by
  by_cases h' : ∃ p : ℤ × B, reflectionOf M (orbitRoot M l p.1 p.2) = t
  · obtain ⟨⟨m, s⟩, rfl⟩ := h'
    rw [vertIndex_reflectionOf hM hl hmem] at h
    exact ⟨m, s, rfl, (Option.some.inj h).symm⟩
  · simp [vertIndex, h'] at h

include hM hl hmem in
/-- A reflection has an index exactly when the defect of its root is not zero. -/
theorem vertIndex_isSome_iff {t : M.Group} (ht : M.toCoxeterSystem.IsReflection t) :
    (vertIndex M l t).isSome ↔ eulerForm M l (nullVector M) (positiveRoot M t) ≠ 0 := by
  obtain ⟨hα, -, hαt⟩ := positiveRoot_spec ht
  constructor
  · intro h h0
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨m, s, hms, -⟩ := exists_of_vertIndex_eq hM hl hmem hn
    have hd := defect_orbitRoot_pos hM hl hmem m s
    rcases (reflectionOf_eq_iff hα (isRoot_orbitRoot M l m s)).1 (hαt.trans hms.symm) with h' | h'
    · rw [h', h0] at hd; exact lt_irrefl _ hd
    · rw [h', map_neg, h0, neg_zero] at hd; exact lt_irrefl _ hd
  · intro h0
    rcases h0.lt_or_gt with h | h
    · obtain ⟨m, s, hms⟩ := exists_orbitRoot_eq hM hl hmem hα.neg (by simpa using h)
      rw [show t = reflectionOf M (orbitRoot M l m s) by rw [hms, reflectionOf_neg hα, hαt],
        vertIndex_reflectionOf hM hl hmem]
      rfl
    · obtain ⟨m, s, hms⟩ := exists_orbitRoot_eq hM hl hmem hα h
      rw [show t = reflectionOf M (orbitRoot M l m s) by rw [hms, hαt],
        vertIndex_reflectionOf hM hl hmem]
      rfl

include hM hl hmem in
/-- An element with an index: it is a reflection, the index determines it, and its positive root
is the translate or its negative as the index is positive or not. -/
theorem exists_vertIndex_eq {t : M.Group} {n : ℤ} (h : vertIndex M l t = some n) :
    ∃ m s, reflectionOf M (orbitRoot M l m s) = t ∧ n = l.idxOf s + 1 + l.length * m ∧
      positiveRoot M t = (if 0 < n then orbitRoot M l m s else -orbitRoot M l m s) := by
  obtain ⟨m, s, rfl, rfl⟩ := exists_of_vertIndex_eq hM hl hmem h
  refine ⟨m, s, rfl, rfl, ?_⟩
  have hs : (l.idxOf s : ℤ) < l.length := by exact_mod_cast List.idxOf_lt_length_iff.2 (hmem s)
  have hr := isRoot_orbitRoot M l m s
  by_cases hm : 0 ≤ m
  · rw [if_pos (by nlinarith), positiveRoot_reflectionOf hr
      ((orbitRoot_nonneg_iff hM hl hmem).2 hm)]
  · have hm1 : m + 1 ≤ 0 := by omega
    rw [if_neg (not_lt.2 (by nlinarith)), ← reflectionOf_neg hr, positiveRoot_reflectionOf hr.neg
      (neg_nonneg.2 (hr.nonneg_or_nonpos.resolve_left
        (mt (orbitRoot_nonneg_iff hM hl hmem).1 hm)))]

include hM hl hmem in
/-- The index is injective where it is defined. -/
theorem eq_of_vertIndex_eq {t t' : M.Group} {n : ℤ} (h : vertIndex M l t = some n)
    (h' : vertIndex M l t' = some n) : t = t' := by
  obtain ⟨m, s, rfl, hn⟩ := exists_of_vertIndex_eq hM hl hmem h
  obtain ⟨m', s', rfl, hn'⟩ := exists_of_vertIndex_eq hM hl hmem h'
  have hs : (l.idxOf s : ℤ) < l.length := by exact_mod_cast List.idxOf_lt_length_iff.2 (hmem s)
  have hs' : (l.idxOf s' : ℤ) < l.length := by exact_mod_cast List.idxOf_lt_length_iff.2 (hmem s')
  have hmm : m = m' := by
    rcases lt_trichotomy m m' with hlt | he | hgt
    · nlinarith
    · exact he
    · nlinarith
  subst hmm
  rw [(List.idxOf_inj (hmem s)).1 (by omega : l.idxOf s = l.idxOf s')]

omit [Fintype B] in
include hmem in
/-- The pairs of the indices are ordered as the indices are. -/
theorem orbit_lt_of_index_lt {m m' : ℤ} {s s' : B}
    (h : (l.idxOf s : ℤ) + 1 + l.length * m < l.idxOf s' + 1 + l.length * m') :
    m < m' ∨ m = m' ∧ l.idxOf s < l.idxOf s' := by
  have hs' : (l.idxOf s' : ℤ) < l.length := by exact_mod_cast List.idxOf_lt_length_iff.2 (hmem s')
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · exact Or.inl hlt
  · exact Or.inr ⟨rfl, by omega⟩
  · nlinarith

include hM hl hmem in
/-- Only finitely many elements have an index in a given bounded range. -/
theorem finite_vertIndex_range (a b : ℤ) :
    {t | ∃ n, vertIndex M l t = some n ∧ a ≤ n ∧ n ≤ b}.Finite := by
  refine Set.Finite.of_finite_image (f := fun t => (vertIndex M l t).getD 0)
    ((Set.finite_Icc a b).subset ?_) ?_
  · rintro _ ⟨t, ⟨n, hn, h1, h2⟩, rfl⟩
    simpa [hn] using And.intro h1 h2
  · rintro t ⟨n, hn, -⟩ t' ⟨n', hn', -⟩ he
    simp only [hn, hn', Option.getD_some] at he
    exact eq_of_vertIndex_eq hM hl hmem hn (he ▸ hn')

include hM hl hmem in
/-- Conjugation by the Coxeter element shifts the index by the number of letters. -/
theorem vertIndex_conj (t : M.Group) :
    vertIndex M l ((M.toCoxeterSystem.wordProd l)⁻¹ * t * M.toCoxeterSystem.wordProd l) =
      (vertIndex M l t).map (· - (l.length : ℤ)) := by
  set c := M.toCoxeterSystem.wordProd l with hc
  have key : ∀ (k m : ℤ) (s : B), c ^ k * reflectionOf M (orbitRoot M l m s) * (c ^ k)⁻¹ =
      reflectionOf M (orbitRoot M l (k + m) s) := fun k m s => by
    rw [← titsRepresentation_zpow_orbitRoot, ← hc,
      reflectionOf_titsRepresentation (isRoot_orbitRoot M l m s)]
  rcases h : vertIndex M l t with _ | n
  · rcases h' : vertIndex M l (c⁻¹ * t * c) with _ | n'
    · rfl
    · exfalso
      obtain ⟨m, s, hms, -⟩ := exists_of_vertIndex_eq hM hl hmem h'
      have ht : t = reflectionOf M (orbitRoot M l (1 + m) s) := by
        rw [← key 1 m s, hms, zpow_one]
        group
      rw [ht, vertIndex_reflectionOf hM hl hmem] at h
      exact Option.some_ne_none _ h
  · obtain ⟨m, s, rfl, rfl⟩ := exists_of_vertIndex_eq hM hl hmem h
    have e : c⁻¹ * reflectionOf M (orbitRoot M l m s) * c =
        reflectionOf M (orbitRoot M l (-1 + m) s) := by
      rw [← key (-1) m s]
      group
    rw [e, vertIndex_reflectionOf hM hl hmem, Option.map_some]
    congr 1
    ring

end GarsideBaxter
