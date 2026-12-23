import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization
import Canon.Lemmas.GarsideBaxter.Retraction.Frame

/-!
# Frames from shelling keys of reflection intervals

A key on the reflections below an element `w` of a Coxeter group that shells `[1, w]`, that puts
the positive indices first and the indices at most zero last, and whose index the conjugation by
`w` shifts, gives a frame for the reflection length.

* `GarsideBaxter.Retraction.frameOfKey`: the frame.
-/

namespace GarsideBaxter.Retraction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- An element of reflection length one is a reflection. -/
theorem isReflection_of_reflectionLength {r : W} (h : reflectionLength cs r = 1) :
    cs.IsReflection r := by
  obtain ⟨l, hl⟩ := exists_isReducedFactorization cs r
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (hl.length_eq.trans h)
  simpa [← hl.prod_eq] using hl.isReflection a (by simp)

/-- The atoms below an element in the prefix order are the reflections below it. -/
theorem isReflectionBelow_iff_length {u r : W} :
    IsReflectionBelow cs u r ↔ reflectionLength cs r = 1 ∧
      reflectionLength cs r + reflectionLength cs (r⁻¹ * u) = reflectionLength cs u := by
  constructor
  · intro h
    rw [h.isReflection.inv, reflectionLength_of_isReflection h.isReflection]
    exact ⟨rfl, by rw [← h.length_mul, add_comm]⟩
  · rintro ⟨h1, h2⟩
    have hr := isReflection_of_reflectionLength h1
    rw [hr.inv, h1, add_comm] at h2
    exact ⟨hr, h2⟩

/-- Factorisations in atoms are reduced factorisations in reflections. -/
theorem isFactorisation_iff {u : W} {l : List W} :
    IsFactorisation (reflectionLength cs) u l ↔ IsReducedFactorization cs u l :=
  ⟨fun h => ⟨fun t ht => isReflection_of_reflectionLength (h.2.1 t ht), h.1, h.2.2⟩,
    fun h => ⟨h.prod_eq, fun t ht => reflectionLength_of_isReflection (h.isReflection t ht),
      h.length_eq⟩⟩

/-- The frame of a shelling key. -/
noncomputable def frameOfKey (cs : CoxeterSystem M W) (w : W) (N : ℕ) (index : W → Option ℤ)
    (tie : W → ℤ)
    (hN : 0 < N) (hfirst : HasLeastFirst cs w (atomKey index tie))
    (hlast : ∀ u ∈ reflectionInterval cs w, ∀ t l, IsReducedFactorization cs u (l ++ [t]) →
      ((l ++ [t]).map (atomKey index tie)).Pairwise (· < ·) →
        ∀ s, IsReflectionBelow cs u s → atomKey index tie s ≤ atomKey index tie t)
    (hconj : ∀ r, IsReflectionBelow cs w r →
      index (w⁻¹ * r * w) = (index r).map (· - (N : ℤ)))
    (hindex : ∀ l, IsReducedFactorization cs w l → ∃ r ∈ l, (index r).isSome) :
    Frame W where
  w := w
  len := reflectionLength cs
  window := N
  index := index
  tie := tie
  window_pos := hN
  len_one := reflectionLength_one cs
  eq_one_of_len _ := eq_one_of_reflectionLength_eq_zero cs
  len_mul_le := reflectionLength_mul_le cs
  len_conj := reflectionLength_conj cs
  key_injective _ _ h h' hr hr' he :=
    hfirst.injOn (isReflectionBelow_iff_length.2 ⟨h, hr⟩)
      (isReflectionBelow_iff_length.2 ⟨h', hr'⟩) he
  index_conj r h hr := hconj r (isReflectionBelow_iff_length.2 ⟨h, hr⟩)
  exists_increasing _ hx :=
    let ⟨l, ⟨hl, hinc⟩, _⟩ := hfirst.existsUnique_increasing hx
    ⟨l, isFactorisation_iff.2 hl, List.pairwise_map.1 hinc⟩
  increasing_unique _ _ _ hx hl hl' hinc hinc' :=
    (hfirst.existsUnique_increasing hx).unique
      ⟨isFactorisation_iff.1 hl, List.pairwise_map.2 hinc⟩
      ⟨isFactorisation_iff.1 hl', List.pairwise_map.2 hinc'⟩
  head_le x g l r hx hl hinc h hr :=
    hfirst.first_le x hx g l (isFactorisation_iff.1 hl) (List.pairwise_map.2 hinc) r
      (isReflectionBelow_iff_length.2 ⟨h, hr⟩)
  le_last x g l r hx hl hinc h hr :=
    hlast x hx g l (isFactorisation_iff.1 hl) (List.pairwise_map.2 hinc) r
      (isReflectionBelow_iff_length.2 ⟨h, hr⟩)
  exists_index l hl := hindex l (isFactorisation_iff.1 hl)

end GarsideBaxter.Retraction
