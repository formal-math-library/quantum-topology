/-
The connected components of the surface that a picture in a strip sweeps out around a link.
-/
import Canon.Knot.Tube

/-!
# Surfaces swept out by a strip picture

Disjoint strands and an arc in a strip, turned around the components of a link, give a surface in
space times time whose pieces are closed and disjoint.  So a strand is joined at the later end to
its own place alone.

## Main results

* `FoamCat.KirbyColour.joinedIn_swept_iff`: the place at the later end to which a strand is joined.
-/

open scoped Manifold ContDiff
open Set

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- An arc that comes down from the place `p` and goes up again at the place `q` is closed. -/
theorem isClosed_range_arc {c : ℝ → ℝ × ℝ} {p q : ℝ} (hc : Continuous c) {R : ℝ}
    (hlo : ∀ u ≤ -R, c u = (p, -u)) (hhi : ∀ u ≥ R, c u = (q, u)) :
    IsClosed (range c) := by
  have e : range c = c '' Icc (-R) R ∪ ({p} ×ˢ Ici R ∪ {q} ×ˢ Ici R) := by
    apply eq_of_subset_of_subset
    · rintro _ ⟨u, rfl⟩
      rcases le_or_gt u (-R) with h | h
      · exact Or.inr (Or.inl ⟨by simp [hlo u h], by rw [hlo u h]; exact le_neg.1 h⟩)
      rcases le_or_gt R u with h' | h'
      · exact Or.inr (Or.inr ⟨by simp [hhi u h'], by rw [hhi u h']; exact h'⟩)
      · exact Or.inl ⟨u, ⟨h.le, h'.le⟩, rfl⟩
    · rintro ⟨a, b⟩ (⟨u, -, h⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨u, h⟩
      · obtain rfl : a = p := ha
        exact ⟨-b, by rw [hlo _ (neg_le_neg hb), neg_neg]⟩
      · obtain rfl : a = q := ha
        exact ⟨b, hhi _ hb⟩
  rw [e]
  exact (isCompact_Icc.image hc).isClosed.union
    ((isClosed_singleton.prod isClosed_Ici).union (isClosed_singleton.prod isClosed_Ici))

/-- A set of the strip, turned around the `i`-th component of the link. -/
def turned (T : Knot.Tube L) (i : Fin n) (P : Set (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {q | ∃ t ρ : ℝ, (ρ, q.2) ∈ P ∧ q.1 = T i (t, (ρ : ℂ))}

/-- A closed set of the strip, turned around a component, is closed in space times time. -/
theorem isClosed_turned (T : Knot.Tube L) (i : Fin n) {P : Set (ℝ × ℝ)} (hP : IsClosed P)
    (hP' : ∀ p ∈ P, p.1 ∈ Icc (0 : ℝ) 1) : IsClosed (turned T i P) := by
  have e : turned T i P =
      Prod.snd '' {x : (Icc (0 : ℝ) (2 * Real.pi) × Icc (0 : ℝ) 1) ×
          (EuclideanSpace ℝ (Fin 3) × ℝ) |
        ((x.1.2 : ℝ), x.2.2) ∈ P ∧ x.2.1 = T i ((x.1.1 : ℝ), ((x.1.2 : ℝ) : ℂ))} := by
    ext q
    constructor
    · rintro ⟨t, ρ, h, e⟩
      obtain ⟨s, hs, hst⟩ := (show Function.Periodic (fun t : ℝ => T i (t, (ρ : ℂ)))
        (2 * Real.pi) from fun t => T.periodic i t _).exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨((⟨s, hs.1, hs.2.le⟩, ⟨ρ, hP' _ h⟩), q), ⟨h, e.trans hst⟩, rfl⟩
    · rintro ⟨x, ⟨h, e⟩, rfl⟩
      exact ⟨_, _, h, e⟩
  rw [e]
  refine isClosedMap_snd_of_compactSpace _ (IsClosed.inter ?_ ?_)
  · exact hP.preimage (by fun_prop)
  · exact isClosed_eq (by fun_prop) ((T.contMDiff i).continuous.comp (by fun_prop))

/-- In the surface that disjoint strands `γ a` and an arc `c` missing them sweep out around the
components of a link, the point of the strand `a` at the time `0` is joined to the point over the
place `ρ` at the time `1` exactly when the strand `a` ends there. -/
theorem joinedIn_swept_iff (T : Knot.Tube L) {ι : Type*} [Finite ι] {k : ι → Fin n}
    {γ : ι → ℝ → ℝ} {i : Fin n} {c : ℝ → ℝ × ℝ} (hγ : ∀ a, Continuous (γ a))
    (hγ' : ∀ a τ, γ a τ ∈ Icc (0 : ℝ) 1)
    (hne : ∀ a b, a ≠ b → k a = k b → ∀ τ, γ a τ ≠ γ b τ) (hc : IsClosed (range c))
    (hc' : ∀ u, (c u).1 ∈ Icc (0 : ℝ) 1) (hmiss : ∀ a, k a = i → ∀ u, (c u).1 ≠ γ a (c u).2)
    (a : ι) (l : Fin n) (ρ : ℝ) :
    JoinedIn ({q | ∃ (a : ι) (t : ℝ), q.1 = T (k a) (t, (γ a q.2 : ℂ))} ∪
        {q | ∃ u t : ℝ, q.2 = (c u).2 ∧ q.1 = T i (t, ((c u).1 : ℂ))})
      (T (k a) (0, (γ a 0 : ℂ)), (0 : ℝ)) (T l (0, (ρ : ℂ)), 1) ↔ l = k a ∧ ρ = γ a 1 := by
  constructor
  · rintro ⟨p, hp⟩
    let A (b : ι) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := turned T (k b) {x | γ b x.2 = x.1}
    let B : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      (⋃ b : {b : ι // b ≠ a}, A b.1) ∪ turned T i (range c)
    have hA (b : ι) : IsClosed (A b) :=
      isClosed_turned T _ (isClosed_eq ((hγ b).comp continuous_snd) continuous_fst)
        fun x hx => (show γ b x.2 = x.1 from hx) ▸ hγ' b x.2
    have hB : IsClosed B :=
      (isClosed_iUnion_of_finite fun b : {b : ι // b ≠ a} => hA b.1).union <|
        isClosed_turned T i hc (by rintro _ ⟨u, rfl⟩; exact hc' u)
    have hcov : range p ⊆ A a ∪ B := by
      rintro _ ⟨s, rfl⟩
      rcases hp s with ⟨b, t, e⟩ | ⟨u, t, e2, e1⟩
      · by_cases hb : b = a
        · subst hb
          exact Or.inl ⟨t, γ b (p s).2, rfl, e⟩
        · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨b, hb⟩, t, γ b (p s).2, rfl, e⟩))
      · exact Or.inr (Or.inr ⟨t, _, ⟨u, Prod.ext rfl e2.symm⟩, e1⟩)
    have hdisj : ¬ (range p ∩ (A a ∩ B)).Nonempty := by
      rintro ⟨q, -, ⟨t, ρ, hρ, e⟩, hq | ⟨s, ρ', ⟨u, hu⟩, e'⟩⟩
      · obtain ⟨⟨b, hb⟩, s, ρ', hρ', e'⟩ := mem_iUnion.1 hq
        obtain ⟨h1, h2, -⟩ := T.injective (e.symm.trans e')
        exact hne a b (Ne.symm hb) h1 q.2
          (hρ.trans ((Complex.ofReal_injective h2).trans hρ'.symm))
      · obtain ⟨h1, h2, -⟩ := T.injective (e.symm.trans e')
        refine hmiss a h1 u ?_
        rw [hu]
        exact (Complex.ofReal_injective h2).symm.trans hρ.symm
    have h1 : p 1 ∈ A a := by
      refine (hcov (mem_range_self _)).resolve_right fun hq => hdisj ?_
      exact isPreconnected_closed_iff.1 (isPreconnected_range p.continuous) _ _ (hA a) hB hcov
        ⟨p 0, mem_range_self _, by rw [p.source]; exact ⟨0, γ a 0, rfl, rfl⟩⟩
        ⟨p 1, mem_range_self _, hq⟩
    rw [p.target] at h1
    obtain ⟨t, ρ', hρ, e⟩ := h1
    obtain ⟨e1, e2, -⟩ := T.injective e
    exact ⟨e1, (Complex.ofReal_injective e2).trans (show γ a 1 = ρ' from hρ).symm⟩
  · rintro ⟨rfl, rfl⟩
    refine JoinedIn.ofLine (f := fun τ => (T (k a) (0, (γ a τ : ℂ)), τ)) ?_ rfl rfl ?_
    · have := hγ a
      exact (((T.contMDiff (k a)).continuous.comp (by fun_prop)).prodMk
        continuous_id).continuousOn
    · rintro _ ⟨τ, -, rfl⟩
      exact Or.inl ⟨a, 0, rfl⟩

end FoamCat.KirbyColour
