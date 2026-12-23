import Canon.Skein.Hecke.Basic

/-!
# Stacking vertical ribbon graphs

Halved into the lower half of the cylinder, or into the upper half, a vertical ribbon graph is
the part of itself lying there.

* `Homfly.SpecialRibbonGraph.IsVertical.mem_flags_iff`: the flags of a vertical graph.
* `Homfly.SpecialRibbonGraph.IsVertical.image_half_eq`: a slab of height `1/2` of a vertical
  graph is the graph halved into that slab.
* `Homfly.SpecialRibbonGraph.IsVertical.isStacking`: a vertical graph stacked on itself is
  itself.
-/

open Set unitInterval

namespace Homfly.SpecialRibbonGraph.IsVertical

variable {N : ℕ} {ℓ : FramedPoints} {R : SpecialRibbonGraph N ℓ ℓ}

/-- The flags of a vertical graph are those of its bands. -/
theorem mem_flags_iff (hR : R.IsVertical) (q : (I → ℂ × ℝ) × Bool) :
    q ∈ R.flags ↔ ∃ b, ∃ t s : C(I, I), Monotone t ∧ Monotone s ∧
      q = (fun u => R.toFun (.inl (b, t u, s u)), false) := by
  obtain ⟨ha, hc, -⟩ := hR
  simp only [flags, mem_union, mem_iUnion, pieceFlags, mem_ofPred_eq]
  refine ⟨?_, fun ⟨b, t, s, ht, hs, e⟩ => Or.inl (Or.inl ⟨b, t, s, ht, hs, e⟩)⟩
  rintro ((h | ⟨a, -⟩) | ⟨c, -⟩)
  · exact h
  · exact Fin.elim0 (Fin.cast ha a)
  · exact Fin.elim0 (Fin.cast hc c)

/-- The flags of a vertical graph at heights between `a` and `a + 1/2` are its flags halved in
height and raised by `a`. -/
theorem image_half_eq (hR : R.IsVertical) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    {q ∈ R.flags | ∀ u, a ≤ (q.1 u).2 ∧ (q.1 u).2 ≤ a + 1 / 2} =
      (fun q => (fun u => ((q.1 u).1, a + (q.1 u).2 / 2), q.2)) '' R.flags := by
  have reparam : ∀ (f : ℝ → ℝ), Monotone f → Continuous f → ∀ t : C(I, I), Monotone t →
      (∀ u, f (t u) ∈ Icc (0 : ℝ) 1) →
        ∃ t' : C(I, I), Monotone t' ∧ ∀ u, (t' u : ℝ) = f (t u) := fun f hf hc t ht h =>
    ⟨⟨fun u => ⟨f (t u), h u⟩, by fun_prop⟩, fun u v huv => hf (ht huv), fun _ => rfl⟩
  ext q
  simp only [mem_ofPred_eq, mem_image, hR.mem_flags_iff]
  constructor
  · rintro ⟨⟨b, t, s, ht, hs, rfl⟩, hu⟩
    obtain ⟨p, w, -, hf⟩ := hR.2.2 b
    simp only [hf] at hu
    rcases eq_or_ne (ℓ.sign p) 1 with h | h
    · obtain ⟨t', ht', hv⟩ := reparam (fun x => 2 * (x - a))
        (fun x y hxy => by dsimp only; linarith) (by fun_prop) t ht fun u => by
          have := hu u
          simp only [h, if_true] at this
          constructor <;> linarith
      refine ⟨_, ⟨b, t', s, ht', hs, rfl⟩, Prod.ext (funext fun u => ?_) rfl⟩
      simp [hf, h, hv]
    · obtain ⟨t', ht', hv⟩ := reparam (fun x => 1 - 2 * (1 - x - a))
        (fun x y hxy => by dsimp only; linarith) (by fun_prop) t ht fun u => by
          have := hu u
          simp only [h, if_false] at this
          constructor <;> linarith
      refine ⟨_, ⟨b, t', s, ht', hs, rfl⟩, Prod.ext (funext fun u => ?_) rfl⟩
      simp [hf, h, hv]
  · rintro ⟨_, ⟨b, t, s, ht, hs, rfl⟩, rfl⟩
    obtain ⟨p, w, -, hf⟩ := hR.2.2 b
    refine ⟨?_, fun u => ?_⟩
    · rcases eq_or_ne (ℓ.sign p) 1 with h | h
      · obtain ⟨t', ht', hv⟩ := reparam (fun x => a + x / 2)
          (fun x y hxy => by dsimp only; linarith) (by fun_prop) t ht fun u => by
            constructor <;> linarith [(t u).2.1, (t u).2.2]
        refine ⟨b, t', s, ht', hs, Prod.ext (funext fun u => ?_) rfl⟩
        simp [hf, h, hv]
      · obtain ⟨t', ht', hv⟩ := reparam (fun x => 1 - (a + (1 - x) / 2))
          (fun x y hxy => by dsimp only; linarith) (by fun_prop) t ht fun u => by
            constructor <;> linarith [(t u).2.1, (t u).2.2]
        refine ⟨b, t', s, ht', hs, Prod.ext (funext fun u => ?_) rfl⟩
        simp [hf, h, hv]
    · simp only [hf]
      split_ifs <;> constructor <;> linarith [(t u).2.1, (t u).2.2]

/-- A vertical graph stacked on itself is itself. -/
theorem isStacking (hR : R.IsVertical) : R.IsStacking R R := by
  have hmem : ∀ q ∈ R.flags, ∀ u, 0 ≤ (q.1 u).2 ∧ (q.1 u).2 ≤ 1 := by
    intro q hq u
    obtain ⟨b, t, s, -, -, rfl⟩ := (hR.mem_flags_iff q).1 hq
    obtain ⟨p, w, -, hf⟩ := hR.2.2 b
    simp only [hf]
    split_ifs <;> constructor <;> linarith [(t u).2.1, (t u).2.2]
  constructor
  · convert hR.image_half_eq (a := 0) le_rfl (by norm_num) using 1
    · ext q
      simp only [mem_ofPred_eq, zero_add]
      exact and_congr_right fun hq => forall_congr' fun u => iff_and_self.2 fun _ => (hmem q hq u).1
    · simp
  · convert hR.image_half_eq (a := 1 / 2) (by norm_num) le_rfl using 1
    · ext q
      simp only [mem_ofPred_eq, add_halves]
      exact and_congr_right fun hq => forall_congr' fun u => iff_self_and.2 fun _ => (hmem q hq u).2
    · simp [add_div]

end Homfly.SpecialRibbonGraph.IsVertical
