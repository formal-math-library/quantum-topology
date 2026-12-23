/-
The lines that meet a defect sphere.
-/
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Sequence
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular
import Canon.Lemmas.DefectTQFT.Gray.Realise.LoopParameter

/-!
# The places of the lines of a diagram

A sequence of `n` lines is drawn with exactly `n` line points in the square, one for each line, so
the top and the bottom of the sphere between two sequences of lines show as many points as these
have lines, and the other faces none.

## Main results

* `FurtherTheory.ChartedSphere.exists_places`
* `FurtherTheory.ChartedSphere.exists_gen`
* `FurtherTheory.ChartedSphere.ncard_lines_drawing`
* `FurtherTheory.ChartedSphere.ncard_lines_chart`
-/

noncomputable section

open Set

universe u

namespace FurtherTheory.ChartedSphere

open DefectTQFT

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b}

/-- A step shows its line at one point and nowhere else. -/
theorem stratum_step_eq_one_iff (s : Step LineLabel f g) (t x : ℝ) :
    (s.drawing LineLabel.glyph t x).stratum.1 = 1 ↔
      t = 1 / 2 ∧ x = slot (s.left.letters.length + 1 + s.right.letters.length)
        s.left.letters.length := by
  unfold Step.drawing
  dsimp only
  split_ifs with h h'
  · exact ⟨fun _ => h, fun _ => rfl⟩
  all_goals exact ⟨fun e => absurd e (stratum_stackMark_ne_one _ _ _), fun e => absurd e h⟩

/-- The lines of a sequence are drawn at one point each, in the middle of successive windows. -/
theorem exists_places : ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g),
    ∃ pos : ℕ → ℝ, (∀ k, pos k ∈ Ioo (0 : ℝ) 1) ∧ ∀ τ x,
      (X.drawingAt LineLabel.glyph τ x).stratum.1 = 1 ↔
        ∃ k < X.gens.length, τ = k + 1 / 2 ∧ x = pos k
  | _, .nil => ⟨fun _ => 1 / 2, fun _ => by norm_num, fun τ x => by
      simp only [StepSequence.drawingAt, StepSequence.gens, List.length_nil, Nat.not_lt_zero,
        false_and, exists_false, iff_false]
      exact stratum_stackMark_ne_one _ _ _⟩
  | _, .cons p s => by
    obtain ⟨pos, h₁, h₂⟩ := exists_places p
    set y := slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length
    have hy : y ∈ Ioo (0 : ℝ) 1 := slot_mem (by omega)
    refine ⟨fun k => if k < p.gens.length then pos k else y, fun k => ?_, fun τ x => ?_⟩
    · dsimp only
      split_ifs
      exacts [h₁ k, hy]
    have hlen : (StepSequence.cons p s).gens.length = p.gens.length + 1 := by
      simp [StepSequence.gens]
    rw [hlen, StepSequence.drawingAt]
    split_ifs with hτ
    · rw [h₂]
      constructor
      · rintro ⟨k, hk, rfl, rfl⟩
        exact ⟨k, by omega, rfl, (if_pos hk).symm⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        have hk' : k < p.gens.length := by
          by_contra hn
          have : (p.gens.length : ℝ) ≤ k := by exact_mod_cast not_lt.1 hn
          linarith
        exact ⟨k, hk', rfl, if_pos hk'⟩
    · rw [stratum_step_eq_one_iff]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨p.gens.length, by omega, by linarith, (if_neg (lt_irrefl _)).symm⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        have hk' : k = p.gens.length := by
          by_contra hn
          have : k + 1 ≤ p.gens.length := by omega
          have : (k : ℝ) + 1 ≤ p.gens.length := by exact_mod_cast this
          linarith
        subst hk'
        exact ⟨by ring, if_neg (lt_irrefl _)⟩

/-- A line point of a diagram of lines is that of one of its lines, with the label and the
orientation of this line. -/
theorem exists_gen : ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g) {τ x : ℝ},
    (X.drawingAt LineLabel.glyph τ x).stratum.1 = 1 → ∃ p ∈ X.gens,
      X.drawingAt LineLabel.glyph τ x = Mark.line (L := D.Label) p.2.2.2.label p.2.2.2.sign
  | _, .nil, _, _, h => absurd h (stratum_stackMark_ne_one _ _ _)
  | _, .cons p s, τ, x, h => by
    rw [StepSequence.drawingAt] at h ⊢
    split_ifs at h ⊢ with hτ
    · obtain ⟨q, hq, e⟩ := exists_gen p h
      exact ⟨q, List.mem_append_left _ hq, e⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        if_pos ((stratum_step_eq_one_iff s _ x).1 h)⟩

/-- A diagram of lines shows as many line points as it has lines, all inside the square. -/
theorem ncard_lines_drawing (X : StepSequence LineLabel f g) :
    {p : ℝ × ℝ | (X.drawing LineLabel.glyph p.1 p.2).stratum.1 = 1}.ncard = X.gens.length ∧
      ∀ p : ℝ × ℝ, (X.drawing LineLabel.glyph p.1 p.2).stratum.1 = 1 →
        p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨pos, h₁, h₂⟩ := exists_places X
  set n := X.gens.length
  have key : ∀ p : ℝ × ℝ, (X.drawing LineLabel.glyph p.1 p.2).stratum.1 = 1 ↔
      ∃ k < n, p = (pos k, 1 - ((k : ℝ) + 1 / 2) / n) := by
    rintro ⟨x, y⟩
    rw [StepSequence.drawing, h₂]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    rw [Prod.mk.injEq, and_comm, and_congr_right_iff]
    rintro -
    constructor
    · intro h
      rw [← h]
      field_simp
      ring
    · rintro rfl
      field_simp
      ring
  constructor
  · rw [show {p : ℝ × ℝ | (X.drawing LineLabel.glyph p.1 p.2).stratum.1 = 1} =
        (fun k : ℕ => (pos k, 1 - ((k : ℝ) + 1 / 2) / n)) '' Finset.range n by
      ext p
      simp [key, eq_comm], InjOn.ncard_image, ncard_coe_finset, Finset.card_range]
    intro k hk l hl h
    have hn : (0 : ℝ) < n := by
      exact_mod_cast (Nat.zero_le k).trans_lt (Finset.mem_range.1 hk)
    have h' := congrArg Prod.snd h
    simp only at h'
    have : (k : ℝ) = l := by
      field_simp at h'
      linarith
    exact_mod_cast this
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := (key p).1 hp
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    refine ⟨h₁ k, ?_, ?_⟩
    · rw [sub_pos, div_lt_one hn]
      linarith
    · rw [sub_lt_self_iff]
      positivity

open StratifiedComplex in
/-- The points of a charted complex that lie on lines, over a part of space, are those of the
picture. -/
theorem ncard_lines_chart {c : ℕ} {P : StratifiedComplex D.Label c} {S : Set (Fin 3 → ℝ)}
    {μ : (Fin 3 → ℝ) → Mark D.Label} {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : P.PictureIso S μ n)
    (T : Set (Fin 3 → ℝ)) :
    {x : P.Space | (∃ l, P.labelAt x = some ⟨1, l⟩) ∧ (φ.toHomeomorph x).1 ∈ T}.ncard =
      {q | q ∈ S ∧ q ∈ T ∧ (μ q).stratum.1 = 1}.ncard := by
  have hone : ∀ x, (∃ l, P.labelAt x = some ⟨1, l⟩) ↔
      (μ (φ.toHomeomorph x).1).stratum.1 = 1 := fun x => by
    rw [φ.labelAt_eq]
    generalize (μ (φ.toHomeomorph x).1).stratum = σ
    obtain ⟨i, l⟩ := σ
    exact ⟨fun ⟨l', e⟩ => congrArg Sigma.fst (Option.some_inj.1 e), by rintro rfl; exact ⟨l, rfl⟩⟩
  refine ncard_congr (fun x _ => (φ.toHomeomorph x).1)
    (fun x hx => ⟨(φ.toHomeomorph x).2, hx.2, (hone x).1 hx.1⟩)
    (fun x y _ _ e => φ.toHomeomorph.injective (Subtype.ext e)) fun q ⟨hS, hT, hq⟩ =>
      ⟨φ.toHomeomorph.symm ⟨q, hS⟩, ⟨(hone _).2 ?_, ?_⟩, ?_⟩
  all_goals simp [hT, hq]

open StratifiedComplex in
/-- A horizontal face of a charted sphere that shows a diagram of lines has one point stratum for
each of its lines. -/
theorem ncard_lines_face {c : ℕ} {P : StratifiedComplex D.Label c}
    {μ : (Fin 3 → ℝ) → Mark D.Label} {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (φ : P.PictureIso cubeBoundary μ n) (X : StepSequence LineLabel f g) {h : ℝ} (hh : h = 0 ∨ h = 1)
    (hμ : ∀ q : Fin 3 → ℝ, q 2 = h → μ q = X.drawing LineLabel.glyph (q 0) (q 1)) :
    {x : P.Space | (∃ l, P.labelAt x = some ⟨1, l⟩) ∧ (φ.toHomeomorph x).1 2 = h}.ncard =
      X.gens.length := by
  obtain ⟨hcard, hin⟩ := ncard_lines_drawing X
  rw [← hcard]
  refine (ncard_lines_chart φ {q | q 2 = h}).trans (ncard_congr (fun q _ => (q 0, q 1))
    (fun q hq => ?_) (fun q q' hq hq' e => funext fun i => ?_) fun p hp => ?_)
  · have := hq.2.2
    rwa [hμ q hq.2.1] at this
  · fin_cases i
    exacts [congrArg Prod.fst e, congrArg Prod.snd e, hq.2.1.trans hq'.2.1.symm]
  · obtain ⟨h₀, h₁⟩ := hin p hp
    have hh' : h ∈ Icc (0 : ℝ) 1 := by rcases hh with rfl | rfl <;> norm_num
    refine ⟨![p.1, p.2, h], ⟨⟨fun i => ?_, 2, hh⟩, rfl, ?_⟩, rfl⟩
    · fin_cases i
      exacts [Ioo_subset_Icc_self h₀, Ioo_subset_Icc_self h₁, hh']
    · rw [hμ _ rfl]
      exact hp

end FurtherTheory.ChartedSphere

end
