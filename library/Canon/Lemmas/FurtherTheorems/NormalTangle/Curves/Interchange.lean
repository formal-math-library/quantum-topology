/-
Stacks of framed tangles side by side.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Associativity

/-!
# Stacks of framed tangles side by side

The laws of a monoidal category for framed tangles that are stacked and placed side by side.

## Main definitions

* `Supplements.FramedCurves.narrow`: a framed tangle pressed into a part of the row.

## Main statements

* `Supplements.FramedCurves.exists_interchange`: two stacks side by side are a stack of tangles
  side by side.
* `Supplements.FramedCurves.exists_isBeside_isBeside`: three tangles can be placed side by side in
  two ways with the same result.
-/

open Set FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff

noncomputable section

namespace Supplements.FramedCurves

variable {k : ℕ} {a b c d e f : List Bool}

section Beside

variable {a' b' : List Bool} {M : FramedCurves k a b} {N : FramedCurves k c d}
  {L : FramedCurves k a' b'}

/-- Tangles on the two sides of a wall can be placed side by side as they are. -/
theorem exists_isBeside_of_lt (M : FramedCurves k a b) (N : FramedCurves k c d) {r : ℝ}
    (hM : ∀ x ∈ M.carrier, x row < r) (hN : ∀ x ∈ N.carrier, r < x row) :
    ∃ L : FramedCurves k (a ++ c) (b ++ d), L.IsBeside M N := by
  have hl := fun (_ : ℝ) x y (hx : x ∈ M.carrier) (hy : y ∈ N.carrier) =>
    (hM x hx).trans (hN y hy)
  refine ⟨(isFamily_union M.isFamily_still N.isFamily_still hl).curves 0, r, hM, hN,
    fun x hx => ⟨or_iff_left fun h => absurd (hN x h) (not_lt.2 hx), fun h h' => ?_⟩,
    fun x hx => ⟨or_iff_right fun h => absurd (hM x h) (not_lt.2 hx), fun h h' => ?_⟩⟩
  · exact (unionFrame_left (T := M.still) (f := fun y => M.frameAt y.1)
      (f' := fun y => N.frameAt y.1) (y := (x, 0)) h').trans (M.frameAt_eq h')
  · exact (unionFrame_right (T := M.still) (T' := N.still) (f := fun y => M.frameAt y.1)
      (f' := fun y => N.frameAt y.1) (y := (x, 0)) hl h').trans (N.frameAt_eq h')

/-- Vertical tangles side by side are vertical. -/
theorem isUpright_of_isBeside (h : L.IsBeside M N) {s : Set ℝ} (hM : M.framing.IsUpright s)
    (hN : N.framing.IsUpright s) : L.framing.IsUpright s := by
  obtain ⟨-, h⟩ := h.mem_iff
  intro x hx t ht
  rcases (h x.1).1.1 x.2 with hxM | hxN
  · obtain ⟨h1, h2⟩ := hM ⟨x.1, hxM⟩ hx t ht
    refine ⟨(h _).1.2 (.inl h1), ?_⟩
    rw [← L.frameAt_eq, ← L.frameAt_eq, (h _).2.1 h1, (h _).2.1 hxM, M.frameAt_eq h1,
      M.frameAt_eq hxM, h2]
  · obtain ⟨h1, h2⟩ := hN ⟨x.1, hxN⟩ hx t ht
    refine ⟨(h _).1.2 (.inr h1), ?_⟩
    rw [← L.frameAt_eq, ← L.frameAt_eq, (h _).2.2 h1, (h _).2.2 hxN, N.frameAt_eq h1,
      N.frameAt_eq hxN, h2]

end Beside

/-- A framed tangle pressed into a part of the row. -/
def narrow (M : FramedCurves k a b) {γ δ : ℝ} (hγ : 0 < γ) (h0 : δ ≤ 0) (h1 : 1 ≤ γ + δ) :
    FramedCurves k a b :=
  (isFamily_slide M.isFamily_still (γ := fun _ => γ) (δ := fun _ => δ) contDiff_const contDiff_const
    (fun _ => hγ) (fun _ => h0) fun _ => h1).curves 0

section Narrow

variable {M : FramedCurves k a b} {N : FramedCurves k c d} {L : FramedCurves k e f} {γ δ : ℝ}
  {hγ : 0 < γ} {h0 : δ ≤ 0} {h1 : 1 ≤ γ + δ} {x : EuclideanSpace ℝ (Fin (k + 2))}

theorem mem_narrow : x ∈ (narrow M hγ h0 h1).carrier ↔ slide γ δ x ∈ M.carrier := Iff.rfl

theorem narrow_frame (hx : x ∈ (narrow M hγ h0 h1).carrier) :
    (narrow M hγ h0 h1).framing.frame ⟨x, hx⟩ =
      slideFrame γ (M.framing.frame ⟨slide γ δ x, mem_narrow.1 hx⟩) := by
  rw [← M.frameAt_eq]
  rfl

theorem row_mem_of_mem_narrow (hx : x ∈ (narrow M hγ h0 h1).carrier) :
    γ * x row + δ ∈ Ioo (0 : ℝ) 1 := by
  rw [← slide_row]
  exact M.mem_Ioo _ (mem_narrow.1 hx) (Fin.last k)

/-- To press a tangle into a part of the row is an isotopy. -/
theorem isIsotopic_narrow (M : FramedCurves k a b) (hγ : 0 < γ) (h0 : δ ≤ 0) (h1 : 1 ≤ γ + δ) :
    M.IsIsotopic (narrow M hγ h0 h1) := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, 0 ≤ 1 - s u := fun u => sub_nonneg.2 (Real.smoothTransition.le_one u)
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  have h := isFamily_slide M.isFamily_still (γ := fun u => 1 - s u + s u * γ)
    (δ := fun u => s u * δ) ((contDiff_const.sub hs).add (hs.mul contDiff_const))
    (hs.mul contDiff_const) (fun u => ?_) (fun u => mul_nonpos_of_nonneg_of_nonpos (hs0 u) h0)
    fun u => ?_
  · refine h.isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ ⟨fun x => ?_, fun x hx => ?_⟩
    · change slide (1 - s 0 + s 0 * γ) (s 0 * δ) x ∈ M.carrier ↔ _
      simp [e0, slide_one]
    · change slideFrame (1 - s 0 + s 0 * γ) (M.frameAt (slide (1 - s 0 + s 0 * γ) (s 0 * δ) x)) = _
      rw [← M.frameAt_eq hx]
      simp [e0, slide_one, slideFrame_one]
    · change slide (1 - s 1 + s 1 * γ) (s 1 * δ) x ∈ M.carrier ↔ _
      simp [e1, mem_narrow]
    · change slideFrame (1 - s 1 + s 1 * γ) (M.frameAt (slide (1 - s 1 + s 1 * γ) (s 1 * δ) x)) = _
      rw [narrow_frame, ← M.frameAt_eq]
      simp [e1]
  · rcases (hs0 u).eq_or_lt with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (hs1 u) (mul_pos h hγ)
  · nlinarith [hs0 u]

theorem isUpright_narrow {s : Set ℝ} (h : M.framing.IsUpright s) :
    (narrow M hγ h0 h1).framing.IsUpright s := by
  intro x hx t ht
  have e : slide γ δ (mapCoord height (fun _ => t) x.1) =
      mapCoord height (fun _ => t) (slide γ δ x.1) := by
    refine ext_coords (by simp) ?_ fun j => ?_
    · rw [slide_row, mapCoord_of_ne (Fin.castSucc_ne_last _), mapCoord_of_ne
        (Fin.castSucc_ne_last _), slide_row]
    · rw [slide_depth, mapCoord_of_ne (Fin.castSucc_ne_last _), mapCoord_of_ne
        (Fin.castSucc_ne_last _), slide_depth]
  obtain ⟨h2, h3⟩ := h ⟨_, mem_narrow.1 x.2⟩ (by simpa using hx) t ht
  refine ⟨mem_narrow.2 (e ▸ h2), ?_⟩
  rw [narrow_frame, narrow_frame x.2, ← h3]
  simp only [e]

theorem eqOn_narrow {s : Set ℝ} (h : M.framing.EqOn N.framing {x | x height ∈ s}) :
    (narrow M hγ h0 h1).framing.EqOn (narrow N hγ h0 h1).framing {x | x height ∈ s} := by
  intro x hx
  obtain ⟨h2, h3⟩ := h (slide γ δ x) (by simpa using hx)
  exact ⟨h2, fun h4 h5 => by rw [narrow_frame, narrow_frame, h3]⟩

end Narrow

/-- Two tangles can be stacked at half height. -/
theorem exists_stack_half (M : FramedCurves k a b) (N : FramedCurves k b c) :
    ∃ (M' : FramedCurves k a b) (N' : FramedCurves k b c) (L : FramedCurves k a c),
      M.IsIsotopic M' ∧ N.IsIsotopic N' ∧ M'.framing.IsUpright (Ici (1 / 2)) ∧
        N'.framing.IsUpright (Iic (1 / 2)) ∧ L.framing.EqOn M'.framing {x | x height ∈ Iic (1 / 2)} ∧
          L.framing.EqOn N'.framing {x | x height ∈ Ici (1 / 2)} := by
  obtain ⟨q, hq, hN⟩ := (N.isFamily_still.bottom 0).exists_runs
  obtain ⟨M₁, hM₁, h₁, -⟩ := M.exists_runs_top hq (hN.mem_Ioo N.isFamily_still self_mem_Iic)
  obtain ⟨M', hM', h₂⟩ := M₁.exists_lower h₁
  obtain ⟨N', hN', h₃⟩ := N.exists_upper hN
  norm_num at h₃
  obtain ⟨L, hLM, hLN⟩ := exists_eqOn M' N' (s := Ioo (1 / 3) (2 / 3)) isOpen_Ioo (r := 1 / 2)
    (by norm_num) (by norm_num) (h₂.mono fun t ht => ht.1.le) (h₃.mono fun t ht => ht.2.le)
  exact ⟨M', N', L, hM₁.trans hM', hN',
    ((h₂.mono (Ici_subset_Ici.2 (by norm_num))).isStandard hq).isUpright fun _ => M'.frameAt_eq,
    ((h₃.mono (Iic_subset_Iic.2 (by norm_num))).isStandard hq).isUpright fun _ => N'.frameAt_eq,
    hLM, hLN⟩

/-- Tangles side by side agree where their parts agree. -/
theorem eqOn_of_isBeside {a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ : List Bool}
    {L : FramedCurves k a₁ b₁} {M : FramedCurves k a₂ b₂} {N : FramedCurves k a₃ b₃}
    {L' : FramedCurves k c₁ d₁} {M' : FramedCurves k c₂ d₂} {N' : FramedCurves k c₃ d₃}
    (h : L.IsBeside M N) (h' : L'.IsBeside M' N') {s : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    (hM : M.framing.EqOn M'.framing s) (hN : N.framing.EqOn N'.framing s) :
    L.framing.EqOn L'.framing s := by
  obtain ⟨-, h⟩ := h.mem_iff
  obtain ⟨-, h'⟩ := h'.mem_iff
  intro x hx
  refine ⟨(h x).1.trans ((or_congr (hM x hx).1 (hN x hx).1).trans (h' x).1.symm), fun h1 h2 => ?_⟩
  rw [← L.frameAt_eq h1, ← L'.frameAt_eq h2]
  rcases (h x).1.1 h1 with h3 | h3
  · have h4 := (hM x hx).1.1 h3
    rw [(h x).2.1 h3, (h' x).2.1 h4, M.frameAt_eq h3, M'.frameAt_eq h4, (hM x hx).2 h3 h4]
  · have h4 := (hN x hx).1.1 h3
    rw [(h x).2.2 h3, (h' x).2.2 h4, N.frameAt_eq h3, N'.frameAt_eq h4, (hN x hx).2 h3 h4]

/-- **Interchange.**  Up to isotopy, two stacks side by side are a stack of tangles side by side. -/
theorem exists_interchange (M : FramedCurves k a b) (M' : FramedCurves k b c)
    (N : FramedCurves k d e) (N' : FramedCurves k e f) :
    ∃ (M₁ : FramedCurves k a b) (M₂ : FramedCurves k b c) (N₁ : FramedCurves k d e)
      (N₂ : FramedCurves k e f) (P : FramedCurves k a c) (Q : FramedCurves k d f)
      (L₁ : FramedCurves k (a ++ d) (b ++ e)) (L₂ : FramedCurves k (b ++ e) (c ++ f))
      (X : FramedCurves k (a ++ d) (c ++ f)),
      M.IsIsotopic M₁ ∧ M'.IsIsotopic M₂ ∧ N.IsIsotopic N₁ ∧ N'.IsIsotopic N₂ ∧
        P.IsStack M₁ M₂ ∧ Q.IsStack N₁ N₂ ∧ L₁.IsBeside M₁ N₁ ∧ L₂.IsBeside M₂ N₂ ∧
          X.IsBeside P Q ∧ X.IsStack L₁ L₂ := by
  obtain ⟨M₁, M₂, P, hM₁, hM₂, hu₁, hu₂, hP₁, hP₂⟩ := exists_stack_half M M'
  obtain ⟨N₁, N₂, Q, hN₁, hN₂, hv₁, hv₂, hQ₁, hQ₂⟩ := exists_stack_half N N'
  have l0 : (0 : ℝ) < 2 := two_pos
  have l1 : (1 : ℝ) ≤ 2 + 0 := by norm_num
  have r0 : (-1 : ℝ) ≤ 0 := by norm_num
  have r1 : (1 : ℝ) ≤ 2 + -1 := by norm_num
  have hl : ∀ {a b} (K : FramedCurves k a b), ∀ x ∈ (narrow K l0 le_rfl l1).carrier,
      x row < 1 / 2 := fun K x hx => by linarith [(row_mem_of_mem_narrow hx).2]
  have hr : ∀ {a b} (K : FramedCurves k a b), ∀ x ∈ (narrow K l0 r0 r1).carrier,
      1 / 2 < x row := fun K x hx => by linarith [(row_mem_of_mem_narrow hx).1]
  obtain ⟨L₁, hL₁⟩ := exists_isBeside_of_lt _ _ (hl M₁) (hr N₁)
  obtain ⟨L₂, hL₂⟩ := exists_isBeside_of_lt _ _ (hl M₂) (hr N₂)
  obtain ⟨X, hX⟩ := exists_isBeside_of_lt _ _ (hl P) (hr Q)
  exact ⟨_, _, _, _, _, _, L₁, L₂, X, hM₁.trans (isIsotopic_narrow ..),
    hM₂.trans (isIsotopic_narrow ..), hN₁.trans (isIsotopic_narrow ..),
    hN₂.trans (isIsotopic_narrow ..),
    ⟨1 / 2, by norm_num, isUpright_narrow hu₁, isUpright_narrow hu₂, eqOn_narrow hP₁,
      eqOn_narrow hP₂⟩,
    ⟨1 / 2, by norm_num, isUpright_narrow hv₁, isUpright_narrow hv₂, eqOn_narrow hQ₁,
      eqOn_narrow hQ₂⟩, hL₁, hL₂, hX,
    ⟨1 / 2, by norm_num, isUpright_of_isBeside hL₁ (isUpright_narrow hu₁) (isUpright_narrow hv₁),
      isUpright_of_isBeside hL₂ (isUpright_narrow hu₂) (isUpright_narrow hv₂),
      eqOn_of_isBeside hX hL₁ (eqOn_narrow hP₁) (eqOn_narrow hQ₁),
      eqOn_of_isBeside hX hL₂ (eqOn_narrow hP₂) (eqOn_narrow hQ₂)⟩⟩

/-- Three tangles can be placed side by side in two ways with the same result, up to isotopy. -/
theorem exists_isBeside_isBeside (M : FramedCurves k a b) (N : FramedCurves k c d)
    (P : FramedCurves k e f) : ∃ (M' : FramedCurves k a b) (N' : FramedCurves k c d)
      (P' : FramedCurves k e f) (L : FramedCurves k (a ++ c) (b ++ d))
      (L' : FramedCurves k (c ++ e) (d ++ f)) (X : FramedCurves k (a ++ c ++ e) (b ++ d ++ f))
      (X' : FramedCurves k (a ++ (c ++ e)) (b ++ (d ++ f))), M.IsIsotopic M' ∧ N.IsIsotopic N' ∧
        P.IsIsotopic P' ∧ L.IsBeside M' N' ∧ L'.IsBeside N' P' ∧ X.IsBeside L P' ∧
          X'.IsBeside M' L' ∧ X.framing.EqOn X'.framing univ := by
  have h0 : (0 : ℝ) < 3 := by norm_num
  have l1 : (1 : ℝ) ≤ 3 + 0 := by norm_num
  have m0 : (-1 : ℝ) ≤ 0 := by norm_num
  have m1 : (1 : ℝ) ≤ 3 + -1 := by norm_num
  have r0 : (-2 : ℝ) ≤ 0 := by norm_num
  have r1 : (1 : ℝ) ≤ 3 + -2 := by norm_num
  have hM : ∀ x ∈ (narrow M h0 le_rfl l1).carrier, x row < 1 / 3 := fun x hx => by
    linarith [(row_mem_of_mem_narrow hx).2]
  have hN : ∀ x ∈ (narrow N h0 m0 m1).carrier, 1 / 3 < x row ∧ x row < 2 / 3 := fun x hx => by
    have := row_mem_of_mem_narrow hx
    constructor <;> linarith [this.1, this.2]
  have hP : ∀ x ∈ (narrow P h0 r0 r1).carrier, 2 / 3 < x row := fun x hx => by
    linarith [(row_mem_of_mem_narrow hx).1]
  obtain ⟨L, hL⟩ := exists_isBeside_of_lt _ _ hM fun x hx => (hN x hx).1
  obtain ⟨L', hL'⟩ := exists_isBeside_of_lt _ _ (fun x hx => (hN x hx).2) hP
  obtain ⟨-, h⟩ := hL.mem_iff
  obtain ⟨-, h'⟩ := hL'.mem_iff
  obtain ⟨X, hX⟩ := exists_isBeside_of_lt L _ (r := 2 / 3) (fun x hx => ((h x).1.1 hx).elim
    (fun hx => (hM x hx).trans (by norm_num)) fun hx => (hN x hx).2) hP
  obtain ⟨X', hX'⟩ := exists_isBeside_of_lt _ L' (r := 1 / 3) hM fun x hx => ((h' x).1.1 hx).elim
    (fun hx => (hN x hx).1) fun hx => lt_trans (by norm_num) (hP x hx)
  obtain ⟨-, g⟩ := hX.mem_iff
  obtain ⟨-, g'⟩ := hX'.mem_iff
  refine ⟨_, _, _, L, L', X, X', isIsotopic_narrow .., isIsotopic_narrow .., isIsotopic_narrow ..,
    hL, hL', hX, hX', fun x _ => ⟨?_, fun h1 h2 => ?_⟩⟩
  · rw [(g x).1, (h x).1, (g' x).1, (h' x).1, or_assoc]
  · rw [← X.frameAt_eq h1, ← X'.frameAt_eq h2]
    rcases (g x).1.1 h1 with h3 | h3
    · rw [(g x).2.1 h3]
      rcases (h x).1.1 h3 with h4 | h4
      · rw [(h x).2.1 h4, (g' x).2.1 h4]
      · rw [(h x).2.2 h4, (g' x).2.2 ((h' x).1.2 (.inl h4)), (h' x).2.1 h4]
    · rw [(g x).2.2 h3, (g' x).2.2 ((h' x).1.2 (.inr h3)), (h' x).2.2 h3]

/-- Vertical lines can be placed side by side. -/
theorem exists_isBeside_isUpright (k : ℕ) (a b : List Bool) :
    ∃ (U : FramedCurves k a a) (V : FramedCurves k b b) (L : FramedCurves k (a ++ b) (a ++ b)),
      U.framing.IsUpright univ ∧ V.framing.IsUpright univ ∧ L.framing.IsUpright univ ∧
        L.IsBeside U V := by
  obtain ⟨U, hU⟩ := exists_isUpright k a
  obtain ⟨V, hV⟩ := exists_isUpright k b
  obtain ⟨L, hL⟩ := exists_isBeside_of_lt (narrow U two_pos le_rfl (by norm_num))
    (narrow V (δ := -1) two_pos (by norm_num) (by norm_num)) (r := 1 / 2)
    (fun x hx => by linarith [(row_mem_of_mem_narrow hx).2])
    fun x hx => by linarith [(row_mem_of_mem_narrow hx).1]
  exact ⟨_, _, L, isUpright_narrow hU, isUpright_narrow hV,
    isUpright_of_isBeside hL (isUpright_narrow hU) (isUpright_narrow hV), hL⟩

/-- The tangle without curves is neutral. -/
theorem exists_isBeside_nil (M : FramedCurves k a b) : ∃ (U : FramedCurves k [] [])
    (L : FramedCurves k ([] ++ a) ([] ++ b)) (R : FramedCurves k (a ++ []) (b ++ [])),
      U.framing.IsUpright univ ∧ L.IsBeside U M ∧ R.IsBeside M U ∧
        L.framing.EqOn M.framing univ ∧ R.framing.EqOn M.framing univ := by
  obtain ⟨U, hU⟩ := exists_isUpright k []
  have hU' : ∀ x, x ∉ U.carrier := fun x hx => by
    obtain ⟨p, -, h⟩ := exists_runs_of_isUpright hU
    obtain ⟨i, -⟩ := (h x trivial).1.1 hx
    exact i.elim0
  obtain ⟨L, hL⟩ := exists_isBeside_of_lt U M (r := 0) (fun x hx => absurd hx (hU' x)) fun x hx =>
    (M.mem_Ioo x hx (Fin.last k)).1
  obtain ⟨R, hR⟩ := exists_isBeside_of_lt M U (r := 1) (fun x hx =>
    (M.mem_Ioo x hx (Fin.last k)).2) fun x hx => absurd hx (hU' x)
  obtain ⟨-, h⟩ := hL.mem_iff
  obtain ⟨-, h'⟩ := hR.mem_iff
  refine ⟨U, L, R, hU, hL, hR, fun x _ => ⟨(h x).1.trans (or_iff_right (hU' x)), fun h1 h2 => ?_⟩,
    fun x _ => ⟨(h' x).1.trans (or_iff_left (hU' x)), fun h1 h2 => ?_⟩⟩
  · rw [← L.frameAt_eq, ← M.frameAt_eq, (h x).2.2 h2]
  · rw [← R.frameAt_eq, ← M.frameAt_eq, (h' x).2.1 h2]

end Supplements.FramedCurves
