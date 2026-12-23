/-
Subdivisions of periodic sets of break points and paths through prescribed points.
-/
import Canon.Lemmas.Knot.Polygon.Move
import Canon.Lemmas.Knot.Polygon.BreakReps

/-!
# Subdividing a closed polygonal path

* `Knot.IsBreakSet.exists_subdivision`: every gap is cut at the same fractions of its length.
* `Knot.IsBreakSet.exists_subdivided_path`: a closed piecewise linear path in `ℝ³` through
  prescribed points at the new break points.
* `Knot.IsBreakSet.exists_insert`: finitely many parameters and their translates become break
  points.
-/

noncomputable section

namespace Knot

namespace IsBreakSet

variable {B : Set ℝ} {γ : ℝ}

/-- Every periodic assignment of points of `ℝ³` to the break points extends to a closed piecewise
linear path. -/
theorem exists_path (h : IsBreakSet B γ) (f : ℝ → PolyLink.R3)
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∃ q : ℝ → PolyLink.R3,
      Function.Periodic q (2 * Real.pi) ∧ (∀ x ∈ B, q x = f x) ∧ IsPLPath B γ q := by
  have hk : ∀ k : Fin 3, ∃ τ : ℝ → ℝ, Function.Periodic τ (2 * Real.pi) ∧
      (∀ x ∈ B, τ x = f x k) ∧ IsPLPath B γ τ := fun k =>
    h.exists_interpolation (fun x => f x k) fun x => by simp only [hf x]
  choose τ hper hval hpl using hk
  refine ⟨fun x => WithLp.toLp 2 fun k => τ k x, fun x => ?_, fun x hx => ?_,
    ⟨h.gap, fun a b hab hfree x hx => ?_⟩⟩
  · simp only [hper _ x]
  · ext k
    exact hval k x hx
  · ext k
    have := (hpl k).2 a b hab hfree x hx
    simpa [smul_eq_mul] using this

/-- The fractions of a strictly increasing finite sequence from `0` to `1`. -/
theorem fraction_mem {M : ℕ} {φ : ℕ → ℝ} (h0 : φ 0 = 0) (h1 : φ M = 1)
    (hφ : ∀ k < M, φ k < φ (k + 1)) {k : ℕ} (hk : k ≤ M) :
    φ k ∈ Set.Icc (0 : ℝ) 1 ∧ (k < M → φ k < 1) ∧ ∀ j ≤ M, k < j → φ k < φ j := by
  have hmono : ∀ i j, i < j → j ≤ M → φ i < φ j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact hφ i (by omega)
    | succ j hij ih => exact (ih (by omega)).trans (hφ j (by omega))
  refine ⟨⟨?_, ?_⟩, fun h => h1 ▸ hmono k M h le_rfl, fun j hj hkj => hmono k j hkj hj⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact h0.ge
    · exact h0 ▸ (hmono 0 k hpos hk).le
  · rcases hk.eq_or_lt with rfl | hlt
    · exact h1.le
    · exact h1 ▸ (hmono k M hlt le_rfl).le

/-- **Subdivision.**  The points at the fractions `φ k` of all gaps form a set of break points,
whose gaps are the pieces between consecutive such points. -/
theorem exists_subdivision (h : IsBreakSet B γ) {M : ℕ} (hM : 0 < M) {φ : ℕ → ℝ}
    (h0 : φ 0 = 0) (h1 : φ M = 1) (hφ : ∀ k < M, φ k < φ (k + 1)) {δ : ℝ} (hδ : 0 < δ)
    (hδle : ∀ k < M, δ ≤ φ (k + 1) - φ k) :
    ∃ B' : Set ℝ, IsBreakSet B' (δ * γ) ∧ B ⊆ B' ∧
      (∀ x, x ∈ B' ↔ ∃ a b, IsGap B a b ∧ ∃ k < M, x = a + φ k * (b - a)) ∧
      (∀ a b, IsGap B a b → ∀ k < M,
        IsGap B' (a + φ k * (b - a)) (a + φ (k + 1) * (b - a))) ∧
      ∀ x y, IsGap B' x y → ∃ a b, IsGap B a b ∧ ∃ k < M,
        x = a + φ k * (b - a) ∧ y = a + φ (k + 1) * (b - a) := by
  set B' : Set ℝ := {x | ∃ a b, IsGap B a b ∧ ∃ k < M, x = a + φ k * (b - a)} with hB'
  have hsub : B ⊆ B' := fun x hx => by
    obtain ⟨a, b, hg, hax, hxb⟩ := h.exists_gap x
    obtain rfl : x = a := le_antisymm (not_lt.1 fun hlt => hg.notMem hx hlt hxb) hax
    exact ⟨x, b, hg, 0, hM, by rw [h0]; ring⟩
  have hnext : ∀ a b, IsGap B a b → ∀ k < M, a + φ (k + 1) * (b - a) ∈ B' := by
    intro a b hg k hk
    rcases (Nat.succ_le_iff.2 hk).eq_or_lt with heq | hlt
    · rw [show k + 1 = M from heq, h1, one_mul, add_sub_cancel]
      exact hsub hg.2.1
    · exact ⟨a, b, hg, k + 1, hlt, rfl⟩
  have hgap : ∀ a b, IsGap B a b → ∀ k < M,
      IsGap B' (a + φ k * (b - a)) (a + φ (k + 1) * (b - a)) := by
    intro a b hg k hk
    have hd : 0 < b - a := sub_pos.2 hg.2.2.1
    refine ⟨⟨a, b, hg, k, hk, rfl⟩, hnext a b hg k hk, by nlinarith [hφ k hk], ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hz1, hz2⟩ ⟨a', b', hg', j, hj, rfl⟩
    obtain ⟨⟨hk0, hk1⟩, -, -⟩ := fraction_mem h0 h1 hφ hk.le
    obtain ⟨⟨hk0', hk1'⟩, -, -⟩ := fraction_mem h0 h1 hφ (Nat.succ_le_iff.2 hk)
    obtain ⟨⟨hj0, hj1⟩, hjlt, -⟩ := fraction_mem h0 h1 hφ hj.le
    have hd' : 0 < b' - a' := sub_pos.2 hg'.2.2.1
    have hzlt : a' + φ j * (b' - a') < b' := by nlinarith [hjlt hj]
    have hin : a' + φ j * (b' - a') ∈ Set.Ioo a b :=
      ⟨by nlinarith, by nlinarith⟩
    rcases hg.eq_or_eq hg' ⟨hin.1.le, hin.2.le⟩ ⟨by nlinarith, hzlt.le⟩ with
      ⟨rfl, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩
    · have h3 : φ k < φ j := lt_of_mul_lt_mul_right (by linarith) hd.le
      have h4 : φ j < φ (k + 1) := lt_of_mul_lt_mul_right (by linarith) hd.le
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd ((fraction_mem h0 h1 hφ hj.le).2.2 k hk.le hlt) (not_lt.2 h3.le)
      · exact lt_irrefl _ h3
      · rcases (Nat.succ_le_iff.2 hgt).eq_or_lt with heq | hlt
        · exact absurd (congrArg φ heq) (ne_of_gt h4)
        · exact absurd ((fraction_mem h0 h1 hφ (Nat.succ_le_iff.2 hk)).2.2 j hj.le hlt)
            (not_lt.2 h4.le)
    · exact absurd he hin.2.ne
    · exact absurd he hin.1.ne'
  have hγ : 0 < δ * γ := mul_pos hδ h.pos
  have hshift : ∀ x ∈ B', ∀ m : ℤ, x + m * (2 * Real.pi) ∈ B' := by
    rintro _ ⟨a, b, hg, k, hk, rfl⟩ m
    exact ⟨_, _, hg.shift h m, k, hk, by ring⟩
  have hBS : IsBreakSet B' (δ * γ) := by
    refine ⟨hγ, ⟨_, hsub h.nonempty.some_mem⟩, fun x hx => by simpa using hshift x hx 1,
      fun x hx => by simpa [sub_eq_add_neg] using hshift x hx (-1), ?_⟩
    rintro _ ⟨a, b, hg, k, hk, rfl⟩ y hy hlt
    have h2 : a + φ (k + 1) * (b - a) ≤ y := not_lt.1 fun hcon =>
      (hgap a b hg k hk).notMem hy hlt hcon
    have h3 := mul_le_mul (hδle k hk) (hg.gap_le h) h.pos.le
      (by linarith [hφ k hk] : 0 ≤ φ (k + 1) - φ k)
    linarith
  refine ⟨B', hBS, hsub, fun x => Iff.rfl, hgap, fun x y hxy => ?_⟩
  obtain ⟨a, b, hg, k, hk, rfl⟩ := hxy.1
  exact ⟨a, b, hg, k, hk, rfl, hxy.eq_of_left (hgap a b hg k hk)⟩

/-- **A subdivided path.**  Points `W a b k` that depend periodically on the gap and agree at its
ends with a closed path `p` are passed, at the fractions `φ k`, by a closed piecewise linear
path. -/
theorem exists_subdivided_path (h : IsBreakSet B γ) {M : ℕ} (hM : 0 < M) {φ : ℕ → ℝ}
    (h0 : φ 0 = 0) (h1 : φ M = 1) (hφ : ∀ k < M, φ k < φ (k + 1)) {B' : Set ℝ} {γ' : ℝ}
    (hB' : IsBreakSet B' γ') (hmem : ∀ x, x ∈ B' ↔ ∃ a b, IsGap B a b ∧ ∃ k < M,
      x = a + φ k * (b - a))
    {p : ℝ → PolyLink.R3} {W : ℝ → ℝ → ℕ → PolyLink.R3}
    (hW : ∀ a b (m : ℤ) k, W (a + m * (2 * Real.pi)) (b + m * (2 * Real.pi)) k = W a b k)
    (hW0 : ∀ a b, IsGap B a b → W a b 0 = p a) (hWM : ∀ a b, IsGap B a b → W a b M = p b) :
    ∃ q : ℝ → PolyLink.R3, Function.Periodic q (2 * Real.pi) ∧ IsPLPath B' γ' q ∧
      ∀ a b, IsGap B a b → ∀ k ≤ M, q (a + φ k * (b - a)) = W a b k := by
  classical
  have huniq : ∀ a b a' b' k j, IsGap B a b → IsGap B a' b' → k < M → j < M →
      a + φ k * (b - a) = a' + φ j * (b' - a') → a = a' ∧ b = b' ∧ k = j := by
    intro a b a' b' k j hg hg' hk hj he
    obtain ⟨⟨hk0, -⟩, hk1, hkm⟩ := fraction_mem h0 h1 hφ hk.le
    obtain ⟨⟨hj0, -⟩, hj1, hjm⟩ := fraction_mem h0 h1 hφ hj.le
    have hd := sub_pos.2 hg.2.2.1
    have hd' := sub_pos.2 hg'.2.2.1
    have hx : a + φ k * (b - a) < b := by nlinarith [hk1 hk]
    have hx' : a' + φ j * (b' - a') < b' := by nlinarith [hj1 hj]
    rcases hg.eq_or_eq hg' (s := a + φ k * (b - a)) ⟨by nlinarith, hx.le⟩
      ⟨by rw [he]; nlinarith, by rw [he]; exact hx'.le⟩ with ⟨rfl, rfl⟩ | ⟨h2, -⟩ | ⟨-, h2⟩
    · have h3 : φ k = φ j := mul_right_cancel₀ hd.ne' (by linarith)
      refine ⟨rfl, rfl, ?_⟩
      rcases lt_trichotomy k j with hlt | heq | hgt
      · exact absurd h3 (hkm j hj.le hlt).ne
      · exact heq
      · exact absurd h3.symm (hjm k hk.le hgt).ne
    · linarith
    · linarith
  let f : ℝ → PolyLink.R3 := fun x =>
    if hx : ∃ a b k, IsGap B a b ∧ k < M ∧ x = a + φ k * (b - a) then
      W hx.choose hx.choose_spec.choose hx.choose_spec.choose_spec.choose
    else 0
  have hf : ∀ a b k, IsGap B a b → k < M → f (a + φ k * (b - a)) = W a b k := by
    intro a b k hg hk
    have hx : ∃ a' b' j, IsGap B a' b' ∧ j < M ∧ a + φ k * (b - a) = a' + φ j * (b' - a') :=
      ⟨a, b, k, hg, hk, rfl⟩
    obtain ⟨hg', hj, he⟩ := hx.choose_spec.choose_spec.choose_spec
    obtain ⟨e1, e2, e3⟩ := huniq _ _ _ _ _ _ hg hg' hk hj he
    simp only [f, dif_pos hx]
    exact (congr (congr (congrArg W e1) e2) e3).symm
  have hper : Function.Periodic f (2 * Real.pi) := by
    intro x
    by_cases hx : ∃ a b k, IsGap B a b ∧ k < M ∧ x = a + φ k * (b - a)
    · obtain ⟨a, b, k, hg, hk, rfl⟩ := hx
      have hs := hg.shift h 1
      rw [hf a b k hg hk, ← hW a b 1 k, ← hf _ _ k hs hk]
      push_cast
      congr 1
      ring
    · have hx' : ¬ ∃ a b k, IsGap B a b ∧ k < M ∧ x + 2 * Real.pi = a + φ k * (b - a) := by
        rintro ⟨a, b, k, hg, hk, he⟩
        exact hx ⟨_, _, k, hg.shift h (-1), hk, by push_cast; linarith⟩
      simp only [f, dif_neg hx, dif_neg hx']
  obtain ⟨q, hqper, hqf, hqpl⟩ := hB'.exists_path f hper
  refine ⟨q, hqper, hqpl, fun a b hg k hk => ?_⟩
  rcases hk.eq_or_lt with rfl | hlt
  · obtain ⟨c, hc, hbc, hmin⟩ := h.exists_next b
    have hg' : IsGap B b c := ⟨hg.2.1, hc, hbc, by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy hyB
      linarith [hmin y hyB hy.1, hy.2]⟩
    rw [h1, one_mul, add_sub_cancel, hWM a b hg, ← hW0 b c hg', ← hf b c 0 hg' hM, h0, zero_mul,
      add_zero]
    exact hqf b ((hmem b).2 ⟨b, c, hg', 0, hM, by rw [h0]; ring⟩)
  · rw [← hf a b k hg hlt]
    exact hqf _ ((hmem _).2 ⟨a, b, hg, k, hlt, rfl⟩)

/-- **Inserting break points.**  Finitely many parameters and their translates can be made break
points. -/
theorem exists_insert (h : IsBreakSet B γ) {K : Set ℝ} (hK : K.Finite) :
    ∃ B' γ', IsBreakSet B' γ' ∧ B ⊆ B' ∧ K ⊆ B' ∧
      ∀ a b, IsGap B' a b → ∃ a₀ b₀, IsGap B a₀ b₀ ∧ a₀ ≤ a ∧ b ≤ b₀ := by
  set B' : Set ℝ := B ∪ {x | ∃ y ∈ K, ∃ m : ℤ, x = y + m * (2 * Real.pi)} with hB'
  have hπ := Real.two_pi_pos
  have hshift : ∀ x ∈ B', ∀ m : ℤ, x + m * (2 * Real.pi) ∈ B' := by
    rintro x (hx | ⟨y, hy, k, rfl⟩) m
    · exact Or.inl (h.add_int_mul_mem hx m)
    · exact Or.inr ⟨y, hy, k + m, by push_cast; ring⟩
  have hfin : (B' ∩ Set.Icc 0 (2 * (2 * Real.pi))).Finite := by
    obtain ⟨R, hR⟩ := (hK.image fun y => |y|).bddAbove
    set N : ℤ := ⌈(max R 0 + 2 * (2 * Real.pi)) / (2 * Real.pi)⌉ with hN
    refine ((h.finite_inter_Icc 0 (2 * (2 * Real.pi))).union
      ((hK.prod (Set.finite_Icc (-N) N)).image fun p : ℝ × ℤ => p.1 + p.2 * (2 * Real.pi))).subset ?_
    rintro x ⟨hx | ⟨y, hy, m, rfl⟩, hI⟩
    · exact Or.inl ⟨hx, hI⟩
    · refine Or.inr ⟨(y, m), ⟨hy, ?_⟩, rfl⟩
      have hy' := abs_le.1 ((hR ⟨y, hy, rfl⟩).trans (le_max_left R 0))
      have hc := Int.le_ceil ((max R 0 + 2 * (2 * Real.pi)) / (2 * Real.pi))
      rw [← hN, div_le_iff₀ hπ] at hc
      have h1 : (m : ℝ) * (2 * Real.pi) ≤ N * (2 * Real.pi) := by linarith [hI.2]
      have h2 : -(N : ℝ) * (2 * Real.pi) ≤ m * (2 * Real.pi) := by linarith [hI.1]
      exact ⟨by exact_mod_cast le_of_mul_le_mul_right h2 hπ,
        by exact_mod_cast le_of_mul_le_mul_right h1 hπ⟩
  obtain ⟨γ', hγ', hγ'le⟩ : ∃ γ', 0 < γ' ∧ ∀ p ∈ (B' ∩ Set.Icc 0 (2 * (2 * Real.pi))) ×ˢ
      (B' ∩ Set.Icc 0 (2 * (2 * Real.pi))), p.1 ≠ p.2 → γ' ≤ |p.1 - p.2| := by
    classical
    set S := ((hfin.prod hfin).toFinset).filter fun p : ℝ × ℝ => p.1 ≠ p.2
    rcases S.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun p hp hne => ?_⟩
      have : p ∈ S := Finset.mem_filter.2 ⟨(hfin.prod hfin).mem_toFinset.2 hp, hne⟩
      simp [he] at this
    · obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image (fun p : ℝ × ℝ => |p.1 - p.2|) hne
      exact ⟨_, abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp₀).2), fun p hp hne =>
        hmin p (Finset.mem_filter.2 ⟨(hfin.prod hfin).mem_toFinset.2 hp, hne⟩)⟩
  have hsep : ∀ x ∈ B', ∀ y ∈ B', x < y → min γ' (2 * Real.pi) ≤ y - x := by
    intro x hx y hy hxy
    by_cases hbig : 2 * Real.pi ≤ y - x
    · exact (min_le_right _ _).trans hbig
    have h1 := toIcoMod_mem_Ico hπ 0 x
    rw [zero_add, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at h1
    set m := toIcoDiv hπ 0 x
    have hx' := hshift x hx (-m)
    have hy' := hshift y hy (-m)
    push_cast at hx' hy'
    have h2 := hγ'le (x + -(m : ℝ) * (2 * Real.pi), y + -(m : ℝ) * (2 * Real.pi))
      ⟨⟨hx', by linarith [h1.1], by linarith [h1.2]⟩,
        ⟨hy', by linarith [h1.1], by linarith [h1.2]⟩⟩ (by intro he; linarith)
    refine (min_le_left _ _).trans (h2.trans ?_)
    rw [abs_le]
    constructor <;> linarith
  have hBS : IsBreakSet B' (min γ' (2 * Real.pi)) :=
    ⟨lt_min hγ' hπ, h.nonempty.mono Set.subset_union_left,
      fun x hx => by simpa using hshift x hx 1,
      fun x hx => by simpa [sub_eq_add_neg] using hshift x hx (-1), hsep⟩
  exact ⟨B', _, hBS, Set.subset_union_left, fun y hy => Or.inr ⟨y, hy, 0, by simp⟩,
    fun a b hg => h.exists_gap_of_inter_eq_empty (Set.eq_empty_of_subset_empty
      (hg.2.2.2 ▸ Set.inter_subset_inter_right _ Set.subset_union_left))⟩

end IsBreakSet

end Knot
