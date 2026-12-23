/-
The strip of a diagram with a distinguished strand.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.KinkStrip
import Canon.Lemmas.Kirby.EmbeddedTangle.PlainClass
import Canon.Lemmas.Kirby.EmbeddedTangle.Rows
import Canon.Lemmas.Kirby.EmbeddedTangle.StripPass
import Canon.Lemmas.Kirby.EmbeddedTangle.StripSide

/-!
# Distinguished strands as flat strips

The distinguished strand of a diagram is realised by a flat strip beside a Kirby tangle, such that
its parallels are lines along the strip.

## Main results

* `Kirby.CubeTangle.exists_isStripOf_side`, `exists_isStripOf_kink`, `exists_isStripOf_ring`: a strip
  between two diagrams, with a curl, and through a disk.
* `Kirby.CubeTangle.exists_isStripOf`: the strip of a distinguished strand, with any ends.
-/

open Set Function Filter Topology TangleB

noncomputable section

namespace Kirby.CubeTangle

open KirbyDiagram

variable {l r l' r' : ℕ} {A B A' B' : Finset ℝ}

/-- There are places for strands. -/
theorem exists_areEnds (l r : ℕ) : ∃ A B, AreEnds l r A B := by
  obtain ⟨A, hA, rfl⟩ := (Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)).exists_subset_card_eq l
  obtain ⟨B, hB, rfl⟩ := (Ioo_infinite (show (1 / 2 : ℝ) < 1 by norm_num)).exists_subset_card_eq r
  exact ⟨A, B, rfl, rfl, fun x hx => hA hx, fun x hx => hB hx⟩

/-- **A vertical strip between any two diagrams.** -/
theorem exists_isStripOf_side (f : KirbyDiagram l l') (g : KirbyDiagram r r') (h : AreEnds l r A B)
    (h' : AreEnds l' r' A' B') : ∃ q η S 𝒟,
      IsStripOf (fun n => (MarkedStrand.side f g).realize n) A B A' B' q η S 𝒟 := by
  have hD : ∀ U : Finset ℝ, (∀ u ∈ U, |u - 1 / 2| < 1 / 4) → ∃ K : CubeTangle U U,
      K.undotted = (fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2)) '' ((U : Set ℝ) ×ˢ Icc 0 1) ∧
        K.disks = ∅ ∧ HasClass (.id U.card) K := fun U hU => by
    obtain ⟨K, hK, hu⟩ := exists_isPlain_strands (X := U) (fun u hu => by
      have := abs_lt.1 (hU u hu)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩) rfl
    refine ⟨K, hu.trans ?_, hK.1, IsPlain.hasClass (D := .id U.card) hK (isUndotted_id _)⟩
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(p.1, p.2.2), ⟨h1, h3⟩, Prod.ext rfl (Prod.ext h2.symm rfl)⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, rfl, h2⟩
  obtain ⟨S, 𝒟, hS⟩ := exists_isStripOf_between (f := f) (g := g) (D := .id)
    (isFlatStrip_vertical (by norm_num) ⟨by norm_num, by norm_num⟩) hD h h'
  exact ⟨_, _, S, 𝒟, hS⟩

/-- **A strip with a curl.** -/
theorem exists_isStripOf_kink (b : Bool) (h : AreEnds l r A B) (h' : AreEnds l r A' B') :
    ∃ q η S 𝒟, IsStripOf (fun n => (MarkedStrand.kink l r b).realize n) A B A' B' q η S 𝒟 := by
  obtain ⟨q, η, hq, hK⟩ := exists_kinkStrip b
  have hD : ∀ U : Finset ℝ, (∀ u ∈ U, |u - 1 / 2| < η) → ∃ K : CubeTangle U U,
      K.undotted = q '' ((U : Set ℝ) ×ˢ Icc 0 1) ∧ K.disks = ∅ ∧
        HasClass (bundleKink b U.card) K := fun U hU => by
    obtain ⟨K, hK, hu⟩ := hK U hU
    refine ⟨K, hu, hK.1, IsPlain.hasClass ?_ (isUndotted_bundleKink b _)⟩
    rw [undot_bundleKink]
    cases b
    exacts [hK, hK]
  obtain ⟨S, 𝒟, hS⟩ := exists_isStripOf_between (f := .id l) (g := .id r)
    (D := fun n => bundleKink b n) hq hD h h'
  exact ⟨_, _, S, 𝒟, hS⟩

/-- The rim of a flat round disk is a circle. -/
theorem mem_rim_flatDisk {x r z : ℝ} (hr : 0 < r) {p : ℝ × ℝ × ℝ} (hp : p ∈ rim (flatDisk x r z)) :
    (p.1 - x) ^ 2 + p.2.1 ^ 2 = r ^ 2 := by
  let f : ℂ → ℝ × ℝ × ℝ := fun w => (x + r * w.re, r * w.im, z)
  have hre : ∀ {w w' : ℂ}, r * w.re = r * w'.re → r * w.im = r * w'.im → w = w' :=
    fun h h' => Complex.ext (mul_left_cancel₀ hr.ne' h) (mul_left_cancel₀ hr.ne' h')
  have hd : ∀ w, HasFDerivAt f ((r • Complex.reCLM).prod ((r • Complex.imCLM).prod 0)) w := fun w =>
    ((Complex.reCLM.hasFDerivAt.const_mul r).const_add x).prodMk
      ((Complex.imCLM.hasFDerivAt.const_mul r).prodMk (hasFDerivAt_const z w))
  have hf : IsDiskEmbedding f := by
    refine ⟨?_, fun w _ w' _ e => ?_, fun w _ => ?_⟩
    · exact (contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)).prodMk
        ((contDiff_const.mul Complex.imCLM.contDiff).prodMk contDiff_const)
    · simp only [f, Prod.mk.injEq, add_right_inj, and_true] at e
      exact hre e.1 e.2
    · rw [(hd w).fderiv]
      exact fun w w' e => hre (congrArg Prod.fst e) (congrArg (fun p => p.2.1) e)
  have hn : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h : flatDisk x r z = f '' Metric.closedBall 0 1 := by
    ext ⟨u, v, z'⟩
    constructor
    · rintro ⟨h1, rfl⟩
      refine ⟨⟨(u - x) / r, v / r⟩, ?_, by simp [f, mul_div_cancel₀ _ hr.ne']⟩
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← hn]
      have h2 : ((u - x) / r) ^ 2 + (v / r) ^ 2 = ((u - x) ^ 2 + v ^ 2) / r ^ 2 := by ring
      rw [h2, div_le_one (by positivity)]
      exact h1
    · rintro ⟨w, hw, e⟩
      obtain ⟨rfl, rfl, rfl⟩ : x + r * w.re = u ∧ r * w.im = v ∧ z = z' := by simpa [f] using e
      have h1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (n := 2) (norm_nonneg w) (mem_closedBall_zero_iff.1 hw)) (sq_nonneg r)
      rw [← hn] at h1
      exact ⟨by simp only; linarith, rfl⟩
  rw [h, rim_image_closedBall hf] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have := hn w
  rw [mem_sphere_zero_iff_norm.1 hw] at this
  simp only [f]
  linear_combination r ^ 2 * this

/-- **A strip through a flat round disk**, with some of its neighbours. -/
theorem exists_isStripOf_ring (l i j r : ℕ) : ∃ A B q η S 𝒟, AreEnds (l + i) (j + r) A B ∧
    IsStripOf (fun n => (MarkedStrand.ring l i j r).realize n) A B A B q η S 𝒟 := by
  obtain ⟨A₁, hA₁, rfl⟩ :=
    (Ioo_infinite (show (0 : ℝ) < 1 / 8 by norm_num)).exists_subset_card_eq l
  obtain ⟨A₂, hA₂, rfl⟩ :=
    (Ioo_infinite (show (1 / 8 : ℝ) < 1 / 4 by norm_num)).exists_subset_card_eq i
  obtain ⟨B₁, hB₁, rfl⟩ :=
    (Ioo_infinite (show (1 / 2 : ℝ) < 5 / 8 by norm_num)).exists_subset_card_eq j
  obtain ⟨B₂, hB₂, rfl⟩ :=
    (Ioo_infinite (show (5 / 8 : ℝ) < 1 by norm_num)).exists_subset_card_eq r
  have hA : ∀ x ∈ A₁ ∪ A₂, x ∈ Ioo (0 : ℝ) (1 / 4) := fun x hx => by
    obtain hx | hx := Finset.mem_union.1 hx
    · exact ⟨(hA₁ hx).1, (hA₁ hx).2.trans (by norm_num)⟩
    · exact ⟨lt_trans (by norm_num) (hA₂ hx).1, (hA₂ hx).2⟩
  have hB : ∀ x ∈ B₁ ∪ B₂, x ∈ Ioo (1 / 2 : ℝ) 1 := fun x hx => by
    obtain hx | hx := Finset.mem_union.1 hx
    · exact ⟨(hB₁ hx).1, (hB₁ hx).2.trans (by norm_num)⟩
    · exact ⟨lt_trans (by norm_num) (hB₂ hx).1, (hB₂ hx).2⟩
  have hAc : (A₁ ∪ A₂).card = A₁.card + A₂.card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.2 fun x hx hx' => ((hA₁ hx).2.trans (hA₂ hx').1).false)
  have hBc : (B₁ ∪ B₂).card = B₁.card + B₂.card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.2 fun x hx hx' => ((hB₁ hx).2.trans (hB₂ hx').1).false)
  refine ⟨A₁ ∪ A₂, B₁ ∪ B₂, fun p => (p.1, 0, p.2), 1 / 16,
    {p | (p.1 ∈ A₁ ∪ A₂ ∨ p.1 ∈ B₁ ∪ B₂) ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1},
    {flatDisk (3 / 8) (1 / 4) (1 / 2)}, ⟨hAc, hBc, hA, hB⟩,
    isFlatStrip_vertical (by norm_num) ⟨by norm_num, by norm_num⟩, ?_, ?_, fun U hU => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨h1, -⟩ ⟨p, hp, rfl⟩
    have h2 := hp.1
    obtain h1 | h1 := h1
    · linarith [(hA _ h1).2, h2.1]
    · linarith [(hB _ h1).1, h2.2]
  · rintro _ rfl p hp hq
    refine ⟨Eventually.of_forall fun _ => rfl, fun v hv => hv.2.trans hq.2.symm,
      fun x hx => ⟨?_, hq.2⟩⟩
    have h1 : |x - 3 / 8| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    simpa using h2
  · have hU' : ∀ u ∈ U, u ∈ Ioo (1 / 4 : ℝ) (1 / 2) := fun u hu => by
      have := abs_lt.1 (hU u hu)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hout : ∀ e ∈ A₁, e < 3 / 8 - 1 / 4 := fun e he => by linarith [(hA₁ he).2]
    have hout' : ∀ e ∈ B₂, 3 / 8 + 1 / 4 < e := fun e he => by linarith [(hB₂ he).1]
    have hin : ∀ e, e ∈ A₂ ∨ e ∈ U ∨ e ∈ B₁ → |e - 3 / 8| < 1 / 4 := fun e he => by
      rw [abs_lt]
      obtain he | he | he := he
      · exact ⟨by linarith [(hA₂ he).1], by linarith [(hA₂ he).2]⟩
      · exact ⟨by linarith [(hU' e he).1], by linarith [(hU' e he).2]⟩
      · exact ⟨by linarith [(hB₁ he).1], by linarith [(hB₁ he).2]⟩
    have hmem : ∀ e, e ∈ A₁ ∪ A₂ ∪ U ∪ (B₁ ∪ B₂) ↔
        e ∈ A₁ ∨ (e ∈ A₂ ∨ e ∈ U ∨ e ∈ B₁) ∨ e ∈ B₂ := fun e => by
      simp only [Finset.mem_union]
      tauto
    have hX : ∀ e ∈ A₁ ∪ A₂ ∪ U ∪ (B₁ ∪ B₂), e ∈ Ioo (0 : ℝ) 1 ∧ |e - 3 / 8| ≠ 1 / 4 := by
      intro e he
      obtain he | he | he := (hmem e).1 he
      · have h1 := hout e he
        have h2 : 1 / 4 < |e - 3 / 8| := lt_of_lt_of_le (by linarith) (neg_le_abs _)
        exact ⟨⟨(hA₁ he).1, by linarith⟩, h2.ne'⟩
      · have h1 := hin e he
        have h2 := abs_lt.1 h1
        exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h1.ne⟩
      · have h1 := hout' e he
        have h2 : 1 / 4 < |e - 3 / 8| := lt_of_lt_of_le (by linarith) (le_abs_self _)
        exact ⟨⟨by linarith, (hB₂ he).2⟩, h2.ne'⟩
    obtain ⟨K, hK⟩ := exists_isRow (fun e he => (hX e he).1) (x := 3 / 8) (r := 1 / 4) (z := 1 / 2)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      fun e he => (hX e he).2
    refine ⟨K, hK.1.trans ?_, hK.2, ?_, (hasClass_comp_strands _).2 ((hasClass_strands_comp _).2
      (hasClass_of_isRow hK ?_ ?_ ?_))⟩
    · ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        simp only [Finset.mem_union] at h1
        obtain (h1 | h1) | h1 := h1
        · exact Or.inl ⟨Or.inl (Finset.mem_union.2 h1), h2, h3⟩
        · exact Or.inr ⟨(p.1, p.2.2), ⟨h1, h3⟩, Prod.ext rfl (Prod.ext h2.symm rfl)⟩
        · exact Or.inl ⟨Or.inr (Finset.mem_union.2 h1), h2, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
        · refine ⟨?_, h2, h3⟩
          simp only [Finset.mem_union] at h1 ⊢
          tauto
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h1), rfl, h2⟩
    · rw [Set.disjoint_left]
      rintro _ hv ⟨p, hp, rfl⟩
      simp only [K.dotted_eq, hK.2, mem_singleton_iff, iUnion_iUnion_eq_left] at hv
      have h1 := mem_rim_flatDisk (by norm_num) hv
      have h2 : |p.1 - 3 / 8| ≤ 1 / 16 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have h3 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
      norm_num at h1 h3
      linarith
    · congr 1
      ext e
      rw [Finset.mem_filter, abs_of_pos (by norm_num), hmem]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨Or.inl h, hout e h⟩⟩
      obtain h1 | h1 | h1 := h1
      · exact h1
      · linarith [(abs_lt.1 (hin e h1)).1]
      · linarith [hout' e h1]
    · have h1 : {e ∈ A₁ ∪ A₂ ∪ U ∪ (B₁ ∪ B₂) | |e - 3 / 8| < |(1 / 4 : ℝ)|} = A₂ ∪ U ∪ B₁ := by
        ext e
        have h : e ∈ A₂ ∪ U ∪ B₁ ↔ e ∈ A₂ ∨ e ∈ U ∨ e ∈ B₁ := by
          simp only [Finset.mem_union, or_assoc]
        rw [Finset.mem_filter, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), hmem, h]
        refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨Or.inr (Or.inl h), hin e h⟩⟩
        obtain h1 | h1 | h1 := h1
        · linarith [hout e h1, (abs_lt.1 h2).1]
        · exact h1
        · linarith [hout' e h1, (abs_lt.1 h2).2]
      rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact Finset.disjoint_left.2 fun e h h' => ((hA₂ h).2.trans (hU' e h').1).false
      · refine Finset.disjoint_left.2 fun e h h' => ?_
        obtain h | h := Finset.mem_union.1 h
        · linarith [(hA₂ h).2, (hB₁ h').1]
        · exact ((hU' e h).2.trans (hB₁ h').1).false
    · congr 1
      ext e
      rw [Finset.mem_filter, abs_of_pos (by norm_num), hmem]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨Or.inr (Or.inr h), hout' e h⟩⟩
      obtain h1 | h1 | h1 := h1
      · linarith [hout e h1]
      · linarith [(abs_lt.1 (hin e h1)).2]
      · exact h1

/-- Two strips have a common width. -/
theorem IsStripOf.exists_comp {l'' r'' : ℕ} {A'' B'' : Finset ℝ}
    {D : ∀ n, KirbyDiagram (l + n + r) (l' + n + r')}
    {E : ∀ n, KirbyDiagram (l' + n + r') (l'' + n + r'')} {q q' : ℝ × ℝ → ℝ × ℝ × ℝ} {η η' : ℝ}
    {S S' : Set (ℝ × ℝ × ℝ)} {𝒟 𝒟' : Set (Set (ℝ × ℝ × ℝ))} (h : IsStripOf D A B A' B' q η S 𝒟)
    (h' : IsStripOf E A' B' A'' B'' q' η' S' 𝒟') :
    ∃ q η S 𝒟, IsStripOf (fun n => (D n).comp (E n)) A B A'' B'' q η S 𝒟 :=
  have hη := lt_min h.isFlatStrip.pos h'.isFlatStrip.pos
  ⟨_, _, _, _, (h.mono hη (min_le_left _ _)).comp (h'.mono hη (min_le_right _ _))⟩

/-- **The ends of a strip** may be chosen. -/
theorem IsStripOf.exists_ends {A₁ B₁ A₁' B₁' : Finset ℝ}
    {D : ∀ n, KirbyDiagram (l + n + r) (l' + n + r')} {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η : ℝ}
    {S : Set (ℝ × ℝ × ℝ)} {𝒟 : Set (Set (ℝ × ℝ × ℝ))} (h : IsStripOf D A B A' B' q η S 𝒟)
    (hA : AreEnds l r A B) (hA' : AreEnds l' r' A' B') (h₁ : AreEnds l r A₁ B₁)
    (h₁' : AreEnds l' r' A₁' B₁') : ∃ q η S 𝒟, IsStripOf D A₁ B₁ A₁' B₁' q η S 𝒟 := by
  obtain ⟨q₁, η₁, S₁, 𝒟₁, k₁⟩ := exists_isStripOf_side (.id l) (.id r) h₁ hA
  obtain ⟨q₂, η₂, S₂, 𝒟₂, k₂⟩ := exists_isStripOf_side (.id l') (.id r') hA' h₁'
  obtain ⟨q₃, η₃, S₃, 𝒟₃, k₃⟩ := k₁.exists_comp h
  obtain ⟨q₄, η₄, S₄, 𝒟₄, k₄⟩ := k₃.exists_comp k₂
  have key : ∀ l n r : ℕ, Related ((MarkedStrand.side (.id l) (.id r)).realize n)
      (.id (l + n + r)) := fun l n r =>
    ((related_tensor_id l n).tensor (.refl _)).trans (related_tensor_id (l + n) r)
  refine ⟨q₄, η₄, S₄, 𝒟₄, k₄.congr fun n X Y K hK => ?_⟩
  exact ((((key l n r).comp (.refl _)).trans (related_id_comp _)).comp (key l' n r') |>.trans
    (related_comp_id _)).hasClass_iff.1 hK

/-- **The strip of a distinguished strand**: a diagram with a distinguished strand is realised by a
flat strip beside a Kirby tangle, with any ends. -/
theorem exists_isStripOf (T : MarkedStrand l r l' r') (h : AreEnds l r A B)
    (h' : AreEnds l' r' A' B') :
    ∃ q η S 𝒟, IsStripOf (fun n => T.realize n) A B A' B' q η S 𝒟 := by
  induction T generalizing A B A' B' with
  | side f g => exact exists_isStripOf_side f g h h'
  | comp T₁ T₂ h₁ h₂ =>
    obtain ⟨A'', B'', h''⟩ := exists_areEnds _ _
    obtain ⟨q, η, S, 𝒟, k₁⟩ := h₁ h h''
    obtain ⟨q', η', S', 𝒟', k₂⟩ := h₂ h'' h'
    exact k₁.exists_comp k₂
  | passRight l r b =>
    obtain ⟨A₁, B₁, A₁', B₁', η, S, h₁, h₁', k⟩ := exists_isStripOf_passRight l r b
    exact k.exists_ends h₁ h₁' h h'
  | passLeft l r b =>
    obtain ⟨A₁, B₁, A₁', B₁', η, S, h₁, h₁', k⟩ := exists_isStripOf_passLeft l r b
    exact k.exists_ends h₁ h₁' h h'
  | kink l r b => exact exists_isStripOf_kink b h h'
  | ring l i j r =>
    obtain ⟨A₁, B₁, q, η, S, 𝒟, h₁, k⟩ := exists_isStripOf_ring l i j r
    exact k.exists_ends h₁ h₁ h h'

end Kirby.CubeTangle

end
