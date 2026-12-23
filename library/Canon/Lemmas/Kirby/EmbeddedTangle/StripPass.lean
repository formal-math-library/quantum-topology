/-
Strands that pass a flat strip.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PlainClass
import Canon.Lemmas.Kirby.EmbeddedTangle.Strip
import Canon.Lemmas.FurtherNotions.KirbyHandles.StrandPasses
import Canon.Lemmas.FurtherNotions.KirbySteps.PassSlab

/-!
# Strands that pass a flat strip

A strand runs from one side of a vertical strip to the other one, in front of it or behind it.  The
vertical lines of the strip are the bundle that the strand crosses in a diagram.

## Main results

* `Kirby.CubeTangle.exists_isStripOf_passRight`, `Kirby.CubeTangle.exists_isStripOf_passLeft`: the
  strips of diagrams in which a strand exchanges places with a neighbour.
-/

open CategoryTheory MonoidalCategory Set TangleB FurtherNotions.KirbyHandles FurtherNotions.KirbySteps
open FurtherNotions.KirbyHandles.Undotted FurtherNotions.RelativeHandlebody
open TangleB.RibbonCat (ofWord strandPass isPath_strandPass blockPass isPath_blockPass)

noncomputable section

namespace Kirby

open KirbyDiagram

/-! ### The crossing of a strand with a bundle -/

variable {l r m n : ℕ} {v w : List Bool} {F : FT.of v ⟶ FT.of w}

/-- The names of the numbers of ends do not matter. -/
theorem drawsClass_eqToHom {A A' B B' : Undotted} {T : A' ⟶ B'} (h : DrawsClass T F) (hA : A = A')
    (hB : B' = B) : DrawsClass (eqToHom hA ≫ T ≫ eqToHom hB) F := by
  subst hA hB
  simpa using h

/-- An undotted tangle between vertical strands. -/
theorem drawsClass_tensorHom {T : bundle m ⟶ bundle n}
    (h : DrawsClass (bundle l ◁ T ▷ bundle r) F) :
    DrawsClass ((𝟙 (bundle l) ⊗ₘ T) ⊗ₘ 𝟙 (bundle r)) F := by
  rw [id_tensorHom, tensorHom_id, whisker_assoc, PROB.Presented.associator_eq,
    PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv]
  exact drawsClass_eqToHom h (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _))
    (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _).symm)

/-- A bundle crosses a strand on its right. -/
theorem drawsClass_crossing_one (isOver s : Bool) {a b c : List Bool} (ha : a.length = l)
    (hb : b.length = n) (hc : c.length = r) :
    DrawsClass (undot (((KirbyDiagram.id l).tensor (bundleCrossing isOver n 1)).tensor
      (KirbyDiagram.id r))) (FT.classFunctor.map (ofWord (blockPass isOver s a b c)
        (isPath_blockPass _ _ _ _ _))) := by
  subst ha hb hc
  cases isOver
  exacts [drawsClass_tensorHom (drawsClass_blockPass_false s a b c),
    drawsClass_tensorHom (drawsClass_blockPass_true s a b c)]

/-- A bundle crosses a strand on its left. -/
theorem drawsClass_one_crossing (isOver s : Bool) {a b c : List Bool} (ha : a.length = l)
    (hb : b.length = n) (hc : c.length = r) :
    DrawsClass (undot (((KirbyDiagram.id l).tensor (bundleCrossing isOver 1 n)).tensor
      (KirbyDiagram.id r))) (FT.classFunctor.map (ofWord (strandPass isOver s a b c)
        (isPath_strandPass _ _ _ _ _))) := by
  subst ha hb hc
  cases isOver
  exacts [drawsClass_tensorHom (drawsClass_strandPass_false s a b c),
    drawsClass_tensorHom (drawsClass_strandPass_true s a b c)]

/-- Vertical strands that only name their number in another way. -/
theorem drawsClass_strands {a b c d : ℕ} {D : KirbyDiagram b c} (h : DrawsClass (undot D) F)
    (hab : a = b) (hcd : c = d) :
    DrawsClass (undot (((strands hab).comp D).comp (strands hcd))) F := by
  subst hab hcd
  simpa only [undot, undot_strands, eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-! ### The strands -/

/-- The places `X`, four times as far from each other. -/
def passPlaces (X : Finset ℝ) : List (ℝ × Bool) :=
  X.sort.map fun x => (4 * x, true)

theorem mem_passPlaces {X : Finset ℝ} {a : ℝ × Bool} :
    a ∈ passPlaces X ↔ ∃ x ∈ X, a = (4 * x, true) := by
  simp [passPlaces, eq_comm]

theorem pairwise_passPlaces (X : Finset ℝ) : (passPlaces X).Pairwise fun a b => a.1 < b.1 :=
  List.pairwise_map.2 ((X.sortedLT_sort.pairwise).imp fun h => by simpa using h)

theorem length_passPlaces (X : Finset ℝ) : ((passPlaces X).map Prod.snd).length = X.card := by
  simp [passPlaces]

/-- Vertical strands over `A`, and a strand that runs from the abscissa `p / 4` to `e / 4` and
passes the strip round `3 / 8`, in front of it for `σ = -1` and behind it for `σ = 1`. -/
def passStrands (A : Finset ℝ) (p e σ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ∈ A ∧ q.2.1 = 0 ∨ 4 * q.1 = passPlace p e 1 q.2.2 ∧
    q.2.1 = σ * passDepth (3 / 2) (passPlace p e 1 q.2.2))}

namespace CubeTangle

variable {A U B X Y : Finset ℝ} {p e σ : ℝ}

/-- **Vertical strands and a strand that passes a strip** form a Kirby tangle in the cube. -/
theorem exists_isPlain_pass {a : ℕ} {R : FramedTangleB a 0} {C D : Undotted} {T : C ⟶ D}
    (hT : Undotted.Draws T R) (hw : R.width = 4) (hh : R.height = 1)
    (hv : R.toTangleB.HasVerticalEnds)
    (hf : R.framing = lineFrames 1 (passPlaces A ++ passPlaces U ++ passPlaces B) ∪
      passFrames (3 / 2) (passPlace p e 1) 0 1 σ)
    (hp : 7 / 16 ≤ |p - 3 / 2|) (he : 7 / 16 ≤ |e - 3 / 2|)
    (hX : ∀ x, x ∈ X ↔ x ∈ A ∨ x ∈ U ∨ x ∈ B ∨ 4 * x = p)
    (hY : ∀ x, x ∈ Y ↔ x ∈ A ∨ x ∈ U ∨ x ∈ B ∨ 4 * x = e) :
    ∃ K : CubeTangle X Y, K.IsPlain T ∧ K.undotted = passStrands (A ∪ B) p e σ ∪
      (fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2)) '' ((U : Set ℝ) ×ˢ Icc 0 1) := by
  have hR : ∀ x y z : ℝ, (4 * x, y, z) ∈ R.carrier ↔
      (x, y, z) ∈ passStrands (A ∪ B) p e σ ∨ x ∈ U ∧ y = 0 ∧ z ∈ Icc (0 : ℝ) 1 := by
    intro x y z
    rw [mem_carrier_iff_exists_framing, hf]
    constructor
    · rintro ⟨ν, ⟨a, ha, t, ht, h⟩ | ⟨t, ht, h⟩⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, rfl, rfl⟩, -⟩ := h
        simp only [List.mem_append, mem_passPlaces] at ha
        have key : ∀ {Z : Finset ℝ}, (∃ x ∈ Z, a = (4 * x, true)) → x ∈ Z := by
          rintro Z ⟨x', hx', rfl⟩
          rwa [mul_left_cancel₀ (four_ne_zero) h1]
        obtain (ha | ha) | ha := ha
        · exact Or.inl ⟨ht, Or.inl ⟨Finset.mem_union_left _ (key ha), rfl⟩⟩
        · exact Or.inr ⟨key ha, rfl, ht⟩
        · exact Or.inl ⟨ht, Or.inl ⟨Finset.mem_union_right _ (key ha), rfl⟩⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, rfl, rfl⟩, -⟩ := h
        exact Or.inl ⟨ht, Or.inr ⟨h1, rfl⟩⟩
    · have key : ∀ {Z : Finset ℝ}, x ∈ Z → y = 0 → z ∈ Icc (0 : ℝ) 1 →
          ((4 * x, y, z), ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ lineFrames 1 (passPlaces Z) :=
        fun hx hy hz => ⟨_, mem_passPlaces.2 ⟨x, hx, rfl⟩, z, hz, by rw [hy]⟩
      rw [lineFrames_append, lineFrames_append]
      rintro (⟨hz, ⟨hx, hy⟩ | ⟨h1, h2⟩⟩ | ⟨hx, hy, hz⟩)
      · exact ⟨_, Or.inl ((Finset.mem_union.1 hx).elim (fun hx => Or.inl (Or.inl (key hx hy hz)))
          fun hx => Or.inr (key hx hy hz))⟩
      · exact ⟨(0, -1, 0), Or.inr ⟨z, hz, by simp only [Prod.mk.injEq, and_true]; exact ⟨h1, h2⟩⟩⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr (key hx hy hz)))⟩
  have hb : R.IsBlackboard := by
    refine FramedTangleB.isBlackboard_iff_forall_mem_framing.2 fun q hq => ?_
    obtain ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ := hf.subset hq
    exacts [rfl, rfl]
  obtain ⟨X', Y', K, hK, hu⟩ := exists_isPlain_of_draws hT hb hv
  have hc : ∀ x y z : ℝ, (x, y, z) ∈ K.undotted ↔
      (x, y, z) ∈ passStrands (A ∪ B) p e σ ∨ x ∈ U ∧ y = 0 ∧ z ∈ Icc (0 : ℝ) 1 := by
    intro x y z
    rw [← hR, hu, hw, hh]
    constructor
    · rintro ⟨⟨x', y', z'⟩, h, e⟩
      simp only [div_one, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rwa [mul_div_cancel₀ _ four_ne_zero]
    · exact fun h => ⟨_, h, by simp⟩
  have hends : ∀ {Z : Finset ℝ} {c z x : ℝ}, z ∈ Icc (0 : ℝ) 1 → passPlace p e 1 z = c →
      7 / 16 ≤ |c - 3 / 2| → (∀ x, x ∈ Z ↔ x ∈ A ∨ x ∈ U ∨ x ∈ B ∨ 4 * x = c) →
        ((x, 0, z) ∈ K.undotted ↔ x ∈ Z) := by
    intro Z c z x hz hc' h hZ
    rw [hc, hZ]
    simp only [passStrands, mem_ofPred_eq, hc', passDepth_of_ge _ h, mul_zero, and_true, hz,
      true_and, Finset.mem_union]
    tauto
  obtain rfl : X' = X := by
    ext x
    rw [K.mem_source_iff]
    exact hends ⟨le_rfl, zero_le_one⟩ (passPlace_of_le one_pos (by norm_num)) hp hX
  obtain rfl : Y' = Y := by
    ext x
    rw [K.mem_target_iff]
    exact hends ⟨zero_le_one, le_rfl⟩ (passPlace_of_ge one_pos (by norm_num)) he hY
  refine ⟨K, hK, ?_⟩
  ext ⟨x, y, z⟩
  rw [hc, mem_union]
  refine or_congr Iff.rfl ⟨fun ⟨h1, h2, h3⟩ => ⟨(x, z), ⟨h1, h3⟩, by rw [h2]⟩, ?_⟩
  rintro ⟨q, hq, e⟩
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨hq.1, rfl, hq.2⟩

/-- The places of the strands on both sides of a strip, and of the strip. -/
theorem passPlaces_append (hA : ∀ x ∈ A, x ∈ Ioo (0 : ℝ) (3 / 16))
    (hU : ∀ u ∈ U, |u - 3 / 8| < 5 / 64) (hB : ∀ x ∈ B, x ∈ Ioo (5 / 8 : ℝ) 1) :
    ((passPlaces A ++ passPlaces U ++ passPlaces B).Pairwise fun a b => a.1 < b.1) ∧
      (∀ a ∈ passPlaces A ++ passPlaces U ++ passPlaces B, 0 < a.1 ∧ a.1 < 4) ∧
      (∀ a ∈ passPlaces A, a.1 < 3 / 4) ∧
      (∀ a ∈ passPlaces U, (3 / 4 < a.1 ∧ a.1 < 5 / 2) ∧ |a.1 - 3 / 2| ≤ 5 / 16) ∧
      ∀ a ∈ passPlaces B, 5 / 2 < a.1 := by
  have h1 : ∀ a ∈ passPlaces A, 0 < a.1 ∧ a.1 < 3 / 4 := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := mem_passPlaces.1 ha
    exact ⟨by linarith [(hA x hx).1], by linarith [(hA x hx).2]⟩
  have h2 : ∀ a ∈ passPlaces U, (3 / 4 < a.1 ∧ a.1 < 5 / 2) ∧ |a.1 - 3 / 2| ≤ 5 / 16 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_passPlaces.1 ha
    have := abs_lt.1 (hU x hx)
    exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h3 : ∀ a ∈ passPlaces B, 5 / 2 < a.1 ∧ a.1 < 4 := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := mem_passPlaces.1 ha
    exact ⟨by linarith [(hB x hx).1], by linarith [(hB x hx).2]⟩
  refine ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨pairwise_passPlaces A,
    pairwise_passPlaces U, fun a ha b hb => (h1 a ha).2.trans (h2 b hb).1.1⟩, pairwise_passPlaces B,
    fun a ha b hb => ?_⟩, fun a ha => ?_, fun a ha => (h1 a ha).2, h2, fun a ha => (h3 a ha).1⟩
  · obtain ha | ha := List.mem_append.1 ha
    · linarith [(h1 a ha).2, (h3 b hb).1]
    · exact (h2 a ha).1.2.trans (h3 b hb).1
  · simp only [List.mem_append] at ha
    obtain (ha | ha) | ha := ha
    · exact ⟨(h1 a ha).1, by linarith [(h1 a ha).2]⟩
    · exact ⟨by linarith [(h2 a ha).1.1], by linarith [(h2 a ha).1.2]⟩
    · exact ⟨by linarith [(h3 a ha).1], (h3 a ha).2⟩

/-- **The vertical strip that a strand passes.** -/
theorem isStripOf_pass {l r l' r' : ℕ} {D : ∀ n, KirbyDiagram (l + n + r) (l' + n + r')}
    {A B A' B' C : Finset ℝ} (hσ : σ ≠ 0) (hC : ∀ x ∈ C, x < 1 / 4 ∨ 1 / 2 < x)
    (h : ∀ U : Finset ℝ, (∀ u ∈ U, |u - 3 / 8| < 5 / 64) →
      ∃ K : CubeTangle (A ∪ U ∪ B) (A' ∪ U ∪ B'), K.IsPlain (undot (D U.card)) ∧
        K.undotted = passStrands C p e σ ∪
          (fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2)) '' ((U : Set ℝ) ×ˢ Icc 0 1))
    (hD : ∀ n, (D n).IsUndotted) :
    IsStripOf D A B A' B' (fun p => (p.1, 0, p.2)) (5 / 64) (passStrands C p e σ) ∅ := by
  refine ⟨isFlatStrip_vertical (by norm_num) ⟨by norm_num, by norm_num⟩, ?_, fun _ h => h.elim,
    fun U hU => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ hq ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    obtain ⟨-, ⟨h1, -⟩ | ⟨h1, h2⟩⟩ := hq
    · obtain h | h := hC x h1
      · linarith [hx.1]
      · linarith [hx.2]
    · simp only at h1 h2 hx
      rw [passDepth_of_le _ (by rw [← h1, abs_le]; constructor <;> linarith [hx.1, hx.2])] at h2
      exact mul_ne_zero hσ one_half_pos.ne' h2.symm
  · obtain ⟨K, h1, h2⟩ := h U hU
    refine ⟨K, h2, h1.1, ?_, h1.hasClass (hD _)⟩
    rw [K.dotted_eq, h1.1]
    simp

/-- Places for strands on both sides of a strip. -/
theorem exists_passPlaces (l r : ℕ) : ∃ A B : Finset ℝ, A.card = l ∧ B.card = r ∧
    (∀ x ∈ A, x ∈ Ioo (0 : ℝ) (3 / 16)) ∧ ∀ x ∈ B, x ∈ Ioo (5 / 8 : ℝ) 1 := by
  obtain ⟨A, hA, hl⟩ := (Ioo_infinite (by norm_num : (0 : ℝ) < 3 / 16)).exists_subset_card_eq l
  obtain ⟨B, hB, hr⟩ := (Ioo_infinite (by norm_num : (5 / 8 : ℝ) < 1)).exists_subset_card_eq r
  exact ⟨A, B, hl, hr, fun x hx => hA hx, fun x hx => hB hx⟩

/-- A strand stands beside the others on one side of the strip or on the other side. -/
theorem areEnds_passPlaces {l r : ℕ} (hl : A.card = l) (hr : B.card = r)
    (hA : ∀ x ∈ A, x ∈ Ioo (0 : ℝ) (3 / 16)) (hB : ∀ x ∈ B, x ∈ Ioo (5 / 8 : ℝ) 1) :
    AreEnds l (r + 1) A (insert (5 / 8) B) ∧ AreEnds (l + 1) r (insert (3 / 16) A) B := by
  refine ⟨⟨hl, ?_, fun x hx => ?_, fun x hx => ?_⟩, ⟨?_, hr, fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (hB _ h).1, hr]
  · exact ⟨(hA x hx).1, by linarith [(hA x hx).2]⟩
  · obtain rfl | hx := Finset.mem_insert.1 hx
    exacts [⟨by norm_num, by norm_num⟩, ⟨by linarith [(hB x hx).1], (hB x hx).2⟩]
  · rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (hA _ h).2, hl]
  · obtain rfl | hx := Finset.mem_insert.1 hx
    exacts [⟨by norm_num, by norm_num⟩, ⟨(hA x hx).1, by linarith [(hA x hx).2]⟩]
  · exact ⟨by linarith [(hB x hx).1], (hB x hx).2⟩

/-- **A strand passes its right neighbour**: the neighbour runs from the right of a vertical strip
to its left, behind it or in front of it. -/
theorem exists_isStripOf_passRight (l r : ℕ) (isOver : Bool) :
    ∃ (A B A' B' : Finset ℝ) (η : ℝ) (S : Set (ℝ × ℝ × ℝ)),
      AreEnds l (r + 1) A B ∧ AreEnds (l + 1) r A' B' ∧
        IsStripOf (fun n => (MarkedStrand.passRight l r isOver).realize n) A B A' B'
          (fun p => (p.1, 0, p.2)) η S ∅ := by
  obtain ⟨A, B, hl, hr, hA, hB⟩ := exists_passPlaces l r
  obtain ⟨h, h'⟩ := areEnds_passPlaces hl hr hA hB
  refine ⟨A, insert (5 / 8) B, insert (3 / 16) A, B, 5 / 64,
    passStrands (A ∪ B) (5 / 2) (3 / 4) (passSide !isOver), h, h', isStripOf_pass ?_
      (fun x hx => ?_) (fun U hU => ?_) fun n => ?_⟩
  · cases isOver <;> simp [passSide]
  · exact (Finset.mem_union.1 hx).imp (fun hx => by linarith [(hA x hx).2])
      fun hx => by linarith [(hB x hx).1]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := passPlaces_append hA hU hB
    obtain ⟨R, hw, hh, hv, -, hR, -, -, hf⟩ := exists_blockSlab (W := 4) (H := 1) (x₀ := 3 / 2)
      (p := 5 / 2) (e := 3 / 4) (by norm_num) one_pos h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h3 h4 h5 (!isOver) true rfl rfl rfl
    rw [Bool.not_not] at hR
    have hT := (drawsClass_strands (drawsClass_crossing_one isOver true
      ((length_passPlaces A).trans hl) (length_passPlaces U) ((length_passPlaces B).trans hr))
        (show l + U.card + (r + 1) = l + (U.card + 1) + r by omega)
        (show l + (1 + U.card) + r = l + 1 + U.card + r by omega)).draws hR
    exact exists_isPlain_pass hT hw hh hv hf (by norm_num) (by norm_num) (fun x => by
      simp only [Finset.mem_union, Finset.mem_insert]
      grind) fun x => by
        simp only [Finset.mem_union, Finset.mem_insert]
        grind
  · exact ((isUndotted_strands _).comp (((isUndotted_id l).tensor
      (isUndotted_bundleCrossing isOver n 1)).tensor (isUndotted_id r))).comp (isUndotted_strands _)

/-- **A strand passes its left neighbour**: the neighbour runs from the left of a vertical strip to
its right, behind it or in front of it. -/
theorem exists_isStripOf_passLeft (l r : ℕ) (isOver : Bool) :
    ∃ (A B A' B' : Finset ℝ) (η : ℝ) (S : Set (ℝ × ℝ × ℝ)),
      AreEnds (l + 1) r A B ∧ AreEnds l (r + 1) A' B' ∧
        IsStripOf (fun n => (MarkedStrand.passLeft l r isOver).realize n) A B A' B'
          (fun p => (p.1, 0, p.2)) η S ∅ := by
  obtain ⟨A, B, hl, hr, hA, hB⟩ := exists_passPlaces l r
  obtain ⟨h, h'⟩ := areEnds_passPlaces hl hr hA hB
  refine ⟨insert (3 / 16) A, B, A, insert (5 / 8) B, 5 / 64,
    passStrands (A ∪ B) (3 / 4) (5 / 2) (passSide !isOver), h', h, isStripOf_pass ?_
      (fun x hx => ?_) (fun U hU => ?_) fun n => ?_⟩
  · cases isOver <;> simp [passSide]
  · exact (Finset.mem_union.1 hx).imp (fun hx => by linarith [(hA x hx).2])
      fun hx => by linarith [(hB x hx).1]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := passPlaces_append hA hU hB
    obtain ⟨R, hw, hh, hv, -, hR, -, -, hf⟩ := exists_strandSlab (W := 4) (H := 1) (x₀ := 3 / 2)
      (p := 3 / 4) (e := 5 / 2) (by norm_num) one_pos h1 h2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h3 h4 h5 (!isOver) true rfl rfl rfl
    have hT := (drawsClass_strands (drawsClass_one_crossing (!isOver) true
      ((length_passPlaces A).trans hl) (length_passPlaces U) ((length_passPlaces B).trans hr))
        (show l + 1 + U.card + r = l + (1 + U.card) + r by omega)
        (show l + (U.card + 1) + r = l + U.card + (r + 1) by omega)).draws hR
    exact exists_isPlain_pass hT hw hh hv hf (by norm_num) (by norm_num) (fun x => by
      simp only [Finset.mem_union, Finset.mem_insert]
      grind) fun x => by
        simp only [Finset.mem_union, Finset.mem_insert]
        grind
  · exact ((isUndotted_strands _).comp (((isUndotted_id l).tensor
      (isUndotted_bundleCrossing (!isOver) 1 n)).tensor (isUndotted_id r))).comp
        (isUndotted_strands _)

end CubeTangle

end Kirby

end
