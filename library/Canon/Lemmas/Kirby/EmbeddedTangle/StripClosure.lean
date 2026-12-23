/-
Strips of diagrams, closed on the right.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ClosedLine
import Canon.Lemmas.Kirby.EmbeddedTangle.Strip

/-!
# Strips of diagrams, closed on the right

Some lines of a strip are closed by nested minima below it and nested maxima above it.  They return
on the right of the strip, through any Kirby tangle that stands there.

## Main results

* `Kirby.CubeTangle.IsStripOf.exists_closure`: the closure, with its class.
* `Kirby.CubeTangle.IsStripOf.disjoint_closedLine`: the closed lines do not meet the other strands.
-/

open Set TangleB

noncomputable section

namespace Kirby.CubeTangle

open KirbyDiagram

variable {l l' e : ℕ} {A A' U N P X Y : Finset ℝ} {D : ∀ n, KirbyDiagram (l + n + 0) (l' + n + 0)}
  {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η u x y z : ℝ} {S : Set (ℝ × ℝ × ℝ)} {𝒟 : Set (Set (ℝ × ℝ × ℝ))}

/-- The place of a Kirby tangle on the right of the strip. -/
def returnPart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((p.1 + 1) / 2, p.2.1, 1 / 2 + p.2.2 / 4)

/-- The vertical strands below the strip, over `A`, those above it, over `A'`, and those over
`N`. -/
def outerStrands (A A' N : Finset ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 = 0 ∧ (p.2.2 ∈ Icc 0 (1 / 2) ∧ (2 * p.1 ∈ A ∨ p.1 ∈ N) ∨
    p.2.2 ∈ Icc (3 / 4) 1 ∧ (2 * p.1 ∈ A' ∨ p.1 ∈ N))}

theorem mem_image_returnPart : (x, y, z) ∈ returnPart '' S ↔ (2 * x - 1, y, 4 * z - 2) ∈ S := by
  constructor
  · rintro ⟨p, hp, e⟩
    simp only [returnPart, Prod.mk.injEq] at e
    convert hp using 1
    exact Prod.ext (by linarith) (Prod.ext e.2.1.symm (by linarith))
  · exact fun h => ⟨_, h, Prod.ext (by simp [returnPart]) (Prod.ext rfl (by
      simp [returnPart]; ring))⟩

/-- A closed line without the open part on the right. -/
theorem mem_closedLine_and (hq : IsFlatStrip q (3 / 8) η) (hu : |u - 3 / 8| < η) :
    ((x, y, z) ∈ closedLine q u ∧ ¬(x = 1 - u / 2 ∧ z ∈ Ioo (1 / 2 : ℝ) (3 / 4))) ↔
      (2 * x, y, 4 * z - 2) ∈ q '' ({u} ×ˢ Icc 0 1) ∨
        (x, y, 4 * z - 3) ∈ bentLine (u / 2) ∨ (x, y, 1 - 2 * z) ∈ bentLine (u / 2) := by
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1, (u, z) ∈ stripAt (3 / 8) η := fun z hz =>
    ⟨⟨by linarith [(abs_lt.1 hu).1], by linarith [(abs_lt.1 hu).2]⟩, hz⟩
  have hu' : u < 1 := by
    have := (hq.mem _ (hmem 0 ⟨le_rfl, zero_le_one⟩)).1.2
    rwa [hq.apply_zero] at this
  rw [mem_closedLine]
  constructor
  · rintro ⟨h | ⟨rfl, rfl, h⟩ | h, h'⟩
    · exact Or.inl h
    · obtain h1 | h1 := h.1.eq_or_lt
      · refine Or.inr (Or.inr ?_)
        rw [← h1, show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, mem_bentLine_zero (by linarith)]
        exact Or.inr (by ring)
      obtain h2 | h2 := h.2.eq_or_lt
      · refine Or.inr (Or.inl ?_)
        rw [h2, show 4 * (3 / 4 : ℝ) - 3 = 0 by norm_num, mem_bentLine_zero (by linarith)]
        exact Or.inr (by ring)
      exact absurd ⟨rfl, h1, h2⟩ h'
    · exact Or.inr h
  · rintro (h | h)
    · refine ⟨Or.inl h, fun h' => ?_⟩
      obtain ⟨⟨v, w⟩, ⟨rfl, hw⟩, e⟩ := h
      have h1 := (hq.mem _ (hmem w hw)).1.2
      rw [e] at h1
      simp only at h1
      linarith [h'.1]
    · refine ⟨Or.inr (Or.inr h), fun h' => ?_⟩
      obtain h | h := h <;> have h1 := snd_snd_nonneg_of_mem_bentLine (by linarith) h <;>
        simp only at h1 <;> linarith [h'.2.1, h'.2.2]

/-- The places of a strip and of the strands on its left. -/
theorem IsStripOf.areBendPlaces (h : IsStripOf D A ∅ A' ∅ q η S 𝒟) (hA : AreEnds l 0 A ∅)
    (hA' : AreEnds l' 0 A' ∅) (hU : ∀ u ∈ U, |u - 3 / 8| < η)
    (hN : ∀ x ∈ N, x ∈ Ioo (1 / 2 : ℝ) 1 ∧ ∀ u ∈ U, 1 - u / 2 < x) :
    AreBendPlaces (A.image (· / 2)) (U.image (· / 2)) N ∧
      AreBendPlaces (A'.image (· / 2)) (U.image (· / 2)) N := by
  have hq := h.isFlatStrip
  obtain ⟨K, hK, -⟩ := h.exists_hasClass ∅ (by simp)
  have hmem : ∀ x, |x - 3 / 8| ≤ η → ∀ z ∈ Icc (0 : ℝ) 1, (x, z) ∈ stripAt (3 / 8) η :=
    fun x hx z hz => ⟨⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩, hz⟩
  have hU' : ∀ u ∈ U, u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    have := (hq.mem _ (hmem u (hU u hu).le 0 ⟨le_rfl, zero_le_one⟩)).1
    rwa [hq.apply_zero] at this
  have key : ∀ x ∈ Ioo (0 : ℝ) (1 / 4), (x, (0 : ℝ), (0 : ℝ)) ∈ K.undotted ∨
      (x, (0 : ℝ), (1 : ℝ)) ∈ K.undotted → ∀ u ∈ U, x < u := by
    intro x hx h1 u hu
    by_contra h2
    have h3 := abs_lt.1 (hU u hu)
    have h4 : |x - 3 / 8| ≤ η := abs_le.2 ⟨by linarith, by linarith [hx.2, hq.pos]⟩
    rw [hK, Finset.coe_empty, empty_prod, image_empty, union_empty] at h1
    obtain h1 | h1 := h1
    · exact h.disjoint.notMem_of_mem_left h1 ⟨_, hmem x h4 0 ⟨le_rfl, zero_le_one⟩, hq.apply_zero x⟩
    · exact h.disjoint.notMem_of_mem_left h1 ⟨_, hmem x h4 1 ⟨zero_le_one, le_rfl⟩, hq.apply_one x⟩
  have hm : ∀ v ∈ U.image (· / 2), v ∈ Ioo (0 : ℝ) (1 / 2) := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨by linarith [(hU' u hu).1], by linarith [(hU' u hu).2]⟩
  have hr : ∀ x ∈ N, x ∈ Ioo (1 / 2 : ℝ) 1 ∧ ∀ v ∈ U.image (· / 2), 1 - v < x := fun x hx => by
    refine ⟨(hN x hx).1, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact (hN x hx).2 u hu
  constructor
  · refine ⟨fun v hv => ?_, hm, hr⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨⟨by linarith [(hA.left x hx).1], by linarith [(hA.left x hx).2]⟩, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact div_lt_div_of_pos_right (key x (hA.left x hx) (Or.inl ((K.mem_source_iff x).1
      (by simpa using hx))) u hu) two_pos
  · refine ⟨fun v hv => ?_, hm, hr⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨⟨by linarith [(hA'.left x hx).1], by linarith [(hA'.left x hx).2]⟩, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact div_lt_div_of_pos_right (key x (hA'.left x hx) (Or.inr ((K.mem_target_iff x).1
      (by simpa using hx))) u hu) two_pos

/-- **The closure of some lines of a strip.**  The lines over `U` are closed by nested maxima and
minima; on the right there is any Kirby tangle `R`, through which the closed lines return, and over
`N` there are further strands on the right of them. -/
theorem IsStripOf.exists_closure (h : IsStripOf D A ∅ A' ∅ q η S 𝒟) (hA : AreEnds l 0 A ∅)
    (hA' : AreEnds l' 0 A' ∅) (hU : ∀ u ∈ U, |u - 3 / 8| < η)
    (hN : ∀ x ∈ N, x ∈ Ioo (1 / 2 : ℝ) 1 ∧ ∀ u ∈ U, 1 - u / 2 < x)
    (hX : ∀ x, x ∈ X ↔ 2 * x ∈ A ∨ x ∈ N) (hY : ∀ x, x ∈ Y ↔ 2 * x ∈ A' ∨ x ∈ N)
    (hP : ∀ x, x ∈ P ↔ 1 - x ∈ U ∨ (x + 1) / 2 ∈ N) {R : CubeTangle P P} {g : KirbyDiagram e e}
    (hR : HasClass g R) {n m : ℕ} (hn : U.card = n) (hm : N.card = m)
    (h₁ : l + (n + n) + m = l + n + 0 + e) (h₂ : l' + n + 0 + e = l' + (n + n) + m) :
    ∃ K : CubeTangle X Y,
      K.undotted = outerStrands A A' N ∪ stripPart '' S ∪ returnPart '' R.undotted ∪
        ⋃ u ∈ U, closedLine q u \ {p | p.1 = 1 - u / 2 ∧ p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)} ∧
      K.disks = (stripPart '' ·) '' 𝒟 ∪ (returnPart '' ·) '' R.disks ∧
      HasClass ((((KirbyDiagram.id l).tensor (nestedCup n)).tensor (KirbyDiagram.id m)).comp
        (((strands h₁).comp ((D n).tensor g)).comp ((strands h₂).comp
          (((KirbyDiagram.id l').tensor (nestedCap n)).tensor (KirbyDiagram.id m))))) K := by
  obtain ⟨hb, hb'⟩ := h.areBendPlaces hA hA' hU hN
  obtain ⟨K₁, hu₁, hd₁, -, hc₁⟩ := h.exists_hasClass U hU
  have half : ∀ (B : Finset ℝ) (x : ℝ), x ∈ B.image (· / 2) ↔ 2 * x ∈ B := fun B x => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨y, hy, e⟩ => by rwa [← e, mul_div_cancel₀ _ two_ne_zero], fun h => ⟨_, h, by simp⟩⟩
  have hc : ∀ B : Finset ℝ, (B.image (· / 2)).card = B.card := fun B =>
    Finset.card_image_of_injective _ fun x y e => by simpa using e
  obtain ⟨H, hH⟩ := exists_isHalves K₁ R (fun _ => mem_endHalves) fun _ => mem_endHalves
  have hZ : ∀ (B : Finset ℝ) (x : ℝ), x ∈ endHalves (B ∪ U ∪ ∅) P ↔
      x ∈ B.image (· / 2) ∨ x ∈ U.image (· / 2) ∨ 1 - x ∈ U.image (· / 2) ∨ x ∈ N := fun B x => by
    rw [mem_endHalves, half, half, half, hP, Finset.union_empty, Finset.mem_union, or_assoc,
      show 1 - (2 * x - 1) = 2 * (1 - x) by ring, show (2 * x - 1 + 1) / 2 = x by ring]
  obtain ⟨K₂, hd₂, hu₂, hc₂⟩ := exists_nestedCup hb (hZ A) fun x => by rw [hX, half]
  obtain ⟨K₃, hd₃, hu₃, hc₃⟩ := exists_nestedCap hb' (hZ A') fun x => by rw [hY, half]
  obtain ⟨M, hM⟩ := exists_isStack H K₃
  obtain ⟨K, hK⟩ := exists_isStack K₂ M
  rw [hc, hc, hA.card_left, hn, hm] at hc₂
  rw [hc, hc, hA'.card_left, hn, hm] at hc₃
  rw [hn] at hc₁
  refine ⟨K, ?_, ?_, hc₂.stack (((hasClass_strands_comp h₁).2 (hc₁.halves hR hH)).stack
    ((hasClass_strands_comp h₂).2 hc₃) hM) hK⟩
  · ext ⟨x, y, z⟩
    have h1 : (x, y, z) ∈ outerStrands A A' N ↔ (x ∈ X ∧ y = 0 ∧ 2 * z ∈ Icc (0 : ℝ) 1) ∨
        (x ∈ Y ∧ y = 0 ∧ 4 * z - 3 ∈ Icc (0 : ℝ) 1) := by
      have h2 : z ∈ Icc (0 : ℝ) (1 / 2) ↔ 2 * z ∈ Icc (0 : ℝ) 1 :=
        and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ⟨fun h => by linarith, fun h => by
          linarith⟩
      have h3 : z ∈ Icc (3 / 4 : ℝ) 1 ↔ 4 * z - 3 ∈ Icc (0 : ℝ) 1 :=
        and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ⟨fun h => by linarith, fun h => by
          linarith⟩
      rw [hX, hY, ← h2, ← h3]
      simp only [outerStrands, mem_ofPred_eq]
      tauto
    have h2 : (x, y, 2 * z) ∈ ⋃ u ∈ U.image (· / 2),
        (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, 1 - p.2.2)) '' bentLine u ↔
          ∃ u ∈ U, (x, y, 1 - 2 * z) ∈ bentLine (u / 2) := by
      simp only [mem_iUnion₂, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, p, hp, e⟩
        simp only [Prod.mk.injEq] at e
        refine ⟨u, hu, ?_⟩
        convert hp using 1
        exact Prod.ext e.1.symm (Prod.ext e.2.1.symm (by linarith))
      · rintro ⟨u, hu, h⟩
        exact ⟨_, ⟨u, hu, rfl⟩, _, h, by simp⟩
    have h3 : (x, y, 4 * z - 3) ∈ ⋃ u ∈ U.image (· / 2), bentLine u ↔
        ∃ u ∈ U, (x, y, 4 * z - 3) ∈ bentLine (u / 2) := by
      simp only [mem_iUnion₂, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨u, hu, e⟩, h⟩ => ⟨u, hu, e ▸ h⟩, fun ⟨u, hu, h⟩ => ⟨_, ⟨u, hu, rfl⟩, h⟩⟩
    have h4 : (2 * x, y, 4 * z - 2) ∈ q '' ((U : Set ℝ) ×ˢ Icc 0 1) ↔
        ∃ u ∈ U, (2 * x, y, 4 * z - 2) ∈ q '' ({u} ×ˢ Icc 0 1) :=
      ⟨fun ⟨p, hp, e⟩ => ⟨p.1, hp.1, p, ⟨rfl, hp.2⟩, e⟩, fun ⟨u, hu, p, hp, e⟩ =>
        ⟨p, ⟨hp.1 ▸ hu, hp.2⟩, e⟩⟩
    have h5 : (x, y, z) ∈ ⋃ u ∈ U, closedLine q u \ {p | p.1 = 1 - u / 2 ∧
        p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)} ↔ ∃ u ∈ U, (2 * x, y, 4 * z - 2) ∈ q '' ({u} ×ˢ Icc 0 1) ∨
          (x, y, 4 * z - 3) ∈ bentLine (u / 2) ∨ (x, y, 1 - 2 * z) ∈ bentLine (u / 2) := by
      rw [mem_iUnion₂]
      exact exists_congr fun u => ⟨fun ⟨hu, h'⟩ =>
        ⟨hu, (mem_closedLine_and h.isFlatStrip (hU u hu)).1 h'⟩, fun ⟨hu, h'⟩ =>
          ⟨hu, (mem_closedLine_and h.isFlatStrip (hU u hu)).2 h'⟩⟩
    rw [hK.mem_undotted_iff, hM.mem_undotted_iff, hH.mem_undotted_iff, hu₁, hu₂, hu₃,
      show 2 * (2 * z - 1) = 4 * z - 2 by ring, show 4 * z - 2 - 1 = 4 * z - 3 by ring, mem_union,
      mem_union, mem_union, mem_union, mem_union, mem_union, h1, h2, h3, h4, h5,
      mem_image_stripPart, mem_image_returnPart]
    simp only [and_or_left, exists_or, mem_ofPred_eq]
    exact Iff.of_eq (by ac_rfl)
  · have e₁ : ∀ p : ℝ × ℝ × ℝ, (p.1 / 2, p.2.1, (p.2.2 / 2 + 1) / 2) = stripPart p := fun p =>
      Prod.ext rfl (Prod.ext rfl (by simp only [stripPart]; ring))
    have e₂ : ∀ p : ℝ × ℝ × ℝ, ((p.1 + 1) / 2, p.2.1, (p.2.2 / 2 + 1) / 2) = returnPart p :=
      fun p => Prod.ext rfl (Prod.ext rfl (by simp only [returnPart]; ring))
    rw [hK.2, hM.2, hH.2, hd₁, hd₂, hd₃]
    simp only [image_empty, empty_union, union_empty, image_union, image_image, e₁, e₂]

/-- The closed lines of a strip are disjoint from the other strands. -/
theorem IsStripOf.disjoint_closedLine {D : ∀ n, KirbyDiagram (l + n + 0) (l' + n + 0)}
    {N : Finset ℝ} (h : IsStripOf D A ∅ A' ∅ q η S 𝒟) (hA : AreEnds l 0 A ∅)
    (hA' : AreEnds l' 0 A' ∅) (hu : |u - 3 / 8| < η) (hN : ∀ x ∈ N, 1 - u / 2 < x) :
    Disjoint (outerStrands A A' N ∪ stripPart '' S) (closedLine q u) := by
  have hq := h.isFlatStrip
  obtain ⟨hu', hs⟩ := mem_Ioo_of_abs_lt hq hu
  obtain ⟨K, hK, -⟩ := h.exists_hasClass ∅ (by simp)
  rw [Finset.coe_empty, empty_prod, image_empty, union_empty] at hK
  obtain ⟨hb, hb'⟩ := h.areBendPlaces hA hA' (U := {u}) (N := ∅) (by simpa using hu) (by simp)
  have hlt : ∀ x, x ∈ A ∨ x ∈ A' → x < u := by
    rintro x (hx | hx)
    · have := (hb.left (x / 2) (Finset.mem_image_of_mem _ hx)).2 (u / 2) (by simp)
      linarith
    · have := (hb'.left (x / 2) (Finset.mem_image_of_mem _ hx)).2 (u / 2) (by simp)
      linarith
  have hu2 : u / 2 ≤ 1 / 2 := by linarith [hu'.2]
  rw [Set.disjoint_left]
  rintro ⟨x, y, z⟩ h1 h2
  obtain ⟨⟨v, w⟩, hv, e⟩ | h2 := mem_closedLine.1 h2
  · obtain rfl : v = u := hv.1
    have h3 := (hq.mem _ (hs hv)).1.2
    have h4 := (hq.mem _ (hs hv)).2.2.1
    have h5 := hq.snd_snd_eq (hs hv)
    rw [e] at h3 h4 h5
    simp only at h3 h4 h5
    obtain ⟨-, ⟨h6, h1 | h1⟩ | ⟨h6, h1 | h1⟩⟩ | h1 := h1
    · obtain rfl := h5.1 (by linarith [h6.2, h4.1])
      rw [hq.apply_zero] at e
      exact (hlt _ (Or.inl h1)).ne (congrArg Prod.fst e).symm
    · linarith [hN x h1]
    · obtain rfl := h5.2 (by linarith [h6.1, h4.2])
      rw [hq.apply_one] at e
      exact (hlt _ (Or.inr h1)).ne (congrArg Prod.fst e).symm
    · linarith [hN x h1]
    · exact h.disjoint.notMem_of_mem_left (mem_image_stripPart.1 h1) ⟨_, hs hv, e⟩
  -- the other parts lie between the ends
  have hx : u / 2 ≤ x ∧ x ≤ 1 - u / 2 := by
    obtain ⟨rfl, -⟩ | h2 | h2 := h2
    · exact ⟨by linarith [hu'.2], le_rfl⟩
    · exact (fst_mem_Icc_of_mem_bentLine hu2 h2).1
    · exact (fst_mem_Icc_of_mem_bentLine hu2 h2).1
  obtain ⟨-, ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩⟩ | h1 := h1
  · linarith [hlt _ (Or.inl h1)]
  · linarith [hN x h1]
  · linarith [hlt _ (Or.inr h1)]
  · linarith [hN x h1]
  rw [mem_image_stripPart, ← hK] at h1
  have h3 := mem_Icc_of_mem_undotted h1
  obtain ⟨h2, -⟩ | h2 | h2 := h2
  · linarith [(K.fst_mem_Ioo h1).2, hu'.2]
  · have h4 := snd_snd_nonneg_of_mem_bentLine hu2 h2
    rw [show 4 * z - 2 = 1 from le_antisymm h3.2 (by linarith), mem_undotted_one_iff] at h1
    linarith [hlt _ (Or.inr (by simpa using h1.1))]
  · have h4 := snd_snd_nonneg_of_mem_bentLine hu2 h2
    rw [show 4 * z - 2 = 0 from le_antisymm (by linarith) h3.1, mem_undotted_zero_iff] at h1
    linarith [hlt _ (Or.inl (by simpa using h1.1))]

/-- Vertical strands on the right of a strip complete the closed lines. -/
theorem image_returnPart_union {U N P : Finset ℝ} {V : Set (ℝ × ℝ × ℝ)}
    (hq : IsFlatStrip q (3 / 8) η) (hU : ∀ u ∈ U, |u - 3 / 8| < η)
    (hV : V = {p | p.1 ∈ P ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1})
    (hP : ∀ x, x ∈ P ↔ 1 - x ∈ U ∨ (x + 1) / 2 ∈ N) :
    returnPart '' V ∪ ⋃ u ∈ U, closedLine q u \
        {p | p.1 = 1 - u / 2 ∧ p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)} =
      {p | p.1 ∈ N ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4)} ∪ ⋃ u ∈ U, closedLine q u := by
  have key : ∀ x y z, (x, y, z) ∈ returnPart '' V ↔
      (x ∈ N ∨ ∃ u ∈ U, x = 1 - u / 2) ∧ y = 0 ∧ z ∈ Icc (1 / 2 : ℝ) (3 / 4) := fun x y z => by
    rw [mem_image_returnPart, hV]
    refine and_congr ?_ (and_congr_right fun _ => and_congr ⟨fun h => ?_, fun h => ?_⟩
      ⟨fun h => ?_, fun h => ?_⟩)
    · simp only [hP, show (2 * x - 1 + 1) / 2 = x by ring]
      rw [or_comm]
      refine or_congr_right ⟨fun h => ⟨_, h, by ring⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩
      rwa [show 1 - (2 * (1 - u / 2) - 1) = u by ring]
    all_goals simp only at h ⊢; linarith
  refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
  · rintro ⟨x, y, z⟩ h
    obtain ⟨h | ⟨u, hu, rfl⟩, h'⟩ := (key x y z).1 h
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (mem_biUnion hu (mem_closedLine.2 (Or.inr (Or.inl ⟨rfl, h'⟩))))
  · exact (iUnion₂_mono fun u hu => sdiff_subset).trans subset_union_right
  · rintro ⟨x, y, z⟩ ⟨h, h'⟩
    exact Or.inl ((key x y z).2 ⟨Or.inl h, h'⟩)
  · refine iUnion₂_subset fun u hu => ?_
    rintro ⟨x, y, z⟩ h
    by_cases h' : x = 1 - u / 2 ∧ z ∈ Ioo (1 / 2 : ℝ) (3 / 4)
    · refine Or.inl ((key x y z).2 ⟨Or.inr ⟨u, hu, h'.1⟩, ?_, Ioo_subset_Icc_self h'.2⟩)
      obtain ⟨hu', hs⟩ := mem_Ioo_of_abs_lt hq (hU u hu)
      obtain ⟨p, hp, e⟩ | h | h | h := mem_closedLine.1 h
      · have := (hq.mem p (hs hp)).1.2
        rw [e] at this
        simp only at this
        linarith [hu'.2, h'.1]
      · exact h.2.1
      all_goals exact (fst_mem_Icc_of_mem_bentLine (by linarith [hu'.2]) h).2
    · exact Or.inr (mem_biUnion hu ⟨h, h'⟩)

end Kirby.CubeTangle

end
