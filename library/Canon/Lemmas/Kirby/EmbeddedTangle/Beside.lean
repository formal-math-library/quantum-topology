/-
Kirby tangles in the cube can be put side by side.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Pieces
import Canon.Lemmas.Kirby.EmbeddedTangle.Stack

/-!
# Kirby tangles side by side

Any two Kirby tangles in the cube can be put into the halves of the cube.  A horizontal shear then
moves the ends to any places.

## Main definitions

* `Kirby.CubeTangle.xShear`: the image of a Kirby tangle under a horizontal shear.

## Main results

* `Kirby.CubeTangle.exists_isHalves`: two Kirby tangles in the halves of the cube.
* `Kirby.CubeTangle.exists_xShear_ends`: the ends can be moved to any places.
* `Kirby.CubeTangle.exists_isBeside`: two Kirby tangles side by side, with any ends.
-/

open Function Metric Set StatementNotions StatementNotions.KirbyDrawing TangleB
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y X₁ Y₁ X₂ Y₂ X₃ Y₃ : Finset ℝ}

/-- **Kirby tangles in the halves of the cube**, and their diagrams. -/
theorem exists_isHalves_and_draws (K : CubeTangle X₁ Y₁) (K' : CubeTangle X₂ Y₂)
    (hX : ∀ x, x ∈ X ↔ 2 * x ∈ X₁ ∨ 2 * x - 1 ∈ X₂)
    (hY : ∀ x, x ∈ Y ↔ 2 * x ∈ Y₁ ∨ 2 * x - 1 ∈ Y₂) :
    ∃ K'' : CubeTangle X Y, K.IsHalves K' K'' ∧
      K''.toKirbyTangle.botWord = K.toKirbyTangle.botWord ++ K'.toKirbyTangle.botWord ∧
      K''.toKirbyTangle.topWord = K.toKirbyTangle.topWord ++ K'.toKirbyTangle.topWord ∧
      ∀ {p q r s : ℕ} {D : KirbyDiagram p q} {E : KirbyDiagram r s}, Draws D K.toKirbyTangle →
        Draws E K'.toKirbyTangle → Draws (D.tensor E) K''.toKirbyTangle := by
  let L := K.toKirbyTangle
  let L' := K'.toKirbyTangle
  have hh : L.height = L'.height := K.height_eq.trans K'.height_eq.symm
  have hw : L.width = 1 := K.width_eq
  have hP := FramedTangleB.isTensor_tensor L.toFramedTangleB L'.toFramedTangleB hh
  have hf := FramedTangleB.isIncrDiffeo_const_mul (show (0 : ℝ) < 1 / 2 by norm_num)
  have hf0 : (1 / 2 : ℝ) * 0 = 0 := mul_zero _
  let U := KirbyTangle.juxtapose hP
  let V := U.rescale hf isIncrDiffeo_id hf0 rfl
  have hUV : U.IsRescaling V := U.isRescaling_rescale hf isIncrDiffeo_id hf0 rfl
  have hR : U.toTangleB.IsRescaling V.toTangleB := hUV.imp fun _ => Exists.imp fun _ => And.left
  have hVw : V.width = 1 := by
    change 1 / 2 * (L.width + L'.width) = 1
    rw [hw, K'.width_eq]
    norm_num
  -- the points and the disks
  have e₁ : (fun q : ℝ × ℝ × ℝ => (1 / 2 * q.1, q.2.1, q.2.2)) = fun q => (q.1 / 2, q.2) := by
    ext1 q
    rw [one_div_mul_eq_div]
  have e₂ : (fun q : ℝ × ℝ × ℝ => (q.1 / 2, q.2)) ∘ (fun q => q + (1, 0, 0)) =
      fun q => ((q.1 + 1) / 2, q.2) := by
    ext1 q
    simp
  have hV : V.carrier = (fun q => (q.1 / 2, q.2)) '' K.undotted ∪
      (fun q => ((q.1 + 1) / 2, q.2)) '' K'.undotted := by
    have hU : U.carrier = _ := hP.1.carrier_eq
    have e : V.carrier = _ := U.toTangleB.image_carrier_rescale hf isIncrDiffeo_id hf0 rfl
    rw [e, hU, e₁, image_union, ← image_comp, hw, e₂]
    rfl
  have hd : (range fun i => V.disk i '' closedBall 0 1) =
      ((fun q => (q.1 / 2, q.2)) '' ·) '' K.disks ∪
        ((fun q => ((q.1 + 1) / 2, q.2)) '' ·) '' K'.disks := by
    rw [U.range_image_disk_rescale, KirbyTangle.range_image_disk_juxtapose, hw, e₁, image_union,
      image_image]
    simp only [← image_comp, e₂]
    rfl
  have hz : ∀ x z, (x, 0, z) ∈ V.carrier ↔
      (2 * x, 0, z) ∈ K.undotted ∨ (2 * x - 1, 0, z) ∈ K'.undotted := by
    intro x z
    rw [hV]
    refine or_congr ⟨?_, fun h => ⟨_, h, by simp⟩⟩ ⟨?_, fun h => ⟨_, h, by simp⟩⟩
    · rintro ⟨q, hq, e⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      rwa [← h2, show 2 * x = q.1 by linarith]
    · rintro ⟨q, hq, e⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      rwa [← h2, show 2 * x - 1 = q.1 by linarith]
  refine ⟨⟨V, hVw, K.height_eq, Finset.ext fun x => ?_, Finset.ext fun x => ?_,
    (tensor_hasVerticalEnds hh K.hasVerticalEnds K'.hasVerticalEnds).rescale hf isIncrDiffeo_id hf0
      rfl⟩, ⟨hV, hd⟩, hR.botWord_eq.symm.trans hP.1.botWord_eq,
    hR.topWord_eq.symm.trans hP.1.topWord_eq, fun {p q r s D E} hD hE => ?_⟩
  · rw [V.mem_source_iff, hz, hX, K.mem_source_iff, K'.mem_source_iff]
  · rw [V.mem_target_iff, hz, hY, K.mem_target_iff, K'.mem_target_iff,
      show V.height = 1 from K.height_eq]
  · have h : Draws (D.tensor E) U := hD.tensor hE hP.1 (KirbyTangle.range_disk_juxtapose hP)
      (hasRegularProjection_of_isTensor (hasRegularProjection_of_draws hD)
        (hasRegularProjection_of_draws hE) hP.1 (KirbyTangle.range_disk_juxtapose hP))
    exact h.planarIsotopy
      (isPlanarIsotopic_of_isReparam (hasRegularProjection_of_draws h) hUV (.refl _) rfl)

/-- **Kirby tangles in the cube can be put side by side**, in the halves of the cube. -/
theorem exists_isHalves (K : CubeTangle X₁ Y₁) (K' : CubeTangle X₂ Y₂)
    (hX : ∀ x, x ∈ X ↔ 2 * x ∈ X₁ ∨ 2 * x - 1 ∈ X₂)
    (hY : ∀ x, x ∈ Y ↔ 2 * x ∈ Y₁ ∨ 2 * x - 1 ∈ Y₂) :
    ∃ K'' : CubeTangle X Y, K.IsHalves K' K'' :=
  (exists_isHalves_and_draws K K' hX hY).imp fun _ => And.left

/-- An increasing diffeomorphism of the interval carries a finite set to any other one with as many
elements. -/
theorem exists_isIncrDiffeo_image {A B : Finset ℝ} (hA : ∀ x ∈ A, x ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ x ∈ B, x ∈ Ioo (0 : ℝ) 1) (h : A.card = B.card) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ f 0 = 0 ∧ f 1 = 1 ∧ A.image f = B := by
  have hl : ∀ {C : Finset ℝ}, (∀ x ∈ C, x ∈ Ioo (0 : ℝ) 1) →
      ((0 : ℝ) :: (C.sort ++ [1])).Pairwise (· < ·) := fun {C} hC => by
    simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_singleton,
      Finset.mem_sort]
    refine ⟨?_, C.sortedLT_sort.pairwise, by simp, ?_⟩
    · rintro _ (hx | rfl)
      exacts [(hC _ hx).1, one_pos]
    · rintro x hx _ rfl
      exact (hC x hx).2
  obtain ⟨f, h1, h2, h3⟩ := exists_isIncrDiffeo_map_eq (A.sort ++ [1]) (B.sort ++ [1]) 0
    (by simp [h]) (hl hA) (hl hB)
  rw [List.map_append] at h3
  obtain ⟨h3, h4⟩ := List.append_inj h3 (by simp [h])
  refine ⟨f, h1, h2 0 le_rfl, by simpa using h4, Finset.ext fun x => ?_⟩
  rw [← Finset.mem_sort (s := B) (· ≤ ·), ← h3]
  simp

/-- The image of a Kirby tangle in the cube under a horizontal shear which does not depend on the
height near the bottom and near the top. -/
def xShear (K : CubeTangle X Y) {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ 1)
    (hc : ∃ δ > 0, (∀ x z, z ≤ δ → χ (x, z) = χ (x, 0)) ∧ ∀ x z, 1 - δ ≤ z → χ (x, z) = χ (x, 1)) :
    CubeTangle (X.image fun x => χ (x, 0)) (Y.image fun x => χ (x, 1)) :=
  have hχ' : IsXShear χ K.toKirbyTangle.width := K.width_eq.symm ▸ hχ
  have hz : ∀ x z, (x, 0, z) ∈ (K.toKirbyTangle.xShear hχ').carrier ↔
      ∃ x', (x', 0, z) ∈ K.undotted ∧ χ (x', z) = x := by
    intro x z
    rw [K.toKirbyTangle.carrier_xShear hχ']
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      exact ⟨q.1, by rwa [← h2], by rwa [← show q.2.2 = z from congrArg Prod.snd h2]⟩
    · rintro ⟨x', h, rfl⟩
      exact ⟨_, h, rfl⟩
  { toKirbyTangle := K.toKirbyTangle.xShear hχ'
    width_eq := K.width_eq
    height_eq := K.height_eq
    source_eq := Finset.ext fun x => by
      rw [KirbyTangle.mem_source_iff, hz, Finset.mem_image]
      exact exists_congr fun x' => and_congr_left' (K.mem_source_iff x').symm
    target_eq := Finset.ext fun x => by
      rw [KirbyTangle.mem_target_iff, hz, Finset.mem_image,
        show (K.toKirbyTangle.xShear hχ').height = 1 from K.height_eq]
      exact exists_congr fun x' => and_congr_left' (K.mem_target_iff x').symm
    hasVerticalEnds := by
      obtain ⟨δ, hδ, hlo, hhi⟩ := hc
      exact HasVerticalEnds.xShear K.hasVerticalEnds hχ' hδ hlo (K.height_eq.symm ▸ hhi) }

section Shear

variable (K : CubeTangle X Y) {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ 1)
  (hc : ∃ δ > 0, (∀ x z, z ≤ δ → χ (x, z) = χ (x, 0)) ∧ ∀ x z, 1 - δ ≤ z → χ (x, z) = χ (x, 1))

theorem undotted_xShear : (K.xShear hχ hc).undotted = xShearMap χ '' K.undotted :=
  K.toKirbyTangle.carrier_xShear (K.width_eq.symm ▸ hχ)

theorem disks_xShear : (K.xShear hχ hc).disks = (xShearMap χ '' ·) '' K.disks := by
  refine Eq.trans ?_ (range_comp _ _)
  exact congrArg range (funext fun i => (image_image (xShearMap χ) _ _).symm)

/-- **The diagram of a sheared Kirby tangle.** -/
theorem draws_xShear {p q : ℕ} {D : KirbyDiagram p q} (h : Draws D K.toKirbyTangle) :
    Draws D (K.xShear hχ hc).toKirbyTangle :=
  h.planarIsotopy
    (KirbyTangle.isPlanarIsotopic_xShear (hasRegularProjection_of_draws h) (K.width_eq.symm ▸ hχ))

end Shear

/-- A horizontal shear which does not depend on the height near the bottom and near the top carries
a Kirby tangle in the cube to a Kirby tangle in the cube. -/
theorem exists_xShear (K : CubeTangle X₁ Y₁) {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ 1) {δ : ℝ}
    (hδ : 0 < δ) (hlo : ∀ x z, z ≤ δ → χ (x, z) = χ (x, 0))
    (hhi : ∀ x z, 1 - δ ≤ z → χ (x, z) = χ (x, 1))
    (hX : X₁.image (fun x => χ (x, 0)) = X) (hY : Y₁.image (fun x => χ (x, 1)) = Y) :
    ∃ K' : CubeTangle X Y, K'.undotted = xShearMap χ '' K.undotted ∧
      K'.disks = (xShearMap χ '' ·) '' K.disks := by
  subst hX hY
  exact ⟨K.xShear hχ ⟨δ, hδ, hlo, hhi⟩, K.undotted_xShear hχ _, K.disks_xShear hχ _⟩

theorem fst_mem_Ioo (K : CubeTangle X Y) {q : ℝ × ℝ × ℝ} (hq : q ∈ K.undotted) :
    q.1 ∈ Ioo (0 : ℝ) 1 := by
  rw [undotted, ← image_fst_orientedCarrier] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  exact K.width_eq ▸ K.toKirbyTangle.fst_mem_Ioo_of_mem_orientedCarrier hq'

/-- The points of `A` in the left half of the interval and those of `B` in its right half. -/
def endHalves (A B : Finset ℝ) : Finset ℝ :=
  A.image (· / 2) ∪ B.image fun x => (x + 1) / 2

section Halves

variable {A B : Finset ℝ} {x : ℝ}

theorem mem_endHalves : x ∈ endHalves A B ↔ 2 * x ∈ A ∨ 2 * x - 1 ∈ B := by
  simp only [endHalves, Finset.mem_union, Finset.mem_image]
  refine or_congr ⟨?_, fun h => ⟨_, h, by ring⟩⟩ ⟨?_, fun h => ⟨_, h, by ring⟩⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [mul_div_cancel₀ _ two_ne_zero]
  · rintro ⟨y, hy, rfl⟩
    rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

theorem mem_Ioo_of_mem_endHalves (hA : ∀ x ∈ A, x ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ x ∈ B, x ∈ Ioo (0 : ℝ) 1) (hx : x ∈ endHalves A B) : x ∈ Ioo (0 : ℝ) 1 := by
  obtain hx | hx := mem_endHalves.1 hx
  · have := hA _ hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := hB _ hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem card_endHalves (hA : ∀ x ∈ A, x ∈ Ioo (0 : ℝ) 1) (hB : ∀ x ∈ B, x ∈ Ioo (0 : ℝ) 1) :
    (endHalves A B).card = A.card + B.card := by
  have hd : Disjoint (A.image (· / 2)) (B.image fun x => (x + 1) / 2) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨x, hx, rfl⟩ y hy e
    linarith [(hA x hx).2, (hB y hy).1]
  rw [endHalves, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ fun x y e => by simpa using e,
    Finset.card_image_of_injective _ fun x y e => by simpa using e]

/-- The ends of Kirby tangles side by side. -/
theorem IsHalves.eq_endHalves {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂} {K : CubeTangle X Y}
    (h : K₁.IsHalves K₂ K) : X = endHalves X₁ X₂ ∧ Y = endHalves Y₁ Y₂ := by
  constructor <;> ext x <;> rw [mem_endHalves]
  · rw [K.mem_source_iff, h.mem_undotted_iff, ← mem_source_iff, ← mem_source_iff]
  · rw [K.mem_target_iff, h.mem_undotted_iff, ← mem_target_iff, ← mem_target_iff]

end Halves

/-- Some horizontal shear moves the ends to any places, and it does not depend on the height near
the bottom and near the top. -/
theorem exists_isXShear_ends (hX₁ : ∀ x ∈ X₁, x ∈ Ioo (0 : ℝ) 1) (hX : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1)
    (hY₁ : ∀ x ∈ Y₁, x ∈ Ioo (0 : ℝ) 1) (hY : ∀ x ∈ Y, x ∈ Ioo (0 : ℝ) 1)
    (hX' : X₁.card = X.card) (hY' : Y₁.card = Y.card) : ∃ χ : ℝ × ℝ → ℝ, IsXShear χ 1 ∧
      (∃ δ > 0, (∀ x z, z ≤ δ → χ (x, z) = χ (x, 0)) ∧ ∀ x z, 1 - δ ≤ z → χ (x, z) = χ (x, 1)) ∧
        X₁.image (fun x => χ (x, 0)) = X ∧ Y₁.image (fun x => χ (x, 1)) = Y := by
  obtain ⟨f, hf, hf0, hf1, hfX⟩ := exists_isIncrDiffeo_image hX₁ hX hX'
  obtain ⟨g, hg, hg0, hg1, hgY⟩ := exists_isIncrDiffeo_image hY₁ hY hY'
  have hlo : ∀ x, ∀ z ≤ 1 / 3,
      (1 - Curve.smoothStep z) * f x + Curve.smoothStep z * g x = f x := fun x z hz => by
    rw [Curve.smoothStep_of_le hz]
    ring
  have hhi : ∀ x z, 2 / 3 ≤ z →
      (1 - Curve.smoothStep z) * f x + Curve.smoothStep z * g x = g x := fun x z hz => by
    rw [Curve.smoothStep_of_ge hz]
    ring
  exact ⟨_, isXShear_lerp hf hg hf0 hf1 hg0 hg1 Curve.smoothStep_contDiff
      fun z => ⟨Curve.smoothStep_nonneg z, Curve.smoothStep_le_one z⟩,
    ⟨1 / 3, by norm_num, fun x z hz => (hlo x z hz).trans (hlo x 0 (by norm_num)).symm,
      fun x z hz => (hhi x z (by linarith)).trans (hhi x 1 (by norm_num)).symm⟩,
    (Finset.image_congr fun x _ => hlo x 0 (by norm_num)).trans hfX,
    (Finset.image_congr fun x _ => hhi x 1 (by norm_num)).trans hgY⟩

/-- A horizontal shear moves the ends of a Kirby tangle to any places. -/
theorem exists_xShear_ends (K : CubeTangle X₁ Y₁) (hX : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1)
    (hY : ∀ x ∈ Y, x ∈ Ioo (0 : ℝ) 1) (hX' : X₁.card = X.card) (hY' : Y₁.card = Y.card) :
    ∃ (K' : CubeTangle X Y) (χ : ℝ × ℝ → ℝ), (IsXShear χ 1 ∧
      (∀ x, ∀ z ≤ 0, χ (x, z) = χ (x, 0)) ∧ ∀ x z, 1 ≤ z → χ (x, z) = χ (x, 1)) ∧
        K'.undotted = xShearMap χ '' K.undotted ∧ K'.disks = (xShearMap χ '' ·) '' K.disks := by
  obtain ⟨χ, hχ, ⟨δ, hδ, hlo, hhi⟩, rfl, rfl⟩ := exists_isXShear_ends
    (fun x hx => K.fst_mem_Ioo ((K.mem_source_iff x).1 hx)) hX
    (fun x hx => K.fst_mem_Ioo ((K.mem_target_iff x).1 hx)) hY hX' hY'
  exact ⟨K.xShear hχ ⟨δ, hδ, hlo, hhi⟩, χ, ⟨hχ, fun x z hz => hlo x z (hz.trans hδ.le),
    fun x z hz => hhi x z (by linarith)⟩, K.undotted_xShear hχ _, K.disks_xShear hχ _⟩

/-- Kirby tangles in the halves of the cube still stand side by side after a horizontal shear. -/
theorem IsHalves.isBeside {K : CubeTangle X₁ Y₁} {K' : CubeTangle X₂ Y₂} {H : CubeTangle X₃ Y₃}
    {L : CubeTangle X Y} (h : K.IsHalves K' H) {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ 1)
    (hu : L.undotted = xShearMap χ '' H.undotted) (hd : L.disks = (xShearMap χ '' ·) '' H.disks) :
    K.IsBeside K' L := by
  refine ⟨fun z x => χ (x / 2, z), ?_, fun z _ => ⟨?_, ?_, fun x _ => ?_⟩, ?_, ?_⟩
  · exact hχ.contDiff.comp ((contDiff_snd.div_const 2).prodMk contDiff_fst)
  · exact (congrArg (fun x => χ (x, z)) (zero_div 2)).trans (hχ.apply_zero z)
  · exact (congrArg (fun x => χ (x, z)) (div_self two_ne_zero)).trans (hχ.apply_width z)
  · have h := ((hχ.isIncrDiffeo z).1.differentiable (by simp) (x / 2)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const 2)
    exact h.deriv.symm ▸ mul_pos ((hχ.isIncrDiffeo z).deriv_pos _) (by norm_num)
  · rw [hu, h.1, image_union, image_image, image_image]
    rfl
  · rw [hd, h.2, image_union, image_image, image_image]
    simp only [image_image]
    rfl

/-- **Kirby tangles in the cube can be put side by side**, with any ends. -/
theorem exists_isBeside (K : CubeTangle X₁ Y₁) (K' : CubeTangle X₂ Y₂)
    (hX : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1) (hY : ∀ x ∈ Y, x ∈ Ioo (0 : ℝ) 1)
    (hX' : X₁.card + X₂.card = X.card) (hY' : Y₁.card + Y₂.card = Y.card) :
    ∃ K'' : CubeTangle X Y, K.IsBeside K' K'' := by
  obtain ⟨H, h⟩ := exists_isHalves K K' (fun _ => mem_endHalves) fun _ => mem_endHalves
  obtain ⟨L, χ, ⟨hχ, -⟩, hu, hd⟩ := H.exists_xShear_ends hX hY
    ((card_endHalves (fun x hx => K.fst_mem_Ioo ((K.mem_source_iff x).1 hx))
      fun x hx => K'.fst_mem_Ioo ((K'.mem_source_iff x).1 hx)).trans hX')
    ((card_endHalves (fun x hx => K.fst_mem_Ioo ((K.mem_target_iff x).1 hx))
      fun x hx => K'.fst_mem_Ioo ((K'.mem_target_iff x).1 hx)).trans hY')
  exact ⟨L, IsHalves.isBeside h hχ hu hd⟩

end Kirby.CubeTangle

end
