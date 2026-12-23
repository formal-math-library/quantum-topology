/-
Horizontal juxtaposition of Kirby tangles is associative and has units, up to strands.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BesideUnique
import Canon.Lemmas.Kirby.EmbeddedTangle.Classes
import Canon.Lemmas.Kirby.EmbeddedTangle.Respacing

/-!
# The laws of horizontal juxtaposition

Changes of the first coordinate show that horizontal juxtaposition of classes of Kirby tangles is
associative and has the empty Kirby tangle as unit, up to strands that join the ends.

## Main results

* `Kirby.Ends.besideHom_assoc`: associativity.
* `Kirby.Ends.besideHom_id_left`, `Kirby.Ends.besideHom_id_right`: units.
* `Kirby.Ends.classOf_eq_of_isBeside`: Kirby tangles side by side, with any ends.
-/

open CategoryTheory Function Metric Set TangleB FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby

namespace CubeTangle

variable {X Y X₁ Y₁ X₂ Y₂ : Finset ℝ}

/-- A Kirby tangle in the cube keeps a distance from the sides. -/
theorem exists_forall_fst_mem_Ioo (K : CubeTangle X Y) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ p ∈ K.support, p.1 ∈ Ioo s (1 - s) := by
  obtain ⟨δ, hδ, h⟩ := (K.isCompact_support.image continuous_fst).exists_thickening_subset_open
    isOpen_Ioo (image_subset_iff.2 fun _ => fst_mem_Ioo_of_mem_support)
  have key : ∀ p ∈ K.support, ∀ t, |t| < δ → p.1 + t ∈ Ioo (0 : ℝ) 1 := fun p hp t ht =>
    h (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hp, by simpa [Real.dist_eq] using ht⟩)
  obtain ⟨s, h₁, h₂⟩ := exists_between (lt_min hδ one_pos)
  have h₂ := lt_min_iff.1 h₂
  have hs : |s| < δ := (abs_of_pos h₁).trans_lt h₂.1
  refine ⟨s, ⟨h₁, h₂.2⟩, fun p hp => ⟨?_, ?_⟩⟩
  · linarith [(key p hp (-s) ((abs_neg s).trans_lt hs)).1]
  · linarith [(key p hp s hs).2]

theorem IsHalves.support_eq {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂} {K : CubeTangle X Y}
    (h : K₁.IsHalves K₂ K) : K.support = (fun q => (q.1 / 2, q.2)) '' K₁.support ∪
      (fun q => ((q.1 + 1) / 2, q.2)) '' K₂.support := by
  simp only [support, h.1, h.2, sUnion_union, image_union, image_sUnion]
  exact union_union_union_comm _ _ _ _

end CubeTangle

namespace Ends

open CubeTangle

variable {X Y X' Y' X₁ Y₁ X₂ Y₂ X₃ Y₃ : Ends}

/-- The class of a Kirby tangle which, above strands that join the ends, is isotopic to another one
below such strands. -/
theorem classOf_eq_of_strands {K : CubeTangle X.points Y.points}
    {K' : CubeTangle X'.points Y'.points} (hX : X'.points.card = X.points.card)
    (hY : Y.points.card = Y'.points.card)
    (h : ∀ {S : CubeTangle X.points X'.points}, S.IsPlain (𝟙 (bundle X.points.card)) →
      ∀ {S' : CubeTangle Y.points Y'.points}, S'.IsPlain (𝟙 (bundle Y.points.card)) →
        ∀ {L L' : CubeTangle X.points Y'.points}, S.IsStack K' L → K.IsStack S' L' →
          L.IsIsotopic L') : classOf K' = spacer hX ≫ classOf K ≫ spacer hY := by
  obtain ⟨S, hS, e⟩ := exists_classOf_eq_spacer hX.symm
  obtain ⟨S', hS', e'⟩ := exists_classOf_eq_spacer hY
  obtain ⟨L, hL⟩ := exists_isStack S K'
  obtain ⟨L', hL'⟩ := exists_isStack K S'
  rw [← e', ← classOf_eq_comp hL', ← classOf_eq_iff.2 (h hS hS' hL hL').twoEquivalent,
    classOf_eq_comp hL, e, spacer_comp_spacer_assoc, spacer_self, Category.id_comp]

/-- A change of the first coordinate amounts to strands that join the ends. -/
theorem classOf_eq_of_respacing {K : CubeTangle X.points Y.points}
    {K' : CubeTangle X'.points Y'.points} {B : Finset ℝ} {ρ : ℝ → ℝ} (hρ : IsPiecewiseDiffeo B ρ)
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 1) (hB : ∀ b ∈ B, ∀ p ∈ K.support, p.1 ≠ b)
    (hu : K'.undotted = (fun q => (ρ q.1, q.2)) '' K.undotted)
    (hd : K'.disks = ((fun q => (ρ q.1, q.2)) '' ·) '' K.disks)
    (hX : X'.points.card = X.points.card) (hY : Y.points.card = Y'.points.card) :
    classOf K' = spacer hX ≫ classOf K ≫ spacer hY :=
  classOf_eq_of_strands hX hY (isIsotopic_of_respacing hρ h0 h1 hB hu hd)

/-- **Kirby tangles side by side**, with any ends, up to 2-equivalence. -/
theorem classOf_eq_of_isBeside {K₁ : CubeTangle X₁.points Y₁.points}
    {K₂ : CubeTangle X₂.points Y₂.points} {K : CubeTangle X.points Y.points}
    (h : K₁.IsBeside K₂ K) (hX : X.points.card = (X₁.beside X₂).points.card)
    (hY : (Y₁.beside Y₂).points.card = Y.points.card) :
    classOf K = spacer hX ≫ besideHom (classOf K₁) (classOf K₂) ≫ spacer hY := by
  obtain ⟨H, hH⟩ := exists_isHalves_beside K₁ K₂
  obtain ⟨K', χ, ⟨hχ, hlo, hhi⟩, hu, hd⟩ := H.exists_xShear_ends X.mem_Ioo Y.mem_Ioo hX.symm hY
  rw [classOf_eq_iff.2 (h.isIsotopic (hH.isBeside hχ hu hd)).twoEquivalent,
    ← classOf_eq_besideHom hH]
  exact classOf_eq_of_strands hX hY (isIsotopic_of_xShear_ends hχ hlo hhi hu hd)

/-- **Horizontal juxtaposition is associative.** -/
theorem besideHom_assoc (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    besideHom f₁ (besideHom f₂ f₃) = spacer (by simp only [card_beside, add_assoc]) ≫
      besideHom (besideHom f₁ f₂) f₃ ≫ spacer (by simp only [card_beside, add_assoc]) := by
  obtain ⟨K₁, rfl⟩ := exists_classOf_eq f₁
  obtain ⟨K₂, rfl⟩ := exists_classOf_eq f₂
  obtain ⟨K₃, rfl⟩ := exists_classOf_eq f₃
  obtain ⟨K₁₂, h₁₂⟩ := exists_isHalves_beside K₁ K₂
  obtain ⟨K₂₃, h₂₃⟩ := exists_isHalves_beside K₂ K₃
  obtain ⟨K, h⟩ := exists_isHalves_beside K₁₂ K₃
  obtain ⟨K', h'⟩ := exists_isHalves_beside K₁ K₂₃
  rw [← classOf_eq_besideHom h₁₂, ← classOf_eq_besideHom h₂₃, ← classOf_eq_besideHom h,
    ← classOf_eq_besideHom h']
  obtain ⟨φ, hφ, h₁, h₂, h₃⟩ := IsPiecewiseDiffeo.exists_regroup
  have e₁ : ∀ x ∈ Ioo (0 : ℝ) 1, φ (x / 2 / 2) = x / 2 := fun x hx => by
    rw [h₁ _ (by linarith [hx.2])]
    ring
  have e₂ : ∀ x ∈ Ioo (0 : ℝ) 1, φ ((x + 1) / 2 / 2) = (x / 2 + 1) / 2 := fun x hx => by
    rw [h₂ _ (by linarith [hx.1]) (by linarith [hx.2])]
    ring
  have e₃ : ∀ x ∈ Ioo (0 : ℝ) 1, φ ((x + 1) / 2) = ((x + 1) / 2 + 1) / 2 := fun x hx => by
    rw [h₃ _ (by linarith [hx.1])]
    ring
  refine classOf_eq_of_respacing hφ ?_ ?_ (fun b hb p hp => ?_) ?_ ?_ _ _
  · rw [h₁ 0 (by norm_num), mul_zero]
  · rw [h₃ 1 (by norm_num)]
    norm_num
  · rw [h.support_eq, h₁₂.support_eq, image_union, image_image, image_image] at hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩ <;>
      have hq := fst_mem_Ioo_of_mem_support hq <;> rcases hb with rfl | rfl <;>
        intro e <;> simp only at e <;> linarith [hq.1, hq.2]
  · rw [h.1, h₁₂.1, h'.1, h₂₃.1]
    simp only [image_union, image_image, union_assoc]
    refine congrArg₂ (· ∪ ·) ?_ (congrArg₂ (· ∪ ·) ?_ ?_) <;>
      refine image_congr fun p hp => ?_
    · rw [e₁ _ (fst_mem_Ioo_of_mem_support (Or.inl hp))]
    · rw [e₂ _ (fst_mem_Ioo_of_mem_support (Or.inl hp))]
    · rw [e₃ _ (fst_mem_Ioo_of_mem_support (Or.inl hp))]
  · rw [h.2, h₁₂.2, h'.2, h₂₃.2]
    simp only [image_union, image_image, union_assoc]
    refine congrArg₂ (· ∪ ·) ?_ (congrArg₂ (· ∪ ·) ?_ ?_) <;>
      refine image_congr fun Δ hΔ => image_congr fun p hp => ?_
    · rw [e₁ _ (fst_mem_Ioo_of_mem_support (Or.inr ⟨Δ, hΔ, hp⟩))]
    · rw [e₂ _ (fst_mem_Ioo_of_mem_support (Or.inr ⟨Δ, hΔ, hp⟩))]
    · rw [e₃ _ (fst_mem_Ioo_of_mem_support (Or.inr ⟨Δ, hΔ, hp⟩))]

/-- **The empty Kirby tangle on the left** may be left out. -/
theorem besideHom_id_left {E : Ends} (hE : E.points = ∅) (f : X ⟶ Y) :
    besideHom (𝟙 E) f = spacer (by rw [card_beside, hE, Finset.card_empty, zero_add]) ≫ f ≫
      spacer (by rw [card_beside, hE, Finset.card_empty, zero_add]) := by
  obtain ⟨K, rfl⟩ := exists_classOf_eq f
  obtain ⟨S, hS, hd, e⟩ := exists_classOf_eq_id E
  obtain ⟨K', h⟩ := exists_isHalves_beside S K
  rw [← e, ← classOf_eq_besideHom h]
  obtain ⟨s, hs, hK⟩ := K.exists_forall_fst_mem_Ioo
  obtain ⟨φ, hφ, h0, h1, -, hr⟩ := IsPiecewiseDiffeo.exists_bend hs (t := (s + 1) / 2)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hφ' : ∀ x, s ≤ x → φ x = (x + 1) / 2 := fun x hx => by
    have h3 : 1 - s ≠ 0 := by linarith [hs.2]
    rw [hr x hx]
    field_simp
    ring
  refine classOf_eq_of_respacing hφ h0 h1 (fun b hb p hp => ?_) ?_ ?_ _ _
  · rw [Finset.mem_singleton.1 hb]
    exact (hK p hp).1.ne'
  · rw [h.1, hS, hE]
    simp only [Finset.notMem_empty, false_and, ofPred_false, image_empty, empty_union]
    exact image_congr fun p hp => by rw [hφ' _ (hK p (Or.inl hp)).1.le]
  · rw [h.2, hd, image_empty, empty_union]
    exact image_congr fun Δ hΔ => image_congr fun p hp => by
      rw [hφ' _ (hK p (Or.inr ⟨Δ, hΔ, hp⟩)).1.le]

/-- **The empty Kirby tangle on the right** may be left out. -/
theorem besideHom_id_right {E : Ends} (hE : E.points = ∅) (f : X ⟶ Y) :
    besideHom f (𝟙 E) = spacer (by rw [card_beside, hE, Finset.card_empty, add_zero]) ≫ f ≫
      spacer (by rw [card_beside, hE, Finset.card_empty, add_zero]) := by
  obtain ⟨K, rfl⟩ := exists_classOf_eq f
  obtain ⟨S, hS, hd, e⟩ := exists_classOf_eq_id E
  obtain ⟨K', h⟩ := exists_isHalves_beside K S
  rw [← e, ← classOf_eq_besideHom h]
  obtain ⟨s, hs, hK⟩ := K.exists_forall_fst_mem_Ioo
  obtain ⟨φ, hφ, h0, h1, hl, -⟩ := IsPiecewiseDiffeo.exists_bend (s := 1 - s) (t := (1 - s) / 2)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hφ' : ∀ x ≤ 1 - s, φ x = x / 2 := fun x hx => by
    have h3 : 1 - s ≠ 0 := by linarith [hs.2]
    rw [hl x hx]
    field_simp
  refine classOf_eq_of_respacing hφ h0 h1 (fun b hb p hp => ?_) ?_ ?_ _ _
  · rw [Finset.mem_singleton.1 hb]
    exact (hK p hp).2.ne
  · rw [h.1, hS, hE]
    simp only [Finset.notMem_empty, false_and, ofPred_false, image_empty, union_empty]
    exact image_congr fun p hp => by rw [hφ' _ (hK p (Or.inl hp)).2.le]
  · rw [h.2, hd, image_empty, union_empty]
    exact image_congr fun Δ hΔ => image_congr fun p hp => by
      rw [hφ' _ (hK p (Or.inr ⟨Δ, hΔ, hp⟩)).2.le]

end Ends

end Kirby

end
