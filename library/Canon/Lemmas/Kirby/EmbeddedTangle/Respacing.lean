/-
Changes of the first coordinate of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Strands

/-!
# Changes of the first coordinate

A change of the first coordinate may carry the ends of a Kirby tangle to other places.  Up to
isotopy it is undone by strands below and above the Kirby tangle.

## Main results

* `Kirby.CubeTangle.isIsotopic_of_xShear_ends`, `Kirby.CubeTangle.isIsotopic_of_respacing`: the
  changed Kirby tangle above strands, and the given one below strands.
-/

open CategoryTheory Function Metric Set TangleB Curve FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted
open scoped ContDiff

/-- A piecewise smooth increasing bijection of the interval agrees on a compact set, which does not
meet the finite set `B`, with a smooth one. -/
theorem TangleB.IsPiecewiseDiffeo.exists_eqOn {B : Finset ℝ} {ρ : ℝ → ℝ}
    (hρ : IsPiecewiseDiffeo B ρ) (h0 : ρ 0 = 0) (h1 : ρ 1 = 1) {C : Set ℝ} (hC : IsCompact C)
    (hC' : C ⊆ Ioo 0 1) (hB : Disjoint C B) :
    ∃ ψ : ℝ → ℝ, IsIncrDiffeo ψ ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧ EqOn ψ ρ C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨_, isIncrDiffeo_id, rfl, rfl, eqOn_empty _ _⟩
  obtain ⟨ε, hε, hd⟩ := hB.exists_thickenings hC B.finite_toSet.isClosed
  obtain ⟨ψ, hψ, he⟩ := hρ.exists_isIncrDiffeo hε
  replace he : EqOn ψ ρ C := fun x hx => he x fun b hb => not_lt.1 fun h =>
    hd.notMem_of_mem_left (self_subset_thickening hε C hx)
      (mem_thickening_iff.2 ⟨b, hb, by rwa [Real.dist_eq]⟩)
  obtain ⟨m, hm, hm'⟩ := hC.exists_isLeast hne
  obtain ⟨M, hM, hM'⟩ := hC.exists_isGreatest hne
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min (hC' hm).1 (h0 ▸ hρ.strictMono (hC' hm).1))
  obtain ⟨q, hq', hq⟩ := exists_between (max_lt (hC' hM).2 (h1 ▸ hρ.strictMono (hC' hM).2))
  obtain ⟨hp₁, hp₂⟩ := lt_min_iff.1 hp'
  obtain ⟨hq₁, hq₂⟩ := max_lt_iff.1 hq'
  obtain ⟨ψ₁, hψ₁, hl₁, hr₁⟩ := isIncrDiffeo_id.exists_glue hψ hp₁ (he hm ▸ hp₂)
  obtain ⟨ψ₂, hψ₂, hl₂, hr₂⟩ := hψ₁.exists_glue isIncrDiffeo_id hq₁ (by
    rw [hr₁ M (hm' hM), he hM]
    exact hq₂)
  refine ⟨ψ₂, hψ₂, ?_, hr₂ 1 hq.le, fun x hx => ?_⟩
  · rw [hl₂ 0 (hC' hM).1.le, hl₁ 0 hp.le]
  · rw [hl₂ x (hM' hx), hr₁ x (hm' hx), he hx]

noncomputable section

namespace Kirby.CubeTangle

variable {X Y X' Y' : Finset ℝ} {m n : ℕ} {K : CubeTangle X Y} {K' : CubeTangle X' Y'}

/-- A Kirby tangle is isotopic to its image under a horizontal shear, which does not depend on the
height near the bottom and near the top, with suitable strands below and above. -/
theorem exists_isIsotopic_of_xShear (hm : X.card = m) (hn : Y.card = n) {χ : ℝ × ℝ → ℝ}
    (hχ : IsXShear χ 1) (hlo : ∀ x, ∀ z ≤ 0, χ (x, z) = χ (x, 0))
    (hhi : ∀ x z, 1 ≤ z → χ (x, z) = χ (x, 1)) (hu : K'.undotted = xShearMap χ '' K.undotted)
    (hd : K'.disks = (xShearMap χ '' ·) '' K.disks) :
    ∃ (S : CubeTangle X X') (S' : CubeTangle Y' Y) (L : CubeTangle X Y') (M : CubeTangle X Y),
      S.IsPlain (𝟙 (bundle m)) ∧ S'.IsPlain (𝟙 (bundle n)) ∧ S.IsStack K' L ∧ L.IsStack S' M ∧
        K.IsIsotopic M := by
  -- the ends
  have he : ∀ {Z Z' : Finset ℝ} {z : ℝ}, (∀ x, x ∈ Z ↔ (x, 0, z) ∈ K.undotted) →
      (∀ x, x ∈ Z' ↔ (x, 0, z) ∈ K'.undotted) → Z.image (fun x => χ (x, z)) = Z' := by
    intro Z Z' z h h'
    ext x
    rw [Finset.mem_image, h', hu]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (h x).1 hx, rfl⟩
    · rintro ⟨⟨x, y, z⟩, hx, e⟩
      obtain ⟨h1, rfl, rfl⟩ : χ (x, z) = _ ∧ y = 0 ∧ z = _ := by simpa [xShearMap] using e
      exact ⟨x, (h x).2 hx, h1⟩
  have hX := he K.mem_source_iff K'.mem_source_iff
  have hY := he K.mem_target_iff K'.mem_target_iff
  obtain ⟨V, hV, -⟩ := exists_isPlain_strands
    (fun x hx => K.fst_mem_Ioo ((K.mem_source_iff x).1 hx)) hm
  obtain ⟨W, hW, -⟩ := exists_isPlain_strands
    (fun x hx => K.fst_mem_Ioo ((K.mem_target_iff x).1 hx)) hn
  -- the strands
  have key : ∀ {Z Z₀ Z₁ : Finset ℝ} {A : Undotted} {f g : ℝ → ℝ}, IsIncrDiffeo f → IsIncrDiffeo g →
      f 0 = 0 → f 1 = 1 → g 0 = 0 → g 1 = 1 → Z.image f = Z₀ → Z.image g = Z₁ →
      ∀ {V : CubeTangle Z Z}, V.IsPlain (𝟙 A) → ∃ S : CubeTangle Z₀ Z₁, S.IsPlain (𝟙 A) ∧
        S.undotted = (fun p => ((1 - smoothStep p.2.2) * f p.1 + smoothStep p.2.2 * g p.1, p.2)) ''
          V.undotted := by
    intro Z Z₀ Z₁ A f g hf hg hf0 hf1 hg0 hg1 hfZ hgZ V hV
    have hχ := isXShear_lerp hf hg hf0 hf1 hg0 hg1 smoothStep_contDiff
      fun z => ⟨smoothStep_nonneg z, smoothStep_le_one z⟩
    have h2 : ∀ z : ℝ, z ≤ 1 / 3 → smoothStep z = 0 := fun z => smoothStep_of_le
    have h3 : ∀ z : ℝ, 1 - 1 / 3 ≤ z → smoothStep z = 1 := fun z h => smoothStep_of_ge (by linarith)
    obtain ⟨S, hS, hS'⟩ := V.exists_xShear hχ (δ := 1 / 3) (by norm_num)
      (fun x z hz => by simp only [h2 z hz, h2 0 (by norm_num)])
      (fun x z hz => by simp only [h3 z hz, h3 1 (by norm_num)]) (X := Z₀) (Y := Z₁)
      (by simpa [h2 0 (by norm_num)] using hfZ) (by simpa [h3 1 (by norm_num)] using hgZ)
    exact ⟨S, hV.xShear hχ hS hS', hS⟩
  obtain ⟨S, hS, hSu⟩ := key isIncrDiffeo_id (hχ.isIncrDiffeo 0) rfl rfl (hχ.apply_zero 0)
    (hχ.apply_width 0) Finset.image_id' hX hV
  obtain ⟨S', hS', hSu'⟩ := key (hχ.isIncrDiffeo 1) isIncrDiffeo_id (hχ.apply_zero 1)
    (hχ.apply_width 1) rfl rfl hY Finset.image_id' hW
  obtain ⟨L, hL⟩ := exists_isStack S K'
  obtain ⟨M, hM⟩ := exists_isStack L S'
  obtain ⟨P, hP⟩ := exists_isStack V K
  obtain ⟨Q, hQ⟩ := exists_isStack P W
  refine ⟨S, S', L, M, hS, hS', hL, hM, (hP.isIsotopic_of_id_below hV).trans
    ((hQ.isIsotopic_of_id_above hW).trans ?_)⟩
  -- the shear
  let ρ : ℝ → ℝ := fun z => smoothStep (4 * z) * (1 - smoothStep (2 * z - 1))
  have hρ : ContDiff ℝ ∞ ρ := (smoothStep_contDiff.comp (by fun_prop)).mul
    (contDiff_const.sub (smoothStep_contDiff.comp (by fun_prop)))
  have hρ01 (z : ℝ) : 0 ≤ ρ z ∧ ρ z ≤ 1 :=
    ⟨mul_nonneg (smoothStep_nonneg _) (sub_nonneg.2 (smoothStep_le_one _)),
      mul_le_one₀ (smoothStep_le_one _) (sub_nonneg.2 (smoothStep_le_one _))
        (sub_le_self _ (smoothStep_nonneg _))⟩
  have hχ' : IsXShear (fun p => (1 - ρ p.2) * p.1 + ρ p.2 * χ (p.1, 4 * p.2 - 1)) 1 := by
    refine ⟨?_, fun z => isIncrDiffeo_id.lerp (hχ.isIncrDiffeo (4 * z - 1)) (hρ01 z).1 (hρ01 z).2,
      fun z => ?_, fun z => ?_⟩
    · exact ((contDiff_const.sub (hρ.comp contDiff_snd)).mul contDiff_fst).add
        ((hρ.comp contDiff_snd).mul (hχ.contDiff.comp (by fun_prop)))
    · simp [hχ.apply_zero]
    · simp [hχ.apply_width]
  have e₁ : ∀ w ≤ (1 : ℝ), ρ (w / 2 / 2) = smoothStep w := fun w hw => by
    simp only [ρ]
    rw [smoothStep_of_le (by linarith : 2 * (w / 2 / 2) - 1 ≤ 1 / 3), sub_zero, mul_one]
    congr 1
    ring
  have e₂ : ∀ w ∈ Icc (0 : ℝ) 1, ρ ((w + 1) / 2 / 2) = 1 := fun w hw => by
    simp only [ρ]
    rw [smoothStep_of_le (by linarith [hw.2] : 2 * ((w + 1) / 2 / 2) - 1 ≤ 1 / 3),
      smoothStep_of_ge (by linarith [hw.1]), sub_zero, mul_one]
  have e₃ : ∀ w, (0 : ℝ) ≤ w → ρ ((w + 1) / 2) = 1 - smoothStep w := fun w hw => by
    simp only [ρ]
    rw [smoothStep_of_ge (by linarith), one_mul, mul_div_cancel₀ _ two_ne_zero,
      add_sub_cancel_right]
  have e₄ (w : ℝ) : 4 * ((w + 1) / 2 / 2) - 1 = w := by ring
  refine isIsotopic_of_xShear hχ' (δ := 1 / 12) (by norm_num) (fun x z hz => ?_) ?_ ?_
  · have h : ρ z = 0 := by
      by_cases h : z < 1 / 12
      · exact mul_eq_zero_of_left (smoothStep_of_le (by linarith)) _
      · exact mul_eq_zero_of_right _ (sub_eq_zero.2 (smoothStep_of_ge (by
          by_contra h'
          exact hz ⟨not_lt.1 h, by linarith⟩)).symm)
    simp [h]
  · rw [hM.1, hL.1, hQ.1, hP.1, hSu, hSu', hu]
    simp only [image_union, image_image]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_ <;>
      refine image_congr fun p hp => Prod.ext ?_ rfl <;>
      obtain ⟨h, h'⟩ := mem_Icc_of_mem_undotted hp
    · simp only [xShearMap, e₁ _ h', hlo _ (4 * (p.2.2 / 2 / 2) - 1) (by linarith)]
    · simp [xShearMap, e₂ _ ⟨h, h'⟩, e₄]
    · simp only [xShearMap, e₃ _ h, hhi _ (4 * ((p.2.2 + 1) / 2) - 1) (by linarith)]
      ring
  · rw [hM.2, hL.2, hQ.2, hP.2, hS.1, hS'.1, hV.1, hW.1, hd]
    simp only [image_image, image_empty, union_empty, empty_union]
    refine image_congr fun Δ hΔ => image_congr fun p hp => Prod.ext ?_ rfl
    obtain ⟨h, h'⟩ := (subset_openBox_of_mem_disks hΔ hp).2.2.2.2
    simp [xShearMap, e₂ _ ⟨h.le, h'.le⟩, e₄]

theorem fst_mem_Ioo_of_mem_support {p : ℝ × ℝ × ℝ} (hp : p ∈ K.support) : p.1 ∈ Ioo (0 : ℝ) 1 := by
  rcases hp with hp | ⟨Δ, hΔ, hp⟩
  · exact K.fst_mem_Ioo hp
  · have h := subset_openBox_of_mem_disks hΔ hp
    exact ⟨h.1, h.2.1⟩

/-- **Horizontal shears of the ends**: strands that connect the ends before and after a horizontal
shear may be put below the sheared Kirby tangle or above the given one. -/
theorem isIsotopic_of_xShear_ends {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ 1)
    (hlo : ∀ x, ∀ z ≤ 0, χ (x, z) = χ (x, 0)) (hhi : ∀ x z, 1 ≤ z → χ (x, z) = χ (x, 1))
    (hu : K'.undotted = xShearMap χ '' K.undotted) (hd : K'.disks = (xShearMap χ '' ·) '' K.disks)
    {S : CubeTangle X X'} (hS : S.IsPlain (𝟙 (bundle m))) {S' : CubeTangle Y Y'}
    (hS' : S'.IsPlain (𝟙 (bundle n))) {L L' : CubeTangle X Y'} (hL : S.IsStack K' L)
    (hL' : K.IsStack S' L') : L.IsIsotopic L' := by
  obtain ⟨S₀, S₁, L₀, M, hS₀, hS₁, hL₀, hM, e⟩ :=
    exists_isIsotopic_of_xShear hS.card_eq.1 hS'.card_eq.1 hχ hlo hhi hu hd
  obtain ⟨N, hN⟩ := exists_isStack M S'
  obtain ⟨P, hP⟩ := exists_isStack S₁ S'
  obtain ⟨N', hN'⟩ := exists_isStack L₀ P
  exact (hL.isIsotopic_of_lower hL₀ (hS.isIsotopic hS₀)).trans
    ((hN'.isIsotopic_of_id_above (by simpa using hS₁.stack hS' hP)).trans
      ((hM.assoc hN hP hN').symm.trans (hN.isIsotopic_of_lower hL' e.symm)))

/-- **Respacing**: strands that connect the ends before and after a change of the first coordinate
may be put below the changed Kirby tangle or above the given one. -/
theorem isIsotopic_of_respacing {C : Finset ℝ} {ρ : ℝ → ℝ} (hρ : IsPiecewiseDiffeo C ρ)
    (h0 : ρ 0 = 0) (h1 : ρ 1 = 1)
    (hC : ∀ b ∈ C, ∀ p ∈ K.support, p.1 ≠ b)
    (hu : K'.undotted = (fun q => (ρ q.1, q.2)) '' K.undotted)
    (hd : K'.disks = ((fun q => (ρ q.1, q.2)) '' ·) '' K.disks)
    {S : CubeTangle X X'} (hS : S.IsPlain (𝟙 (bundle m))) {S' : CubeTangle Y Y'}
    (hS' : S'.IsPlain (𝟙 (bundle n))) {L L' : CubeTangle X Y'} (hL : S.IsStack K' L)
    (hL' : K.IsStack S' L') : L.IsIsotopic L' := by
  obtain ⟨ψ, hψ, hψ0, hψ1, he⟩ := hρ.exists_eqOn h0 h1
    (K.isCompact_support.image continuous_fst)
    (image_subset_iff.2 fun _ => fst_mem_Ioo_of_mem_support)
    (disjoint_left.2 (forall_mem_image.2 fun p hp h => hC _ h p hp rfl))
  exact isIsotopic_of_xShear_ends (χ := fun p => ψ p.1)
    ⟨hψ.contDiff.comp contDiff_fst, fun _ => hψ, fun _ => hψ0, fun _ => hψ1⟩ (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (hu.trans (image_congr fun p hp => by rw [← he ⟨p, Or.inl hp, rfl⟩]; rfl))
    (hd.trans (image_congr fun Δ hΔ => image_congr fun p hp => by
      rw [← he ⟨p, Or.inr ⟨Δ, hΔ, hp⟩, rfl⟩]; rfl)) hS hS' hL hL'

end Kirby.CubeTangle

end
