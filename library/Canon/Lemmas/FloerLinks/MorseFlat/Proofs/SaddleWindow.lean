/-
A saddle step made a short window in normal form between two still times.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.LinkCategory
import Canon.Bridge.Proofs.Knot.Movie.Exist.MorseStep
import Canon.Bridge.Proofs.Knot.Movie.FlatSaddle
import Canon.Bridge.Proofs.Knot.Movie.SaddleFrames
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.Collaring
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.StretchMaps

/-!
# The window of a saddle

A saddle step is isotopic to a cobordism that is in general position outside a short stretch
between two still times, and rests outside a round disc during it, where at one height its levels
are the curves `w(|y|²) θ(τ) = y₀² - y₁² + ε`.

## Main definitions

* `FloerLinks.MorseFlat.IsSaddleSlab`: the normal form of the stretch.

## Main results

* `FloerLinks.MorseFlat.exists_saddleSlab`: the window.
-/

open Set Function Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The normal form of a saddle over the disc of radius `r` about the origin, in general position
at both ends: outside half the square of the radius nothing moves, inside the level at the time
`τ` is at the height zero the curve `w(|y|²) θ τ = y₀² - y₁² + ε`, and `θ` passes `ε` at the time
`t`. -/
structure IsSaddleSlab {L₀ L₁ : Canon.Link} (T : Canon.LinkCobordism L₀ L₁) (t ε r : ℝ)
    (w θ : ℝ → ℝ) : Prop where
  /-- The disc is not empty. -/
  radius_pos : 0 < r
  /-- The curves turn. -/
  eps_pos : 0 < ε
  /-- They turn near the origin. -/
  eps_le : 12 * ε ≤ r ^ 2
  /-- The time of the saddle is inside. -/
  time_mem : t ∈ Ioo (0 : ℝ) 1
  /-- The weight is between nought and one. -/
  weight_mem : ∀ a, w a ∈ Icc (0 : ℝ) 1
  /-- It changes slowly. -/
  weight_lipschitz : ∃ L, 0 ≤ L ∧ 2 * ε * L < 1 ∧ ∀ a b, |w a - w b| ≤ L * |a - b|
  /-- It is one near the origin. -/
  weight_one : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1
  /-- It is nought near the rim. -/
  weight_zero : ∀ a, r ^ 2 / 2 ≤ a → w a = 0
  /-- The turning parameter is small and passes `ε` at the time of the saddle. -/
  level_mem : ∀ τ ∈ Icc (0 : ℝ) 1,
    θ τ ∈ Icc (0 : ℝ) (2 * ε) ∧ (τ < t → θ τ < ε) ∧ (t < τ → ε < θ τ)
  /-- Outside nothing moves. -/
  rest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : R3, r ^ 2 / 2 ≤ y 0 ^ 2 + y 1 ^ 2 →
    ((y, τ) ∈ T.carrier ↔ (y, (0 : ℝ)) ∈ T.carrier)
  /-- The shape inside. -/
  shape : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y : R3, y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 → ((y, τ) ∈ T.carrier ↔
    y 2 = 0 ∧ w (y 0 ^ 2 + y 1 ^ 2) * θ τ = y 0 ^ 2 - y 1 ^ 2 + ε)
  /-- The ends are in general position. -/
  generic : T.IsGenericOver 0 univ ∧ T.IsGenericOver 1 univ

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- **The window of a saddle.**  A saddle step is isotopic to a cobordism with two still times
that is in general position outside the stretch between them, every part during which is in
normal form. -/
theorem exists_saddleSlab (hs : IsSaddleStep F G E s) :
    ∃ (S : LinkCobordism F.link G.link) (c₁ c₂ : ℝ) (A B : Canon.Link),
      E.IsotopicB S ∧ 0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧ S.toSlab.IsStillAt c₁ A ∧
      S.toSlab.IsStillAt c₂ B ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Ioo c₁ c₂ → S.toSlab.IsGenericOver τ univ) ∧
      ∀ {n₀ n₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 n₀} {K₁ : Link 𝓘(ℝ, R3) R3 n₁}
        (P : LinkCobordism K₀ K₁), P.toSlab.IsPart S.toSlab c₁ c₂ →
        ∃ t ε r w θ, IsSaddleSlab P.toSlab t ε r w θ := by
  obtain ⟨e, z, τ₀, σ, γ, hS, hup, -⟩ := hs.exists_saddleShape
  obtain ⟨T, M, hiso, hflat⟩ := hS.exists_regular hup
  obtain ⟨-, T₂, -, -, ε, r, w, g, -, hiso₂, -, -, -, -, hwin, hlo, hhi, hgen, -⟩ :=
    hflat.exists_window F.toDrawing G.toDrawing
  set t := M.2
  have hε := hwin.eps_pos
  -- collars at the ends
  obtain ⟨δ, hδ, hδlo, hδhi, hδ2⟩ : ∃ δ > 0, 2 * δ ≤ t - ε ∧ 2 * δ ≤ 1 - (t + ε) ∧ δ < 1 / 2 :=
    ⟨min (t - ε) (1 - (t + ε)) / 2, half_pos (lt_min hlo (by linarith)),
      by linarith [min_le_left (t - ε) (1 - (t + ε))],
      by linarith [min_le_right (t - ε) (1 - (t + ε))],
      by linarith [min_le_left (t - ε) (1 - (t + ε))]⟩
  obtain ⟨T₁, hrel, hmid, hend⟩ :=
    exists_relCollars (E.isCollared_toSlab) (hiso.trans hiso₂) hδ hδ2
  have hgen₁ : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ t → T₁.IsGenericOver τ univ := fun τ hτ hne => by
    by_cases hm : τ ∈ Ioo δ (1 - δ)
    · exact (hgen τ hτ hne).congr_time hτ fun p u v hp =>
        (hmid p u v (hp ▸ Ioo_subset_Icc_self hm)).symm
    · obtain ⟨τ', hτ', hτ'm, hsl⟩ := hend τ hτ hm
      obtain ⟨D, L, hL, ⟨V⟩⟩ := T₂.exists_drawing_of_isGenericOver hτ'
        (hgen τ' hτ' fun h => hτ'm (h ▸ ⟨by linarith, by linarith⟩))
      exact (hsl L hL).isGenericOver_of_drawing V
  have hmem₁ : ∀ τ, |τ - t| ≤ ε → ∀ y : R3, ((y, τ) ∈ T₁.carrier ↔ (y, τ) ∈ T₂.carrier) :=
    fun τ hτ y => Canon.LinkCobordism.mem_carrier_congr hmid (p := (y, τ))
      ⟨by linarith [(abs_le.1 hτ).1], by linarith [(abs_le.1 hτ).2]⟩
  -- one height over the disc
  obtain ⟨F₁, hF₁, hsh, hval⟩ := Canon.LinkCobordism.exists_heightWindow
    (g := fun v => -g v) hwin.contDiff.neg t hε (show ε < ε + δ / 2 by linarith)
  obtain ⟨Φ₁, hΦ₁⟩ := hF₁.exists_map (L₀ := F.link.toPeriodOne) (L₁ := G.link.toPeriodOne)
    (by linarith) (by linarith)
  obtain ⟨hcar₃, -, hrel₃, -, -⟩ := hΦ₁ T₁
  set T₃ := Φ₁ T₁
  have hmem₃ : ∀ τ, |τ - t| ≤ ε → ∀ y : R3, ((y, τ) ∈ T₃.carrier ↔
      (y + g (y 0, y 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), τ) ∈ T₂.carrier) := fun τ hτ y => by
    rw [hcar₃, Set.mem_image_equiv, hval y τ hτ, hmem₁ τ hτ, neg_smul, sub_neg_eq_add]
  have hgen₃ : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ t → T₃.IsGenericOver τ univ := fun τ hτ hne => by
    simpa using (hgen₁ τ hτ hne).image
      ((Canon.LinkCobordism.contDiff_apply_one hF₁.contDiff).differentiable (by simp))
      ((Canon.LinkCobordism.contDiff_symm_apply_one hF₁.contDiff_symm).differentiable (by simp))
      (hF₁.snd_eq 1) (g := Equiv.refl (ℝ × ℝ)) differentiable_id differentiable_id
      (fun z _ => hsh z) hcar₃
  have hplace : ∀ y : R3, (y + g (y 0, y 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = y 0 ∧
      (y + g (y 0, y 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = y 1 ∧
      (y + g (y 0, y 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = y 2 + g (y 0, y 1) := fun y => by simp
  have hshape₃ : ∀ τ, |τ - t| ≤ ε → ∀ y : R3, y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
      ((y, τ) ∈ T₃.carrier ↔ y 2 = 0 ∧
        w (y 0 ^ 2 + y 1 ^ 2) * (τ - t + ε) = y 0 ^ 2 - y 1 ^ 2 + ε) := fun τ hτ y hy => by
    obtain ⟨a₀, a₁, a₂⟩ := hplace y
    rw [hmem₃ τ hτ, hwin.mem_iff τ hτ _ (by rw [a₀, a₁]; exact hy), a₀, a₁, a₂]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  -- still times on both sides of the saddle
  set c₁ := t - ε / 2 with hc₁
  set c₂ := t + ε / 2 with hc₂
  obtain ⟨η₁, F₂, A, hη₁, hη₁ε, hsub₁, hF₂, hstill₁⟩ := T₃.exists_stillWindow (t := c₁)
    ⟨by linarith, by linarith⟩ (hgen₃ c₁ ⟨by linarith, by linarith⟩ (by linarith))
    (show (0 : ℝ) < ε / 4 by linarith)
  obtain ⟨Φ₂, hΦ₂⟩ := hF₂.exists_map (L₀ := F.link.toPeriodOne) (L₁ := G.link.toPeriodOne)
    (hsub₁ (left_mem_Icc.2 (by linarith))).1 (hsub₁ (right_mem_Icc.2 (by linarith))).2
  obtain ⟨hcar₄, hfr₄, hrel₄, hout₄, -⟩ := hΦ₂ T₃
  set T₄ := Φ₂ T₃
  obtain ⟨hA, hgA, hlev₁⟩ := hstill₁ _ hcar₄ hfr₄
  have hgen₄ : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ t → T₄.IsGenericOver τ univ := fun τ hτ hne => by
    by_cases hm : τ ∈ Icc (c₁ - 2 * η₁) (c₁ + 2 * η₁)
    · exact hgA τ hm
    · exact (hgen₃ τ hτ hne).congr_time hτ fun p u v hp =>
        (hout₄ p u v fun h => hm (hp ▸ Ioo_subset_Icc_self h)).symm
  obtain ⟨η₂, F₃, B, hη₂, hη₂ε, hsub₂, hF₃, hstill₂⟩ := T₄.exists_stillWindow (t := c₂)
    ⟨by linarith, by linarith⟩ (hgen₄ c₂ ⟨by linarith, by linarith⟩ (by linarith))
    (show (0 : ℝ) < ε / 4 by linarith)
  obtain ⟨Φ₃, hΦ₃⟩ := hF₃.exists_map (L₀ := F.link.toPeriodOne) (L₁ := G.link.toPeriodOne)
    (hsub₂ (left_mem_Icc.2 (by linarith))).1 (hsub₂ (right_mem_Icc.2 (by linarith))).2
  obtain ⟨hcar₅, hfr₅, hrel₅, hout₅, -⟩ := hΦ₃ T₄
  obtain ⟨S, hES, hS⟩ :=
    E.exists_isotopicB_toSlab_eq (((hrel.trans hrel₃).trans hrel₄).trans hrel₅)
  obtain ⟨hB, hgB, hlev₂⟩ := hstill₂ _ hcar₅ hfr₅
  rw [← hS] at hB hgB hlev₂ hout₅
  have hA₅ : S.toSlab.IsStillAt c₁ A := hA.congr (c := c₁ - ε / 4) (d := c₁ + ε / 4)
    ⟨by linarith, by linarith⟩ fun p u v hp => (hout₅ p u v fun h => by linarith [h.1, hp.2]).symm
  have hgen₅ : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Ioo c₁ c₂ → S.toSlab.IsGenericOver τ univ :=
    fun τ hτ hne => by
      by_cases hm : τ ∈ Icc (c₂ - 2 * η₂) (c₂ + 2 * η₂)
      · exact hgB τ hm
      · exact (hgen₄ τ hτ fun h => hne (h ▸ ⟨by linarith, by linarith⟩)).congr_time hτ
          fun p u v hp => (hout₅ p u v fun h => hm (hp ▸ Ioo_subset_Icc_self h)).symm
  -- the times of the slices
  choose θ₁ hθ₁ hoff₁ hmem₄ using hlev₁
  choose θ₂ hθ₂ hoff₂ hmem₅ using hlev₂
  set θ : ℝ → ℝ := fun τ => θ₁ (θ₂ τ) - t + ε with hθdef
  have hθ : ∀ τ ∈ Icc c₁ c₂,
      θ τ ∈ Icc (0 : ℝ) (2 * ε) ∧ (τ < t → θ τ < ε) ∧ (t < τ → ε < θ τ) := fun τ hτ => by
    have h₂ := hθ₂ τ
    have h₁ := hθ₁ (θ₂ τ)
    rw [mem_uIcc] at h₁ h₂
    simp only [hθdef, mem_Icc]
    rcases le_or_gt τ t with hle | hgt
    · rw [hoff₂ τ fun h => by linarith [h.1]] at h₁ ⊢
      rcases h₁ with ⟨l, u⟩ | ⟨l, u⟩ <;>
        exact ⟨⟨by linarith [hτ.1], by linarith [hτ.1]⟩, fun h => by linarith [hτ.1],
          fun h => absurd h hle.not_gt⟩
    · have hu : θ₂ τ ∈ Icc τ c₂ := by
        rcases h₂ with ⟨l, u⟩ | ⟨l, u⟩ <;> exact ⟨by linarith [hτ.2], by linarith [hτ.2]⟩
      rw [hoff₁ _ fun h => by linarith [h.2, hu.1]]
      exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, fun h => absurd h hgt.asymm,
        fun _ => by linarith [hu.1]⟩
  have hnear : ∀ τ ∈ Icc c₁ c₂, |θ₁ (θ₂ τ) - t| ≤ ε := fun τ hτ => by
    obtain ⟨⟨l, u⟩, -⟩ := hθ τ hτ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hlevel : ∀ τ y, (y, τ) ∈ S.toSlab.carrier ↔ (y, θ₁ (θ₂ τ)) ∈ T₃.carrier := fun τ y =>
    (hmem₅ τ y).trans (hmem₄ _ y)
  refine ⟨S, c₁, c₂, A, B, hES, by linarith, by linarith, by linarith, hA₅, hB, hgen₅,
    fun P hP => ?_⟩
  have hlt : c₁ < c₂ := by linarith
  have hsub : Icc c₁ c₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  have htime : ∀ τ ∈ Icc (0 : ℝ) 1, c₁ + τ * (c₂ - c₁) ∈ Icc c₁ c₂ := fun τ hτ =>
    Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hlt.le hτ
  have hε₂ : c₂ - c₁ = ε := by linarith
  refine ⟨1 / 2, ε, r, w, fun τ => θ (c₁ + τ * (c₂ - c₁)), hwin.radius_pos, hε, hwin.eps_le,
    by constructor <;> norm_num, hwin.weight_mem, ?_, hwin.weight_one, hwin.weight_zero,
    fun τ hτ => ?_, fun τ hτ y hy => ?_, fun τ hτ y hy => ?_, ?_⟩
  · obtain ⟨L, hL, hL'⟩ := hwin.weight_lipschitz
    refine ⟨max L 0, le_max_right _ _, ?_, fun a b =>
      (hL' a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
    rcases max_cases L 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · obtain ⟨h, hl, hr⟩ := hθ _ (htime τ hτ)
    exact ⟨h, fun h' => hl (by rw [hε₂]; nlinarith), fun h' => hr (by rw [hε₂]; nlinarith)⟩
  · obtain ⟨a₀, a₁, -⟩ := hplace y
    have hy' := hwin.rest
    rw [hP.mem_iff hlt.ne hτ, hP.mem_iff hlt.ne (left_mem_Icc.2 zero_le_one), hlevel, hlevel,
      hmem₃ _ (hnear _ (htime τ hτ)), hmem₃ _ (hnear _ (htime 0 (left_mem_Icc.2 zero_le_one))),
      hy' _ (hnear _ (htime τ hτ)) _ (by rw [a₀, a₁]; exact hy),
      hy' _ (hnear _ (htime 0 (left_mem_Icc.2 zero_le_one))) _ (by rw [a₀, a₁]; exact hy)]
  · rw [hP.mem_iff hlt.ne hτ, hlevel, hshape₃ _ (hnear _ (htime τ hτ)) y hy]
  · exact ⟨isGenericOver_of_isPart hP hlt hsub (left_mem_Icc.2 zero_le_one)
      (hgen₅ _ (hsub (htime 0 (left_mem_Icc.2 zero_le_one))) fun h => by linarith [h.1]),
      isGenericOver_of_isPart hP hlt hsub (right_mem_Icc.2 zero_le_one)
      (hgen₅ _ (hsub (htime 1 (right_mem_Icc.2 zero_le_one))) fun h => by linarith [h.2])⟩

end FloerLinks.MorseFlat

end
