/-
Properties of cobordisms along stretches of general position and between still times.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence
import Canon.Lemmas.FloerLinks.Picture.Proofs.DrawnSlices
import Canon.Lemmas.FloerLinks.PlanarStep.Proofs.Step

/-!
# Properties along stretches

A property that passes along isotopies and stacks and holds of isotopy steps holds along every
cobordism whose pictures are all in general position: cut in halves at times that isotopies of
windows make still, in the end each part is one moving link and so the trace of an isotopy step.  So
it holds along a cobordism that is in general position outside a stretch between two still times
when it does along the stretch.

## Main results

* `FloerLinks.MorseFlat.holdsAlong_of_isGenericOver`: general position at all times.
* `FloerLinks.MorseFlat.holdsAlong_of_middle`: general position outside one stretch.
-/

open Set Filter Function Real Knot
open FloerLinks.MovieExist
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {a b : ℝ}

/-- A part is in general position where the whole is. -/
theorem isGenericOver_of_isPart {K₀ K₁ M₀ M₁ : Canon.Link} {P : Canon.LinkCobordism K₀ K₁}
    {T : Canon.LinkCobordism M₀ M₁} (h : P.IsPart T a b) (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hgen : T.IsGenericOver (a + s * (b - a)) univ) :
    P.IsGenericOver s univ :=
  let ⟨_, _, hL, ⟨V⟩⟩ := T.exists_drawing_of_isGenericOver
    (hsub (Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hab.le hs)) hgen
  ((h.isSliceAt_iff hab hs).2 hL).isGenericOver_of_drawing V

/-- A part is still where the whole is. -/
theorem isStillAt_of_isPart {K₀ K₁ M₀ M₁ : Canon.Link} {P : Canon.LinkCobordism K₀ K₁}
    {T : Canon.LinkCobordism M₀ M₁} (h : P.IsPart T a b) (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    {s : ℝ} {L : Canon.Link} (hL : T.IsStillAt (a + s * (b - a)) L) : P.IsStillAt s L := by
  obtain ⟨δ, hδ, hsl⟩ := hL
  refine ⟨δ / (b - a), div_pos hδ (sub_pos.2 hab), fun τ hτ hτs =>
    (h.isSliceAt_iff hab hτ).2 (hsl _ (hsub
      (Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hab.le hτ)) ?_)⟩
  rw [le_div_iff₀ (sub_pos.2 hab)] at hτs
  rwa [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos (sub_pos.2 hab)]

variable {P : ∀ ⦃X Y : FoamCat.DrawnLink⦄, LinkCobordism X.link Y.link → Prop}
  (hP : IsStackClosed P) (hcyl : HoldsOnProducts P) (hiso : HoldsOnSteps P .isotopy) {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, R3) R3 n₀} {L₁ : Link 𝓘(ℝ, R3) R3 n₁} {S : LinkCobordism L₀ L₁}

include hP hcyl hiso

/-- The property holds along the trace of one moving link in general position. -/
theorem holdsAlong_of_isSliceFamily {F : Canon.CurveFamily} (hF : S.toSlab.IsSliceFamily 0 1 F)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, S.toSlab.IsGenericOver τ univ) : HoldsAlong P S := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := S.top'
  obtain ⟨η, hη, hη', hη₀, hη₁⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ η ≤ ε₀ ∧ η ≤ ε₁ :=
    ⟨min (1 / 2) (min ε₀ ε₁), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨σ, hσ, hσI, hσid, hσlo, hσhi, hσ₀, hσ₁⟩ := exists_clamp hη hη'
  -- the family, stopped near the ends, where the cobordism is still
  let Φ : ℝ → Link 𝓘(ℝ, R3) R3 F.numComponents :=
    fun t => Link.ofPeriodOne (F.link (hσI t)) (Equiv.refl _)
  have hslice : ∀ t, S.toSlab.IsSliceAt (σ t) (Φ t).toPeriodOne := fun t => by
    have h := hF.2 _ (hσI t)
    rw [zero_add, sub_zero, mul_one] at h
    exact (Link.toPeriodOne_ofPeriodOne (F.link (hσI t))).symm ▸ h
  have hstill : ∀ t x, (x, t) ∈ S.carrier ↔ (x, σ t) ∈ S.carrier := fun t x => by
    by_cases hlo : t < η
    · rw [(hbot t (hlo.trans_le hη₀)).1, (hbot _ ((hσlo t hlo).trans_le hη₀)).1]
    by_cases hhi : 1 - η < t
    · rw [(htop t (show 1 - ε₁ < t by linarith)).1,
        (htop _ (show 1 - ε₁ < σ t by linarith [hσhi t hhi])).1]
    · rw [hσid t ⟨not_lt.1 hlo, not_lt.1 hhi⟩]
  have e₀ : σ 0 = 0 := hσ₀ 0 (half_pos hη)
  have e₁ : σ 1 = 1 := hσ₁ 1 (by linarith)
  obtain ⟨E, hE⟩ := S.exists_sameFrames_of_isSliceAt (M₀ := Φ 0) (M₁ := Φ 1)
    (by have h := hslice 0; rwa [e₀] at h) (by have h := hslice 1; rwa [e₁] at h)
  have hproj : ∀ t, ∃ D : Diagram.PlaneDiagram F.numComponents, D.IsProjectionOf (Φ t) :=
    fun t => Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
      ((hslice t).isGeneric (hgen _ (hσI t)))
  obtain ⟨D₀, hD₀⟩ := hproj 0
  obtain ⟨D₁, hD₁⟩ := hproj 1
  obtain ⟨P₀, o₀, comp₀, par₀, hm₀⟩ := Diagram.PD.exists_presents D₀
  obtain ⟨P₁, o₁, comp₁, par₁, hm₁⟩ := Diagram.PD.exists_presents D₁
  let F₀ : Frame ⟨P₀, o₀⟩ := ⟨_, Φ 0, D₀, hD₀, comp₀, par₀, hm₀,
    (Finite.equivFinOfCardEq hm₀.2.2.2.2.2.2.symm).symm⟩
  let F₁ : Frame ⟨P₁, o₁⟩ := ⟨_, Φ 1, D₁, hD₁, comp₁, par₁, hm₁,
    (Finite.equivFinOfCardEq hm₁.2.2.2.2.2.2.symm).symm⟩
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2 := fun i => by
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, (2 * π)⁻¹ * p.2) :=
      (hσ.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [((F.contDiff_plane i).comp hq).fst, ((F.contDiff_plane i).comp hq).snd,
      (F.contDiff_height i).comp hq]
  have htr : IsTrace F₀ F₁ E Φ (Equiv.refl _) :=
    ⟨hsmooth, rfl, fun _ _ => rfl, fun t _ x => by
      rw [← hE.carrier_eq, hstill t x, ← Link.image_toPeriodOne, ← (hslice t).1]
      exact ⟨fun hx => ⟨hx, hσI t⟩, fun hx => hx.1⟩⟩
  obtain ⟨s, hs, hk⟩ := htr.exists_isRealizedBy fun t _ => hproj t
  obtain ⟨A, B, T, hT, h⟩ := hiso _ _ _ _ _ s hk hs fun hk' => nomatch hk'
  exact fun X Y T' hT' => hP.holdsAlong_of_drawings hcyl hT h X Y T' (hE.symm.trans hT')

/-- The property holds along a cobordism in general position at all times. -/
theorem holdsAlong_of_isGenericOver
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, S.toSlab.IsGenericOver τ univ) : HoldsAlong P S := by
  choose δ hδ hfam using fun τ : Icc (0 : ℝ) 1 => S.toSlab.exists_isSliceFamily_of_regular τ.2
    fun p hp hpt => ((hgen τ τ.2).1 p ⟨hp, hpt, mem_univ _⟩).1
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun τ : Icc (0 : ℝ) 1 => Metric.ball (τ : ℝ) (δ τ)) (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ _)⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hρ (show (1 / 2 : ℝ) < 1 by norm_num)
  suffices main : ∀ (m : ℕ) {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, R3) R3 n₀} {L₁ : Link 𝓘(ℝ, R3) R3 n₁}
      (S : LinkCobordism L₀ L₁), (∀ τ ∈ Icc (0 : ℝ) 1, S.toSlab.IsGenericOver τ univ) →
      (∀ a b, a < b → Icc a b ⊆ Icc 0 1 → b - a ≤ (1 / 2) ^ m →
        ∃ F, S.toSlab.IsSliceFamily a b F) → HoldsAlong P S by
    refine main m S hgen fun a b hab hsub hle => ?_
    obtain ⟨τ, hτ⟩ := hleb a (hsub (left_mem_Icc.2 hab.le))
    refine hfam τ a b hab fun v hv => ⟨?_, hsub hv⟩
    have hb : v ∈ Metric.ball (τ : ℝ) (δ τ) := hτ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2])
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
    exact ⟨by linarith, by linarith⟩
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ S hgen hfam
    obtain ⟨F, hF⟩ := hfam 0 1 one_pos subset_rfl (by simp)
    exact holdsAlong_of_isSliceFamily hP hcyl hiso hF hgen
  | succ m ih =>
    intro n₀ n₁ L₀ L₁ S hgen hfam
    have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    obtain ⟨η, H, L, hη, -, hsub, hwin, hstill⟩ := S.toSlab.exists_stillWindow hhalf
      (hgen _ (Ioo_subset_Icc_self hhalf)) one_pos
    obtain ⟨Φ, hΦ⟩ := hwin.exists_map (L₀ := L₀.toPeriodOne) (L₁ := L₁.toPeriodOne)
      (hsub (left_mem_Icc.2 (by linarith))).1 (hsub (right_mem_Icc.2 (by linarith))).2
    obtain ⟨hcar, hfr, hrel, hout, -⟩ := hΦ S.toSlab
    obtain ⟨S', hS'iso, hS'⟩ := S.exists_isotopicB_toSlab_eq hrel
    obtain ⟨hst, hgw, -⟩ := hstill _ hcar hfr
    rw [← hS'] at hcar hfr hout hst hgw
    have hgen' : ∀ τ ∈ Icc (0 : ℝ) 1, S'.toSlab.IsGenericOver τ univ := fun τ hτ => by
      by_cases hτw : τ ∈ Icc (1 / 2 - 2 * η) (1 / 2 + 2 * η)
      · exact hgw τ hτw
      · exact (hgen τ hτ).congr_time hτ fun p v w hp =>
          (hout p v w fun hmem => hτw (hp ▸ Ioo_subset_Icc_self hmem)).symm
    let M := Link.ofPeriodOne L (Equiv.refl _)
    rw [← Link.toPeriodOne_ofPeriodOne L] at hst
    obtain ⟨S₁, S₂, h₁, h₂, hcut⟩ := S'.exists_cut (L := M) hhalf hst
    obtain ⟨D, hD⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne (L := M)
      ((hst.isSliceAt (Ioo_subset_Icc_self hhalf)).isGeneric
        (hgen' _ (Ioo_subset_Icc_self hhalf)))
    -- both halves have moving links on intervals of twice the length
    have hpart : ∀ {m₀ m₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 m₀} {K₁ : Link 𝓘(ℝ, R3) R3 m₁}
        (Q : LinkCobordism K₀ K₁) (c d : ℝ), Q.toSlab.IsPart S'.toSlab c d →
        Icc c d ⊆ Icc 0 1 → d - c = 1 / 2 → HoldsAlong P Q := by
      intro _ _ _ _ Q c d hQ hcd hlen
      have hlt : c < d := by linarith
      refine ih Q (fun τ hτ => isGenericOver_of_isPart hQ hlt hcd hτ
        (hgen' _ (hcd (Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hlt.le hτ))))
        fun a b hab hab01 hle => ?_
      have hmem := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
        hcd (Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hlt.le ht)
      obtain ⟨G, hG⟩ := hfam (c + a * (d - c)) (c + b * (d - c)) (by rw [hlen]; linarith)
        (Icc_subset_Icc (hmem a (hab01 (left_mem_Icc.2 hab.le))).1
          (hmem b (hab01 (right_mem_Icc.2 hab.le))).2) (by rw [hlen, pow_succ]; linarith)
      obtain ⟨G', -, hG'⟩ : ∃ G', c + a * (d - c) < c + b * (d - c) ∧
          S'.toSlab.IsSliceFamily (c + a * (d - c)) (c + b * (d - c)) G' :=
        ⟨_, hG.1, hG.image (Canon.LinkCobordism.contDiff_apply_one hwin.contDiff)
          ((Canon.LinkCobordism.contDiff_symm_apply_one hwin.contDiff_symm).differentiable
            (by simp)) (hwin.snd_eq 1) hcar hfr⟩
      refine ⟨G', hab, fun s hs => (hQ.isSliceAt_iff hlt (hab01
        (Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hab.le hs))).2 ?_⟩
      convert hG'.2 s hs using 1
      ring
    exact hP.holdsAlong_isotopicB hS'iso (hP.holdsAlong_isotopicB hcut
      (hP.holdsAlong_stack Picture.hasDrawnSlices hD
        (hpart S₁ 0 (1 / 2) h₁ (Icc_subset_Icc le_rfl (by norm_num)) (by norm_num))
        (hpart S₂ (1 / 2) 1 h₂ (Icc_subset_Icc (by norm_num) le_rfl) (by norm_num))))

/-- The property holds along a cobordism in general position outside a stretch between two still
times, if it holds along the stretch. -/
theorem holdsAlong_of_middle {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₁₂ : c₁ < c₂) (h₂ : c₂ < 1)
    {A B : Canon.Link} (hA : S.toSlab.IsStillAt c₁ A)
    (hB : S.toSlab.IsStillAt c₂ B)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Ioo c₁ c₂ → S.toSlab.IsGenericOver τ univ)
    (hmid : ∀ {m₀ m₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 m₀} {K₁ : Link 𝓘(ℝ, R3) R3 m₁}
      (Q : LinkCobordism K₀ K₁), Q.toSlab.IsPart S.toSlab c₁ c₂ → HoldsAlong P Q) :
    HoldsAlong P S := by
  let MA := Link.ofPeriodOne A (Equiv.refl _)
  let MB := Link.ofPeriodOne B (Equiv.refl _)
  rw [← Link.toPeriodOne_ofPeriodOne A] at hA
  obtain ⟨S₁, S₂, hS₁, hS₂, hcut⟩ := S.exists_cut (L := MA) ⟨h₁, by linarith⟩ hA
  set s := (c₂ - c₁) / (1 - c₁) with hs
  have hpos : 0 < 1 - c₁ := by linarith
  have hs01 : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hpos, (div_lt_one hpos).2 (by linarith)⟩
  have es : c₁ + s * (1 - c₁) = c₂ := by rw [hs, div_mul_cancel₀ _ hpos.ne']; ring
  have hB' : S₂.toSlab.IsStillAt s MB.toPeriodOne := by
    refine isStillAt_of_isPart hS₂ (by linarith) (Icc_subset_Icc h₁.le le_rfl) ?_
    rw [es, Link.toPeriodOne_ofPeriodOne B]
    exact hB
  obtain ⟨S₃, S₄, hS₃, hS₄, hcut'⟩ := S₂.exists_cut (L := MB) hs01 hB'
  have h₃ := hS₃.trans hS₂ hs01.1.le le_rfl hs01.2.le
  have h₄ := hS₄.trans hS₂ hs01.2.le hs01.1.le le_rfl
  rw [zero_mul, add_zero, es] at h₃
  rw [one_mul, add_sub_cancel, es] at h₄
  have hgA : S.toSlab.IsGenericOver c₁ univ :=
    hgen _ ⟨h₁.le, by linarith⟩ fun h => lt_irrefl _ h.1
  obtain ⟨D, hD⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne (L := MA)
    ((hA.isSliceAt ⟨h₁.le, by linarith⟩).isGeneric hgA)
  obtain ⟨D', hD'⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne (L := MB)
    ((hB'.isSliceAt (Ioo_subset_Icc_self hs01)).isGeneric (isGenericOver_of_isPart hS₂ (by linarith)
      (Icc_subset_Icc h₁.le le_rfl) (Ioo_subset_Icc_self hs01)
      (es.symm ▸ hgen c₂ ⟨by linarith, h₂.le⟩ fun h => lt_irrefl _ h.2)))
  have houter : ∀ {m₀ m₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 m₀} {K₁ : Link 𝓘(ℝ, R3) R3 m₁}
      (Q : LinkCobordism K₀ K₁) (c d : ℝ), Q.toSlab.IsPart S.toSlab c d → c < d →
      Icc c d ⊆ Icc 0 1 → Disjoint (Icc c d) (Ioo c₁ c₂) → HoldsAlong P Q :=
    fun Q c d hQ hcd hsub hdis => holdsAlong_of_isGenericOver hP hcyl hiso fun τ hτ =>
      isGenericOver_of_isPart hQ hcd hsub hτ (hgen _
        (hsub (Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hcd.le hτ))
        (Set.disjoint_left.1 hdis (Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hcd.le hτ)))
  refine hP.holdsAlong_isotopicB hcut (hP.holdsAlong_stack Picture.hasDrawnSlices hD
    (houter S₁ 0 c₁ hS₁ h₁ (Icc_subset_Icc le_rfl (by linarith))
      (Set.disjoint_left.2 fun x hx hx' => absurd hx.2 hx'.1.not_ge)) ?_)
  exact hP.holdsAlong_isotopicB hcut' (hP.holdsAlong_stack Picture.hasDrawnSlices hD' (hmid S₃ h₃)
    (houter S₄ c₂ 1 h₄ h₂ (Icc_subset_Icc (by linarith) le_rfl)
      (Set.disjoint_left.2 fun x hx hx' => absurd hx.1 hx'.2.not_ge)))

end FloerLinks.MorseFlat

end
