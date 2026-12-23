/-
Handles in charts of half-spaces about one point of a splitting are equivalent.
-/
import Canon.Knot.StateSurface.Witnesses.Kink
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.BordismPresentation.Markings.DiscSupport
import Canon.Lemmas.Knot.SolidTorusSpread
import Canon.Lemmas.Topology.BandBridge

/-!
# Charts of half-spaces

Let two closed sets cover a space.  A chart of half-spaces is a copy of three-space in it in which
the sets are the lower and the upper half-space.  Two such charts about one point differ near it by
a homeomorphism of the whole space that keeps both sets, up to a reflection: on the plane this is
the Schoenflies theorem, and above and below the plane one pushes along both charts.  So a bounded
set that is symmetric under the reflection, such as a handle, has equivalent images in these charts.

## Main definition

* `Published2.Links.SideChart.IsSideChart`: charts of half-spaces.

## Main result

* `Published2.Links.SideChart.IsSideChart.exists_image_eq`: the images are equivalent.
-/

open Set Filter Topology Metric Function
open scoped ComplexConjugate

noncomputable section

namespace Published2.Links.SideChart

variable {M : Type*} [TopologicalSpace M] {H₁ H₂ : Set M}

/-- A copy of space in which two sets are the lower and the upper half-space. -/
structure IsSideChart (H₁ H₂ : Set M) (α : ℂ × ℝ → M) : Prop where
  /-- The copy is open. -/
  isOpenEmbedding : IsOpenEmbedding α
  /-- The first set is the lower half-space. -/
  mem_fst : ∀ p, α p ∈ H₁ ↔ p.2 ≤ 0
  /-- The second set is the upper half-space. -/
  mem_snd : ∀ p, α p ∈ H₂ ↔ 0 ≤ p.2

/-- A homeomorphism of compact support that pushes down and moves the origin. -/
theorem exists_push_down : ∃ (P : ℂ × ℝ ≃ₜ ℂ × ℝ) (C : Set (ℂ × ℝ)), IsCompact C ∧
    (∀ p ∉ C, P p = p) ∧ (∀ p, (P p).2 ≤ p.2) ∧ (P 0).2 < 0 := by
  set a : ℂ → ℝ := fun w => max (1 - ‖w‖) 0 / 2
  set b : ℝ → ℝ := fun s => max (1 - |s|) 0
  have ha : ∀ w, 0 ≤ a w ∧ a w ≤ 1 / 2 := fun w =>
    ⟨by positivity, div_le_div_of_nonneg_right
      (max_le (by linarith [norm_nonneg w]) zero_le_one) two_pos.le⟩
  have hb : ∀ s, 0 ≤ b s ∧ b s ≤ 1 := fun s =>
    ⟨le_max_right _ _, max_le (by linarith [abs_nonneg s]) zero_le_one⟩
  have hP : Continuous fun p : ℂ × ℝ => (p.1, p.2 - a p.1 * b p.2) := by fun_prop
  have hout : ∀ p ∉ closedBall (0 : ℂ × ℝ) 1, (p.1, p.2 - a p.1 * b p.2) = p := fun p hp => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le,
      Real.norm_eq_abs] at hp
    refine Prod.ext rfl ?_
    rcases hp with h | h
    · simp [a, max_eq_right (sub_nonpos.2 h.le)]
    · simp [b, max_eq_right (sub_nonpos.2 h.le)]
  have hbij : Bijective fun p : ℂ × ℝ => (p.1, p.2 - a p.1 * b p.2) := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Prod.ext h1 (sub_eq_zero.1 (abs_eq_zero.1 ?_))
      simp only [show p.1 = q.1 from h1] at h2
      have h3 : |b p.2 - b q.2| ≤ |p.2 - q.2| :=
        (abs_max_sub_max_le_abs _ _ _).trans (by
          rw [sub_sub_sub_cancel_left, abs_sub_comm p.2]
          exact abs_abs_sub_abs_le _ _)
      have h4 : |p.2 - q.2| = a q.1 * |b p.2 - b q.2| := by
        rw [← abs_of_nonneg (ha q.1).1, ← abs_mul]
        congr 1
        linarith
      nlinarith [abs_nonneg (p.2 - q.2), (ha q.1).2, (ha q.1).1, abs_nonneg (b p.2 - b q.2)]
    · obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show p.2 ≤ p.2 + 1 by linarith)
        (f := fun s => s - a p.1 * b s) (by fun_prop) (show p.2 ∈ Icc _ _ from
          ⟨by nlinarith [(ha p.1).1, (hb p.2).1], by
            nlinarith [(ha p.1).1, (ha p.1).2, (hb (p.2 + 1)).2, (hb (p.2 + 1)).1]⟩)
      exact ⟨(p.1, s), Prod.ext rfl hs⟩
  have h := BorderedFloer.isHomeomorph_of_eq_self_off_compact hP hbij (isCompact_closedBall _ _)
    hout
  exact ⟨h.homeomorph _, _, isCompact_closedBall _ _, hout,
    fun p => sub_le_self _ (mul_nonneg (ha _).1 (hb _).1), by
      show (0 : ℝ) - a 0 * b 0 < 0
      norm_num [a, b]⟩

/-- Two charts that agree on the plane agree on the upper side near the origin, after a
homeomorphism that fixes the first set: push down along one chart and up again along the other. -/
theorem exists_push [T2Space M] (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hU : H₁ ∪ H₂ = univ)
    {α β : ℂ × ℝ → M} (hα : IsSideChart H₁ H₂ α) (hβ : IsSideChart H₁ H₂ β)
    (hαβ : ∀ w, α (w, 0) = β (w, 0)) :
    ∃ Λ : M ≃ₜ M, (∀ x ∈ H₁, Λ x = x) ∧ ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), 0 ≤ p.2 → Λ (α p) = β p := by
  -- the first chart above and the second one below
  let γ : ℂ × ℝ → M := fun p => if p.2 ≤ 0 then β p else α p
  have hγβ : ∀ p : ℂ × ℝ, p.2 ≤ 0 → γ p = β p := fun p hp => if_pos hp
  have hγα : ∀ p : ℂ × ℝ, 0 ≤ p.2 → γ p = α p := fun p hp => by
    rcases hp.eq_or_lt with h | h
    · rw [hγβ p h.ge, show p = (p.1, 0) from Prod.ext rfl h.symm, hαβ]
    · exact if_neg h.not_ge
  have hγ₁ : ∀ p, γ p ∈ H₁ ↔ p.2 ≤ 0 := fun p => by
    rcases le_total p.2 0 with h | h
    · rw [hγβ p h, hβ.mem_fst]
    · rw [hγα p h, hα.mem_fst]
  have hγ₂ : ∀ p, γ p ∈ H₂ ↔ 0 ≤ p.2 := fun p => by
    rcases le_total p.2 0 with h | h
    · rw [hγβ p h, hβ.mem_snd]
    · rw [hγα p h, hα.mem_snd]
  have hγ : IsOpenEmbedding γ := by
    refine .of_continuous_injective_isOpenMap
      (Continuous.if_le hβ.isOpenEmbedding.continuous hα.isOpenEmbedding.continuous continuous_snd
        continuous_const fun p hp => ?_) (fun p q h => ?_) fun U hUo => ?_
    · rw [show p = (p.1, 0) from Prod.ext rfl hp, hαβ]
    · rcases le_total p.2 0 with hp | hp
      · have hq := (hγ₁ q).1 (h ▸ (hγ₁ p).2 hp)
        rw [hγβ p hp, hγβ q hq] at h
        exact hβ.isOpenEmbedding.injective h
      · have hq := (hγ₂ q).1 (h ▸ (hγ₂ p).2 hp)
        rw [hγα p hp, hγα q hq] at h
        exact hα.isOpenEmbedding.injective h
    · have e : (γ '' U)ᶜ = H₁ ∩ (β '' U)ᶜ ∪ H₂ ∩ (α '' U)ᶜ := by
        ext x
        constructor
        · intro hx
          rcases hU.ge (mem_univ x) with h | h
          · refine .inl ⟨h, ?_⟩
            rintro ⟨p, hp, rfl⟩
            exact hx ⟨p, hp, hγβ p ((hβ.mem_fst p).1 h)⟩
          · refine .inr ⟨h, ?_⟩
            rintro ⟨p, hp, rfl⟩
            exact hx ⟨p, hp, hγα p ((hα.mem_snd p).1 h)⟩
        · rintro (⟨h, hx⟩ | ⟨h, hx⟩) ⟨p, hp, rfl⟩
          · exact hx ⟨p, hp, (hγβ p ((hγ₁ p).1 h)).symm⟩
          · exact hx ⟨p, hp, (hγα p ((hγ₂ p).1 h)).symm⟩
      rw [← isClosed_compl_iff, e]
      exact (h₁.inter (hβ.isOpenEmbedding.isOpenMap U hUo).isClosed_compl).union
        (h₂.inter (hα.isOpenEmbedding.isOpenMap U hUo).isClosed_compl)
  -- the push along both charts
  obtain ⟨P, C, hC, hPC, hPle, hP0⟩ := exists_push_down
  obtain ⟨Γ, hΓ, hΓ'⟩ := Knot.exists_homeomorph_of_isOpenEmbedding hγ P hC hPC
  obtain ⟨B, hB, hB'⟩ := Knot.exists_homeomorph_of_isOpenEmbedding hβ.isOpenEmbedding P hC hPC
  have key : ∀ p, (P p).2 ≤ 0 → (Γ.trans B.symm) (γ p) = β p := fun p hp => by
    rw [Homeomorph.trans_apply, hΓ, hγβ _ hp, ← hB, B.symm_apply_apply]
  refine ⟨Γ.trans B.symm, fun x hx => ?_, ?_⟩
  · by_cases h : x ∈ range β
    · obtain ⟨p, rfl⟩ := h
      have hp := (hβ.mem_fst p).1 hx
      conv_lhs => rw [← hγβ p hp]
      exact key p ((hPle p).trans hp)
    · have h' : x ∉ range γ := by
        rintro ⟨p, rfl⟩
        exact h ⟨p, (hγβ p ((hγ₁ p).1 hx)).symm⟩
      rw [Homeomorph.trans_apply, hΓ' x h', Homeomorph.symm_apply_eq, hB' x h]
  · have hc : Continuous fun p => (P p).2 := continuous_snd.comp P.continuous
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hP0)] with p hp h0
    rw [← hγα p h0]
    exact key p hp.le

/-- A homeomorphism that fixes the points of one set keeps both. -/
theorem mem_iff_of_fixes (hU : H₁ ∪ H₂ = univ) {Λ : M ≃ₜ M} (h : ∀ x ∈ H₁, Λ x = x) (x : M) :
    (Λ x ∈ H₁ ↔ x ∈ H₁) ∧ (Λ x ∈ H₂ ↔ x ∈ H₂) := by
  have h1 : Λ x ∈ H₁ ↔ x ∈ H₁ :=
    ⟨fun hx => Λ.injective (h _ hx) ▸ hx, fun hx => (h x hx).symm ▸ hx⟩
  refine ⟨h1, ?_⟩
  by_cases hx : x ∈ H₁
  · rw [h x hx]
  · exact iff_of_true ((hU.ge (mem_univ _)).resolve_left (mt h1.1 hx))
      ((hU.ge (mem_univ _)).resolve_left hx)

namespace IsSideChart

variable {α β : ℂ × ℝ → M}

/-- A homeomorphism that keeps both sets takes charts to charts. -/
theorem comp_homeomorph (hα : IsSideChart H₁ H₂ α) {Λ : M ≃ₜ M}
    (h : ∀ x, (Λ x ∈ H₁ ↔ x ∈ H₁) ∧ (Λ x ∈ H₂ ↔ x ∈ H₂)) : IsSideChart H₁ H₂ (Λ ∘ α) where
  isOpenEmbedding := Λ.isOpenEmbedding.comp hα.isOpenEmbedding
  mem_fst p := (h _).1.trans (hα.mem_fst p)
  mem_snd p := (h _).2.trans (hα.mem_snd p)

/-- A chart may be restricted along an open embedding of the plane. -/
theorem comp_prodMap (hα : IsSideChart H₁ H₂ α) {b : ℂ → ℂ} (hb : IsOpenEmbedding b) :
    IsSideChart H₁ H₂ (α ∘ Prod.map b id) where
  isOpenEmbedding := hα.isOpenEmbedding.comp (hb.prodMap .id)
  mem_fst _ := hα.mem_fst _
  mem_snd _ := hα.mem_snd _

/-- A chart upside down is one for the two sets in the other order. -/
theorem flip (hα : IsSideChart H₁ H₂ α) : IsSideChart H₂ H₁ (α ∘ Prod.map id Neg.neg) where
  isOpenEmbedding := hα.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
  mem_fst p := (hα.mem_snd _).trans (by simp)
  mem_snd p := (hα.mem_fst _).trans (by simp)

/-- The same for charts that agree on the plane near the origin only. -/
theorem exists_push_local [T2Space M] (hα : IsSideChart H₁ H₂ α) (hβ : IsSideChart H₁ H₂ β)
    (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hU : H₁ ∪ H₂ = univ)
    (hαβ : ∀ᶠ w in 𝓝 (0 : ℂ), α (w, 0) = β (w, 0)) :
    ∃ Λ : M ≃ₜ M, (∀ x ∈ H₁, Λ x = x) ∧ ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), 0 ≤ p.2 → Λ (α p) = β p := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hαβ
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hb := b.isOpenEmbedding hbs
  have hs : IsOpenEmbedding (Prod.map b id : ℂ × ℝ → ℂ × ℝ) := hb.prodMap .id
  obtain ⟨Λ, hΛ, hp⟩ := exists_push h₁ h₂ hU (hα.comp_prodMap hb) (hβ.comp_prodMap hb) fun w =>
    hball _ (OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ ▸ b.map_source (hbs ▸ mem_univ w))
  refine ⟨Λ, hΛ, ?_⟩
  have h0 : (Prod.map b id : ℂ × ℝ → ℂ × ℝ) 0 = 0 :=
    Prod.ext (OpenPartialHomeomorph.univBall_apply_zero _ _) rfl
  rw [← h0, ← hs.map_nhds_eq, eventually_map]
  exact hp

/-- Two charts that agree on the plane near the origin agree near it, after a homeomorphism that
keeps both sets. -/
theorem exists_match_of_eventuallyEq [T2Space M] (hα : IsSideChart H₁ H₂ α)
    (hβ : IsSideChart H₁ H₂ β) (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hU : H₁ ∪ H₂ = univ)
    (hαβ : ∀ᶠ w in 𝓝 (0 : ℂ), α (w, 0) = β (w, 0)) :
    ∃ Λ : M ≃ₜ M, (∀ x, (Λ x ∈ H₁ ↔ x ∈ H₁) ∧ (Λ x ∈ H₂ ↔ x ∈ H₂)) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), Λ (α p) = β p := by
  obtain ⟨Λ, hΛ, hp⟩ := hα.exists_push_local hβ h₁ h₂ hU hαβ
  have hΛ' := mem_iff_of_fixes hU hΛ
  have hU' : H₂ ∪ H₁ = univ := union_comm H₁ H₂ ▸ hU
  obtain ⟨Λ₂, hΛ₂, hp₂⟩ := (hα.comp_homeomorph hΛ').flip.exists_push_local hβ.flip h₂ h₁ hU' (by
    filter_upwards [hαβ] with w hw
    show Λ (α (w, -0)) = β (w, -0)
    rw [neg_zero, hΛ _ ((hα.mem_fst _).2 le_rfl), hw])
  have hΛ₂' := mem_iff_of_fixes hU' hΛ₂
  refine ⟨Λ.trans Λ₂, fun x => ⟨(hΛ₂' _).2.trans (hΛ' x).1, (hΛ₂' _).1.trans (hΛ' x).2⟩, ?_⟩
  have hc : Tendsto (Prod.map id Neg.neg : ℂ × ℝ → ℂ × ℝ) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMap continuous_neg).tendsto' _ _ (Prod.ext rfl neg_zero)
  filter_upwards [hp, hc.eventually hp₂] with p h1 h2
  have hf : Prod.map id Neg.neg (Prod.map id Neg.neg p) = p := Prod.ext rfl (neg_neg p.2)
  rcases le_total p.2 0 with h | h
  · have h3 := h2 (neg_nonneg.2 h)
    rwa [comp_apply, comp_apply, comp_apply, hf] at h3
  · rw [Homeomorph.trans_apply, h1 h]
    exact hΛ₂ _ ((hβ.mem_snd p).2 h)

/-- The same for charts that differ on the plane by a homeomorphism of compact support. -/
theorem exists_match_of_plane [T2Space M] (hα : IsSideChart H₁ H₂ α)
    (hβ : IsSideChart H₁ H₂ β) (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hU : H₁ ∪ H₂ = univ)
    (g : ℂ ≃ₜ ℂ) {B : ℝ} (hg : ∀ w, B ≤ ‖w‖ → g w = w)
    (hαβ : ∀ᶠ w in 𝓝 (0 : ℂ), β (g w, 0) = α (w, 0)) :
    ∃ Λ : M ≃ₜ M, (∀ x, (Λ x ∈ H₁ ↔ x ∈ H₁) ∧ (Λ x ∈ H₂ ↔ x ∈ H₂)) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), Λ (α p) = β p := by
  obtain ⟨F, hF, hF0, hF1, hFB, -⟩ := BordismPresentation.Markings.exists_planeFamily g hg
  let τ : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one (1 - |s|)
  have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hK : Continuous fun p : ℂ × ℝ => (F (τ p.2) p.1, p.2) :=
    (hF.comp ((hτ.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
  have hKb : Bijective fun p : ℂ × ℝ => (F (τ p.2) p.1, p.2) := by
    refine ⟨fun p q h => ?_, fun p => ⟨((F (τ p.2)).symm p.1, p.2), by simp⟩⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    rw [h2] at h1
    exact Prod.ext ((F _).injective h1) h2
  have hC : IsCompact (closedBall (0 : ℂ) B ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hout : ∀ p ∉ closedBall (0 : ℂ) B ×ˢ Icc (-1 : ℝ) 1, (F (τ p.2) p.1, p.2) = p := by
    intro p hp
    rw [mem_prod, mem_closedBall_zero_iff, mem_Icc, ← abs_le, not_and_or, not_le, not_le] at hp
    refine Prod.ext ?_ rfl
    rcases hp with h | h
    · exact hFB _ _ h.le
    · have : τ p.2 = 0 := projIcc_of_le_left _ (by linarith)
      exact this ▸ hF0 _
  obtain ⟨Ξ, hΞ, hΞ'⟩ := Knot.exists_homeomorph_of_isOpenEmbedding hβ.isOpenEmbedding
    ((BorderedFloer.isHomeomorph_of_eq_self_off_compact hK hKb hC hout).homeomorph _) hC hout
  have hkeep : ∀ x, (Ξ x ∈ H₁ ↔ x ∈ H₁) ∧ (Ξ x ∈ H₂ ↔ x ∈ H₂) := fun x => by
    by_cases hx : x ∈ range β
    · obtain ⟨p, rfl⟩ := hx
      rw [hΞ, hβ.mem_fst, hβ.mem_fst, hβ.mem_snd, hβ.mem_snd]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [hΞ' x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hkeep' : ∀ x, (Ξ.symm x ∈ H₁ ↔ x ∈ H₁) ∧ (Ξ.symm x ∈ H₂ ↔ x ∈ H₂) := fun x => by
    simpa using (hkeep (Ξ.symm x)).imp Iff.symm Iff.symm
  obtain ⟨Λ, hΛ, hp⟩ := (hα.comp_homeomorph hkeep').exists_match_of_eventuallyEq hβ h₁ h₂ hU (by
    filter_upwards [hαβ] with w hw
    rw [comp_apply, Homeomorph.symm_apply_eq, hΞ, ← hw]
    have : τ 0 = 1 := projIcc_of_right_le _ (by simp)
    show β (g w, 0) = β (F (τ 0) w, 0)
    rw [this, hF1])
  exact ⟨Ξ.symm.trans Λ, fun x => ⟨(hΛ _).1.trans (hkeep' x).1, (hΛ _).2.trans (hkeep' x).2⟩, hp⟩

/-- **Two charts about one point agree near it**, up to a reflection and a homeomorphism that keeps
both sets. -/
theorem exists_match [T2Space M] (hα : IsSideChart H₁ H₂ α)
    (hβ : IsSideChart H₁ H₂ β) (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hU : H₁ ∪ H₂ = univ)
    (h0 : α 0 = β 0) :
    ∃ Λ : M ≃ₜ M, (∀ x, (Λ x ∈ H₁ ↔ x ∈ H₁) ∧ (Λ x ∈ H₂ ↔ x ∈ H₂)) ∧
      ((∀ᶠ p in 𝓝 (0 : ℂ × ℝ), Λ (α p) = β p) ∨
        ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), Λ (α (-conj p.1, p.2)) = β p) := by
  -- the first chart read in the second one, on the plane
  have hc : Continuous fun w : ℂ => α (w, 0) := hα.isOpenEmbedding.continuous.comp (by fun_prop)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hc.continuousAt.eventually
    (hβ.isOpenEmbedding.isOpen_range.mem_nhds (show α (0, 0) ∈ range β from ⟨0, h0.symm⟩)))
  set f : ℂ → ℂ × ℝ := fun w => invFun β (α (w, 0))
  have hf : ∀ w ∈ closedBall (0 : ℂ) r, β (f w) = α (w, 0) := fun w hw => invFun_eq (hball hw)
  have hf2 : ∀ w ∈ closedBall (0 : ℂ) r, f w = ((f w).1, 0) := fun w hw => by
    refine Prod.ext rfl (le_antisymm ((hβ.mem_fst _).1 ?_) ((hβ.mem_snd _).1 ?_)) <;> rw [hf w hw]
    exacts [(hα.mem_fst _).2 le_rfl, (hα.mem_snd _).2 le_rfl]
  have hfc : ContinuousOn f (closedBall 0 r) :=
    hβ.isOpenEmbedding.isInducing.continuousOn_iff.2 (hc.continuousOn.congr hf)
  have hfi : ∀ w ∈ closedBall (0 : ℂ) r, ∀ w' ∈ closedBall (0 : ℂ) r, (f w).1 = (f w').1 → w = w' :=
    fun w hw w' hw' h => by
      have h1 := hf w hw
      rw [hf2 w hw, h, ← hf2 w' hw', hf w' hw'] at h1
      exact (Prod.ext_iff.1 (hα.isOpenEmbedding.injective h1.symm)).1
  -- its extension to the plane
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, r * z ∈ closedBall (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  obtain ⟨Φ, hΦ⟩ := Diagram.StateKink.exists_homeomorph_extend (g := fun z => (f (r * z)).1)
    (continuous_fst.comp_continuousOn (hfc.comp (by fun_prop) hmem))
    fun z hz z' hz' h => mul_left_cancel₀ hr' (hfi _ (hmem z hz) _ (hmem z' hz') h)
  obtain ⟨g, B, hg, hfar⟩ := Homeomorph.exists_eqOn_closedBall
    ((Homeomorph.mulLeft₀ (r : ℂ) hr').symm.trans Φ) hr
  have hgf : ∀ w ∈ closedBall (0 : ℂ) r, β (g w, 0) = α (w, 0) := fun w hw => by
    have h1 : (r : ℂ)⁻¹ * w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rwa [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
        inv_mul_le_one₀ hr]
    have h2 : g w = (f w).1 := by
      rw [hg w (mem_closedBall_zero_iff.1 hw)]
      exact (hΦ h1).trans (congrArg (fun z => (f z).1) (mul_inv_cancel_left₀ hr' w))
    rw [h2, ← hf2 w hw, hf w hw]
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ closedBall (0 : ℂ) r := closedBall_mem_nhds 0 hr
  rcases hfar with h | h
  · obtain ⟨Λ, hΛ, hp⟩ := hα.exists_match_of_plane hβ h₁ h₂ hU g h (hnear.mono hgf)
    exact ⟨Λ, hΛ, .inl hp⟩
  · obtain ⟨Λ, hΛ, hp⟩ := exists_match_of_plane
      (hα.comp_prodMap Homeomorph.reflectRe.isOpenEmbedding) hβ h₁ h₂ hU
      (Homeomorph.reflectRe.trans g) (B := B)
      (fun w hw => by
        rw [Homeomorph.trans_apply, h _ (by simpa using hw)]
        simp)
      (hnear.mono fun w hw => hgf _ (by simpa using hw))
    exact ⟨Λ, hΛ, .inr hp⟩

end IsSideChart

/-- A homeomorphism of compact support that shrinks a ball along the lines through the origin. -/
theorem exists_shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {R : ℝ}
    (hR : 0 < R) {N : Set E} (hN : N ∈ 𝓝 0) :
    ∃ (S : E ≃ₜ E) (C : Set E) (κ : ℝ → ℝ), IsCompact C ∧ (∀ p ∉ C, S p = p) ∧ (∀ t, 0 < κ t) ∧
      (∀ p, S p = κ ‖p‖ • p) ∧ ∀ p ∈ closedBall (0 : E) R, S p ∈ N := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  set ε := min 1 (δ / (2 * R))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  set κ : ℝ → ℝ := fun t => ε + (1 - ε) * max 0 (min (t / R - 1) 1)
  have hκc : Continuous κ := by fun_prop
  have hκε : ∀ t, ε ≤ κ t := fun t =>
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hε1) (le_max_left _ _))
  have hκ0 : ∀ t, 0 < κ t := fun t => hε.trans_le (hκε t)
  have hκ1 : ∀ t, κ t ≤ 1 := fun t => by
    have : max 0 (min (t / R - 1) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hε1)
    simp only [κ]
    linarith
  have hκm : Monotone κ := fun s t h => by
    have : s / R ≤ t / R := div_le_div_of_nonneg_right h hR.le
    exact add_le_add_right (mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (min_le_min (by linarith) le_rfl)) (sub_nonneg.2 hε1)) _
  have hmono : StrictMonoOn (fun t => κ t * t) (Ici 0) := fun s hs t _ h =>
    (mul_le_mul_of_nonneg_right (hκm h.le) hs).trans_lt (mul_lt_mul_of_pos_left h (hκ0 t))
  have hn : ∀ p : E, ‖κ ‖p‖ • p‖ = κ ‖p‖ * ‖p‖ := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (hκ0 _).le]
  have hb : Bijective fun p : E => κ ‖p‖ • p := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have h1 : ‖p‖ = ‖q‖ := hmono.injOn (norm_nonneg p) (norm_nonneg q) (by
        have := congrArg norm h
        rwa [hn, hn] at this)
      simp only [h1] at h
      exact smul_right_injective E (hκ0 _).ne' h
    · rcases eq_or_ne q 0 with rfl | hq
      · exact ⟨0, by simp⟩
      have hq0 := norm_pos_iff.2 hq
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc (show ‖q‖ ≤ ‖q‖ / ε from
        le_div_self hq0.le hε hε1) (f := fun t => κ t * t) (by fun_prop)
        (show ‖q‖ ∈ Icc _ _ from ⟨mul_le_of_le_one_left hq0.le (hκ1 _), by
          rw [← mul_div_assoc, le_div_iff₀ hε, mul_comm]
          exact mul_le_mul_of_nonneg_right (hκε _) hq0.le⟩)
      have ht0 : 0 ≤ t := hq0.le.trans ht.1
      have e : ‖(t / ‖q‖) • q‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hq0.ne']
      refine ⟨(t / ‖q‖) • q, ?_⟩
      show κ ‖(t / ‖q‖) • q‖ • (t / ‖q‖) • q = q
      rw [e, smul_smul, ← mul_div_assoc, show κ t * t = ‖q‖ from h, div_self hq0.ne', one_smul]
  have hout : ∀ p ∉ closedBall (0 : E) (2 * R), κ ‖p‖ • p = p := fun p hp => by
    rw [mem_closedBall_zero_iff, not_le] at hp
    have h1 : 1 ≤ ‖p‖ / R - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hR]
      linarith
    have h2 : κ ‖p‖ = 1 := by simp [κ, min_eq_right h1]
    rw [h2, one_smul]
  have hcont : Continuous fun p : E => κ ‖p‖ • p := by fun_prop
  refine ⟨(BorderedFloer.isHomeomorph_of_eq_self_off_compact hcont hb (isCompact_closedBall _ _)
    hout).homeomorph _, _, κ, isCompact_closedBall _ _, hout, hκ0, fun p => rfl, fun p hp => ?_⟩
  rw [mem_closedBall_zero_iff] at hp
  have h1 : κ ‖p‖ = ε := by
    have : ‖p‖ / R - 1 ≤ 0 := sub_nonpos.2 ((div_le_one hR).2 hp)
    simp [κ, max_eq_left ((min_le_left _ _).trans this)]
  refine hball (mem_ball_zero_iff.2 ?_)
  show ‖κ ‖p‖ • p‖ < δ
  rw [hn, h1]
  have h2 : ε * R ≤ δ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (2 * R))) hR.le
    have e : δ / (2 * R) * R = δ / 2 := by field_simp
    exact this.trans e.le
  nlinarith [mul_le_mul_of_nonneg_left hp hε.le]

/-- **A symmetric bounded set has equivalent images** in two charts about one point: a homeomorphism
that keeps both sets takes one image to the other. -/
theorem IsSideChart.exists_image_eq [T2Space M] {α β : ℂ × ℝ → M} (hα : IsSideChart H₁ H₂ α)
    (hβ : IsSideChart H₁ H₂ β) (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hU : H₁ ∪ H₂ = univ)
    (h0 : α 0 = β 0) {W : Set (ℂ × ℝ)} (hW : Bornology.IsBounded W)
    (hr : ∀ p ∈ W, (-conj p.1, p.2) ∈ W) :
    ∃ Λ : M ≃ₜ M, (∀ x, (Λ x ∈ H₁ ↔ x ∈ H₁) ∧ (Λ x ∈ H₂ ↔ x ∈ H₂)) ∧ Λ '' (α '' W) = β '' W := by
  obtain ⟨Λ, hΛ, hp⟩ := hα.exists_match hβ h₁ h₂ hU h0
  obtain ⟨R, hR, hWR⟩ := hW.subset_closedBall_lt 0 0
  -- the reflection, or the identity
  obtain ⟨ρ, hρW, hρ, hN⟩ : ∃ ρ : ℂ × ℝ → ℂ × ℝ, (∀ p ∈ W, ρ p ∈ W ∧ ρ (ρ p) = p) ∧
      (∀ (c : ℝ) p, ρ (c • p) = c • ρ p ∧ ‖ρ p‖ = ‖p‖) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), Λ (α (ρ p)) = β p := by
    rcases hp with hp | hp
    · exact ⟨id, fun p hp => ⟨hp, rfl⟩, fun c p => ⟨rfl, rfl⟩, hp⟩
    · refine ⟨fun p => (-conj p.1, p.2), fun p hp => ⟨hr p hp, by simp⟩, fun c p => ⟨?_, ?_⟩, hp⟩
      · simp
      · simp [Prod.norm_def]
  obtain ⟨S, C, κ, hC, hSC, hκ, hS, hSN⟩ := exists_shrink hR hN
  obtain ⟨A, hA, hA'⟩ := Knot.exists_homeomorph_of_isOpenEmbedding hα.isOpenEmbedding S hC hSC
  obtain ⟨B, hB, hB'⟩ := Knot.exists_homeomorph_of_isOpenEmbedding hβ.isOpenEmbedding S hC hSC
  have hS2 : ∀ p, ((S p).2 ≤ 0 ↔ p.2 ≤ 0) ∧ (0 ≤ (S p).2 ↔ 0 ≤ p.2) := fun p => by
    rw [hS, Prod.smul_snd, smul_eq_mul]
    exact ⟨by rw [← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left (hκ _), neg_nonneg],
      mul_nonneg_iff_of_pos_left (hκ _)⟩
  have hkeep : ∀ {γ : ℂ × ℝ → M} {G : M ≃ₜ M}, IsSideChart H₁ H₂ γ → (∀ p, G (γ p) = γ (S p)) →
      (∀ x ∉ range γ, G x = x) → ∀ x, (G x ∈ H₁ ↔ x ∈ H₁) ∧ (G x ∈ H₂ ↔ x ∈ H₂) := by
    intro γ G hγ hG hG' x
    by_cases hx : x ∈ range γ
    · obtain ⟨p, rfl⟩ := hx
      rw [hG, hγ.mem_fst, hγ.mem_fst, hγ.mem_snd, hγ.mem_snd]
      exact hS2 p
    · rw [hG' x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hAk := hkeep hα hA hA'
  have hBk : ∀ x, (B.symm x ∈ H₁ ↔ x ∈ H₁) ∧ (B.symm x ∈ H₂ ↔ x ∈ H₂) := fun x => by
    simpa using (hkeep hβ hB hB' (B.symm x)).imp Iff.symm Iff.symm
  have key : ∀ p ∈ W, (A.trans (Λ.trans B.symm)) (α p) = β (ρ p) := fun p hp => by
    have h1 : ρ (S (ρ p)) = S p := by
      rw [hS, hS, (hρ 0 p).2, (hρ _ _).1, (hρW p hp).2]
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hA, ← h1, hSN _ (hWR (hρW p hp).1), ← hB,
      B.symm_apply_apply]
  refine ⟨A.trans (Λ.trans B.symm), fun x => ⟨(hBk _).1.trans ((hΛ _).1.trans (hAk x).1),
    (hBk _).2.trans ((hΛ _).2.trans (hAk x).2)⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨ρ p, (hρW p hp).1, (key p hp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨ρ p, (hρW p hp).1, rfl⟩, by rw [key _ (hρW p hp).1, (hρW p hp).2]⟩

end Published2.Links.SideChart

end
