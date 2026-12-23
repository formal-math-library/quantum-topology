/-
Two ends of curves at a puncture, read on the surface.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneCurves
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneDisc

/-!
# Two ends at a puncture

Let two ends of a multicurve meet at a puncture.  Joining them past the puncture on either side
gives two further multicurves.  In the classical limit the sum of their classes is the variable of
the puncture times the class of the first one.  This is the relation of Roger and Yang at a
puncture, for curves that lie on the surface.

## Main definitions and results

* `FurtherTheory.RogerYang.IsTwoEnds K ψ κ₁ κ₂ t₁ t₂`: in the disc `ψ` the curves are two ends at
  its centre.
* `FurtherTheory.RogerYang.IsEndsTriple o v γ γl γr`: two ends joined on both sides of `v`.
* `FurtherTheory.RogerYang.ForgetsHeights.smul_mk_link_eq_add`: the relation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {H : Fin n ⊕ Fin m → ℝ → ℝ}
  {K' : Fin n' ⊕ Fin m' → ℝ → Sbar} {H' : Fin n' ⊕ Fin m' → ℝ → ℝ} {ψ : ℝ × ℝ → Sbar} {r : ℝ}

/-- In the disc `ψ` the curves run simply along the first axis, from both sides to the centre of the
disc, where they end: `κ₁` at the parameter `t₁` and `κ₂` at the parameter `t₂`. -/
structure IsTwoEnds (K : Fin n ⊕ Fin m → ℝ → Sbar) (ψ : ℝ × ℝ → Sbar) (κ₁ κ₂ : Fin n ⊕ Fin m)
    (t₁ t₂ : ℝ) : Prop where
  image : ∀ p ∈ planeSquare 3,
    (∃ κ, ∃ t ∈ coreDom (n := n) (m := m) κ, K κ t = ψ p) ↔ p.2 = 0
  simple : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
    K κ t = K κ' t' → K κ t ∈ ψ '' planeSquare 3 → K κ t ≠ ψ (0, 0) → SameParam κ κ' t t'
  mem₁ : t₁ ∈ coreDom (n := n) (m := m) κ₁
  mem₂ : t₂ ∈ coreDom (n := n) (m := m) κ₂
  eq_center_iff : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ,
    K κ t = ψ (0, 0) ↔ κ = κ₁ ∧ t = t₁ ∨ κ = κ₂ ∧ t = t₂
  left : ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ₁] t₁, ∃ x ∈ Icc (-3 : ℝ) 0, K κ₁ s = ψ (x, 0)
  right : ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ₂] t₂, ∃ x ∈ Icc (0 : ℝ) 3, K κ₂ s = ψ (x, 0)

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- In a disc around the puncture `v` the multicurve `γ` is two ends at `v`, and `γl` and `γr` join
these ends past `v` on its two sides.  The three multicurves agree outside the disc. -/
def IsEndsTriple (o : Manifold.Orientation (𝓡 2) Sbar) (v : Sbar) (γ γl γr : Multicurve V) : Prop :=
  ∃ ψ : ℝ × ℝ → Sbar, IsPunctureBall o V v (fun p => (ψ (p 0, p 1), p 2)) ∧
    (∃ κ₁ κ₂ t₁ t₂, IsTwoEnds γ.curve ψ κ₁ κ₂ t₁ t₂) ∧
    IsSmoothed γl.curve ψ {p | p.2 = Skein.hill p.1} ∧ IsSmoothed γr.curve ψ {p | p.2 = -Skein.hill p.1} ∧
    AgreeOff (ψ '' planeSquare 2) γ.curve γl.curve ∧
    AgreeOff (ψ '' planeSquare 2) γ.curve γr.curve

variable {o : Manifold.Orientation (𝓡 2) Sbar}

/-- The heights of the two ends. -/
theorem IsTwoEnds.exists_isLift {κ₁ κ₂ : Fin n ⊕ Fin m} {t₁ t₂ : ℝ} (h : IsTwoEnds K ψ κ₁ κ₂ t₁ t₂)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2)) (hv : ψ (0, 0) ∈ V)
    (hK : IsShadow V K) (hK' : IsShadow V K') (hf : (multiplePoints K).Finite)
    (hf' : (multiplePoints K').Finite) (h' : IsLift K' H' (1 / 4))
    (ha : AgreeOff (ψ '' planeSquare 2) K K')
    (hH : ∀ p ∈ planeSquare 3, ∀ z ∈ heightsOver K' H' (ψ p),
      z = 1 - 2 * Real.smoothTransition ((p.1 + 1) / 2)) :
    ∃ H, IsLift K H (1 / 4) ∧ (∀ p ∈ planeSquare 3, ∀ z, z ∈ heightsOver K H (ψ p) ↔
      p.2 = 0 ∧ (p.1 ≤ 0 ∧ z = 1 ∨ 0 ≤ p.1 ∧ z = -1)) ∧
      ∀ x ∉ ψ '' planeSquare 2, heightsOver K H x = heightsOver K' H' x := by
  classical
  have hinj := injOn_disc hψ
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ planeSquare 3 := by constructor <;> constructor <;> norm_num
  have hax : ∀ x ∈ Icc (-3 : ℝ) 3, (x, (0 : ℝ)) ∈ planeSquare 3 := fun x hx => ⟨hx, h0.2⟩
  -- the two sides of the disc
  let L : Set Sbar := ψ '' (Ioo (-3) 0 ×ˢ Ioo (-3) 3)
  let R : Set Sbar := ψ '' (Ioo 0 3 ×ˢ Ioo (-3) 3)
  let O : Set Sbar := ψ '' (Ioo (-3) 3 ×ˢ Ioo (-3) 3)
  have hL : IsOpen L := isOpen_image_disc hψ (isOpen_Ioo.prod isOpen_Ioo)
  have hR : IsOpen R := isOpen_image_disc hψ (isOpen_Ioo.prod isOpen_Ioo)
  have hO : IsOpen O := isOpen_image_disc hψ (isOpen_Ioo.prod isOpen_Ioo)
  have hO3 : Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 ⊆ planeSquare 3 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have h2O : planeSquare 2 ⊆ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 :=
    prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hmemL : ∀ p ∈ planeSquare 3, ψ p ∈ L → p.1 < 0 := by
    rintro p hp ⟨q, hq, e⟩
    exact hinj (hO3 ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩) hp e ▸ hq.1.2
  -- the two ends are different
  have hne : ¬(κ₂ = κ₁ ∧ t₂ = t₁) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨s, hs, ⟨x, hx, e⟩, y, hy, e'⟩ := ((hK.frequently_notMem
      (finite_singleton (ψ (0, 0))) h.mem₁).and_eventually (h.left.and h.right)).exists
    have hxy := hinj (hax x ⟨hx.1, by linarith [hx.2]⟩) (hax y ⟨by linarith [hy.1], hy.2⟩)
      (e.symm.trans e')
    have hxy' : x = y := congrArg Prod.fst hxy
    have hx0 : x = 0 := le_antisymm hx.2 (hxy' ▸ hy.1)
    exact hs (by rw [e, hx0]; rfl)
  have hc₁ : K κ₁ t₁ = ψ (0, 0) := (h.eq_center_iff _ _ h.mem₁).2 (.inl ⟨rfl, rfl⟩)
  have hc₂ : K κ₂ t₂ = ψ (0, 0) := (h.eq_center_iff _ _ h.mem₂).2 (.inr ⟨rfl, rfl⟩)
  -- the heights in the disc
  let P : Fin n ⊕ Fin m → ℝ → ℝ := fun κ t => if K κ t ∈ L ∨ κ = κ₁ ∧ t = t₁ then 1 else -1
  have hP₁ : P κ₁ t₁ = 1 := if_pos (.inr ⟨rfl, rfl⟩)
  have hP₂ : P κ₂ t₂ = -1 := if_neg (not_or.2 ⟨fun hc => (hmemL _ h0 (hc₂ ▸ hc)).false, hne⟩)
  have hPneg : ∀ κ t, ∀ p ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3, K κ t = ψ p → p.1 < 0 →
      P κ t = 1 := fun κ t p hp e hlt => if_pos (.inl ⟨p, ⟨⟨hp.1.1, hlt⟩, hp.2⟩, e.symm⟩)
  have hPpos : ∀ κ t, ∀ p ∈ planeSquare 3, K κ t = ψ p → 0 < p.1 → P κ t = -1 := by
    refine fun κ t p hp e hlt => if_neg (not_or.2 ⟨fun hc => (hmemL p hp (e ▸ hc)).not_gt hlt, ?_⟩)
    rintro ⟨rfl, rfl⟩
    exact hlt.ne' (congrArg Prod.fst (hinj hp h0 (e.symm.trans hc₁)))
  have hstep : ∀ p ∈ planeSquare 3, p ∉ planeSquare 2 → p.2 = 0 →
      p.1 < -2 ∧ 1 - 2 * Real.smoothTransition ((p.1 + 1) / 2) = 1 ∨
      2 < p.1 ∧ 1 - 2 * Real.smoothTransition ((p.1 + 1) / 2) = -1 := by
    intro p hp hp2 hp0
    by_cases h1 : p.1 < -2
    · exact .inl ⟨h1, by rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num⟩
    · have h2 : 2 < p.1 := by
        by_contra h2
        exact hp2 ⟨⟨not_lt.1 h1, not_lt.1 h2⟩, by rw [hp0]; constructor <;> norm_num⟩
      exact .inr ⟨h2, by rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num⟩
  have hcont : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t ∈ ψ '' planeSquare 2 →
      ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ] t, P κ s = P κ t := by
    rintro κ t ht ⟨p, hp, e⟩
    have hp3 := hO3 (h2O hp)
    have hp0 : p.2 = 0 := (h.image p hp3).1 ⟨κ, t, ht, e.symm⟩
    have hKt := (hK.contMDiffOn κ).continuousOn t ht
    rcases lt_trichotomy p.1 0 with h1 | h1 | h1
    · rw [hPneg κ t p (h2O hp) e.symm h1]
      filter_upwards [hKt.eventually (hL.mem_nhds (e ▸ ⟨p, ⟨⟨(h2O hp).1.1, h1⟩, (h2O hp).2⟩, rfl⟩))]
        with s hs
      exact if_pos (.inl hs)
    · have hpc : p = (0, 0) := Prod.ext h1 hp0
      have hnear : ∀ t₀ t' : ℝ, ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ] t₀, s = t' → t' = t₀ := by
        intro t₀ t'
        by_cases h2 : t' = t₀
        · exact Eventually.of_forall fun _ _ => h2
        · exact ((isOpen_ne.eventually_mem (Ne.symm h2)).filter_mono nhdsWithin_le_nhds).mono
            fun s hs h3 => absurd h3 hs
      rcases (h.eq_center_iff κ t ht).1 (hpc ▸ e.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hP₁]
        filter_upwards [h.left, hnear t t₂, self_mem_nhdsWithin,
          hKt.eventually (hO.mem_nhds (e ▸ ⟨p, h2O hp, rfl⟩))] with s ⟨x, hx, ex⟩ h2 hsd hsO
        rcases hx.2.eq_or_lt with rfl | hx0
        · rcases (h.eq_center_iff κ s hsd).1 ex with ⟨-, rfl⟩ | ⟨-, h3⟩
          · exact hP₁
          · rw [h3, h2 h3, hP₁]
        · obtain ⟨q, hq, e'⟩ := hsO
          have hqx := hinj (hO3 hq) (hax x ⟨hx.1, by linarith⟩) (e'.trans ex)
          exact hPneg κ s q hq e'.symm (hqx ▸ hx0)
      · rw [hP₂]
        filter_upwards [h.right, hnear t t₁, self_mem_nhdsWithin] with s ⟨x, hx, ex⟩ h2 hsd
        rcases hx.1.eq_or_lt with rfl | hx0
        · rcases (h.eq_center_iff κ s hsd).1 ex with ⟨-, h3⟩ | ⟨-, rfl⟩
          · rw [h3, h2 h3, hP₂]
          · exact hP₂
        · exact hPpos κ s _ (hax x ⟨by linarith, hx.2⟩) ex hx0
    · rw [hPpos κ t p hp3 e.symm h1]
      filter_upwards [hKt.eventually (hR.mem_nhds (e ▸ ⟨p, ⟨⟨h1, (h2O hp).1.2⟩, (h2O hp).2⟩, rfl⟩))]
        with s hs
      obtain ⟨q, hq, e'⟩ := hs
      exact hPpos κ s q (hO3 ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩) e'.symm hq.1.1
  have hκ₁ : ∀ i, (.inl i : Fin n ⊕ Fin m) ≠ κ₁ := by
    rintro i rfl
    exact hK.notMem i t₁ (hc₁ ▸ hv)
  have hfit : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t ∈ ψ '' planeSquare 2 →
      ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ] t, K κ s ∉ ψ '' planeSquare 2 →
        ∀ z ∈ heightsOver K' H' (K κ s), z = P κ s := by
    intro κ t ht htD
    filter_upwards [((hK.contMDiffOn κ).continuousOn t ht).eventually
      (hO.mem_nhds (image_mono h2O htD)), self_mem_nhdsWithin] with s ⟨p, hp, e⟩ hsd hsD z hz
    have hp0 : p.2 = 0 := (h.image p (hO3 hp)).1 ⟨κ, s, hsd, e.symm⟩
    rw [← e] at hz
    rw [hH p (hO3 hp) z hz]
    rcases hstep p (hO3 hp) (fun hp2 => hsD ⟨p, hp2, e⟩) hp0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, hPneg κ s p hp e.symm (by linarith)]
    · rw [h2, hPpos κ s p (hO3 hp) e.symm (by linarith)]
  have hsep : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
      K κ t = K κ' t' → ¬SameParam κ κ' t t' → K κ t ∈ ψ '' planeSquare 2 →
        2 * (1 / 4) < |P κ t - P κ' t'| := by
    intro κ κ' t ht t' ht' e hs htD
    have hc : K κ t = ψ (0, 0) := by
      by_contra hc
      exact hs (h.simple κ κ' t ht t' ht' e (image_mono (h2O.trans hO3) htD) hc)
    rcases (h.eq_center_iff κ t ht).1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (h.eq_center_iff κ' t' ht').1 (e ▸ hc) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd .rfl hs
    · rw [hP₁, hP₂]
      norm_num
    · rw [hP₁, hP₂]
      norm_num
    · exact absurd .rfl hs
  obtain ⟨H, h1, h2, h3⟩ := h'.exists_transport hK hK' hf hf' (isClosed_image_planeSquare hψ 2)
    ha.1 ha.2 (P := P) (fun κ t ht htD => ⟨contDiffWithinAt_const.congr_of_eventuallyEq
      (hcont κ t ht htD) rfl, hfit κ t ht htD⟩) (fun i t => by simp [P, hK.periodic i t, hκ₁]) hsep
  refine ⟨H, h1, fun p hp z => ?_, h3⟩
  by_cases hpD : p ∈ planeSquare 2
  · constructor
    · rintro ⟨κ, t, ht, e, rfl⟩
      have hp0 : p.2 = 0 := (h.image p hp).1 ⟨κ, t, ht, e⟩
      rw [h2 κ t (e ▸ ⟨p, hpD, rfl⟩)]
      refine ⟨hp0, ?_⟩
      rcases lt_trichotomy p.1 0 with h4 | h4 | h4
      · exact .inl ⟨h4.le, hPneg κ t p (h2O hpD) e h4⟩
      · rcases (h.eq_center_iff κ t ht).1 (e.trans (congrArg ψ (Prod.ext h4 hp0))) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨h4.le, hP₁⟩
        · exact .inr ⟨h4.ge, hP₂⟩
      · exact .inr ⟨h4.le, hPpos κ t p hp e h4⟩
    · rintro ⟨hp0, h4⟩
      obtain ⟨κ, t, ht, e⟩ := (h.image p hp).2 hp0
      have hHt := h2 κ t (e ▸ ⟨p, hpD, rfl⟩)
      have hc : p.1 = 0 → ψ (0, 0) = ψ p := fun h5 => congrArg ψ (Prod.ext h5.symm hp0.symm)
      rcases h4 with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
      · rcases h4.lt_or_eq with h5 | h5
        · exact ⟨κ, t, ht, e, hHt.trans (hPneg κ t p (h2O hpD) e h5)⟩
        · exact ⟨κ₁, t₁, h.mem₁, hc₁.trans (hc h5),
            (h2 κ₁ t₁ ((hc₁.trans (hc h5)) ▸ ⟨p, hpD, rfl⟩)).trans hP₁⟩
      · rcases h4.lt_or_eq with h5 | h5
        · exact ⟨κ, t, ht, e, hHt.trans (hPpos κ t p hp e h5)⟩
        · exact ⟨κ₂, t₂, h.mem₂, hc₂.trans (hc h5.symm),
            (h2 κ₂ t₂ ((hc₂.trans (hc h5.symm)) ▸ ⟨p, hpD, rfl⟩)).trans hP₂⟩
  · have hx : ψ p ∉ ψ '' planeSquare 2 := by
      rintro ⟨q, hq, e⟩
      exact hpD (hinj (hO3 (h2O hq)) hp e ▸ hq)
    have key : ∀ z ∈ heightsOver K H (ψ p),
        p.2 = 0 ∧ (p.1 < -2 ∧ z = 1 ∨ 2 < p.1 ∧ z = -1) := by
      intro z hz
      have hp0 : p.2 = 0 := by
        obtain ⟨κ, t, ht, e, -⟩ := hz
        exact (h.image p hp).1 ⟨κ, t, ht, e⟩
      rw [hH p hp z (h3 _ hx ▸ hz)]
      exact ⟨hp0, hstep p hp hpD hp0⟩
    constructor
    · intro hz
      obtain ⟨hp0, h4 | h4⟩ := key z hz
      · exact ⟨hp0, .inl ⟨by linarith, h4.2⟩⟩
      · exact ⟨hp0, .inr ⟨by linarith, h4.2⟩⟩
    · rintro ⟨hp0, h4⟩
      obtain ⟨κ, t, ht, e⟩ := (h.image p hp).2 hp0
      have h5 : H κ t ∈ heightsOver K H (ψ p) := ⟨κ, t, ht, e, rfl⟩
      have h6 : z = H κ t := by
        obtain ⟨-, h6 | h6⟩ := key _ h5 <;> rcases h4 with h4 | h4
        · rw [h4.2, h6.2]
        · linarith
        · linarith
        · rw [h4.2, h6.2]
      exact h6 ▸ h5

/-- The relation for two ends at a puncture of a link. -/
theorem smul_mk_of_isPunctureTriple (R : Type*) [CommRing R] (u : V → Rˣ) (v : V)
    {Lp Ll Lr : Link V} (h : IsPunctureTriple o v.1 Lp Ll Lr) :
    (u v : R) • ClassicalLimit.mk o R u Lp =
      ClassicalLimit.mk o R u Ll + ClassicalLimit.mk o R u Lr := by
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R (1 : Rˣ) u))).2
    (Submodule.subset_span (.inl (.inl (.inr ⟨v, Lp, Ll, Lr, h, rfl⟩))))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, inv_one, Units.val_one, one_smul,
    one_smul, sub_sub, sub_eq_zero] at h0
  refine e.injective ?_
  rw [map_smul, map_add, he, he, he]
  exact h0

/-- **The relation at a puncture.**  The variable of a puncture times the class of a multicurve with
two ends there is the sum of the classes of the two multicurves that join these ends past the
puncture. -/
theorem ForgetsHeights.smul_mk_link_eq_add [SigmaCompactSpace Sbar] {R : Type*} [CommRing R]
    {w : V → Rˣ} (hw : ForgetsHeights o R w) (v : V) {γ γl γr : Multicurve V}
    (h : IsEndsTriple o v.1 γ γl γr) :
    (w v : R) • ClassicalLimit.mk o R w γ.link =
      ClassicalLimit.mk o R w γl.link + ClassicalLimit.mk o R w γr.link := by
  obtain ⟨ψ, hball, ⟨κ₁, κ₂, t₁, t₂, he⟩, hl, hr, hal, har⟩ := h
  have hψ := hball.1
  have hv : ψ (0, 0) = v := by
    obtain ⟨-, ψ', f, -, hv', hφ, -⟩ := hball
    simpa using (congrArg Prod.fst (hφ 0)).trans (by simpa using hv')
  obtain ⟨g, hg, hgG⟩ := exists_contMDiff_eq_of_disc hψ
    (G := fun p => 1 - 2 * Real.smoothTransition ((p.1 + 1) / 2))
    (contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))))
  have h23 : ψ '' planeSquare 2 ⊆ ψ '' planeSquare 3 := image_mono
    (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num)))
  -- the three links
  obtain ⟨Hl, hLl, hHl⟩ := γl.isShadow.exists_isLift_eq γl.finite (isClosed_image_planeSquare hψ 3)
    (disjoint_left.2 <| by
      rintro _ hx ⟨κ, κ', t, ht, t', ht', rfl, e, hne⟩
      exact hne (hl.simple κ κ' t ht t' ht' e.symm hx)) hg (r := 1 / 4) (by norm_num)
  have hgl : ∀ x ∈ ψ '' planeSquare 3, ∀ z ∈ heightsOver γl.curve Hl x, z = g x := by
    rintro _ hx _ ⟨κ, t, ht, rfl, rfl⟩
    exact hHl κ t hx
  obtain ⟨H, hL, hH, hoff⟩ := he.exists_isLift hψ (hv ▸ v.2) γ.isShadow γl.isShadow γ.finite
    γl.finite hLl hal fun p hp z hz => (hgl _ ⟨p, hp, rfl⟩ z hz).trans (hgG p hp)
  obtain ⟨Hr, hLr, hgr, hoffr⟩ := hL.exists_isLift_of_isSmoothed hψ γr.isShadow γ.isShadow
    γr.finite γ.finite hr har.2 har.1 hg fun x hx hxD z hz => hgl x hx z (hoff x hxD ▸ hz)
  -- their parts in the ball
  have hres : ∀ {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {H : Fin n ⊕ Fin m → ℝ → ℝ} {e : ℝ},
      IsSmoothed K ψ {p | p.2 = e * Skein.hill p.1} →
      (∀ x ∈ ψ '' planeSquare 3, ∀ z ∈ heightsOver K H x, z = g x) → ∀ q ∈ standardBall,
        q ∈ punctureResolution e ↔ ∃ z ∈ heightsOver K H (ψ (q 0, q 1)), |q 2 - z| ≤ 1 / 4 := by
    intro n m K H e hs hz q hq
    have hq3 := mem_planeSquare_of_mem_standardBall hq
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨κ, t, ht, e'⟩ := (hs.image _ hq3).2 h1
      refine ⟨H κ t, ⟨κ, t, ht, e', rfl⟩, ?_⟩
      rwa [hz _ ⟨_, hq3, rfl⟩ _ ⟨κ, t, ht, e', rfl⟩, hgG _ hq3]
    · rintro ⟨z, hz', h2⟩
      rw [hz _ ⟨_, hq3, rfl⟩ z hz', hgG _ hq3] at h2
      obtain ⟨κ, t, ht, e', -⟩ := hz'
      exact ⟨(hs.image _ hq3).1 ⟨κ, t, ht, e'⟩, h2⟩
  have hbound : ∀ {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {H : Fin n ⊕ Fin m → ℝ → ℝ},
      (∀ x ∈ ψ '' planeSquare 3, ∀ z ∈ heightsOver K H x, z = g x) →
        ∀ x ∈ ψ '' planeSquare 2, ∀ z ∈ heightsOver K H x, |z| + 1 / 4 ≤ 3 := by
    intro n m K H hz x hx z hz'
    obtain ⟨p, hp, rfl⟩ := h23 hx
    rw [hz _ ⟨p, hp, rfl⟩ z hz', hgG p hp]
    have h1 := Real.smoothTransition.nonneg ((p.1 + 1) / 2)
    have h2 := Real.smoothTransition.le_one ((p.1 + 1) / 2)
    have h3 := abs_le.2 (show 1 - 2 * Real.smoothTransition ((p.1 + 1) / 2) ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith, by linarith⟩)
    linarith
  have hbound' : ∀ x ∈ ψ '' planeSquare 2, ∀ z ∈ heightsOver γ.curve H x, |z| + 1 / 4 ≤ 3 := by
    intro x hx z hz
    obtain ⟨p, hp, rfl⟩ := h23 hx
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (hH p hp z).1 hz <;> norm_num
  rw [← hw.mk_link γ hL, ← hw.mk_link γl hLl, ← hw.mk_link γr hLr]
  refine smul_mk_of_isPunctureTriple R w v ⟨_, hball, ?_, ?_, ?_, ?_, ?_⟩
  · refine hL.link_inter_image_standardBall γ.isShadow fun q hq => ?_
    have hq3 := mem_planeSquare_of_mem_standardBall hq
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨1, (hH _ hq3 _).2 ⟨h1, .inl ⟨h2, rfl⟩⟩, h3⟩
      · exact ⟨-1, (hH _ hq3 _).2 ⟨h1, .inr ⟨h2, rfl⟩⟩, by rwa [sub_neg_eq_add]⟩
    · rintro ⟨z, hz, h3⟩
      obtain ⟨h1, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩ := (hH _ hq3 z).1 hz
      · exact .inl ⟨h1, h2, h3⟩
      · exact .inr ⟨h1, h2, by rwa [sub_neg_eq_add] at h3⟩
  · exact hLl.link_inter_image_standardBall γl.isShadow (hres (by simpa using hl) hgl)
  · exact hLr.link_inter_image_standardBall γr.isShadow (hres (by simpa using hr) hgr)
  · exact (hL.link_diff_image_standardBall_subset γ.isShadow γl.isShadow hLl hoff hbound').antisymm
      (hLl.link_diff_image_standardBall_subset γl.isShadow γ.isShadow hL
        (fun x hx => (hoff x hx).symm) (hbound hgl))
  · exact (hL.link_diff_image_standardBall_subset γ.isShadow γr.isShadow hLr
      (fun x hx => (hoffr x hx).symm) hbound').antisymm
      (hLr.link_diff_image_standardBall_subset γr.isShadow γ.isShadow hL hoffr (hbound hgr))

end FurtherTheory.RogerYang
