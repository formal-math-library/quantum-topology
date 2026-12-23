/-
Disjoint dual circles of one circle in a round position.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Arrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.EmbeddedBands

/-!
# Dual circles in a round position

Two disjoint circles dual to the circle of a cut become two arcs of the capped surface between the
two new points. After a turn of each circle near the circle of the cut they are opposite halves of
the core of a band.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.Dual.IsTurned`: turns near the circle of the cut;
* `FurtherProofs.FloerNaturality.Cut.Dual.IsRound`: the round position.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_isRound`;
* `FurtherProofs.FloerNaturality.Cut.Dual.IsTurned.birth_eq`: turns keep births.
-/

noncomputable section

open CategoryTheory Set Function Filter Topology Canon
open scoped Manifold ContDiff Real

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- The dual circle is carried to another one by a diffeomorphism that keeps the cut and is isotopic
to the identity before and after surgery. -/
def Cut.Dual.IsTurned (e d : K.Dual) : Prop :=
  ∃ (g : Diffeo F F) (h : Diffeo K.base K.base), K.Induces K g h ∧ g.IsTrivial ∧
    IsSmoothlyIsotopicToId (𝓡 2) (insert K.base.point K.cap.centres) h ∧
      g '' e.curve.range = d.curve.range

namespace Cut.Dual

variable {e e' d d' : K.Dual}

/-- One turn after another. -/
theorem IsTurned.trans (h : e.IsTurned e') (h' : e'.IsTurned d) : e.IsTurned d := by
  obtain ⟨g, k, hK, hg, hk, he⟩ := h
  obtain ⟨g', k', hK', hg', hk', he'⟩ := h'
  refine ⟨g.trans g', k.trans k', hK.trans hK', hg'.comp hg, hk'.comp hk, ?_⟩
  rw [← he', ← he, image_image]
  rfl

/-- Turns keep the class of the arc. -/
theorem IsTurned.exists_homotopic (h : e.IsTurned d) (a : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0))
    (ha : ∀ t, a t ∈ e.arc) : ∃ b : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0),
      a.Homotopic b ∧ ∀ t, b t ∈ d.arc := by
  obtain ⟨g, k, hK, -, ⟨Φ, -, hΦ, -, -, -, hw, h0, h1⟩, he⟩ := h
  have hk : ∀ z ∈ K.cap.centres, k z = z := fun z hz => (h1 z).symm.trans (hw 1 z (.inr hz))
  refine ⟨(a.map k.toDiffeomorph.continuous).cast (hk _ (.inl rfl)).symm (hk _ (.inr rfl)).symm,
    ⟨⟨⟨⟨fun z => Φ (z.1, a z.2), hΦ.continuous.comp (by fun_prop)⟩, fun t => h0 _, fun t => h1 _⟩,
      fun t x hx => ?_⟩⟩, fun t => ?_⟩
  · rcases hx with rfl | rfl
    · simpa using hw t _ (.inr (.inl rfl))
    · simpa using hw t _ (.inr (.inr rfl))
  · rw [← image_arc hK hk he]
    exact mem_image_of_mem k (ha t)

/-- Turns keep the class of the closed curve of two arcs. -/
theorem Near.of_isTurned {X : Body K.base} (h : e.Near X e') (he : e.IsTurned d)
    (he' : e'.IsTurned d') : d.Near X d' := by
  obtain ⟨u, a, a', ha, ha', hX⟩ := h
  obtain ⟨b, hab, hb⟩ := he.exists_homotopic a ha
  obtain ⟨b', hab', hb'⟩ := he'.exists_homotopic a' ha'
  refine ⟨u, b, b', hb, hb', ?_⟩
  rwa [← Path.Homotopic.Quotient.eq.2
    ((((Path.Homotopic.refl u).hcomp hab).hcomp hab'.symm₂).hcomp (.refl _))]

/-- Turns keep births. -/
theorem IsTurned.birth_eq {C : Type u} [Category.{v} C] {T : BendTheory C} (h : e.IsTurned d)
    (P : T.Pair K.base) : T.birth K e P = T.birth K d P := by
  obtain ⟨g, k, hK, hg, ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6, h7⟩, he⟩ := h
  have hk : k.IsTrivial := ⟨Φ, Ψ, h1, h2, h3, h4, fun t p hp => h5 t p (.inl hp), h6, h7⟩
  have h8 := BendTheory.Arrow.move_handle hK he ⟨P, 𝟙 (T.obj P)⟩
  rw [BendTheory.Arrow.move_of_isTrivial hg, BendTheory.Arrow.move_of_isTrivial hk] at h8
  obtain ⟨h9, h10⟩ := BendTheory.Arrow.exists_comp_eqToHom h8
  simpa [BendTheory.Arrow.handle] using h10

end Cut.Dual

/-- The arcs of two dual circles are the halves of the core of a band that reads the caps. -/
structure Cut.Dual.IsRound (e e' : K.Dual) (B : ℝ × ℝ → K.base) : Prop where
  isAnnularBand : IsAnnularBand (𝓡 2) B
  notMem : K.base.point ∉ range B
  disc₁ : ∀ᶠ v in 𝓝 0, K.cap.disc₁ v = B (v 0, v 1)
  disc₂ : ∀ᶠ v in 𝓝 0, K.cap.disc₂ v = B (1 / 2 - v 0, v 1)
  arc : e.arc = B '' (Icc 0 (1 / 2) ×ˢ {0})
  arc' : e'.arc = B '' (Icc (1 / 2) 1 ×ˢ {0})

/-- Half a turn of the plane. -/
theorem turnPolar_add_half (x s : ℝ) : turnPolar (x + 1 / 2, s) = -turnPolar (x, s) := by
  rw [turnPolar, turnPolar, ← map_neg]
  congr 1
  rw [show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring, Complex.ofReal_add, add_mul,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The surface along the arc of a dual circle that crosses along the line opposite to the first
one. -/
theorem Cut.Dual.CrossesAt.exists_axis {e : K.Dual} (he : e.CrossesAt (1 / 2)) :
    ∃ T : ℝ × ℝ → K.base,
      (∀ x ∈ Icc (-1 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T (x, 0)) ∧
      InjOn (fun x => T (x, 0)) (Icc (-1) 1) ∧ (fun x => T (x, 0)) '' Icc (-1) 1 = e.arc ∧
      (∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), T (v 0 - 1, v 1) = K.cap.disc₁ (-v)) ∧
      ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), T (1 - v 0, v 1) = K.cap.disc₂ (-v) := by
  have hb := K.cap.isAnnularBand_band
  obtain ⟨δ, hδ, hδP⟩ := hb.exists_pos_forall_strip_mem (U := {F.point}ᶜ)
    isClosed_singleton.isOpen_compl fun t ht => K.notMem ⟨t, by rw [← K.cap.band_core]; exact ht⟩
  obtain ⟨A, hA, hr, hpos, hAπ, -⟩ := exists_turnFun (contDiff_const (c := π)) (u := 1) norm_one hδ
  obtain ⟨g, h, hK, -, hh, hgb, -⟩ := K.exists_turn hA hr hpos fun p hp => hr _ (by
    rw [norm_turnPoint]
    by_contra hlt
    exact hδP p.1 p.2 (not_le.1 hlt).le hp)
  obtain ⟨ε, hε, hAε⟩ := Metric.eventually_nhds_iff.1 hAπ
  have hhalf : ∀ x s : ℝ, |s| < ε → g (K.cap.band (x, s)) = K.cap.band (x + 1 / 2, s) :=
    fun x s hs => by
      rw [hgb, hAε (by rwa [dist_zero_right, norm_turnPoint])]
      congr 2
      field_simp
  have hh0 : ∀ z ∈ K.cap.centres, h.symm z = z := fun z hz => by
    obtain ⟨H, -, -, -, -, -, hfix, -, h1⟩ := hh
    have h2 : h z = z := by rw [← h1, hfix 1 _ (.inr hz)]
    exact (congrArg h.symm h2.symm).trans (h.toDiffeomorph.symm_apply_apply z)
  -- the discs are turned
  have hdisc : ∀ b, ∀ᶠ v in 𝓝 0, h.symm (K.disc b v) = K.disc b (-v) := fun b => by
    filter_upwards [Metric.ball_mem_nhds 0 hε] with v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [neg_zero]
      exact hh0 _ (K.range_disc_zero ▸ ⟨b, rfl⟩)
    · obtain ⟨q, hq0, hqb, hqv, hq, hqd⟩ := K.exists_band_eq b (neg_ne_zero.2 hv0)
      have h1 : h (K.disc b (-v)) = K.disc b v := by
        rw [← hqd, hK.apply_toFun _ (K.band_notMem hq0), hhalf _ _ (by
          rw [hqv, norm_neg]
          exact mem_ball_zero_iff.1 hv)]
        refine (K.toFun_band (q := (q.1 + 1 / 2, q.2)) hq0).trans ?_
        rw [turnPolar_add_half, hq, hqb, neg_neg]
      rw [← h1]
      exact h.toDiffeomorph.symm_apply_apply _
  obtain ⟨d, hd⟩ := e.exists_image_of_turn (apply_curve_of_turn hgb)
  have hd0 : d.IsStraight := by
    obtain ⟨ε', hε', he'⟩ := he
    refine ⟨min ε ε', lt_min hε hε', fun s hs => ?_⟩
    rw [hd, ← hb.periodic, ← add_halves 1, ← add_assoc, ← hhalf _ _ (hs.trans_le (min_le_left _ _)),
      zero_add]
    exact mem_image_of_mem g (he' s (hs.trans_le (min_le_right _ _)))
  obtain ⟨T, hT, hinj, harc, h1, h2⟩ := hd0.exists_axis
  refine ⟨h.symm ∘ T, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · exact (hT x hx).comp _ _ (h.symm.toDiffeomorph.isLocalDiffeomorph _)
  · exact h.symm.toDiffeomorph.injective.comp_injOn hinj
  · have h3 : g.symm '' d.curve.range = e.curve.range := by
      rw [hd, image_image]
      exact (image_congr fun x _ => g.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
    rw [← Cut.Dual.image_arc hK.symm hh0 h3, ← harc, image_image]
    rfl
  · filter_upwards [h1, hdisc true] with v hv hv'
    exact (congrArg h.symm hv).trans hv'
  · filter_upwards [h2, hdisc false] with v hv hv'
    exact (congrArg h.symm hv).trans hv'

/-- The arcs of disjoint dual circles meet in the two new points only. -/
theorem Cut.Dual.arc_inter_arc {e e' : K.Dual} (hd : Disjoint e.curve.range e'.curve.range) :
    e.arc ∩ e'.arc ⊆ K.cap.centres := by
  rintro y ⟨h | ⟨x, hx, rfl⟩, h' | ⟨x', hx', h'⟩⟩
  · exact h
  · exact h
  · exact h'
  · exact (disjoint_left.1 hd hx.1 (K.cap.leftInvOn.injOn hx'.2 hx.2 h' ▸ hx'.1)).elim

/-- Disjoint dual circles that cross along opposite lines are in a round position. -/
theorem Cut.Dual.IsStraight.exists_isRound {e e' : K.Dual} (he : e.IsStraight)
    (he' : e'.CrossesAt (1 / 2)) (hd : Disjoint e.curve.range e'.curve.range) :
    ∃ B, e.IsRound e' B := by
  obtain ⟨T₁, hT₁, hi₁, ha₁, h11, h12⟩ := IsStraight.exists_axis he
  obtain ⟨T₂, hT₂, hi₂, ha₂, h21, h22⟩ := he'.exists_axis
  obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (t₀ := 0) (t₁ := 1 / 2) (by norm_num) (ψ₀ := fun t => t - 1) (ψ₁ := fun t => t + 1 / 2)
    (.of_forall fun t => by fun_prop) (.of_forall fun t => by fun_prop) (by norm_num) (by simp)
    (by simp)
  have hφ0' : φ 0 = -1 := by simpa using hφ0.self_of_nhds
  have hφ1' : φ (1 / 2) = 1 := hφ1.self_of_nhds.trans (by norm_num)
  have hmono := strictMono_of_deriv_pos hφd
  have hφm : ∀ x ∈ Icc (0 : ℝ) (1 / 2), φ x ∈ Icc (-1 : ℝ) 1 := fun x hx =>
    ⟨hφ0' ▸ hmono.monotone hx.1, hφ1' ▸ hmono.monotone hx.2⟩
  have hφs : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) (1 / 2), φ x = y := fun y hy =>
    intermediate_value_Icc (by norm_num) hφ.continuous.continuousOn (by rwa [hφ0', hφ1'])
  -- the two halves of the band
  let f₁ : ℝ × ℝ → K.base := fun q => T₁ (φ q.1, q.2)
  let f₂ : ℝ × ℝ → K.base := fun q => T₂ (φ (1 - q.1), -q.2)
  have hc : Tendsto (fun q : ℝ × ℝ => !₂[q.1, q.2]) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by ext i; fin_cases i <;> rfl)
  have hc' : Tendsto (fun q : ℝ × ℝ => !₂[-q.1, -q.2]) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by ext i; fin_cases i <;> simp)
  have hn : ∀ q : ℝ × ℝ, (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) = -!₂[-q.1, -q.2] := fun q => by
    ext i; fin_cases i <;> simp
  have hl : ∀ {l : ℝ × ℝ → ℝ} {a : ℝ}, Continuous l → l 0 = a → Tendsto l (𝓝 0) (𝓝 a) :=
    fun h h0 => h.tendsto' _ _ h0
  have e1 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), f₁ q = K.cap.disc₁ !₂[q.1, q.2] := by
    filter_upwards [hc.eventually h11, (hl continuous_fst rfl).eventually hφ0] with q h1 h2
    rw [← h1]
    exact congrArg T₁ (Prod.ext h2 rfl)
  have e1' : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), f₂ (q.1 + 1, q.2) = K.cap.disc₁ !₂[q.1, q.2] := by
    filter_upwards [hc'.eventually h21, (hl (l := fun q => -q.1) (by fun_prop) (by simp)).eventually
      hφ0] with q h1 h2
    rw [hn, ← h1]
    refine congrArg T₂ (Prod.ext (Eq.trans ?_ h2) rfl)
    simp
  have e2 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), f₁ (1 / 2 - q.1, q.2) = K.cap.disc₂ !₂[q.1, q.2] := by
    filter_upwards [hc.eventually h12, (hl (l := fun q => 1 / 2 - q.1) (a := 1 / 2) (by fun_prop)
      (by simp)).eventually hφ1] with q h1 h2
    rw [← h1]
    refine congrArg T₁ (Prod.ext (h2.trans ?_) rfl)
    show 1 / 2 - q.1 + 1 / 2 = 1 - q.1
    ring
  have e2' : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), f₂ (1 / 2 - q.1, q.2) = K.cap.disc₂ !₂[q.1, q.2] := by
    filter_upwards [hc'.eventually h22, (hl (l := fun q => 1 - (1 / 2 - q.1)) (a := 1 / 2)
      (by fun_prop) (by norm_num)).eventually hφ1] with q h1 h2
    rw [hn, ← h1]
    refine congrArg T₂ (Prod.ext (h2.trans ?_) rfl)
    show 1 - (1 / 2 - q.1) + 1 / 2 = 1 - -q.1
    ring
  have e3 : ∀ᶠ q in 𝓝 ((1 / 2, 0) : ℝ × ℝ), f₁ q = f₂ q := by
    have hc : Tendsto (fun q : ℝ × ℝ => (1 / 2 - q.1, q.2)) (𝓝 (1 / 2, 0)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hc.eventually e2, hc.eventually e2'] with q h1 h2
    simpa using h1.trans h2.symm
  -- the band near its core
  let P : ℝ × ℝ → K.base := fun q =>
    if Int.fract q.1 ≤ 1 / 2 then f₁ (Int.fract q.1, q.2) else f₂ (Int.fract q.1, q.2)
  have hP : ∀ q : ℝ × ℝ, q.1 ∈ Ico (0 : ℝ) 1 → P q = if q.1 ≤ 1 / 2 then f₁ q else f₂ q :=
    fun q hq => by
      simp only [P]
      rw [Int.fract_eq_self.2 hq]
  have hP0 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), P q = f₁ q := by
    filter_upwards [e1, e1', (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually
      (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))]
      with q h1 h2 h3
    rcases le_or_gt 0 q.1 with h | h
    · rw [hP q ⟨h, by linarith [h3.2]⟩, if_pos h3.2.le]
    · have h4 : Int.fract q.1 = q.1 + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith [h3.1], by linarith, -1, by simp⟩
      simp only [P]
      rw [h4, if_neg (by linarith [h3.1]), h2, h1]
  have hP1 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ᶠ q in 𝓝 (x, 0), P q = f₁ q := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h0
    · exact hP0
    have h3 := (continuous_fst.tendsto (x, (0 : ℝ))).eventually
      (Ioo_mem_nhds h0 (by linarith [hx.2] : x < 1))
    rcases hx.2.lt_or_eq with h | rfl
    · filter_upwards [h3, (continuous_fst.tendsto (x, (0 : ℝ))).eventually (gt_mem_nhds h)]
        with q h1 h2
      rw [hP q ⟨h1.1.le, h1.2⟩, if_pos h2.le]
    · filter_upwards [h3, e3] with q h1 h2
      rw [hP q ⟨h1.1.le, h1.2⟩, ← h2, ite_self]
  have hP2 : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, ∀ᶠ q in 𝓝 (x, 0), P q = f₂ q := by
    intro x hx
    filter_upwards [(continuous_fst.tendsto (x, (0 : ℝ))).eventually (Ioo_mem_nhds hx.1 hx.2)]
      with q h1
    rw [hP q ⟨by linarith [h1.1], h1.2⟩, if_neg h1.1.not_ge]
  have hv1 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), P (x, 0) = T₁ (φ x, 0) := fun x hx =>
    (hP1 x hx).self_of_nhds
  have hv2 : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, P (x, 0) = T₂ (φ (1 - x), 0) := fun x hx =>
    (hP2 x hx).self_of_nhds.trans (congrArg T₂ (Prod.ext rfl neg_zero))
  have hφm' : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, φ (1 - x) ∈ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨hφ0' ▸ hmono (by linarith [hx.2]), hφ1' ▸ hmono (by linarith [hx.1])⟩
  have hl : T₂ (-1, 0) = K.cap.disc₁ 0 := by simpa using h21.self_of_nhds
  have hr : T₂ (1, 0) = K.cap.disc₂ 0 := by simpa using h22.self_of_nhds
  have hmix : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ y ∈ Ioo (1 / 2 : ℝ) 1, P (x, 0) ≠ P (y, 0) := by
    intro x hx y hy h
    have hy' := hφm' y hy
    have h1 : T₂ (φ (1 - y), 0) ∈ K.cap.centres := arc_inter_arc hd
      ⟨ha₁ ▸ ⟨_, hφm x hx, (hv1 x hx).symm.trans (h.trans (hv2 y hy))⟩,
        ha₂ ▸ ⟨_, Ioo_subset_Icc_self hy', rfl⟩⟩
    rcases h1 with h1 | h1
    · exact hy'.1.ne' (hi₂ (Ioo_subset_Icc_self hy') (by simp) (h1.trans hl.symm))
    · exact hy'.2.ne (hi₂ (Ioo_subset_Icc_self hy') (by simp) (h1.trans hr.symm))
  have hcase : ∀ x ∈ Ico (0 : ℝ) 1, x ∈ Icc (0 : ℝ) (1 / 2) ∨ x ∈ Ioo (1 / 2 : ℝ) 1 := fun x hx =>
    (le_or_gt x (1 / 2)).imp (fun h => ⟨hx.1, h⟩) fun h => ⟨h, hx.2⟩
  have hper : ∀ x s, P (x + 1, s) = P (x, s) := fun x s => by simp only [P, Int.fract_add_one]
  obtain ⟨B, hB, hBO, δ, hδ, hBP⟩ := exists_embedded_band hper (fun x hx => by
      rcases hcase x hx with h | h
      · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := T₁ ∘ Prod.map φ id)
          ((isLocalDiffeomorph_prodMap hφ contDiff_id (fun t => (hφd t).ne') (by simp) (x, 0)).comp
            _ _ (hT₁ _ (hφm x h))) (hP1 x h)
      · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
          (f := T₂ ∘ Prod.map (fun t => φ (1 - t)) fun t => -t)
          ((isLocalDiffeomorph_prodMap (σ := fun t => φ (1 - t)) (hφ.comp (by fun_prop))
            contDiff_neg (fun t => by
              rw [deriv_comp_const_sub]
              exact neg_ne_zero.2 (hφd _).ne') (by simp) (x, 0)).comp _ _ (by
            simpa using hT₂ _ (Ioo_subset_Icc_self (hφm' x h)))) (hP2 x h)) (fun x hx y hy h => by
      rcases hcase x hx with h1 | h1 <;> rcases hcase y hy with h2 | h2
      · exact hmono.injective
          (hi₁ (hφm x h1) (hφm y h2) ((hv1 x h1).symm.trans (h.trans (hv1 y h2))))
      · exact (hmix x h1 y h2 h).elim
      · exact (hmix y h2 x h1 h.symm).elim
      · have h3 := hmono.injective (hi₂ (Ioo_subset_Icc_self (hφm' x h1))
          (Ioo_subset_Icc_self (hφm' y h2)) ((hv2 x h1).symm.trans (h.trans (hv2 y h2))))
        linarith) (O := {K.base.point}ᶜ) isOpen_compl_singleton fun x hx h => by
      rcases hcase x hx with h1 | h1
      · exact e.point_notMem_arc (ha₁ ▸ ⟨_, hφm x h1, (hv1 x h1).symm.trans h⟩)
      · exact e'.point_notMem_arc (ha₂ ▸ ⟨_, Ioo_subset_Icc_self (hφm' x h1),
          (hv2 x h1).symm.trans h⟩)
  have hB0 : ∀ x, B (x, 0) = P (x, 0) := fun x => hBP (x, 0) (by simpa using hδ.le)
  have hv2' : ∀ x ∈ Icc (1 / 2 : ℝ) 1, P (x, 0) = T₂ (φ (1 - x), 0) := fun x hx => by
    rcases hx.1.eq_or_lt with rfl | h1
    · exact ((hP1 _ ⟨by norm_num, le_rfl⟩).self_of_nhds.trans e3.self_of_nhds).trans
        (congrArg T₂ (Prod.ext rfl neg_zero))
    rcases hx.2.eq_or_lt with rfl | h2
    · have h2 : T₁ (-1, 0) = K.cap.disc₁ 0 := by simpa using h11.self_of_nhds
      rw [← zero_add 1, hper, hv1 0 (by simp), hφ0', h2, ← hl, zero_add, sub_self, hφ0']
    · exact hv2 x ⟨h1, h2⟩
  have hv : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hvc : ∀ v : EuclideanSpace ℝ (Fin 2), !₂[v 0, v 1] = v := fun v => by
    ext i; fin_cases i <;> rfl
  have hvδ : ∀ᶠ v : EuclideanSpace ℝ (Fin 2) in 𝓝 0, |v 1| ≤ δ := by
    filter_upwards [Metric.closedBall_mem_nhds _ hδ] with v h
    exact (PiLp.norm_apply_le v 1).trans (mem_closedBall_zero_iff.1 h)
  refine ⟨B, hB, fun h => hBO h rfl, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hv.eventually hP0, hv.eventually e1, hvδ] with v h1 h2 h3
    rw [hBP _ h3, h1, h2, hvc]
  · have hv' : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => (1 / 2 - v 0, v 1)) (𝓝 0)
        (𝓝 (1 / 2, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hv'.eventually (hP1 (1 / 2) ⟨by norm_num, le_rfl⟩), hv.eventually e2, hvδ]
      with v h1 h2 h3
    rw [hBP _ h3, h1, h2, hvc]
  · rw [← ha₁]
    refine Subset.antisymm ?_ ?_
    · rintro - ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hφs y hy
      exact ⟨(x, 0), ⟨hx, rfl⟩, (hB0 x).trans (hv1 x hx)⟩
    · rintro - ⟨⟨x, s⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨_, hφm x hx, ((hB0 x).trans (hv1 x hx)).symm⟩
  · rw [← ha₂]
    refine Subset.antisymm ?_ ?_
    · rintro - ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hφs y hy
      have hx' : 1 - x ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact ⟨(1 - x, 0), ⟨hx', rfl⟩, ((hB0 _).trans (hv2' _ hx')).trans (by rw [sub_sub_cancel])⟩
    · rintro - ⟨⟨x, s⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨_, hφm (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        ((hB0 x).trans (hv2' x hx)).symm⟩

/-- **Round position.** Two disjoint dual circles are turned near the circle of the cut until their
arcs are the halves of the core of a band. -/
theorem Cut.Dual.exists_isRound {e e' : K.Dual} (hd : Disjoint e.curve.range e'.curve.range) :
    ∃ (d d' : K.Dual) (B : ℝ × ℝ → K.base), e.IsTurned d ∧ e'.IsTurned d' ∧ d.IsRound d' B := by
  obtain ⟨g, h, d, hK, hg, hh, he, hs⟩ := e.exists_isStraight
  obtain ⟨c, hc⟩ := e'.exists_image_of_image_curve hK.image_curve
  have hdc : Disjoint d.curve.range c.curve.range := by
    rw [← he, ← hc]
    exact (disjoint_image_iff g.toDiffeomorph.injective).2 hd
  have h0 : K.curve 0 ∈ d.curve.range := by
    obtain ⟨ε, hε, h⟩ := hs
    exact K.cap.band_core 0 ▸ h 0 (by simpa using hε)
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, K.curve t ∉ d.curve.range := fun t ht h1 => by
    obtain ⟨m, rfl⟩ := K.curve.injective_mod 0 t ((d.inter_eq h0).le ⟨⟨t, rfl⟩, h1⟩).symm
    rw [zero_add] at ht
    have h2 : (0 : ℤ) < m := by exact_mod_cast ht.1
    have h3 : m < (1 : ℤ) := by exact_mod_cast ht.2
    omega
  obtain ⟨θ, hθ, hθc⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1, K.curve θ ∈ c.curve.range := by
    obtain ⟨x, hx⟩ := c.crossing
    obtain ⟨⟨θ, rfl⟩, hθ⟩ : x ∈ K.curve.range ∩ c.curve.range := hx ▸ rfl
    have h1 : K.curve (Int.fract θ) = K.curve θ := by
      have h2 := K.curve.periodic.sub_int_mul_eq (x := θ) ⌊θ⌋
      rwa [mul_one] at h2
    refine ⟨Int.fract θ, ⟨(Int.fract_nonneg θ).lt_of_ne fun h2 => ?_, Int.fract_lt_one θ⟩, h1 ▸ hθ⟩
    exact disjoint_left.1 hdc h0 (by rwa [h2, h1])
  obtain ⟨g', h', d', hK', hg', hh', he', hs', hsub⟩ := c.exists_crossesAt hθc (1 / 2)
    (O := d.curve.rangeᶜ) d.curve.isCompact_range.isClosed.isOpen_compl fun t ht =>
      hoff t ((convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset hθ (by norm_num) ht)
  obtain ⟨B, hB⟩ := hs.exists_isRound hs' (disjoint_left.2 fun x hx hx' =>
    (hsub hx').elim (disjoint_left.1 hdc hx) fun h => h hx)
  exact ⟨d, d', B, ⟨g, h, hK, hg, hh, he⟩, IsTurned.trans ⟨g, h, hK, hg, hh, hc⟩
    ⟨g', h', hK', hg', hh', he'⟩, hB⟩

end FurtherProofs.FloerNaturality

end
