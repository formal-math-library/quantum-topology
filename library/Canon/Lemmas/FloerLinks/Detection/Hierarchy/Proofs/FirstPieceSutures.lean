/-
Lemmas only: the sutures of the cuts of a link exterior along its sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.TautChildren
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceTaut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.WidthChange
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutCopies

/-!
# Every component of the edge of a cut of a link exterior has a suture

Below the height one the edge of the cut of width `ε` is, over each point of a component, one arc
of the disc of the tube, given in terms of `t = cot (θ / 2)` by the height `ε (t ² + 1) / 4`.  On
it the cut suture function changes sign once, where `ε t (t ² + 1) = 16`: one parallel in every
tube.  A component of the edge that does not come below the height one would be a copy of a closed
component of the sheet, and there is none.  A change of width carries this to every width.

## Main results

* `FloerLinks.Detection.exists_cutSuture`
* `FloerLinks.Detection.IsLinkExterior.cutSutures_eq`
* `FloerLinks.Detection.IsLinkExterior.hasEdgeSutures`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- The unit number at half angle cotangent `t`. -/
def arcUnit (t : ℝ) : ℂ :=
  ⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩

/-- The point of the edge of the cut of width `ε` in a disc at half angle cotangent `t`. -/
def arcPoint (ε t : ℝ) : ℂ :=
  (Real.sqrt (1 + ε * (t ^ 2 + 1) / 4) : ℂ) * arcUnit t

/-- The arc unit lies on the circle. -/
theorem norm_arcUnit (t : ℝ) : ‖arcUnit t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [arcUnit]
  field_simp
  ring

/-- The squared distance of the arc unit from one. -/
theorem normSq_arcUnit_sub_one (t : ℝ) :
    Complex.normSq (arcUnit t - 1) = 4 / (t ^ 2 + 1) := by
  simp only [arcUnit, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  field_simp
  ring

/-- A unit number other than one is at the cotangent of half of its angle. -/
theorem exists_arcUnit {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) : ∃ t, arcUnit t = u := by
  have hn : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hre : u.re < 1 := by
    refine lt_of_le_of_ne (by nlinarith [mul_self_nonneg u.im]) fun h => h1 (Complex.ext h ?_)
    have : u.im * u.im = 0 := by rw [h] at hn; linarith
    simpa using mul_self_eq_zero.1 this
  have hd : (1 - u.re) ≠ 0 := by linarith
  have hs : (u.im / (1 - u.re)) ^ 2 + 1 = 2 / (1 - u.re) := by
    field_simp
    linear_combination hn
  refine ⟨u.im / (1 - u.re), Complex.ext ?_ ?_⟩
  · show ((u.im / (1 - u.re)) ^ 2 - 1) / _ = u.re
    rw [show (u.im / (1 - u.re)) ^ 2 - 1 = ((u.im / (1 - u.re)) ^ 2 + 1) - 2 by ring, hs]
    field_simp
    ring
  · show 2 * (u.im / (1 - u.re)) / _ = u.im
    rw [hs]
    field_simp

/-- The arc point depends continuously on the parameter. -/
theorem continuous_arcPoint (ε : ℝ) : Continuous (arcPoint ε) := by
  have h : ∀ t : ℝ, t ^ 2 + 1 ≠ 0 := fun t => by positivity
  have hu : arcUnit = fun t : ℝ =>
      (((t ^ 2 - 1) / (t ^ 2 + 1) : ℝ) : ℂ) + ((2 * t / (t ^ 2 + 1) : ℝ) : ℂ) * Complex.I :=
    funext fun t => (Complex.re_add_im (arcUnit t)).symm
  unfold arcPoint
  rw [hu]
  fun_prop (disch := exact h _)

/-- The norm of the arc point. -/
theorem norm_arcPoint (ε t : ℝ) :
    ‖arcPoint ε t‖ = Real.sqrt (1 + ε * (t ^ 2 + 1) / 4) := by
  rw [arcPoint, norm_mul, norm_arcUnit, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- For a small width there is one place of the suture, below the height one. -/
theorem exists_cutSuture {ε : ℝ} (hε : 0 < ε) (hε' : ε < 4 / 17) :
    ∃ t₀ : ℝ, ε * t₀ * (t₀ ^ 2 + 1) = 16 ∧ ε * (t₀ ^ 2 + 1) < 4 ∧
      ∀ t, ε * t * (t ^ 2 + 1) = 16 → t = t₀ := by
  obtain ⟨t₀, ht₀, h⟩ : ∃ t ∈ Icc (0 : ℝ) (16 / ε), ε * t * (t ^ 2 + 1) = 16 := by
    refine intermediate_value_Icc (by positivity)
      (by fun_prop : Continuous fun t : ℝ => ε * t * (t ^ 2 + 1)).continuousOn ⟨by simp, ?_⟩
    show 16 ≤ ε * (16 / ε) * ((16 / ε) ^ 2 + 1)
    rw [mul_div_cancel₀ _ hε.ne']
    nlinarith [sq_nonneg (16 / ε)]
  refine ⟨t₀, h, ?_, fun t ht => ?_⟩
  · by_contra! hle
    have h4 : t₀ ≤ 4 := by nlinarith [ht₀.1]
    nlinarith [pow_le_pow_left₀ ht₀.1 h4 2]
  · rcases lt_trichotomy t t₀ with hlt | he | hlt
    · nlinarith [mul_pos hε (sub_pos.2 hlt), sq_nonneg (t + t₀), sq_nonneg t, sq_nonneg t₀]
    · exact he
    · nlinarith [mul_pos hε (sub_pos.2 hlt), sq_nonneg (t + t₀), sq_nonneg t, sq_nonneg t₀]

/-- A connected part of the edge of a fine cut with positive cut suture function comes down to the
small height, every component of the sheet meeting the edge: above it, it would be a copy of an
open and compact part of the sheet. -/
private theorem exists_height_le_of_isFine {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] {P : Piece N} {φ : N → ℂ}
    {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) {K U : Set N} (hK : IsConnected K) (hKc : IsCompact K) (hU : IsOpen U)
    (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U) (hpos : ∀ z ∈ K, 0 < P.cutSign φ z) :
    ∃ z ∈ K, P.height z ≤ c := by
  by_contra! hhigh
  obtain ⟨e, -, heh⟩ := hB.exists_copy_pos hφ
  have hA : ∀ z ∈ K, z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z := fun z hz =>
    ⟨⟨(hKU.subset hz).1, (hhigh z hz).le⟩, hpos z hz⟩
  set T := Subtype.val '' (e '' {w | w.1 ∈ K})
  obtain ⟨V, hV, hVT⟩ := isOpen_induced_iff.1 (e.isOpenMap _
    (show IsOpen {w : {z // z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} | w.1 ∈ K} by
      rw [show {w : {z // z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} | w.1 ∈ K} =
        Subtype.val ⁻¹' U from Set.ext fun w =>
          ⟨fun h => (hKU.subset h).2, fun h => hKU.symm.subset ⟨w.2.1.1, h⟩⟩]
      exact hU.preimage continuous_subtype_val))
  have hT : IsClosed T := by
    refine (IsCompact.image ((Subtype.isCompact_iff.2 ?_).image e.continuous)
      continuous_subtype_val).isClosed
    rwa [show Subtype.val '' {w : {z // z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} | w.1 ∈ K} = K
      from Set.ext fun z => ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hz => ⟨⟨z, hA z hz⟩, hz, rfl⟩⟩]
  have hTh : ∀ x ∈ T, c < P.height x ∧ x ∈ V := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, hVT.ge hw⟩
    obtain ⟨v, hv, rfl⟩ := hw
    exact (show c ≤ P.height (e v).1 from (e v).2.2).lt_of_ne fun h =>
      (hhigh v.1 hv).ne' ((heh v).1 h.symm)
  obtain ⟨z, hz⟩ := hK.nonempty
  set y := e ⟨z, hA z hz⟩
  have hyT : y.1 ∈ T := mem_image_of_mem _ (mem_image_of_mem e hz)
  obtain ⟨u, hu, hu0⟩ := hm y.1 y.2.1
  obtain ⟨v, hv, ⟨hvV, hvc⟩, hvT⟩ := isPreconnected_connectedComponentIn
    (V ∩ {x | c < P.height x}) Tᶜ (hV.inter (isOpen_lt continuous_const P.continuous_height))
    hT.isOpen_compl (fun x _ => (em (x ∈ T)).imp (fun h => ⟨(hTh x h).2, (hTh x h).1⟩) id)
    ⟨y.1, mem_connectedComponentIn y.2.1, (hTh _ hyT).2, (hTh _ hyT).1⟩
    ⟨u, hu, fun h => by
      linarith [(hTh u h).1, hB.height_pos, show P.height u = 0 from hu0]⟩
  exact hvT ⟨⟨v, connectedComponentIn_subset _ _ hv, le_of_lt hvc⟩, hVT.le hvV, rfl⟩

namespace IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {ε : ℝ}

/-- The cut functions at a point of an arc. -/
theorem cut_arcPoint (hX : IsLinkExterior L τ E φ) (hε : 0 < ε) (i : Fin n) (z : Circle) {t : ℝ}
    (ht : ε * (t ^ 2 + 1) < 12) :
    E.height (τ i (z, arcPoint ε t)) = ε * (t ^ 2 + 1) / 4 ∧
      E.cutHeight φ ε (τ i (z, arcPoint ε t)) = 0 ∧
      E.cutSign φ (τ i (z, arcPoint ε t)) = 8 / (t ^ 2 + 1) - ε * t / 2 := by
  have hn := norm_arcPoint ε t
  have hq : (0 : ℝ) < 1 + ε * (t ^ 2 + 1) / 4 := by positivity
  have h1 : 1 < ‖arcPoint ε t‖ := by
    rw [hn]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg t])
  have h2 : ‖arcPoint ε t‖ < 2 := by
    rw [hn, Real.sqrt_lt' two_pos]
    linarith
  have hh : E.height (τ i (z, arcPoint ε t)) = ε * (t ^ 2 + 1) / 4 := by
    rw [hX.height_tube i z _ h2, hn, Real.sq_sqrt hq.le]
    ring
  have hu : φ (τ i (z, arcPoint ε t)) = arcUnit t := by
    rw [hX.angle_tube i z _ (by linarith) h2, hn, arcPoint,
      mul_div_cancel_left₀ _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')]
  refine ⟨hh, ?_, ?_⟩
  · rw [Piece.cutHeight, Piece.cutGauge, hu, normSq_arcUnit_sub_one, hh]
    field_simp
    ring
  · rw [Piece.cutSign, Piece.cutGauge, hu, normSq_arcUnit_sub_one, hh, hX.sign_eq]
    show 4 / (t ^ 2 + 1) * 2 - ε * (t ^ 2 + 1) / 4 * (2 * t / (t ^ 2 + 1)) = _
    field_simp
    ring

/-- A point of the edge of a cut below the height one is on an arc. -/
theorem exists_arcPoint (hX : IsLinkExterior L τ E φ) (hε : 0 < ε) {x : SphereThree}
    (hx : E.cutHeight φ ε x = 0) (h1 : E.height x < 1) :
    ∃ i z t, ε * (t ^ 2 + 1) < 4 ∧ τ i (z, arcPoint ε t) = x := by
  have h0 := E.cutHeight_nonneg_subset hε hx.ge
  obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : ∃ i, x ∈ τ i '' (univ ×ˢ ball 0 2) := by
    by_contra! h
    linarith [hX.one_le_height x h]
  rw [mem_ball_zero_iff] at hw
  have hh := hX.height_tube i z w hw
  have hw1 : 1 < ‖w‖ := by
    have : 0 < E.height (τ i (z, w)) := h0.1
    rw [hh] at this
    nlinarith [norm_nonneg w]
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hw1).ne'
  obtain ⟨t, ht⟩ := exists_arcUnit (u := w / (‖w‖ : ℂ))
    (by rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]) fun h => h0.2
      ⟨le_of_lt (show 0 < E.height (τ i (z, w)) from h0.1),
        (hX.angle_tube i z w (by linarith) hw).trans h⟩
  have hg : ε * (t ^ 2 + 1) / 4 = ‖w‖ ^ 2 - 1 := by
    have h := sub_eq_zero.1 hx
    rw [Piece.cutGauge, hX.angle_tube i z w (by linarith) hw, ← ht, normSq_arcUnit_sub_one,
      hh] at h
    rw [← h]
    field_simp
  rw [hh] at h1
  refine ⟨i, z, t, by linarith, ?_⟩
  rw [arcPoint, show 1 + ε * (t ^ 2 + 1) / 4 = ‖w‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg w), ht, mul_div_cancel₀ _ hw0]

/-- The sutures of the cut are the parallels at one point of the discs. -/
theorem cutSutures_eq (hX : IsLinkExterior L τ E φ) (hε : 0 < ε) {t₀ : ℝ}
    (h₀ : ε * t₀ * (t₀ ^ 2 + 1) = 16) (h₀' : ε * (t₀ ^ 2 + 1) < 4) (hε' : ε < 4 / 17)
    (huniq : ∀ t, ε * t * (t ^ 2 + 1) = 16 → t = t₀) :
    {x | E.cutHeight φ ε x = 0 ∧ E.cutSign φ x = 0} =
      ⋃ i, range fun z : Circle => τ i (z, arcPoint ε t₀) := by
  refine Set.ext fun x => ⟨fun ⟨hH, hS⟩ => ?_, fun hx => ?_⟩
  · have h0 := E.cutHeight_nonneg_subset hε hH.ge
    have hnorm := hX.isSheet.norm_eq_one x (le_of_lt (show 0 < E.height x from h0.1))
    obtain ⟨t, ht⟩ := exists_arcUnit hnorm fun h =>
      h0.2 ⟨le_of_lt (show 0 < E.height x from h0.1), h⟩
    have hG : Piece.cutGauge φ x = 4 / (t ^ 2 + 1) := by
      rw [Piece.cutGauge, ← ht, normSq_arcUnit_sub_one]
    have hh : E.height x = ε * (t ^ 2 + 1) / 4 := by
      have h := sub_eq_zero.1 hH
      rw [hG] at h
      rw [← h]
      field_simp
    have htt : t = t₀ := huniq t <| by
      rw [Piece.cutSign, hG, hX.sign_eq, hh, ← ht, show (arcUnit t).im = 2 * t / (t ^ 2 + 1) from
        rfl] at hS
      field_simp at hS
      nlinarith
    obtain ⟨i, z, s, hs, rfl⟩ := hX.exists_arcPoint hε hH (by rw [hh, htt]; linarith)
    obtain ⟨hsh, -, -⟩ := hX.cut_arcPoint hε i z (t := s) (by linarith)
    refine mem_iUnion.2 ⟨i, z, ?_⟩
    have hsame : s = t₀ := huniq s <| by
      have hS' := (hX.cut_arcPoint hε i z (t := s) (by linarith)).2.2.symm.trans hS
      field_simp at hS'
      nlinarith
    rw [hsame]
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨-, hH, hS⟩ := hX.cut_arcPoint hε i z (t := t₀) (by linarith)
    refine ⟨hH, hS.trans ?_⟩
    field_simp
    linarith

/-- For small widths every component of the edge of the cut meets the zeros of the cut suture
function. -/
private theorem eventually_exists_cutSign_eq_zero (hX : IsLinkExterior L τ E φ)
    (hm : E.MeetsEdge φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), E.IsAdmissibleWidth φ ε → ∀ x, E.cutHeight φ ε x = 0 →
      ∃ y ∈ connectedComponentIn {w | E.cutHeight φ ε w = 0} x, E.cutSign φ y = 0 := by
  have hφ := hX.isSheet
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨C'⟩ := hφ.neg.nonempty_cutCollar
  obtain ⟨B'⟩ := C'.nonempty_bounds hφ.neg
  obtain ⟨c₁, hc₁, h₁⟩ := B.exists_isFine hφ
  obtain ⟨c₂, hc₂, h₂⟩ := B'.exists_isFine hφ.neg
  set c := min (min c₁ c₂) (1 / 2)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) one_half_pos
  obtain ⟨ε₁, hε₁, hf₁⟩ := h₁ c ⟨hc, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨ε₂, hε₂, hf₂⟩ := h₂ c ⟨hc, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hε₁ hε₂)
    (show (0 : ℝ) < 4 / 17 by norm_num))] with ε hε hadm x hx
  obtain ⟨hεa, hε17⟩ := lt_min_iff.1 hε.2
  obtain ⟨hεb, hεc⟩ := lt_min_iff.1 hεa
  set Z := {w | E.cutHeight φ ε w = 0}
  set K := connectedComponentIn Z x
  by_contra! hno
  have hsgn : Continuous (E.cutSign φ) := (E.contMDiff_cutSign hφ.contMDiff).continuous
  by_cases hlow : ∃ y ∈ K, E.height y < 1
  · -- the arc through a low point reaches the suture
    obtain ⟨y, hyK, hy1⟩ := hlow
    obtain ⟨i, z, s, hs, rfl⟩ :=
      hX.exists_arcPoint hε.1 (connectedComponentIn_subset Z x hyK) hy1
    obtain ⟨t₀, h₀, h₀', -⟩ := exists_cutSuture hε.1 hε17
    set J := {t : ℝ | ε * (t ^ 2 + 1) < 12}
    have hJ : IsPreconnected J := by
      refine OrdConnected.isPreconnected ⟨fun a ha b hb t ht => ?_⟩
      show ε * (t ^ 2 + 1) < 12
      rcases le_total 0 t with h | h
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith [ht.2]) hε.1.le) hb
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith [ht.1]) hε.1.le) ha
    have hpath : (fun t => τ i (z, arcPoint ε t)) '' J ⊆ K := by
      show _ ⊆ connectedComponentIn Z x
      rw [connectedComponentIn_eq hyK]
      refine (hJ.image _ ((hX.isOpenEmbedding i).continuous.comp (continuous_const.prodMk
        (continuous_arcPoint ε))).continuousOn).subset_connectedComponentIn
          ⟨s, show ε * (s ^ 2 + 1) < 12 by linarith, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact (hX.cut_arcPoint hε.1 i z ht).2.1
    refine hno _ (hpath ⟨t₀, show ε * (t₀ ^ 2 + 1) < 12 by linarith, rfl⟩) ?_
    rw [(hX.cut_arcPoint hε.1 i z (t := t₀) (by linarith)).2.2]
    field_simp
    linarith
  · -- a high component would copy part of the sheet
    push Not at hlow
    have hh := (hadm.2 ε ⟨hε.1, le_rfl⟩).1
    obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hadm (x := x) hx.ge
    have hxQ : x ∈ Q.edge := by
      rw [hQ.edge_eq, hQs]
      exact ⟨mem_connectedComponentIn hx.ge, hx⟩
    have hKQ : K = connectedComponentIn Q.edge x := by
      refine subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) fun w hw => ?_)
        (connectedComponentIn_mono x fun w hw => (hQ.edge_eq.subset hw).2)
      rw [hQ.edge_eq, hQs]
      exact ⟨connectedComponentIn_mono x (fun v (hv : _ = _) => le_of_eq hv.symm) hw,
        connectedComponentIn_subset Z x hw⟩
    have hK : IsConnected K := isConnected_connectedComponentIn_iff.2 hx
    have hKc : IsCompact K := hh.isCompact_zeros.of_isClosed_subset
      (closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure
        |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
          (hh.isCompact_zeros.isClosed.closure_subset_iff.2 (connectedComponentIn_subset Z x))))
      (connectedComponentIn_subset Z x)
    obtain ⟨U, hU, hKU⟩ : ∃ U, IsOpen U ∧ K = Z ∩ U := by
      obtain ⟨U₀, hU₀, hsU, heU⟩ := hQ.2.2.1
      have := Q.hasPlaneCharts_edge.locallyPathConnectedSpace
      obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1
        (isOpen_connectedComponent (x := (⟨x, hxQ⟩ : Q.edge)))
      refine ⟨U₀ ∩ O, hU₀.inter hO, ?_⟩
      rw [hKQ, connectedComponentIn_eq_image hxQ, ← hOK]
      refine Set.ext fun w => ⟨?_, fun ⟨hw0, hwU, hwO⟩ => ?_⟩
      · rintro ⟨⟨w, hw⟩, hwO, rfl⟩
        exact ⟨(hQ.edge_eq.subset hw).2,
          hsU (show 0 ≤ Q.height w from (show _ = _ from hw).ge), hwO⟩
      · have hw : w ∈ Q.edge := show Q.height w = 0 by rw [heU hwU]; exact hw0
        exact ⟨⟨w, hw⟩, hwO, rfl⟩
    rcases (hno x (mem_connectedComponentIn hx)).lt_or_gt with hneg | hpos
    · have hall : ∀ w ∈ K, E.cutSign φ w < 0 := fun w hw => by
        by_contra! hle
        obtain ⟨v, hv, hv0⟩ := hK.isPreconnected.intermediate_value (mem_connectedComponentIn hx)
          hw hsgn.continuousOn ⟨hneg.le, hle⟩
        exact hno v hv hv0
      obtain ⟨w, hw, hwc⟩ := exists_height_le_of_isFine
        (hf₂ ε ⟨hε.1, hεc.le⟩) hφ.neg (fun y hy => by rw [Piece.sheet_neg] at hy ⊢; exact hm y hy)
        hK hKc hU (by rw [Piece.cutHeight_neg]; exact hKU)
        fun w hw => by rw [Piece.cutSign_neg]; linarith [hall w hw]
      linarith [hlow w hw, show E.height w ≤ c from hwc]
    · have hall : ∀ w ∈ K, 0 < E.cutSign φ w := fun w hw => by
        by_contra! hle
        obtain ⟨v, hv, hv0⟩ := hK.isPreconnected.intermediate_value hw
          (mem_connectedComponentIn hx) hsgn.continuousOn ⟨hle, hpos.le⟩
        exact hno v hv hv0
      obtain ⟨w, hw, hwc⟩ := exists_height_le_of_isFine (hf₁ ε ⟨hε.1, hεb.le⟩) hφ hm hK hKc hU
        hKU hall
      linarith [hlow w hw]

/-- **Every component of the edge of every child has a suture**, when every component of the
sheet meets the edge. -/
theorem hasEdgeSutures (hX : IsLinkExterior L τ E φ) (hm : E.MeetsEdge φ) {Q : Piece SphereThree}
    (hQ : E.IsChildOfWidth φ ε Q) : Q.HasEdgeSutures := by
  intro x hx
  obtain ⟨δ, hsmall, hδ⟩ := ((hX.eventually_exists_cutSign_eq_zero hm).and
    (Ioc_mem_nhdsGT hQ.1.1)).exists
  obtain ⟨e, -, he, hsign, -⟩ := hQ.1.exists_homeomorph hX.isSheet hδ
  set Z := {w | E.cutHeight φ ε w = 0}
  have hxZ : x ∈ Z := (hQ.edge_eq.subset hx).2
  obtain ⟨y, hy, hy0⟩ := hsmall (hQ.1.mono hδ) (e x) (he.subset (mem_image_of_mem e hxZ))
  rw [← he, ← e.image_connectedComponentIn hxZ] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨x₀, -, hside⟩ := hQ.2.1
  have hvE : v ∈ connectedComponentIn Q.edge x := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxZ) (fun w hw => ?_) hv
    rw [hQ.edge_eq]
    refine ⟨?_, connectedComponentIn_subset Z x hw⟩
    have hxs : x ∈ connectedComponentIn {y | 0 ≤ E.cutHeight φ ε y} x₀ :=
      hside ▸ (hQ.edge_eq.subset hx).1
    rw [hside, connectedComponentIn_eq hxs]
    exact connectedComponentIn_mono x (fun v (hv : _ = _) => le_of_eq hv.symm) hw
  refine ⟨v, hvE, ?_⟩
  rw [hQ.sutures_eq]
  exact ⟨connectedComponentIn_subset _ _ hvE,
    ((hsign v (connectedComponentIn_subset Z x hv)).2).1 hy0⟩

end IsLinkExterior

end FloerLinks.Detection

end
