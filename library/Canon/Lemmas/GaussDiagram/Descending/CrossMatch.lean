/-
Making two plane curves of descending diagrams agree near the second branch of a double point.
-/
import Canon.Lemmas.GaussDiagram.Descending.Plane
import Canon.Lemmas.Analysis.CrossGermMatch
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Matching the second branch at a double point

Two curves with the same sign at a double point and the same first branch there have second
branches crossing it in the same direction.  In a small window about the second parameter they are
deformed to agree near it; the curves stay curves of descending diagrams, as the functional that
vanishes on the first tangent keeps increasing on the window.

## Main results

* `Descending.exists_isDescFamily_of_window`: small window deformations give families.
* `Descending.exists_crossMatch`: the matching.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Descending

variable {k : ℕ} {τ : ChordTimes k} {ε : Fin k → ℝ} {M δ η : ℝ} {p q : ℝ → ℝ × ℝ}

/-- The functional that vanishes on the first tangent at the double point `i` of `p` and is
positive on the second one. -/
def crossForm (ε : Fin k → ℝ) (p : ℝ → ℝ × ℝ) (τ : ChordTimes k) (i : Fin k) : ℝ × ℝ →L[ℝ] ℝ :=
  ε i • ((deriv p (τ.L i)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
    (deriv p (τ.L i)).2 • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The crossing form is the signed determinant with the first tangent. -/
theorem crossForm_apply (ε : Fin k → ℝ) (p : ℝ → ℝ × ℝ) (τ : ChordTimes k) (i : Fin k)
    (v : ℝ × ℝ) : crossForm ε p τ i v = ε i * det2 (deriv p (τ.L i)) v := by
  simp [crossForm, det2]

/-- Near the first parameter the curve leaves the double point at a definite speed and in the
kernel of the functional up to any given error. -/
theorem eventually_first_branch (h : IsDescPlane τ ε M η p) (i : Fin k) {e : ℝ} (he : 0 < e) :
    ∀ᶠ u in 𝓝 (τ.L i),
      |crossForm ε p τ i (p u - p (τ.L i))| ≤ e * |u - τ.L i| ∧
        ‖deriv p (τ.L i)‖ / 2 * |u - τ.L i| ≤ ‖p u - p (τ.L i)‖ := by
  set ℓ := crossForm ε p τ i
  set v := deriv p (τ.L i)
  have hv : v ≠ 0 := det2_ne_zero_left (v := deriv p (τ.R i)) fun h0 => by
    have h1 := h.sign_pos i
    rw [h0, mul_zero] at h1
    exact h1.false
  have hd := (h.contDiff.differentiable (by simp) (τ.L i)).hasDerivAt
  have hℓv : ℓ v = 0 := by rw [crossForm_apply, det2_self, mul_zero]
  have h1 := (hasDerivAt_iff_isLittleO.1 (ℓ.hasFDerivAt.comp_hasDerivAt _ hd)).def he
  have h2 := (hasDerivAt_iff_isLittleO.1 hd).def (half_pos (norm_pos_iff.2 hv))
  filter_upwards [h1, h2] with u hu1 hu2
  constructor
  · rw [show deriv p (τ.L i) = v from rfl, hℓv] at hu1
    simpa [smul_eq_mul, map_sub] using hu1
  · rw [show deriv p (τ.L i) = v from rfl, Real.norm_eq_abs] at hu2
    have h3 : ‖(u - τ.L i) • v‖ - ‖p u - p (τ.L i)‖ ≤ ‖p u - p (τ.L i) - (u - τ.L i) • v‖ := by
      rw [norm_sub_rev (p u - p (τ.L i))]
      exact norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h3
    nlinarith

/-- Far from its two parameters the curve stays away from a double point. -/
theorem exists_dist_double (h : IsDescPlane τ ε M η p) (i : Fin k) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ u, r ≤ |u - τ.L i| → r ≤ |u - τ.R i| → ρ ≤ ‖p u - p (τ.R i)‖ := by
  set A := {u : ℝ | r ≤ |u - τ.L i| ∧ r ≤ |u - τ.R i|}
  have hA : IsClosed A :=
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  obtain ⟨B, hB⟩ : ∃ B, M ≤ B ∧ ‖p (τ.R i)‖ + 1 ≤ B := ⟨_, le_max_left _ _, le_max_right _ _⟩
  set S := p '' (A ∩ Icc (-B) B)
  have hSc : IsCompact S := (isCompact_Icc.inter_left hA).image h.contDiff.continuous
  have hnot : p (τ.R i) ∉ S := by
    rintro ⟨u, ⟨⟨hu1, hu2⟩, -⟩, he⟩
    have hmem := mem_prohibited_of_mem_ends h.pos.le h.within (τ.mem_ends.2 ⟨i, Or.inr rfl⟩)
    rcases h.unique _ hmem u he with rfl | ⟨l, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
    · simp at hu2; linarith
    · exact τ.R_ne_L i l h1
    · obtain rfl := τ.R_injective h1
      rw [h2] at hu1
      simp at hu1; linarith
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.1 hSc.isClosed.isOpen_compl _ hnot
  refine ⟨min ρ 1, lt_min hρ one_pos, fun u hu1 hu2 => ?_⟩
  by_cases huB : u ∈ Icc (-B) B
  · refine (min_le_left ρ 1).trans ?_
    by_contra hlt
    exact hball (show p u ∈ Metric.ball (p (τ.R i)) ρ by
      rwa [mem_ball_iff_norm, ← not_le]) ⟨u, ⟨⟨hu1, hu2⟩, huB⟩, rfl⟩
  · have hu : B < |u| := by
      by_contra hc
      exact huB (abs_le.1 (not_lt.1 hc))
    refine (min_le_right ρ 1).trans ?_
    have h3 := norm_sub_norm_le (p u) (p (τ.R i))
    have h4 : ‖p u‖ = |u| := by
      rw [h.eq_axis u (hB.1.trans hu.le), Prod.norm_def]
      simp
    linarith [hB.2]

/-- A deformation in a small enough window about the second parameter of a double point, along
which the cross functional increases, is a family of curves of descending diagrams. -/
theorem exists_isDescFamily_of_window (h : IsDescPlane τ ε M η p) (hgap : τ.IsGap M δ) (i : Fin k)
    {c L : ℝ} (hc : 0 < c) :
    ∃ η₀ > 0, ∀ w : ℝ, 0 < w → w ≤ η₀ → ∀ H : ℝ → ℝ → ℝ × ℝ,
      CrossGerm.IsWindowDeformation (crossForm ε p τ i) c L p (τ.R i) w H →
        IsDescFamily τ ε M η H := by
  set ℓ := crossForm ε p τ i with hℓ
  set L₀ := τ.L i with hL₀
  set R := τ.R i with hR
  have hLend : L₀ ∈ τ.ends := τ.mem_ends.2 ⟨i, Or.inl rfl⟩
  have hRend : R ∈ τ.ends := τ.mem_ends.2 ⟨i, Or.inr rfl⟩
  have hLR : L₀ + δ ≤ R := hgap.add_le hLend hRend (τ.lt i)
  have hpLR : p L₀ = p R := h.eq_pair i
  have hv : deriv p L₀ ≠ 0 := det2_ne_zero_left fun h0 => by
    have h1 := h.sign_pos i
    rw [← hL₀, h0, mul_zero] at h1
    exact h1.false
  set m := ‖deriv p L₀‖ / 2 with hm
  have hmpos : 0 < m := half_pos (norm_pos_iff.2 hv)
  set L' := max L 1 with hL'
  have hL'pos : 0 < L' := lt_max_of_lt_right one_pos
  set e := c * m / (2 * L') with he'
  have hepos : 0 < e := by positivity
  have hℓR : 0 < ℓ (deriv p R) := by
    rw [hℓ, crossForm_apply]; exact h.sign_pos i
  obtain ⟨r₁, hr₁, hfirst⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_first_branch h i hepos)
  obtain ⟨r₂, hr₂, hsecond⟩ := Metric.eventually_nhds_iff.1
    (((ℓ.continuous.comp (h.contDiff.continuous_deriv (by simp))).continuousAt (x := R)).eventually
      (eventually_gt_nhds hℓR))
  set r := min (min r₁ r₂) (δ / 2) / 2 with hr
  have hrpos : 0 < r := by
    have := lt_min (lt_min hr₁ hr₂) (half_pos hgap.1)
    linarith
  have hr1 : r < r₁ := by
    have h1 := (min_le_left (min r₁ r₂) (δ / 2)).trans (min_le_left r₁ r₂)
    linarith
  have hr2 : r < r₂ := by
    have h1 := (min_le_left (min r₁ r₂) (δ / 2)).trans (min_le_right r₁ r₂)
    linarith
  have hrδ : r ≤ δ / 4 := by
    have := min_le_right (min r₁ r₂) (δ / 2)
    linarith
  obtain ⟨ρ, hρ, hfar⟩ := exists_dist_double h i hrpos
  refine ⟨min r (ρ / (2 * L')), lt_min hrpos (by positivity), fun w hw hww H hH => ?_⟩
  have hwr : w ≤ r := hww.trans (min_le_left _ _)
  have hwρ : L' * w < ρ := by
    have h1 := hww.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hHs : ∀ s, ContDiff ℝ ∞ (H s) := fun s => contDiff_family_slice hH.contDiff s
  have hlip : ∀ s t, |t - R| ≤ w → ‖H s t - p R‖ ≤ L' * |t - R| := fun s t ht =>
    (hH.norm_le s t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hout : ∀ s t, w < |t - R| → deriv (H s) t = deriv p t := fun s t ht => by
    refine Filter.EventuallyEq.deriv_eq ?_
    have hcont : Continuous fun u : ℝ => |u - R| := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (eventually_gt_nhds ht)] with u hu
    exact hH.eq_self s u hu.le
  have hcentre : ∀ s, H s R = p R := fun s => by
    have h1 := hlip s R (by simp [hw.le])
    rw [sub_self, abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1
  have hmono : ∀ s, StrictMonoOn (fun u => ℓ (H s u)) (Icc (R - r) (R + r)) := fun s => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (ℓ.continuous.comp (hHs s).continuous).continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    have hu' : |u - R| < r := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [show (fun u => ℓ (H s u)) = ℓ ∘ H s from rfl, (ℓ.hasFDerivAt.comp_hasDerivAt u
      ((hHs s).differentiable (by simp) u).hasDerivAt).deriv]
    rcases le_or_gt |u - R| w with hu1 | hu1
    · exact hc.trans_le (hH.deriv_le s u hu1)
    · rw [hout s u hu1]
      exact hsecond (by rw [Real.dist_eq]; linarith)
  -- a parameter of the window meets only itself and the first branch
  have hcore : ∀ s t u, |t - R| ≤ w → H s u = H s t → u = t ∨ t = R ∧ u = L₀ := by
    intro s t u ht he
    by_cases huR : |u - R| ≤ r
    · refine Or.inl ((hmono s).injOn ?_ ?_ (congrArg ℓ he))
      · exact ⟨by linarith [(abs_le.1 huR).1], by linarith [(abs_le.1 huR).2]⟩
      · exact ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    · have hu : H s u = p u := hH.eq_self s u (by linarith [not_le.1 huR])
      rw [hu] at he
      by_cases huL : |u - L₀| ≤ r
      · obtain ⟨h1, h2⟩ := hfirst (y := u) (by rw [Real.dist_eq]; linarith)
        rw [← hL₀, ← hℓ, ← hm, hpLR, he] at *
        have h3 := hlip s t ht
        have h4 := hH.sq_le s t ht
        rw [← hℓ] at h4
        have h5 : c * |t - R| ^ 2 ≤ |t - R| * (e * |u - L₀|) := by
          rw [sq_abs]
          refine h4.trans ((le_abs_self _).trans ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        have h6 : m * |u - L₀| ≤ L' * |t - R| := h2.trans h3
        have h7 : e * L' = c * m / 2 := by rw [he']; field_simp
        have ht0 : |t - R| = 0 := by
          by_contra h0
          have htpos : 0 < |t - R| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          have h8 : c * |t - R| ≤ e * |u - L₀| := by nlinarith
          have h9 : e * (L' * |t - R|) = c * m / 2 * |t - R| := by rw [← mul_assoc, h7]
          nlinarith [mul_le_mul_of_nonneg_left h6 hepos.le,
            mul_le_mul_of_nonneg_left h8 hmpos.le, mul_pos (mul_pos hc hmpos) htpos]
        rw [ht0, mul_zero] at h6
        have hu0 : |u - L₀| = 0 := le_antisymm (nonpos_of_mul_nonpos_right h6 hmpos)
          (abs_nonneg _)
        exact Or.inr ⟨sub_eq_zero.1 (abs_eq_zero.1 ht0), sub_eq_zero.1 (abs_eq_zero.1 hu0)⟩
      · have h1 := hfar u (by linarith [not_le.1 huL]) (by linarith [not_le.1 huR])
        rw [← hR, he] at h1
        nlinarith [hlip s t ht]
  have hends : ∀ x ∈ τ.ends, x ≠ R → w ≤ |x - R| := fun x hx hne => by
    rcases lt_or_gt_of_ne hne with h' | h'
    · rw [abs_of_neg (sub_neg.2 h')]; linarith [hgap.add_le hx hRend h']
    · rw [abs_of_pos (sub_pos.2 h')]; linarith [hgap.add_le hRend hx h']
  have hval : ∀ s, ∀ x ∈ τ.ends, H s x = p x := fun s x hx => by
    by_cases hne : x = R
    · rw [hne, hcentre]
    · exact hH.eq_self s x (hends x hx hne)
  refine ⟨hH.contDiff, fun s => ⟨hHs s, h.pos, h.within, fun t ht => ?_, fun j => ?_, fun j => ?_,
    fun t ht u hu => ?_, fun t ht => ?_⟩⟩
  · rw [← h.eq_axis t ht]
    refine hH.eq_self s t ?_
    have hb := hgap.mem_bounds h.within hRend
    rcases le_abs.1 ht with h' | h'
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · rw [hval s _ (τ.mem_ends.2 ⟨j, Or.inl rfl⟩), hval s _ (τ.mem_ends.2 ⟨j, Or.inr rfl⟩)]
    exact h.eq_pair j
  · have hL : deriv (H s) (τ.L j) = deriv p (τ.L j) := by
      refine hout s _ ?_
      have hne : τ.L j ≠ R := fun h' => τ.R_ne_L i j h'.symm
      rcases lt_or_gt_of_ne hne with h' | h'
      · rw [abs_of_neg (sub_neg.2 h')]
        linarith [hgap.add_le (τ.mem_ends.2 ⟨j, Or.inl rfl⟩) hRend h', hgap.1]
      · rw [abs_of_pos (sub_pos.2 h')]
        linarith [hgap.add_le hRend (τ.mem_ends.2 ⟨j, Or.inl rfl⟩) h', hgap.1]
    rw [hL]
    by_cases hji : j = i
    · subst hji
      have h1 := hH.deriv_le s R (by simp [hw.le])
      rw [crossForm_apply] at h1
      exact hc.trans_le h1
    · rw [hout s _ ?_]
      · exact h.sign_pos j
      · have hne : τ.R j ≠ R := τ.R_injective.ne hji
        rcases lt_or_gt_of_ne hne with h' | h'
        · rw [abs_of_neg (sub_neg.2 h')]
          linarith [hgap.add_le (τ.mem_ends.2 ⟨j, Or.inr rfl⟩) hRend h', hgap.1]
        · rw [abs_of_pos (sub_pos.2 h')]
          linarith [hgap.add_le hRend (τ.mem_ends.2 ⟨j, Or.inr rfl⟩) h', hgap.1]
  · rcases le_or_gt |t - R| w with ht1 | ht1
    · rcases hcore s t u ht1 hu with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, Or.inr ⟨h1, h2⟩⟩
    · rcases le_or_gt |u - R| w with hu1 | hu1
      · rcases hcore s u t hu1 hu.symm with h' | ⟨h1, h2⟩
        · exact Or.inl h'.symm
        · exact Or.inr ⟨i, Or.inl ⟨h2, h1⟩⟩
      · rw [hH.eq_self s t ht1.le, hH.eq_self s u hu1.le] at hu
        exact h.unique t ht u hu
  · rcases le_or_gt |t - R| w with ht1 | ht1
    · intro h0
      have h1 := hH.deriv_le s t ht1
      rw [h0, map_zero] at h1
      linarith
    · rw [hout s t ht1]
      exact h.deriv_ne_zero t ht

/-- **Matching a second branch.**  If two curves have the same double point `i` with the same
velocity of the first branch, they are connected to two curves that agree near its second
parameter; outside a window of any small width nothing moves. -/
theorem exists_crossMatch (hp : IsDescPlane τ ε M η p) (hq : IsDescPlane τ ε M η q)
    (hgap : τ.IsGap M δ) (i : Fin k) (hL : p (τ.L i) = q (τ.L i))
    (hL' : deriv p (τ.L i) = deriv q (τ.L i)) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ (w : ℝ) (p' q' : ℝ → ℝ × ℝ), 0 < w ∧ w ≤ w₀ ∧ IsDescPlane τ ε M η p' ∧
      IsDescPlane τ ε M η q' ∧ Connected τ ε p p' ∧ Connected τ ε q q' ∧
      (∀ t, w ≤ |t - τ.R i| → p' t = p t ∧ q' t = q t) ∧
      ∀ t, |t - τ.R i| ≤ w / 2 → p' t = q' t := by
  have hpq : p (τ.R i) = q (τ.R i) := by rw [← hp.eq_pair, ← hq.eq_pair, hL]
  have hform : crossForm ε q τ i = crossForm ε p τ i := by simp [crossForm, hL']
  have ha : 0 < crossForm ε p τ i (deriv p (τ.R i)) := by
    rw [crossForm_apply]; exact hp.sign_pos i
  have hb : 0 < crossForm ε p τ i (deriv q (τ.R i)) := by
    rw [← hform, crossForm_apply]; exact hq.sign_pos i
  obtain ⟨c, L, η₁, hc, hη₁, hmatch⟩ :=
    CrossGerm.exists_match hp.contDiff hq.contDiff hpq _ ha hb
  obtain ⟨η₂, hη₂, hfp⟩ := exists_isDescFamily_of_window hp hgap i (c := c) (L := L) hc
  obtain ⟨η₃, hη₃, hfq⟩ := exists_isDescFamily_of_window hq hgap i (c := c) (L := L) hc
  set w := min (min η₁ w₀) (min η₂ η₃) with hw
  have hwpos : 0 < w := lt_min (lt_min hη₁ hw₀) (lt_min hη₂ hη₃)
  obtain ⟨H, G, hH, hG, heq⟩ := hmatch w hwpos ((min_le_left _ _).trans (min_le_left _ _))
  have hfH := hfp w hwpos ((min_le_right _ _).trans (min_le_left _ _)) H hH
  have hfG := hfq w hwpos ((min_le_right _ _).trans (min_le_right _ _)) G (hform.symm ▸ hG)
  exact ⟨w, H 1, G 1, hwpos, (min_le_left _ _).trans (min_le_right _ _), hfH.isDescPlane 1,
    hfG.isDescPlane 1, Relation.EqvGen.rel _ _ ⟨M, η, H, hfH, hH.zero, fun _ => rfl⟩,
    Relation.EqvGen.rel _ _ ⟨M, η, G, hfG, hG.zero, fun _ => rfl⟩,
    fun t ht => ⟨hH.eq_self 1 t ht, hG.eq_self 1 t ht⟩, heq⟩

end Descending
