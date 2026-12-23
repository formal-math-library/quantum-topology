import Canon.Lemmas.SharedLemmasB.Proofs.KnotTypes
import Canon.Lemmas.Knot.PolygonChain.Class
import Canon.Other.Proofs.Lemmas.Knot.Polygon.EdgeList
import Canon.Published3.Knot.PolygonalLink

/-!
# The type of a polygon and its smooth forms

The type of an embedded polygon is defined by rounding its corners a little. The official smooth
forms of a polygonal link are the links that every smooth link close to the polygons, in position
and in direction, is isotopic to. For one polygon the two agree, because a polygon with slightly
rounded corners is close to the polygon.

## Main results

* `Published3.Links.PolygonType.isLoopOfType_iff_isSmoothForm`: polygons given by lists.
* `Published3.Links.PolygonType.type_eq_iff_isSmoothForm`: polygons given by sequences.
-/

open Real Set
open scoped Manifold RealInnerProductSpace Topology

namespace Published3.Links.PolygonType

open Canon.Polygon Knot

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {l : List E}

/-- The members of a list in turn, counted by natural numbers or by integers. -/
private theorem listCycle_natCast_eq (k : ℕ) : listCycle l k = loop l k := by
  simp only [listCycle, loop]
  rw [← Int.natCast_mod, Int.toNat_natCast]

/-- The closed path around a list of points, run through in time one. -/
private theorem polyPath_eq_curve (hl : 0 < l.length) (t : ℝ) :
    polyPath l.length (listCycle l) (2 * π * t) =
      Canon.Polygon.curve l.length (loop l) (uniformTime l.length) (max · 0) t := by
  have hl' : (0 : ℝ) < l.length := by exact_mod_cast hl
  have hclosed : loop l l.length = loop l 0 := by simp [loop]
  set m := l.length with hm
  set z := ⌊(m : ℝ) * t⌋ with hz
  have hzm := Int.emod_nonneg z (show (m : ℤ) ≠ 0 by omega)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hzm
  have hkm : k < m := by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < m by omega)
    omega
  have hdiv : z = k + z / m * m := by
    have := Int.emod_add_mul_ediv z m
    rw [hk] at this
    linarith
  have hper : ∀ (c : ℤ) (i : ℤ), listCycle l (i + c * m) = listCycle l i := fun c i => by
    unfold listCycle
    rw [← hm, Int.add_mul_emod_self_right]
  have e : (m : ℝ) * (2 * π * t) / (2 * π) = m * t := by field_simp
  have ht : t = (z / m : ℤ) + (uniformTime m k + Int.fract (m * t) / m) := by
    have h1 := Int.floor_add_fract ((m : ℝ) * t)
    rw [← hz] at h1
    have h2 : (z : ℝ) = k + (z / m : ℤ) * m := by exact_mod_cast hdiv
    rw [uniformTime, ← add_div, eq_comm, ← eq_sub_iff_add_eq', div_eq_iff hl'.ne']
    linarith
  have hstep : uniformTime m (k + 1) - uniformTime m k = 1 / m := by
    simp only [uniformTime]
    push_cast
    ring
  rw [polyPath, e, ← hz]
  conv_rhs => rw [ht]
  rw [(isTimed_uniformTime hl hclosed).curve_max_eq hkm (by positivity)
    (by rw [hstep]; exact div_lt_div_of_pos_right (Int.fract_lt_one _) hl'), velocity_of_lt hkm,
    hstep, smul_smul, hdiv, hper, add_right_comm, hper, listCycle_natCast_eq,
    show (k : ℤ) + 1 = (k + 1 : ℕ) by push_cast; rfl, listCycle_natCast_eq]
  congr 2
  field_simp

/-- The path around an embedded polygon meets itself nowhere. -/
private theorem polyPath_injective (h : IsEmbedded l.length (loop l)) {s t : ℝ}
    (e : polyPath l.length (listCycle l) s = polyPath l.length (listCycle l) t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have key : ∀ u : ℝ, 2 * π * (u / (2 * π)) = u := fun u => mul_div_cancel₀ u (by positivity)
  rw [← key s, ← key t, polyPath_eq_curve h.pos, polyPath_eq_curve h.pos] at e
  have h1 := h.coe_eq_of_curve_max_eq (isTimed_uniformTime h.pos h.closed) e
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h1)
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  push_cast
  rw [hk]
  field_simp
  ring

/-- An embedded polygon has at least three vertices. -/
private theorem three_le (h : IsEmbedded l.length (loop l)) : 3 ≤ l.length := by
  have h0 := h.pos
  have hc := h.closed
  by_contra hlt
  rcases (show l.length = 1 ∨ l.length = 2 by omega) with h1 | h1 <;> rw [h1] at h hc
  · exact h.edge_ne_zero (i := 0) one_pos (by simp [hc])
  · exact h.edge_ne_neg_smul (i := 0) (j := 1) two_pos one_lt_two rfl one_pos (by simp [hc])

/-- A list of points is an embedded polygon exactly if the polygonal link with this one component
is embedded. -/
theorem isEmbedded_iff :
    IsEmbedded l.length (loop l) ↔ PolyLink.Embedded fun _ : Fin 1 => l := by
  refine ⟨fun h => embedded_of_polyPath (three_le h) _ (fun _ => rfl) fun i j s t e =>
    ⟨Subsingleton.elim i j, polyPath_injective h e⟩, fun h => ?_⟩
  have hl : 0 < l.length := by have := h.three_le 0; omega
  have hedge : ∀ i < l.length, (loop l i, loop l (i + 1)) ∈ PolyLink.edges fun _ : Fin 1 => l :=
    fun i hi => ⟨0, List.mem_iff_getElem.2 ⟨i, by rwa [PolyLink.length_edgeList], by
      simp only [PolyLink.edgeList, List.getElem_zip, List.getElem_rotate, loop,
        Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ (Nat.mod_lt (i + 1) hl)]⟩⟩
  have hinj : ∀ i < l.length, ∀ j < l.length, loop l i = loop l j → i = j := by
    intro i hi j hj e
    simp only [loop, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ hj] at e
    exact (h.nodup 0).getElem_inj_iff.1 e
  have hmem : ∀ (p q : E), ∀ a ∈ Ico (0 : ℝ) 1, p + a • (q - p) ∈ segment ℝ p q := fun p q a ha =>
    segment_eq_image' ℝ p q ▸ ⟨a, ⟨ha.1, ha.2.le⟩, rfl⟩
  refine ⟨hl, by simp [loop], fun i hi j hj a ha b hb e => ?_⟩
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    have h1 := h.fst_ne_snd (hedge i hi)
    have h2 : (a - b) • (loop l (i + 1) - loop l i) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel e
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 h1.symm))
  · exfalso
    have h1 := h.inter _ (hedge i hi) _ (hedge j hj) (fun e' => hij (hinj i hi j hj
      (Prod.mk.inj e').1)) _ (hmem _ _ a ha) (e ▸ hmem _ _ b hb)
    have ha0 := eq_zero_of_mem_endpoints rfl ha.2 (h.fst_ne_snd (hedge i hi)) h1.1
    have hb0 := eq_zero_of_mem_endpoints e hb.2 (h.fst_ne_snd (hedge j hj)) h1.2
    rw [ha0, hb0, zero_smul, zero_smul, add_zero, add_zero] at e
    exact hij (hinj i hi j hj e)

/-- At a rounded corner the velocity lies between those of the two edges, and an edge counts only
near the times at which it is run through. So a direction in which the polygon advances throughout
a time of more than the width of the corner is one in which the rounded polygon advances. -/
private theorem inner_deriv_pos {m : ℕ} {p : ℕ → E} {τ : ℕ → ℝ} (h : IsTimed m p τ) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ k < m, 2 * δ < τ (k + 1) - τ k) {w : E} {μ t : ℝ} (hμ : 0 < μ)
    (hw : MonoRate (Canon.Polygon.curve m p τ (max · 0)) w μ (t - δ) (t + δ)) :
    ∃ d : E, 0 < ⟪d, w⟫ ∧ HasDerivAt (Canon.Polygon.curve m p τ (smoothedMax δ)) d t := by
  obtain ⟨j, n, x, hj, ht, hlo, hhi⟩ := h.exists_inDomain hgap t
  have hx : x = t - n - τ j := by rw [ht]; ring
  have hev : Canon.Polygon.curve m p τ (smoothedMax δ) =ᶠ[nhds t]
      fun t' => corner m p τ (smoothedMax δ) j (t' - n - τ j) := by
    have hlo' : n + (prevTime m τ j + δ) < t := by linarith
    have hhi' : t < n + (τ (j + 1) - δ) := by linarith
    filter_upwards [Ioo_mem_nhds hlo' hhi'] with t' ht'
    have := h.curve_eq_corner (isHinge_smoothedMax hδ) hj (x := t' - n - τ j)
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ n
    rwa [show (n : ℝ) + (τ j + (t' - n - τ j)) = t' by ring] at this
  set v := velocity m p τ (j + (m - 1)) with hv
  set v' := velocity m p τ j with hv'
  set σ := Canon.Braiding.rampSlope (x / δ) with hσ
  have hd : HasDerivAt (corner m p τ (smoothedMax δ) j) ((1 : ℝ) • v + σ • (v' - v)) x :=
    (((hasDerivAt_id x).smul_const _).const_add _).add
      ((hasDerivAt_smoothedMax hδ.ne' x).smul_const _)
  have hsh : HasDerivAt (fun t' : ℝ => t' - n - τ j) 1 t :=
    ((hasDerivAt_id' t).sub_const (n : ℝ)).sub_const (τ j)
  have hd' : HasDerivAt (fun t' => corner m p τ (smoothedMax δ) j (t' - n - τ j))
      ((1 : ℝ) • ((1 : ℝ) • v + σ • (v' - v))) t :=
    HasDerivAt.scomp (g₁ := corner m p τ (smoothedMax δ) j) t (hx ▸ hd) hsh
  refine ⟨_, ?_, hd'.congr_of_eventuallyEq hev⟩
  -- an edge that is run through between two times near `t` advances along `w`
  have key : ∀ (a b : ℝ) (u : E), a < b → x - δ ≤ a → b ≤ x + δ →
      (∀ y, a ≤ y → y ≤ b → corner m p τ (max · 0) j y = p j + y • u) → 0 < ⟪u, w⟫ := by
    intro a b u hab ha hb hu
    have hplain : ∀ y, a ≤ y → y ≤ b →
        Canon.Polygon.curve m p τ (max · 0) (n + (τ j + y)) = p j + y • u := fun y h1 h2 =>
      (h.curve_eq_corner (isHinge_max le_rfl) hj ⟨by linarith, by linarith⟩ n).trans (hu y h1 h2)
    have h1 := hw (n + (τ j + a)) (n + (τ j + b)) (by linarith) (by linarith) (by linarith)
    rw [hplain a le_rfl hab.le, hplain b hab.le le_rfl,
      show p j + b • u - (p j + a • u) = (b - a) • u by module, real_inner_smul_left] at h1
    exact (mul_pos_iff_of_pos_left (sub_pos.2 hab)).1
      ((mul_pos hμ (by linarith)).trans_le h1)
  have h0 : x < δ → 0 < ⟪v, w⟫ := fun hxδ =>
    key (x - δ) (min x 0) v (lt_min (by linarith) (by linarith)) le_rfl
      ((min_le_left x 0).trans (by linarith)) fun y _ hy => by
        rw [corner, max_eq_right (hy.trans (min_le_right x 0)), zero_smul, add_zero]
  have h1 : -δ < x → 0 < ⟪v', w⟫ := fun hxδ =>
    key (max x 0) (x + δ) v' (max_lt (by linarith) (by linarith))
      (le_trans (by linarith) (le_max_left x 0)) le_rfl fun y hy _ => by
        rw [corner, bend, max_eq_left ((le_max_right x 0).trans hy)]
        module
  have hσ0 : 0 ≤ σ := Real.smoothTransition.nonneg _
  have hσ1 : σ ≤ 1 := Real.smoothTransition.le_one _
  rw [one_smul, one_smul, inner_add_left, real_inner_smul_left, inner_sub_left]
  rcases le_or_gt x (-δ) with hx1 | hx1
  · have : σ = 0 := Canon.Braiding.rampSlope_eq_zero (by rw [div_le_iff₀ hδ]; linarith)
    rw [this]
    linarith [h0 (by linarith)]
  rcases le_or_gt δ x with hx2 | hx2
  · have : σ = 1 := Canon.Braiding.rampSlope_eq_one (by rw [le_div_iff₀ hδ]; linarith)
    rw [this]
    linarith [h1 (by linarith)]
  rcases hσ0.lt_or_eq with h2 | h2
  · nlinarith [h0 hx2, h1 hx1, mul_pos h2 (h1 hx1), mul_nonneg (sub_nonneg.2 hσ1) (h0 hx2).le]
  · rw [← h2]
    linarith [h0 hx2]

/-- As close as wanted to an embedded polygon there is a smooth knot of its type. -/
private theorem exists_isNear (h : IsEmbedded l.length (loop l)) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) : ∃ M : Knot.Link (𝓡 3) E 1, M.toPeriodOneKnot.type = type (loop l) h ∧
      IsNear (PolygonalLink.curve fun _ => l) ρ ε M := by
  have hτ := isTimed_uniformTime h.pos h.closed
  set m := l.length with hm
  set τ := uniformTime m with hτ'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h.pos
  obtain ⟨δ₀, hδ₀, H⟩ := exists_knot_type h hτ
  -- all small widths do
  have small : ∀ c > 0, ∀ B : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * B < c := fun c hc B =>
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hc
  obtain ⟨δ, ⟨⟨h1, h2⟩, h3, h4⟩, hδ⟩ :=
    ((((small δ₀ hδ₀ 1).and (small (1 / m) (by positivity) 2)).and ((small ρ hρ (2 * π)).and
      (small ε hε (∑ k ∈ Finset.range (m + 1), ‖bend m (loop l) τ k‖)))).and
        self_mem_nhdsWithin).exists
  obtain ⟨K, hK, hKt⟩ := H δ ⟨hδ, by simpa using h1⟩
  obtain ⟨M, rfl⟩ := SharedLemmasB.toPeriodOneKnot_surjective K
  have hcurve : ∀ t, M 0 t = Canon.Polygon.curve m (loop l) τ (smoothedMax δ) ((2 * π)⁻¹ * t) :=
    fun t => by
      rw [← hK, Link.toPeriodOneKnot_curve, mul_inv_cancel_left₀ (by positivity)]
  have hpoly : ∀ t, polyPath m (listCycle l) t =
      Canon.Polygon.curve m (loop l) τ (max · 0) ((2 * π)⁻¹ * t) := fun t => by
    rw [← polyPath_eq_curve h.pos, mul_inv_cancel_left₀ (by positivity)]
  refine ⟨M, hKt, fun i t => ?_, fun i t w μ hμ hw => ?_⟩ <;>
    obtain rfl : i = 0 := Subsingleton.elim _ _
  · rw [hcurve]
    change ‖_ - polyPath m (listCycle l) t‖ ≤ ε
    rw [hpoly]
    exact (IsTimed.norm_curve_smoothedMax_sub_le hδ _).trans h4.le
  · have hgap : ∀ k < m, 2 * δ < τ (k + 1) - τ k := fun k _ => by
      have : τ (k + 1) - τ k = 1 / m := by
        simp only [hτ', uniformTime]
        push_cast
        ring
      linarith
    have ht : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
    obtain ⟨d, hd, hder⟩ := inner_deriv_pos hτ hδ hgap (w := w) (μ := 2 * π * μ)
      (t := (2 * π)⁻¹ * t) (by positivity) fun a b ha hab hb => by
        have := hw (2 * π * a) (2 * π * b)
          (by linarith [mul_le_mul_of_nonneg_left ha two_pi_pos.le]) (by gcongr)
          (by linarith [mul_le_mul_of_nonneg_left hb two_pi_pos.le])
        change _ ≤ ⟪polyPath m (listCycle l) _ - polyPath m (listCycle l) _, w⟫ at this
        rw [polyPath_eq_curve h.pos, polyPath_eq_curve h.pos] at this
        linarith
    have hM : HasDerivAt (M 0) ((2 * π)⁻¹ • d) t := by
      rw [show M 0 = fun t => Canon.Polygon.curve m (loop l) τ (smoothedMax δ) ((2 * π)⁻¹ * t) from
        funext hcurve]
      exact HasDerivAt.scomp (g₁ := Canon.Polygon.curve m (loop l) τ (smoothedMax δ)) t hder
        (by simpa using (hasDerivAt_id t).const_mul (2 * π)⁻¹)
    rw [hM.deriv, real_inner_smul_left]
    positivity

/-- **The type of a polygon is that of its smooth forms.** The closed polygon through the points of
a list is embedded and has the type of the smooth knot `L` exactly if `L` is a smooth form of the
polygonal link with this polygon as its one component. -/
theorem isLoopOfType_iff_isSmoothForm {L : Knot.Link (𝓡 3) E 1} :
    IsLoopOfType l L.toPeriodOneKnot.type ↔ PolygonalLink.IsSmoothForm (fun _ => l) L := by
  constructor
  · rintro ⟨h, hL⟩
    have hP := isEmbedded_iff.1 h
    refine ⟨hP, ?_⟩
    obtain ⟨L₀, ρ, hρ, ε, hε, H⟩ := (realises_polyPath (three_le h) (fun _ : Fin 1 => l)
      (fun _ => rfl) fun i j s t e =>
        ⟨Subsingleton.elim i j, polyPath_injective h e⟩).exists_nearIso hP
    obtain ⟨M, hM, hn⟩ := exists_isNear h hρ hε
    exact NearIso.isotopic ⟨ρ, hρ, ε, hε, H⟩
      ((H M hn).symm.trans (Link.type_toPeriodOneKnot_eq_iff.1 (hM.trans hL)))
  · rintro ⟨hP, ρ, hρ, ε, hε, H⟩
    have h := isEmbedded_iff.2 hP
    obtain ⟨M, hM, hn⟩ := exists_isNear h hρ hε
    exact ⟨h, hM.symm.trans (Link.type_toPeriodOneKnot_eq_iff.2 (H M hn))⟩

/-- The type of an embedded polygon with `m` vertices is that of the smooth knot `L` exactly if `L`
is a smooth form of the polygonal link with this polygon as its one component. -/
theorem type_eq_iff_isSmoothForm {m : ℕ} {p : ℕ → E} (h : IsEmbedded m p)
    {L : Knot.Link (𝓡 3) E 1} : type p h = L.toPeriodOneKnot.type ↔
      PolygonalLink.IsSmoothForm (fun _ => List.ofFn fun k : Fin m => p k) L := by
  have hl : (List.ofFn fun k : Fin m => p k).length = m := List.length_ofFn
  have hloop : loop (List.ofFn fun k : Fin m => p k) = Canon.Polygon.rotate m 0 p :=
    funext fun k => by
      have hk : k % m < m := Nat.mod_lt _ h.pos
      simp [loop, Canon.Polygon.rotate, hk]
  rw [← isLoopOfType_iff_isSmoothForm, IsLoopOfType, hl, hloop, ← type_rotate h 0]
  exact ⟨fun e => ⟨h.rotate 0, e⟩, fun ⟨_, e⟩ => e⟩

end Published3.Links.PolygonType
