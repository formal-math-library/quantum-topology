/-
Frames and coordinates near a framed disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Coordinates

/-!
# Frames and coordinates near a framed disc

The frames by which the boundary arcs of a disc get their classes are uniformly far from being
opposite to the covectors of the disc.  So they also serve for maps near the disc, whose boundary
points have coordinates near those of the disc.

## Main definitions and results

* `KnotContact.LinkCoordinates.HasRoom`: constants for maps near a disc.
* `KnotContact.LinkCoordinates.HasClasses.exists_hasRoom`: there are such constants.
-/

open Set Filter Topology Metric Quaternion Bornology
open scoped Quaternion

noncomputable section

namespace KnotContact

theorem direction_eq_of_norm_eq_one {x : Phase} (hx : ‖x.2‖ = 1) : direction x = x.2 := by
  simp [direction, hx]

theorem norm_add_imQuat_le (q : ℍ[ℝ]) (x y : Phase) : ‖q + imQuat (direction x)‖ ≤
    ‖q + imQuat (direction y)‖ + dist (unitCovector x) (unitCovector y) := by
  refine (sub_le_iff_le_add'.1 (norm_sub_norm_le _ _)).trans (add_le_add_right ?_ _)
  rw [add_sub_add_left_eq_sub, ← dist_eq_norm, isometry_imQuat.dist_eq]
  exact le_max_right _ _

theorem eventually_forall_norm_le {E : Type*} [SeminormedAddCommGroup E] {a : E} {P : E → Prop}
    (h : ∀ᶠ z in 𝓝 a, P z) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z, ‖z - a‖ ≤ s → P z := by
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h
  exact (eventually_lt_nhds hρ).mono fun s hs z hz =>
    h ((dist_eq_norm z a).trans_lt (hz.trans_lt hs))

theorem eventually_forall_le_norm {P : ℂ → Prop} (h : ∀ᶠ z in cocompact ℂ, P z) :
    ∀ᶠ R : ℝ in atTop, ∀ z, R ≤ ‖z‖ → P z := by
  rw [← Metric.cobounded_eq_cocompact] at h
  obtain ⟨R, -, h⟩ := hasBasis_cobounded_norm.eventually_iff.1 h
  exact (eventually_ge_atTop R).mono fun R' hR z hz => h (hR.trans hz)

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type*} {D : ℂ → Phase}

section

variable {x : ι → ℝ} {e : ι → S.FramedChord} {c : S.FramedChord}

/-- Points of a framed disc tend to a point of its domain, or their unit covectors tend to one of a
framed chord. -/
theorem IsFramedDisc.exists_limit (hD : S.IsFramedDisc D x e c) (l : Ultrafilter ℂ)
    (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ ∀ i, z ≠ x i) :
    (∃ z, (z ∈ upperHalf ∧ ∀ i, z ≠ x i) ∧ ↑l ≤ 𝓝 z ∧ Tendsto D l (𝓝 (D z))) ∨
    (∃ i, ↑l ≤ 𝓝 (x i : ℂ) ∧ ∃ t ∈ Icc 0 Real.pi,
      Tendsto (fun z => unitCovector (D z)) l (𝓝 ((e i).curve t))) ∨
    (↑l ≤ cocompact ℂ ∧ ∃ t ∈ Icc 0 Real.pi,
      Tendsto (fun z => unitCovector (D z)) l (𝓝 (c.curve t))) := by
  have key : ∀ (f : S.FramedChord) (a : ℝ),
      Tendsto (fun z : ℂ => dist (unitCovector (D z)) (f.curve (z - a).arg)) l (𝓝 0) →
      ∃ t ∈ Icc 0 Real.pi, Tendsto (fun z => unitCovector (D z)) l (𝓝 (f.curve t)) := by
    intro f a h
    have h1 : ∀ᶠ z : ℂ in l, (z - a).arg ∈ Icc 0 Real.pi := hl.mono fun z hz =>
      ⟨Complex.arg_nonneg_iff.2 (by simpa using (show 0 ≤ z.im from hz.1)), Complex.arg_le_pi _⟩
    obtain ⟨t, ht, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map fun z : ℂ => (z - a).arg)
      (le_principal_iff.2 h1)
    have h2 : Tendsto (fun z : ℂ => f.curve (z - a).arg) l (𝓝 (f.curve t)) :=
      (f.continuousOn t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, h1⟩)
    exact ⟨t, ht, (tendsto_iff_of_dist h).2 h2⟩
  by_cases hc : (l : Filter ℂ) ≤ cocompact ℂ
  · refine Or.inr (Or.inr ⟨hc, key c 0 ?_⟩)
    simpa using hD.tendsto_top.mono_left (le_inf hc (le_principal_iff.2 (hl.mono fun z hz => hz.1)))
  · obtain ⟨s, hs, hsl⟩ := Filter.not_le.1 hc
    obtain ⟨k, hk, hks⟩ := mem_cocompact.1 hs
    have hkl : k ∈ l := by
      by_contra h
      exact hsl (mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 h) hks)
    obtain ⟨z₀, -, hz₀⟩ := hk.ultrafilter_le_nhds l (le_principal_iff.2 hkl)
    have him : z₀ ∈ upperHalf := (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto
      hz₀ (hl.mono fun z hz => hz.1)
    by_cases hz : ∀ i, z₀ ≠ (x i : ℂ)
    · exact Or.inl ⟨z₀, ⟨him, hz⟩, hz₀, (hD.continuousOn z₀ ⟨him, hz⟩).mono_left
        (le_inf hz₀ (le_principal_iff.2 hl))⟩
    push Not at hz
    obtain ⟨i, rfl⟩ := hz
    exact Or.inr (Or.inl ⟨i, hz₀, key (e i) (x i) ((hD.tendsto i).mono_left
      (le_inf hz₀ (le_principal_iff.2 (hl.mono fun z hz => ⟨hz.1, hz.2 i⟩))))⟩)

/-- The frames of a framed disc are uniformly far from being opposite to its covectors. -/
theorem IsFramedDisc.exists_le_norm (hD : S.IsFramedDisc D x e c) {G : ℂ → sphere (0 : ℍ[ℝ]) 1}
    (hG : Continuous G)
    (hne : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → (adPair (G z)).1 ≠ -imQuat (direction (D z)))
    (htop : ∀ᶠ z in cocompact ℂ, G z = c.frame)
    (hx : ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), G z = (e i).frame) :
    ∃ δ > 0, ∀ z ∈ upperHalf, (∀ i, z ≠ x i) →
      δ ≤ ‖(adPair (G z)).1 + imQuat (direction (D z))‖ := by
  by_contra! h
  choose z hz hz' hlt using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hl : (Ultrafilter.of (map z atTop) : Filter ℂ) ≤ map z atTop := Ultrafilter.of_le _
  generalize Ultrafilter.of (map z atTop) = l at hl
  have h0 : Tendsto (fun z => ‖(adPair (G z)).1 + imQuat (direction (D z))‖) l (𝓝 0) :=
    Tendsto.mono_left (tendsto_map'_iff.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => (hlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat)) hl
  have key : ∀ (f : S.FramedChord), (∀ᶠ z in l, G z = f.frame) → ∀ t ∈ Icc 0 Real.pi,
      ¬ Tendsto (fun z => unitCovector (D z)) l (𝓝 (f.curve t)) := by
    intro f hf t ht hlim
    have h1 : Tendsto (fun z => (adPair (G z)).1 + imQuat (direction (D z))) l
        (𝓝 ((adPair f.frame).1 + imQuat (f.curve t).2)) :=
      (tendsto_const_nhds.congr' (hf.mono fun z hz => by rw [hz])).add
        ((continuous_imQuat.tendsto _).comp ((continuous_snd.tendsto _).comp hlim))
    exact f.ne t ht (eq_neg_of_add_eq_zero_left (norm_eq_zero.1
      (tendsto_nhds_unique h1.norm h0)))
  obtain ⟨z, hz, hlz, hlim⟩ | ⟨i, hli, t, ht, hlim⟩ | ⟨hlc, t, ht, hlim⟩ := hD.exists_limit l
    (hl (mem_map.2 (univ_mem' fun n => ⟨hz n, hz' n⟩)))
  · have h1 : Tendsto (fun z => (adPair (G z)).1 + imQuat (direction (D z))) l
        (𝓝 ((adPair (G z)).1 + imQuat (direction (D z)))) :=
      ((continuous_fst.comp (continuous_adPair.comp hG)).continuousAt.tendsto.mono_left hlz).add
        ((continuous_imQuat.tendsto _).comp ((continuous_snd.tendsto _).comp
          ((continuousAt_unitCovector (hD.fibre_ne_zero z hz.1 hz.2)).tendsto.comp hlim)))
    exact hne z hz.1 hz.2 (eq_neg_of_add_eq_zero_left (norm_eq_zero.1
      (tendsto_nhds_unique h1.norm h0)))
  · exact key _ (hli (hx i)) t ht hlim
  · exact key _ (hlc htop) t ht hlim

end

variable {k : ℕ}

variable (S) in
/-- There is room about the disc `D` with the frames `G` and the coordinates `lift`: up to the
distance `s₀` from the punctures, and from the distance `R₀` on, the frames are those of the framed
chords and the coordinates are near those of their ends; and boundary points whose unit covectors
are `η`-near to those of `D` have coordinates near those of `D`. -/
structure HasRoom (D : ℂ → Phase) (x : Fin k → ℝ) (e : Fin k → S.FramedChord) (c : S.FramedChord)
    (A : Fin (k + 1) → Fin 3 → ℤ) (G : ℂ → sphere (0 : ℍ[ℝ]) 1) (lift : ℝ → Fin 3 → ℝ)
    (η s₀ R₀ : ℝ) : Prop where
  /-- The frames are continuous. -/
  continuous : Continuous G
  /-- The far distance is not negative. -/
  nonneg : 0 ≤ R₀
  /-- The punctures are apart. -/
  sep : ∀ i j, i < j → x i + s₀ < x j - s₀
  /-- The punctures are not far away. -/
  lt : ∀ i, |x i| + s₀ < R₀
  /-- The frames near the punctures. -/
  frame_eq : ∀ i (z : ℂ), ‖z - x i‖ ≤ s₀ → G z = (e i).frame
  /-- The frame far away. -/
  frame_top : ∀ z, R₀ ≤ ‖z‖ → G z = c.frame
  /-- The frames are not opposite to near covectors. -/
  ne : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → ∀ y, dist (unitCovector y) (unitCovector (D z)) ≤ η →
    (adPair (G z)).1 ≠ -imQuat (direction y)
  /-- The coordinates to the left of a puncture. -/
  left : ∀ i, ∀ t < x i, |t - x i| ≤ s₀ → dist (lift t) ((e i).left + turns (A i.castSucc)) ≤ 1
  /-- The coordinates to the right of a puncture. -/
  right : ∀ i, ∀ t > x i, |t - x i| ≤ s₀ → dist (lift t) (e i).right ≤ 1
  /-- Near boundary points have near coordinates. -/
  near : ∀ t : ℝ, (∀ i, t ≠ x i) → ∀ y ∈ conormalCone K ∪ fibreCone p,
    dist (unitCovector y) (unitCovector (D t)) ≤ η →
      ∃ v, S.HasCoordinates y (G t) v ∧ dist v (lift t) ≤ 1 / 2
  /-- Near boundary points at near places have near coordinates. -/
  arc : ∀ t : ℝ, (∀ i, t ≠ x i) → ∀ y v, S.HasCoordinates y (G t) v →
    dist (unitCovector y) (unitCovector (D t)) ≤ η →
      ∀ᶠ q : ℝ in 𝓝 t, dist (lift q) (lift t) ≤ 1 ∧ ∀ y' ∈ conormalCone K ∪ fibreCone p,
        dist (unitCovector y') (unitCovector (D q)) ≤ η →
          ∃ v', S.HasCoordinates y' (G q) v' ∧ dist v' v ≤ 1
  /-- The coordinates far to the left. -/
  bot : ∀ t ≤ -R₀, dist (lift t) c.left ≤ 1 / 2
  /-- The coordinates far to the right. -/
  top : ∀ t ≥ R₀, dist (lift t) (c.right + turns (A (Fin.last k))) ≤ 1 ∧
    ∀ y ∈ conormalCone K ∪ fibreCone p, dist (unitCovector y) (unitCovector (D t)) ≤ η →
      ∃ v, S.HasCoordinates y c.frame v ∧ dist v c.right ≤ 1

variable {x : Fin k → ℝ} {e : Fin k → S.FramedChord} {c : S.FramedChord}

/-- There is room about a disc whose boundary arcs have classes. -/
theorem HasClasses.exists_hasRoom {A : Fin (k + 1) → Fin 3 → ℤ} (hx : StrictMono x)
    (hD : S.IsFramedDisc D x e c) (hA : S.HasClasses D x e c A) :
    ∃ G lift, ∃ η > 0, ∃ s₀ > 0, ∃ R₀, S.HasRoom D x e c A G lift η s₀ R₀ := by
  obtain ⟨G, lift, hG, hne, htop, hpt, hlift, hbot, htop', hlr⟩ := hA
  obtain ⟨δ₁, hδ₁, h1⟩ := hD.exists_le_norm hG hne htop hpt
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hc0 : direction (c.curve 0) = (c.curve 0).2 := direction_eq_of_norm_eq_one
    (c.norm_eq_one 0 h0)
  have hc1 : unitCovector (c.curve 0) = c.curve 0 := Prod.ext rfl hc0
  obtain ⟨δ, hδ, hδ', hδ''⟩ : ∃ δ > 0, 2 * δ ≤ δ₁ ∧
      δ ≤ ‖(adPair c.frame).1 + imQuat (direction (c.curve 0))‖ := by
    have h2 : 0 < ‖(adPair c.frame).1 + imQuat (direction (c.curve 0))‖ := norm_pos_iff.2
      fun h2 => c.ne 0 h0 (by rw [← hc0]; exact eq_neg_of_add_eq_zero_left h2)
    exact ⟨min (δ₁ / 2) _, lt_min (half_pos hδ₁) h2, by
      linarith [min_le_left (δ₁ / 2) ‖(adPair c.frame).1 + imQuat (direction (c.curve 0))‖],
      min_le_right _ _⟩
  obtain ⟨η₁, hη₁, hnear⟩ := exists_hasCoordinates_near S hδ (half_pos one_pos)
  obtain ⟨η, hη, hηδ, hηη⟩ : ∃ η > 0, η ≤ δ ∧ 4 * η ≤ η₁ :=
    ⟨min δ (η₁ / 4), lt_min hδ (by positivity), min_le_left _ _, by
      linarith [min_le_right δ (η₁ / 4)]⟩
  have hgap : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → ∀ y,
      dist (unitCovector y) (unitCovector (D z)) ≤ η →
        δ ≤ ‖(adPair (G z)).1 + imQuat (direction y)‖ := by
    intro z hz hz' y hy
    have h2 := norm_add_imQuat_le (adPair (G z)).1 (D z) y
    rw [dist_comm] at h2
    linarith [h1 z hz hz']
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ upperHalf := fun t => (Complex.ofReal_im t).ge
  have hoff : ∀ t : ℝ, (∀ i, t ≠ x i) → ∀ i, (t : ℂ) ≠ x i := fun t ht i h =>
    ht i (Complex.ofReal_injective h)
  obtain ⟨s₀, hs₀, hsep, hframe, hleft, hright⟩ : ∃ s₀ > 0, (∀ i j, i < j → x i + s₀ < x j - s₀) ∧
      (∀ i (z : ℂ), ‖z - x i‖ ≤ s₀ → G z = (e i).frame) ∧
      (∀ i (t : ℝ), ‖t - x i‖ ≤ s₀ → t ∈ Iio (x i) →
        dist (lift t) ((e i).left + turns (A i.castSucc)) ≤ 1) ∧
      ∀ i (t : ℝ), ‖t - x i‖ ≤ s₀ → t ∈ Ioi (x i) → dist (lift t) (e i).right ≤ 1 := by
    have h2 : ∀ᶠ s₀ : ℝ in 𝓝 0, ∀ i j, i < j → x i + s₀ < x j - s₀ := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i < j
      · exact (ContinuousAt.eventually_lt (f := fun s₀ => x i + s₀) (g := fun s₀ => x j - s₀)
          (by fun_prop) (by fun_prop) (by simpa using hx hij)).mono fun s₀ h _ => h
      · exact Eventually.of_forall fun s₀ h => absurd h hij
    have h3 := eventually_all.2 fun i => eventually_forall_norm_le (hpt i)
    have h4 := eventually_all.2 fun i => eventually_forall_norm_le (eventually_nhdsWithin_iff.1
      ((hlr i).1.eventually (closedBall_mem_nhds _ one_pos)))
    have h5 := eventually_all.2 fun i => eventually_forall_norm_le (eventually_nhdsWithin_iff.1
      ((hlr i).2.eventually (closedBall_mem_nhds _ one_pos)))
    obtain ⟨s₀, ⟨h2, h3, h4, h5⟩, hs₀⟩ := (((h2.and (h3.and (h4.and h5))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨s₀, hs₀, h2, h3, h4, h5⟩
  obtain ⟨R₀, hR₀, hlt, htop, hbot, hlim, hcurve⟩ : ∃ R₀ ≥ 0, (∀ i, |x i| + s₀ < R₀) ∧
      (∀ z, R₀ ≤ ‖z‖ → G z = c.frame) ∧ (∀ t ≤ -R₀, dist (lift t) c.left ≤ 1 / 2) ∧
      (∀ t ≥ R₀, dist (lift t) (c.right + turns (A (Fin.last k))) ≤ 1) ∧
      ∀ t : ℝ, t ≥ R₀ → dist (unitCovector (D t)) (c.curve 0) ≤ η := by
    have h2 : ∀ᶠ R₀ : ℝ in atTop, ∀ i, |x i| + s₀ < R₀ :=
      eventually_all.2 fun i => eventually_gt_atTop _
    have h3 := (tendsto_neg_atTop_atBot (G := ℝ)).eventually (eventually_forall_le_atBot.2
      (hbot.eventually (closedBall_mem_nhds _ (half_pos one_pos))))
    have h4 := eventually_forall_ge_atTop.2
      (htop'.eventually (closedBall_mem_nhds _ one_pos))
    have h5 : Tendsto (fun t : ℝ => dist (unitCovector (D t)) (c.curve 0)) atTop (𝓝 0) := by
      have h6 : Tendsto (fun t : ℝ => (t : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 upperHalf) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall hreal)⟩
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_abs_atTop_atTop
      refine (hD.tendsto_top.comp h6).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
      simp [Complex.arg_ofReal_of_nonneg ht]
    have h6 := eventually_forall_ge_atTop.2 (h5.eventually (ge_mem_nhds hη))
    obtain ⟨R₀, h0, h2, h7, h3, h4, h6⟩ := ((eventually_ge_atTop 0).and
      (h2.and ((eventually_forall_le_norm htop).and (h3.and (h4.and h6))))).exists
    exact ⟨R₀, h0, h2, h7, h3, h4, h6⟩
  refine ⟨G, lift, η, hη, s₀, hs₀, R₀, ⟨hG, hR₀, hsep, hlt, hframe, htop, fun z hz hz' y hy h => ?_,
    fun i t ht hs => hleft i t hs ht, fun i t ht hs => hright i t hs ht, fun t ht y hy hd => ?_,
    fun t ht y v hv hd => ?_, hbot, fun t ht => ⟨hlim t ht, fun y hy hd => ?_⟩⟩⟩
  · have h2 := hgap z hz hz' y hy
    rw [h, neg_add_cancel, norm_zero] at h2
    exact hδ.not_ge h2
  · exact hnear (D t) y (G t) (G t) (lift t) (hlift t ht).2 hy (by
      linarith [h1 t (hreal t) (hoff t ht)]) (by linarith) (by rw [dist_self]; exact hη₁.le)
  · have h2 : ∀ᶠ q in 𝓝 t, ∀ i, q ≠ x i := eventually_all.2 fun i => eventually_ne_nhds (ht i)
    have h3 : Tendsto (fun q : ℝ => unitCovector (D q)) (𝓝 t) (𝓝 (unitCovector (D t))) :=
      (continuousAt_unitCovector (hD.fibre_ne_zero t (hreal t) (hoff t ht))).tendsto.comp
        ((hD.continuousOn t ⟨hreal t, hoff t ht⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨Complex.continuous_ofReal.continuousAt, h2.mono fun q hq => ⟨hreal q, hoff q hq⟩⟩))
    have h4 : Tendsto (fun q : ℝ => G q) (𝓝 t) (𝓝 (G t)) :=
      (hG.comp Complex.continuous_ofReal).continuousAt
    filter_upwards [(hlift t ht).1.eventually (closedBall_mem_nhds _ one_pos),
      h3.eventually (closedBall_mem_nhds _ hη), h4.eventually (closedBall_mem_nhds _ hη₁)] with
      q h5 h6 h7
    refine ⟨h5, fun y' hy' hd' => ?_⟩
    obtain ⟨v', hv', hvv⟩ := hnear y y' (G t) (G q) v hv hy' (hgap t (hreal t) (hoff t ht) y hd) (by
      have h8 := dist_triangle4 (unitCovector y') (unitCovector (D q)) (unitCovector (D t))
        (unitCovector y)
      rw [dist_comm (unitCovector (D t)) (unitCovector y)] at h8
      linarith [mem_closedBall.1 h6]) h7
    exact ⟨v', hv', by linarith⟩
  · obtain ⟨v', hv', hvv⟩ := hnear (c.curve 0) y c.frame c.frame c.right c.right_mem hy hδ'' (by
      rw [hc1]
      linarith [dist_triangle (unitCovector y) (unitCovector (D t)) (c.curve 0), hcurve t ht]) (by
      rw [dist_self]; exact hη₁.le)
    exact ⟨v', hv', by linarith⟩

end LinkCoordinates

end KnotContact
