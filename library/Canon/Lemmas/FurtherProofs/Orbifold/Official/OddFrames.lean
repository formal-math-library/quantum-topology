/-
Frames of bifold bundles which turn once round a singular curve.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignActions

/-!
# Frames round a singular curve

Near a singular curve with the isotropy of a half turn a unit section of a bifold bundle points
along the axis of the half turn.  Frames with this section as first vector exist off the curve only,
and if they are odd they make one half turn more than the coordinate across the curve: they are
unique up to rotations which have a continuous square root.

## Main definitions

* `IsUnitField P O c`: continuous unit sections, also over singular points.
* `IsOddRoot A ψ i x s r`: square roots of `ψ` in a chart which change their sign under `s`.
* `IsOddFrame P ψ c V G`: odd frames.

## Main results

* `exists_isOddFrame`: they exist near each point of the curve.
* `IsOddFrame.exists_root`: two of them differ by squares.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.BifoldConnection (contDiff_star exists_stabiliserRotation)
open GaugeAnalysis.Marking (isRotation_iff_isRot)
open GaugeAnalysis.SphereMarking

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {O V : Set M}

/-- The unit vectors `c` are a continuous section of the bundle `P` over `O`, also over the singular
points. -/
structure IsUnitField (P : BifoldBundle A) (O : Set M)
    (c : A.Index → Coord n → EuclideanSpace ℝ (Fin 3)) : Prop where
  norm_eq {i x} : x ∈ A.domain i → A.chart i x ∈ O → ‖c i x‖ = 1
  apply_eq {i j x y} : A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
    A.chart i x ∈ O → P.transition i j x y (c i x) = c j y
  continuousOn (i) : ContinuousOn (c i) {x ∈ A.domain i | A.chart i x ∈ O}

/-- Among the sign changes of the chart `i` only `s` fixes the point `x` of the domain, and `r` is a
square root of the function `ψ` near `x` which changes its sign under `s`. -/
structure IsOddRoot (A : BifoldAtlas n I M S) (ψ : M → ℂ) (i : A.Index) (x : Coord n)
    (s : Fin n → ℤˣ) (r : Coord n → ℂ) : Prop where
  mem_signGroup : s ∈ signGroup (A.axes i)
  ne_one : s ≠ 1
  signAct_eq : signAct s x = x
  eq_one_or_eq {t} : t ∈ signGroup (A.axes i) → signAct t x = x → t = 1 ∨ t = s
  eventually : ∀ᶠ y in 𝓝 x, ContinuousAt r y ∧ r y ^ 2 = ψ (A.chart i y) ∧ r (signAct s y) = -r y

/-- The frame `G` of the bundle `P` over the regular points in `V` has the first vector `c`, and in
a chart round a singular point it comes from a continuous frame by the rotation with the phase of a
square root of `ψ`. -/
structure IsOddFrame (P : BifoldBundle A) (ψ : M → ℂ)
    (c : A.Index → Coord n → EuclideanSpace ℝ (Fin 3)) (V : Set M) (G : FrameZeroForm A) :
    Prop where
  isFrameOver : IsFrameOver P (V \ S) G
  apply_single {i x} : A.IsRegularPoint i x → A.chart i x ∈ V → G i x (.single 0 1) = c i x
  exists_eq {i x} : x ∈ A.domain i → A.chart i x ∈ V ∩ S → ∃ (r : Coord n → ℂ) (F : Coord n → End3),
    IsRotation (F x) ∧ ContinuousAt F x ∧
      ∀ᶠ y in 𝓝 x, r y ^ 2 = ψ (A.chart i y) ∧
        (A.IsRegularPoint i y → G i y = F y * turn (phase (r y)))

variable {ψ : M → ℂ} {c : A.Index → Coord n → EuclideanSpace ℝ (Fin 3)} {G G' : FrameZeroForm A}

/-! ### Existence -/

/-- A continuous frame near a singular point whose first vector is given and which the half turn
carries to its product with a half turn. -/
private theorem exists_halfTurnFrame (hc : IsUnitField P O c) (hO : IsOpen O) {i : A.Index}
    {x : Coord n} (hx : x ∈ A.domain i) (hxO : A.chart i x ∈ O) {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) (h1 : s ≠ 1) (hsx : signAct s x = x)
    (hst : ∀ t ∈ signGroup (A.axes i), signAct t x = x → t = 1 ∨ t = s) :
    ∃ F : Coord n → End3, ∀ᶠ y in 𝓝 x, ContinuousAt F y ∧ IsRotation (F y) ∧
      F y (.single 0 1) = c i y ∧ (A.IsRegularPoint i y →
        F (signAct s y) = P.transition i i y (signAct s y) * F y * turn (phase (-1))) := by
  obtain ⟨h, hh, hreg, -, -, hne⟩ := exists_stabiliserRotation P hs h1 hx hsx hst
  have hl := isLift_signAct i hs
  obtain ⟨v, hv⟩ : ∃ v, v - star (h x) v ≠ 0 := by
    by_contra! h2
    have h3 : star (h x) = 1 := ContinuousLinearMap.ext fun v => (sub_eq_zero.1 (h2 v)).symm
    exact hne (by rw [← star_star (h x), h3, star_one])
  set e : Coord n → EuclideanSpace ℝ (Fin 3) := fun y =>
    (v - star (h y) v) - ⟪c i y, v - star (h y) v⟫ • c i y with he
  have hO' : IsOpen {y ∈ A.domain i | A.chart i y ∈ O} :=
    (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO
  have hce : ∀ y ∈ {y ∈ A.domain i | A.chart i y ∈ O}, ContinuousAt (c i) y ∧ ContinuousAt e y := by
    intro y hy
    have h2 := (hc.continuousOn i).continuousAt (hO'.mem_nhds hy)
    have h3 : ContinuousAt (fun y => v - star (h y) v) y := continuousAt_const.sub
      ((contDiff_star.continuous.continuousAt.comp
        (hh.continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds hy.1))).clm_apply
          continuousAt_const)
    exact ⟨h2, h3.sub ((ContinuousAt.inner (𝕜 := ℝ) h2 h3).smul h2)⟩
  -- the change of frames carries the section to itself
  have hcs {y : Coord n} (hy : A.IsRegularPoint i y) (hyO : A.chart i y ∈ O) :
      A.IsRegularPoint i (signAct s y) ∧ h y (c i y) = c i (signAct s y) := by
    have h2 : A.IsRegularPoint i (signAct s y) :=
      ⟨hl.2.2.1 hy.1, (isFree_iff_of_isLift hl hy.1).2 hy.2⟩
    exact ⟨h2, hreg y hy ▸ hc.apply_eq hy h2 (hl.2.2.2.2 y hy.1).symm hyO⟩
  have hhx : h x (c i x) = c i x := by
    have := neBot_isFree (A.axes i) x
    have h2 := (hce x ⟨hx, hxO⟩).1
    have h3 : ContinuousAt (fun y => h y (c i y)) x :=
      (hh.continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds hx)).clm_apply h2
    have h4 : ContinuousAt (fun y => c i (signAct s y)) x :=
      ContinuousAt.comp_of_eq h2 (continuous_signAct s).continuousAt hsx
    have h5 := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{y | IsFree (A.axes i) y}] x)
      (h3.tendsto.mono_left nhdsWithin_le_nhds) (h4.tendsto.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [nhdsWithin_le_nhds (hO'.mem_nhds ⟨hx, hxO⟩), self_mem_nhdsWithin] with y hy
          hyf using (hcs ⟨hy.1, hyf⟩ hy.2).2)
    rwa [hsx] at h5
  have hex : e x ≠ 0 := by
    have h2 : ⟪c i x, v - star (h x) v⟫ = 0 := by
      rw [inner_sub_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, hhx, sub_self]
    simp only [he]
    rwa [h2, zero_smul, sub_zero]
  refine ⟨fun y => columnMap (c i y) (‖e y‖⁻¹ • e y), ?_⟩
  filter_upwards [hO'.mem_nhds ⟨hx, hxO⟩, (hce x ⟨hx, hxO⟩).2.eventually_ne hex] with y hy hey
  refine ⟨continuousAt_columnMap (hce y hy).1 (((hce y hy).2.norm.inv₀ (norm_ne_zero_iff.2
    hey)).smul (hce y hy).2), isRotation_columnMap (hc.norm_eq hy.1 hy.2) ?_ ?_,
      columnMap_single _ _, fun hyr => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hey)]
  · rw [real_inner_smul_right, he, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hc.norm_eq hy.1 hy.2]
    ring
  · obtain ⟨hyr', h2⟩ := hcs hyr hy.2
    have hys : signAct s (signAct s y) = y := PiLp.ext fun k => by
      rcases Int.units_eq_one_or (s k) with e | e <;> simp [signAct, e]
    have hyc := (hl.2.2.2.2 y hyr.1).symm
    have h5 := isRotation_iff_isRot.1 (hreg y hyr ▸ P.isRotation i i _ _ hyr hyr' hyc :
      IsRotation (h y))
    have h3 : star (h (signAct s y)) = h y := by
      have h6 : h (signAct s y) * h y = 1 := by
        rw [hreg _ hyr', hreg y hyr, hys, P.transition_comp i i i y _ y hyr hyr' hyr hyc hyc.symm,
          P.transition_self i y hyr]
      have h7 : h (signAct s y) = star (h y) := by
        rw [← mul_one (h (signAct s y)), ← h5.self_mul_star, ← mul_assoc, h6, one_mul]
      rw [h7, star_star]
    have h4 : e (signAct s y) = -h y (e y) := by
      have h6 : v - h y v = -h y (v - star (h y) v) := by
        have h7 : h y (star (h y) v) = v := congrArg (fun R : End3 => R v) h5.self_mul_star
        rw [map_sub, h7, neg_sub]
      simp only [he]
      rw [h3, ← h2, h6, inner_neg_right, h5.inner_map, map_sub (h y) (_ - _), map_smul, neg_smul]
      abel
    rw [← hreg y hyr, mul_assoc, ← columnMap_neg, mul_columnMap (isRotation_iff_isRot.2 h5), h2, h4,
      norm_neg, h5.norm_map, map_neg, map_smul, smul_neg]

/-- A continuous frame in a chart gives an odd frame near the point below, if it is compatible
with the changes of frames in the chart. -/
private theorem exists_isOddFrame_of_chart (hc : IsUnitField P O c) {i : A.Index}
    {D : Set (Coord n)} (hD : IsOpen D) (hDO : ∀ y ∈ D, y ∈ A.domain i ∧ A.chart i y ∈ O)
    {r : Coord n → ℂ} {F : Coord n → End3}
    (hF : ∀ y ∈ D, ContinuousAt F y ∧ IsRotation (F y) ∧ F y (.single 0 1) = c i y)
    (hr : ∀ y ∈ D, ContinuousAt r y ∧ r y ^ 2 = ψ (A.chart i y))
    (h0 : ∀ y ∈ D, r y = 0 → A.chart i y ∈ S)
    (hFr : ∀ y ∈ D, ∀ z ∈ D, A.chart i y = A.chart i z → A.IsRegularPoint i y →
      F z * turn (phase (r z)) = P.transition i i y z * (F y * turn (phase (r y)))) :
    ∃ G, IsOddFrame P ψ c (A.chart i '' D) G := by
  set V := A.chart i '' D
  choose! p hp hpm using fun m (hm : m ∈ V) => hm
  set G₀ : Coord n → End3 := fun y => F y * turn (phase (r y)) with hG₀
  set G : FrameZeroForm A := fun j y =>
    P.transition i j (p (A.chart j y)) y * G₀ (p (A.chart j y)) with hG
  have hreg {j l : A.Index} {y z : Coord n} (hy : A.IsRegularPoint j y) (hz : z ∈ A.domain l)
      (e : A.chart l z = A.chart j y) : A.IsRegularPoint l z :=
    isRegularPoint_of_chart_eq hy hz e.symm
  -- the frame over a point of the chart
  have hGe {j : A.Index} {y z : Coord n} (hy : A.IsRegularPoint j y) (hz : z ∈ D)
      (e : A.chart i z = A.chart j y) : G j y = P.transition i j z y * G₀ z := by
    have hm : A.chart j y ∈ V := e ▸ ⟨z, hz, rfl⟩
    have h1 := hreg hy (hDO _ (hp _ hm)).1 (hpm _ hm)
    have h2 := hreg hy (hDO z hz).1 e
    rw [hG]
    simp only
    rw [← P.transition_comp i i j z _ y h2 h1 hy (e.trans (hpm _ hm).symm) (hpm _ hm), mul_assoc,
      hG₀]
    simp only
    rw [hFr z hz _ (hp _ hm) (e.trans (hpm _ hm).symm) h2]
  have hloc {j : A.Index} {y : Coord n} (hy : y ∈ A.domain j) (hm : A.chart j y ∈ V) :
      ∃ (φ : Coord n → Coord n) (k : Coord n → End3), ContinuousAt φ y ∧ ContinuousAt k y ∧
        IsRotation (k y) ∧ φ y ∈ D ∧ ∀ᶠ z in 𝓝 y, φ z ∈ D ∧ A.chart i (φ z) = A.chart j z ∧
          (A.IsRegularPoint j z → G j z = star (k z) * G₀ (φ z)) := by
    obtain ⟨U, φ, hU, hyU, hUj, hφy, hφ, hφc, e⟩ :=
      A.exists_lift j i y hy _ (hDO _ (hp _ hm)).1 (hpm _ hm).symm
    obtain ⟨k, hk⟩ := exists_isFrameChange P (⟨hU, hUj, hφ, hφc, e⟩ : A.IsLift j i U φ)
    have hφy' := hφc.continuousOn.continuousAt (hU.mem_nhds hyU)
    have hyD : φ y ∈ D := hφy ▸ hp _ hm
    refine ⟨φ, k, hφy', hk.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hyU),
      hk.isRotation hyU, hyD, ?_⟩
    filter_upwards [hU.mem_nhds hyU, hφy'.eventually (hD.mem_nhds hyD)] with z hz hzD
    refine ⟨hzD, e z hz, fun hzr => ?_⟩
    have h1 := hreg hzr (hφ hz) (e z hz)
    have h2 := isRotation_iff_isRot.1 (P.isRotation j i z _ hzr h1 (e z hz).symm)
    rw [hGe hzr hzD (e z hz), hk.apply_eq hz hzr.2]
    congr 1
    rw [← mul_one (P.transition i j _ _), ← h2.self_mul_star, ← mul_assoc,
      P.transition_comp j i j z _ z hzr h1 hzr (e z hz).symm (e z hz), P.transition_self j z hzr,
      one_mul]
  have hG₀r {z : Coord n} (hz : z ∈ D) : IsRotation (G₀ z) ∧ G₀ z (.single 0 1) = c i z :=
    ⟨isRotation_mul (hF z hz).2.1 (isRotation_turn _),
      (congrArg (F z) (turn_single _)).trans (hF z hz).2.2⟩
  refine ⟨G, ⟨fun {j y} hy hm => ?_, fun {j l y z} hy hz e hm => ?_, fun j => ?_⟩,
    fun {j y} hy hm => ?_, fun {j y} hy hm => ?_⟩
  · obtain ⟨z, hz, e⟩ := hm.1
    rw [hGe hy hz e]
    exact isRotation_mul (P.isRotation i j z y (hreg hy (hDO z hz).1 e) hy e) (hG₀r hz).1
  · obtain ⟨w, hw, e'⟩ := hm.1
    rw [hGe hy hw e', hGe hz hw (e'.trans e), ← mul_assoc,
      P.transition_comp i j l w y z (hreg hy (hDO w hw).1 e') hy hz e' e]
  · rintro y ⟨hy, hm, hmS⟩
    obtain ⟨φ, k, hφ, hk, -, hφy, hev⟩ := hloc hy.1 hm
    have h1 : ContinuousAt G₀ (φ y) := (hF _ hφy).1.mul (continuous_turn.continuousAt.comp
      (ContinuousAt.comp (g := phase) (continuousAt_phase fun h => hmS ?_) (hr _ hφy).1))
    · refine (((contDiff_star.continuous.continuousAt.comp hk).mul
        (ContinuousAt.comp (g := G₀) h1 hφ)).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hz hz'
        exact hz.2.2 hz'.1
      · exact hev.self_of_nhds.2.2 hy
    · exact hev.self_of_nhds.2.1 ▸ h0 _ hφy h
  · obtain ⟨z, hz, e⟩ := hm
    rw [hGe hy hz e, ← hc.apply_eq (hreg hy (hDO z hz).1 e) hy e (hDO z hz).2, ← (hG₀r hz).2]
    rfl
  · obtain ⟨φ, k, hφ, hk, hkr, hφy, hev⟩ := hloc hy hm.1
    refine ⟨r ∘ φ, fun z => star (k z) * F (φ z), isRotation_mul (isRotation_iff_isRot.2
      (isRotation_iff_isRot.1 hkr).star_isRot) (hF _ hφy).2.1,
        (contDiff_star.continuous.continuousAt.comp hk).mul
          (ContinuousAt.comp (g := F) (hF _ hφy).1 hφ), ?_⟩
    filter_upwards [hev] with z hz
    refine ⟨hz.2.1 ▸ (hr _ hz.1).2, fun hzr => ?_⟩
    rw [hz.2.2 hzr, mul_assoc]
    rfl

/-- **Odd frames** exist near a singular point whose isotropy is a half turn. -/
theorem exists_isOddFrame (hc : IsUnitField P O c) (hO : IsOpen O) (h0 : ∀ m ∈ O, ψ m = 0 → m ∈ S)
    {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hxO : A.chart i x ∈ O) {s : Fin n → ℤˣ}
    {r : Coord n → ℂ} (hr : IsOddRoot A ψ i x s r) :
    ∃ V, IsOpen V ∧ A.chart i x ∈ V ∧ V ⊆ O ∧ ∃ G, IsOddFrame P ψ c V G := by
  obtain ⟨F, hF⟩ := exists_halfTurnFrame hc hO hx hxO hr.mem_signGroup hr.ne_one hr.signAct_eq
    fun t ht => hr.eq_one_or_eq ht
  obtain ⟨W, hW, hW'⟩ := exists_nhds_signAct x
  have hO' : IsOpen {y ∈ A.domain i | A.chart i y ∈ O} :=
    (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO
  obtain ⟨D, hD, hDo, hxD⟩ := mem_nhds_iff.1 (Filter.inter_mem hW (Filter.inter_mem
    (hO'.mem_nhds ⟨hx, hxO⟩) (hF.and hr.eventually)))
  refine ⟨A.chart i '' D, A.isOpen_image i D hDo fun y hy => (hD hy).2.1.1, ⟨x, hxD, rfl⟩, ?_,
    exists_isOddFrame_of_chart hc hDo (fun y hy => (hD hy).2.1)
      (fun y hy => ⟨(hD hy).2.2.1.1, (hD hy).2.2.1.2.1, (hD hy).2.2.1.2.2.1⟩)
      (fun y hy => ⟨(hD hy).2.2.2.1, (hD hy).2.2.2.2.1⟩) (fun y hy h => ?_)
      fun y hy z hz e hyr => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hD hy).2.1.2
  · exact h0 _ (hD hy).2.1.2 (by rw [← (hD hy).2.2.2.2.1, h, zero_pow two_ne_zero])
  · obtain ⟨t, ht, rfl⟩ := (A.chart_eq_iff i y hyr.1 z (hD hz).2.1.1).1 e
    rcases hr.eq_one_or_eq ht (hW' t y (hD hy).1 (hD hz).1) with rfl | rfl
    · have h1 : signAct 1 y = y := PiLp.ext fun k => by simp [signAct]
      rw [h1, P.transition_self i y hyr, one_mul]
    · have hr0 : r y ≠ 0 := fun h => (A.chart_mem_iff i y hyr.1).1 (h0 _ (hD hy).2.1.2
        (by rw [← (hD hy).2.2.2.2.1, h, zero_pow two_ne_zero])) hyr.2
      rw [(hD hy).2.2.1.2.2.2 hyr, (hD hy).2.2.2.2.2, phase_neg hr0, turn_mul]
      have h2 : turn (phase (-1)) * turn (phase (-1)) = 1 := by
        rw [← turn_mul, ← phase_mul (by simp) (by simp), neg_one_mul, neg_neg,
          ← Complex.ofReal_one, phase_ofReal one_pos, turn_one]
      rw [mul_assoc, ← mul_assoc (turn (phase (-1))), h2, one_mul, mul_assoc]

/-! ### Uniqueness -/

/-- A function is continuous at a point if it is so in a chart. -/
private theorem continuousAt_of_comp_chart {X : Type*} [TopologicalSpace X] {f : M → X}
    {i : A.Index} {y : Coord n} (hy : y ∈ A.domain i)
    (h : ContinuousAt (fun y => f (A.chart i y)) y) : ContinuousAt f (A.chart i y) := fun U hU => by
  obtain ⟨D, hD, hDo, hyD⟩ := mem_nhds_iff.1 (inter_mem (h hU) ((A.isOpen_domain i).mem_nhds hy))
  refine Filter.mem_map.2 (mem_of_superset ((A.isOpen_image i D hDo fun r hr =>
    (hD hr).2).mem_nhds ⟨y, hyD, rfl⟩) ?_)
  rintro _ ⟨r, hr, rfl⟩
  exact (hD hr).1

/-- **Two frames with the same first vector** differ by a turn. -/
theorem IsFrameOver.exists_turn (h : IsFrameOver P (V \ S) G) (h' : IsFrameOver P (V \ S) G')
    (hV : IsOpen V) (he : ∀ {i x}, A.IsRegularPoint i x → A.chart i x ∈ V →
      G' i x (.single 0 1) = G i x (.single 0 1)) :
    ∃ a : M → Circle, ContinuousOn a (V \ S) ∧ ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ V →
      G' i x = G i x * turn (a (A.chart i x)) := by
  have hex (m : M) : ∃ p : A.Index × Coord n, p.2 ∈ A.domain p.1 ∧ A.chart p.1 p.2 = m := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart m
    exact ⟨(i, x), hx, e⟩
  choose p hp hpm using hex
  have hS {i x} (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ V) : A.chart i x ∈ V \ S :=
    ⟨hm, (isRegularPoint_iff hx.1).1 hx⟩
  have hreg {i x} (hx : A.IsRegularPoint i x) :
      A.IsRegularPoint (p (A.chart i x)).1 (p (A.chart i x)).2 :=
    isRegularPoint_of_chart_eq hx (hp _) (hpm _).symm
  set T : A.Index → Coord n → End3 := fun i x => star (G i x) * G' i x with hT
  have hu {R : End3} (hR : IsRotation R) : star R * R = 1 ∧ R * star R = 1 :=
    ⟨hR.1, (isRotation_iff_isRot.1 hR).self_mul_star⟩
  have hT1 {i x} (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ V) :
      ‖axisValue (T i x)‖ = 1 ∧ turn (phase (axisValue (T i x))) = T i x := by
    have h1 := h.isRotation hx (hS hx hm)
    refine turn_phase_axisValue (isRotation_iff_isRot.2 ((isRotation_iff_isRot.1 h1).star_isRot.mul
      (isRotation_iff_isRot.1 (h'.isRotation hx (hS hx hm))))) ?_
    show star (G i x) (G' i x (.single 0 1)) = _
    rw [he hx hm]
    exact congrArg (fun R : End3 => R (.single 0 1)) (hu h1).1
  have hTe {i x} (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ V) :
      T (p (A.chart i x)).1 (p (A.chart i x)).2 = T i x := by
    have e := (hpm (A.chart i x)).symm
    rw [hT]
    simp only
    rw [← h.mul_eq hx (hreg hx) e (hS hx hm), ← h'.mul_eq hx (hreg hx) e (hS hx hm), star_mul,
      mul_assoc, ← mul_assoc (star (P.transition _ _ _ _)),
      (hu (P.isRotation _ _ _ _ hx (hreg hx) e)).1, one_mul]
  refine ⟨fun m => phase (axisValue (T (p m).1 (p m).2)), ?_, fun i x hx hm => ?_⟩
  · rintro m ⟨hm, hmS⟩
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
    have hx' := (isRegularPoint_iff hx).2 hmS
    refine (continuousAt_of_comp_chart hx ?_).continuousWithinAt
    have hn : ∀ᶠ y in 𝓝 x, A.IsRegularPoint i y ∧ A.chart i y ∈ V := by
      filter_upwards [(A.isOpen_domain i).mem_nhds hx,
        (isOpen_setOf_isFree (A.axes i)).mem_nhds hx'.2,
        ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).eventually
          (hV.mem_nhds hm)] with y hy hyf hym using ⟨⟨hy, hyf⟩, hym⟩
    have hn' : {y | A.IsRegularPoint i y ∧ A.chart i y ∈ V \ S} ∈ 𝓝 x := by
      filter_upwards [hn] with y hy using ⟨hy.1, hS hy.1 hy.2⟩
    have h1 : ContinuousAt (fun y => axisValue (T i y)) x := continuous_axisValue.continuousAt.comp
      ((contDiff_star.continuous.continuousAt.comp
        ((h.continuousOn i).continuousAt hn')).mul ((h'.continuousOn i).continuousAt hn'))
    refine (ContinuousAt.comp (g := phase) (f := fun y => axisValue (T i y)) (continuousAt_phase
      (norm_ne_zero_iff.1 ((hT1 hx' hm).1.trans_ne one_ne_zero))) h1).congr ?_
    filter_upwards [hn] with y hy
    exact congrArg (fun R => phase (axisValue R)) (hTe hy.1 hy.2).symm
  · show _ = G i x * turn (phase (axisValue (T _ _)))
    rw [hTe hx hm, (hT1 hx hm).2, hT, ← mul_assoc, (hu (h.isRotation hx (hS hx hm))).2, one_mul]

/-- The continuous frames which belong to an odd frame. -/
private theorem IsOddFrame.eventually_isRotation (h : IsOddFrame P ψ c V G) (hV : IsOpen V)
    {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hm : A.chart i x ∈ V) {r : Coord n → ℂ}
    {F : Coord n → End3} (hr : ∀ᶠ y in 𝓝 x, r y ^ 2 = ψ (A.chart i y) ∧
      (A.IsRegularPoint i y → G i y = F y * turn (phase (r y)))) :
    ∀ᶠ y in 𝓝 x, A.IsRegularPoint i y →
      A.chart i y ∈ V ∧ IsRotation (F y) ∧ F y (.single 0 1) = c i y := by
  filter_upwards [hr, ((A.continuousOn_chart i).continuousAt
    ((A.isOpen_domain i).mem_nhds hx)).eventually (hV.mem_nhds hm)] with y hy hyV hreg
  have h1 := hy.2 hreg
  have h2 : F y = G i y * turn (phase (r y))⁻¹ := by
    rw [h1, mul_assoc, ← turn_mul, mul_inv_cancel, turn_one, mul_one]
  refine ⟨hyV, h2 ▸ isRotation_mul (h.isFrameOver.isRotation hreg
    ⟨hyV, (isRegularPoint_iff hreg.1).1 hreg⟩) (isRotation_turn _), ?_⟩
  rw [← h.apply_single hreg hyV, h2]
  exact congrArg (G i y) (turn_single _)

/-- **Two odd frames** with the same first vector differ by squares. -/
theorem IsOddFrame.exists_root (h : IsOddFrame P ψ c V G) (h' : IsOddFrame P ψ c V G')
    (hV : IsOpen V) (h0 : ∀ m ∈ V, ψ m = 0 → m ∈ S) {m : M} (hm : m ∈ V ∩ S) :
    ∃ N, IsOpen N ∧ m ∈ N ∧ N ⊆ V ∧ ∃ z : M → Circle, ContinuousOn z (N \ S) ∧
      ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ N →
        G' i x = G i x * turn (z (A.chart i x) * z (A.chart i x)) := by
  obtain ⟨a, ha, haG⟩ := h.isFrameOver.exists_turn h'.isFrameOver hV fun hx hm => by
    rw [h.apply_single hx hm, h'.apply_single hx hm]
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  obtain ⟨r, F, hF, hFc, hr⟩ := h.exists_eq hx hm
  obtain ⟨r', F', hF', hFc', hr'⟩ := h'.exists_eq hx hm
  set β : Coord n → ℂ := fun y => axisValue (star (F y) * F' y) with hβ
  have hβc : ContinuousAt β x := continuous_axisValue.continuousAt.comp
    ((contDiff_star.continuous.continuousAt.comp hFc).mul hFc')
  have hVx : ∀ᶠ y in 𝓝 x, y ∈ A.domain i ∧ A.chart i y ∈ V :=
    Filter.Eventually.and ((A.isOpen_domain i).mem_nhds hx)
      (((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).eventually
        (hV.mem_nhds hm.1))
  -- the first columns
  have hF1 := h.eventually_isRotation hV hx hm.1 hr
  have hF1' := h'.eventually_isRotation hV hx hm.1 hr'
  have hβ1 {y : Coord n} (h : IsRotation (F y)) (h' : IsRotation (F' y))
      (e : F y (.single 0 1) = F' y (.single 0 1)) :
      ‖β y‖ = 1 ∧ turn (phase (β y)) = star (F y) * F' y := by
    refine turn_phase_axisValue (isRotation_iff_isRot.2 ((isRotation_iff_isRot.1 h).star_isRot.mul
      (isRotation_iff_isRot.1 h'))) ?_
    show star (F y) (F' y (.single 0 1)) = _
    rw [← e]
    exact congrArg (fun R : End3 => R (.single 0 1)) h.1
  have hβ0 : ‖β x‖ = 1 := by
    have := neBot_isFree (A.axes i) x
    refine (hβ1 hF hF' (tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{y | IsFree (A.axes i) y}] x)
      ((hFc.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
      ((hFc'.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) ?_)).1
    filter_upwards [nhdsWithin_le_nhds hVx, nhdsWithin_le_nhds hF1, nhdsWithin_le_nhds hF1',
      self_mem_nhdsWithin] with y hy h1 h2 h3
    rw [(h1 ⟨hy.1, h3⟩).2.2, (h2 ⟨hy.1, h3⟩).2.2]
  have hab : ∀ᶠ y in 𝓝 x, A.IsRegularPoint i y →
      ‖β y‖ = 1 ∧ (a (A.chart i y) = phase (β y) ∨ a (A.chart i y) = phase (-β y)) := by
    filter_upwards [hVx, hF1, hF1', hr, hr'] with y hy h1 h2 h3 h4 h5
    have h6 := hβ1 (h1 h5).2.1 (h2 h5).2.1 ((h1 h5).2.2.trans (h2 h5).2.2.symm)
    refine ⟨h6.1, ?_⟩
    have hr0 : r y ≠ 0 := fun h => (isRegularPoint_iff h5.1).1 h5
      (h0 _ hy.2 (by rw [← h3.1, h, zero_pow two_ne_zero]))
    have h7 : phase (β y) = phase (r y) * a (A.chart i y) * (phase (r' y))⁻¹ := by
      refine turn_injective ?_
      have h8 := haG i y h5 hy.2
      rw [h3.2 h5, h4.2 h5] at h8
      have h9 : F' y =
          F y * turn (phase (r y)) * turn (a (A.chart i y)) * turn (phase (r' y))⁻¹ := by
        rw [← h8, mul_assoc, ← turn_mul, mul_inv_cancel, turn_one, mul_one]
      rw [h6.2, h9, turn_mul, turn_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, (h1 h5).2.1.1,
        one_mul]
    have h8 : a (A.chart i y) = phase (β y) * (phase (r' y) * (phase (r y))⁻¹) := by
      rw [h7, mul_assoc (_ * _), inv_mul_cancel_left, mul_comm (phase (r y)), mul_inv_cancel_right]
    have hβy : β y ≠ 0 := norm_ne_zero_iff.1 (h6.1.trans_ne one_ne_zero)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h4.1.trans h3.1.symm) with e | e
    · exact Or.inl (by rw [h8, e, mul_inv_cancel, mul_one])
    · refine Or.inr ?_
      rw [h8, e, neg_eq_neg_one_mul (r y), neg_eq_neg_one_mul (β y), phase_mul (by simp) hr0,
        phase_mul (by simp) hβy, mul_inv_cancel_right, mul_comm]
  -- the angle is near that at the singular point, up to the sign
  set w : M → Circle := fun m => (phase (β x))⁻¹ * a m with hw
  have hf : ContinuousAt (fun y => (starRingEnd ℂ (β x) * β y).re) x :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hβc)
  have hf0 : 0 < (starRingEnd ℂ (β x) * β x).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hβ0]
    norm_num
  have hco {u : ℂ} (hu : ‖u‖ = 1) : (phase u : ℂ) = u := by
    rw [coe_phase (norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)), hu,
      Complex.ofReal_one, div_one]
  have hre : ∀ᶠ y in 𝓝 x, A.IsRegularPoint i y → ((w (A.chart i y) : Circle) : ℂ).re ≠ 0 := by
    filter_upwards [hab, hf.eventually (lt_mem_nhds hf0)] with y hy hfy hreg
    obtain ⟨h1, h2⟩ := hy hreg
    rw [hw, Circle.coe_mul, Circle.coe_inv_eq_conj, hco hβ0]
    rcases h2 with h2 | h2
    · rw [h2, hco h1]
      exact hfy.ne'
    · rw [h2, hco (by rwa [norm_neg]), mul_neg, Complex.neg_re]
      exact (neg_neg_of_pos hfy).ne
  obtain ⟨D, hD, hDo, hxD⟩ := mem_nhds_iff.1 (hVx.and hre)
  refine ⟨A.chart i '' D, A.isOpen_image i D hDo fun y hy => (hD hy).1.1, ⟨x, hxD, rfl⟩, ?_,
    fun m => root true (phase (β x)) * halfRoot (w m), ?_,
      fun j y hy hm => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hD hy).1.2
  · rintro _ ⟨⟨y, hy, rfl⟩, hyS⟩
    refine continuousWithinAt_const.mul ((continuousAt_halfRoot ((hD hy).2
      ((isRegularPoint_iff (hD hy).1.1).2 hyS))).comp_continuousWithinAt
        (continuousWithinAt_const.mul ((ha _ ⟨(hD hy).1.2, hyS⟩).mono ?_)))
    rintro _ ⟨⟨y, hy, rfl⟩, hyS⟩
    exact ⟨(hD hy).1.2, hyS⟩
  · obtain ⟨y', hy', e⟩ := hm
    rw [haG j y hy (e ▸ (hD hy').1.2), mul_mul_mul_comm, root_mul_self,
      halfRoot, root_mul_self, hw, mul_inv_cancel_left]

end FurtherProofs.Orbifold.Official
