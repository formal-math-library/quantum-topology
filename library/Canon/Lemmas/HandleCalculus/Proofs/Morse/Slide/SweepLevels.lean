/-
The orbits between the levels of a sweep.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.AxisTubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bands

/-!
# The levels of a sweep

Let boxes of a pseudo-gradient, whose orbits leave every strip or end at critical points, be
given at critical points above a regular value `a`, their descending circles and neighbourhoods
crossing the level `a` once each.  In a higher regular
level with exactly the first `k` centres below it and no other critical value in between, the
sides of the other boxes and the neighbourhoods of the ascending circles of the first `k` boxes
cross, and exactly the points off these circles come from the level `a`.

## Main definitions

* `HandleCalculus.Cerf.IsSweepData g a X φ c`: the boxes;
* `HandleCalculus.Cerf.IsSweepLevel g a c v k`: a level with the first `k` centres below it;
* `HandleCalculus.Cerf.lowerAxes`: the tubes about the ascending circles in such a level.

## Main results

* `HandleCalculus.Cerf.IsSweepData.isCrossedSide`, `isCrossedAxis`: what crosses a level;
* `HandleCalculus.Cerf.IsSweepData.isTubeSystem_sideTube`, `isTubeSystem_lowerAxes`;
* `HandleCalculus.Cerf.IsSweepData.mem_crossed_iff`: the points coming from the lowest level;
* `HandleCalculus.Cerf.IsSweepLevel.mem_crossed_band`, `mem_crossed_step`: bands.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : M → ℝ} {a v v' : ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M} {m k : ℕ} {c : Fin m → ℂ × ℂ → M} {x : M}

/-- Boxes of a pseudo-gradient at critical points with increasing values above the regular value
`a` whose sides cross the level of `a`, no two of their points on one orbit. -/
structure IsSweepData (g : M → ℝ) (a : ℝ) (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M)
    (c : Fin m → ℂ × ℂ → M) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g
  /-- It has finitely many critical points. -/
  finite : {p | IsCriticalPoint (𝓡 4) g p}.Finite
  /-- The orbits leave every strip or end at critical points. -/
  limits : HasOrbitLimits g φ
  /-- The field is a pseudo-gradient. -/
  pseudo : IsPseudoGradient g X
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The lowest value is regular. -/
  regular : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ a
  /-- They are boxes. -/
  isFlowBox : ∀ i, IsFlowBox φ (c i)
  /-- The centres are critical. -/
  critical : ∀ i, IsCriticalPoint (𝓡 4) g (c i 0)
  /-- Their values increase. -/
  strictMono : StrictMono fun i => g (c i 0)
  /-- Their values are above the lowest one. -/
  lt : ∀ i, a < g (c i 0)
  /-- The sides cross the lowest level. -/
  side : ∀ i, IsCrossedSide φ (fun y => g y - a) (c i)
  /-- No two points of the sides lie on one orbit. -/
  once : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
    ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q'

/-- A regular value above `a` with exactly the first `k` centres below it, such that only centres
are critical between. -/
structure IsSweepLevel (g : M → ℝ) (a : ℝ) (c : Fin m → ℂ × ℂ → M) (v : ℝ) (k : ℕ) : Prop where
  /-- It is not below the lowest value. -/
  le : a ≤ v
  /-- It is regular. -/
  regular : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v
  /-- Exactly the first `k` centres are below. -/
  lt_iff : ∀ j : Fin m, g (c j 0) < v ↔ (j : ℕ) < k
  /-- Only centres are critical between. -/
  centre : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∈ Ioo a v → ∃ j, c j 0 = p

/-- The tubes about the ascending circles of the first `k` boxes in the level of a cut. -/
def lowerAxes (φ : ℝ → M → M) (h : M → ℝ) (c : Fin m → ℂ × ℂ → M) (hk : k ≤ m) :
    Fin k → ℝ × ℂ → M :=
  fun j => axisTube φ h (c (Fin.castLE hk j))

/-- A point of the first axis other than the centre lies on the orbit of a point of the unit
circle. -/
theorem exists_flow_eq_core {d : ℂ × ℂ → M} (hd : IsFlowBox φ d) (hφ : IsFlowOf φ X)
    (hfix : ∀ t, φ t (d 0) = d 0) (hx : x ≠ d 0)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (d 0))) :
    ∃ (t : ℝ) (e : ℂ), ‖e‖ = 1 ∧ φ t x = d (e, 0) := by
  obtain ⟨t, e, he, ht⟩ := exists_flow_eq_axis (isFlowBox_swap hd) hφ.reverse (x := x)
    (fun t => by simpa [Prod.mk_zero_zero] using hfix (-t)) (by simpa [Prod.mk_zero_zero] using hx)
    (by simpa [Prod.mk_zero_zero, comp_def] using hlim.comp tendsto_neg_atBot_atTop)
  exact ⟨-t, e, he, ht⟩

/-- The limits of an orbit are those of its points. -/
theorem tendsto_flow_iff (hφ : IsFlowOf φ X) {l : Filter M} (s : ℝ) :
    (Tendsto (fun t => φ t (φ s x)) atTop l ↔ Tendsto (fun t => φ t x) atTop l) ∧
      (Tendsto (fun t => φ t (φ s x)) atBot l ↔ Tendsto (fun t => φ t x) atBot l) := by
  have e : ∀ r, φ r (φ s x) = φ (r + s) x := fun r => (hφ.map_add r s x).symm
  simp only [e]
  refine ⟨⟨fun h => ?_, fun h => h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)⟩,
    ⟨fun h => ?_, fun h => h.comp (tendsto_atBot_add_const_right atBot s tendsto_id)⟩⟩
  · simpa [comp_def] using h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  · simpa [comp_def] using h.comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id)

variable [T2Space M]

namespace IsSweepData

variable (D : IsSweepData g a X φ c)

omit [T2Space M] in
include D in
/-- The level of a regular value is a cut. -/
theorem isFlowCut (hv : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v) :
    IsFlowCut X fun y => g y - v :=
  isFlowCut_sub_const D.contMDiff D.pseudo hv

include D in
/-- The centres are fixed. -/
theorem flow_centre (i : Fin m) (t : ℝ) : φ t (c i 0) = c i 0 :=
  D.pseudo.flow_eq_self D.isFlow (D.critical i) t

omit [T2Space M] in
include D in
/-- A crossed orbit neither comes from above nor ends below. -/
theorem limits_of_crossed (hv : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v)
    (hx : x ∈ IsFlowCut.crossed φ fun y => g y - v) :
    (∀ p, IsCriticalPoint (𝓡 4) g p → Tendsto (fun t => φ t x) atBot (𝓝 p) → g p < v) ∧
      ∀ q, IsCriticalPoint (𝓡 4) g q → Tendsto (fun t => φ t x) atTop (𝓝 q) → v < g q :=
  (D.limits.mem_crossed_iff D.contMDiff D.pseudo D.isFlow hv).1 hx

omit [T2Space M] in
include D in
/-- An orbit which crosses the lowest level does not come from a centre. -/
theorem not_tendsto_atBot_centre (hx : x ∈ IsFlowCut.crossed φ fun y => g y - a) (i : Fin m) :
    ¬Tendsto (fun t => φ t x) atBot (𝓝 (c i 0)) := fun h =>
  lt_asymm ((D.limits_of_crossed D.regular hx).1 _ (D.critical i) h) (D.lt i)

include D in
/-- A centre does not cross the lowest level. -/
theorem centre_notMem_crossed (i : Fin m) :
    c i 0 ∉ IsFlowCut.crossed φ fun y => g y - a := fun h =>
  D.not_tendsto_atBot_centre h i (tendsto_const_nhds.congr fun t => (D.flow_centre i t).symm)

include D in
/-- A point of a side whose orbit ends at a centre is on the core about this centre. -/
theorem eq_core_of_tendsto {i j : Fin m} {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ < 1)
    (hlim : Tendsto (fun t => φ t (c i q)) atTop (𝓝 (c j 0))) : i = j ∧ q.2 = 0 := by
  obtain ⟨t, e, he, ht⟩ := exists_flow_eq_core (D.isFlowBox j) D.isFlow (D.flow_centre j)
    (fun e => D.centre_notMem_crossed j (e ▸ D.side i q h1 h2)) hlim
  obtain ⟨hij, hq⟩ := D.once i j q (e, 0) h1 h2 he (by simp) t ht
  exact ⟨hij, by rw [hq]⟩

include D in
/-- A point about an ascending circle does not run into a centre. -/
theorem not_tendsto_axis {i : Fin m} {q : ℂ × ℂ} (h2 : ‖q.2‖ = 1) (h1 : ‖q.1‖ < 1) (j : Fin m) :
    ¬Tendsto (fun t => φ t (c i q)) atTop (𝓝 (c j 0)) := fun hlim => by
  have hφ := D.isFlow
  rcases eq_or_ne q.1 0 with h0 | h0
  · have hq : q = (0, q.2) := Prod.ext h0 rfl
    have hne : c i q ≠ c j 0 := fun e => by
      have hfix : Tendsto (fun t => φ t (c i q)) atBot (𝓝 (c j 0)) := by
        rw [e]
        exact tendsto_const_nhds.congr fun t => (D.flow_centre j t).symm
      rw [hq] at hfix e
      have hij := D.strictMono.injective (congrArg g (tendsto_nhds_unique hfix
        ((D.isFlowBox i).tendsto_snd (h2.trans_lt one_lt_two))))
      subst hij
      have hd : ((0 : ℂ), q.2) ∈ boxDomain := ⟨by simp, h2.trans_lt one_lt_two⟩
      have := congrArg Prod.snd ((D.isFlowBox j).injOn hd (by simp [boxDomain]) e)
      simp only [Prod.snd_zero] at this
      simp [this] at h2
    obtain ⟨t, e, he, ht⟩ := exists_flow_eq_core (D.isFlowBox j) hφ (D.flow_centre j) hne hlim
    refine D.not_tendsto_atBot_centre (D.side j (e, 0) he (by simp)) i ?_
    rw [← ht, (tendsto_flow_iff hφ t).2, hq]
    exact (D.isFlowBox i).tendsto_snd (h2.trans_lt one_lt_two)
  · have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
    rw [← (tendsto_flow_iff hφ (Real.log ‖q.1‖)).1,
      box_axis_flow_side (D.isFlowBox i) h2 h1 h0] at hlim
    have h := (D.eq_core_of_tendsto (by simp [hn.ne'])
      (by simp [h2, h1]) hlim).2
    simp [hn.ne'] at h
    simp [h] at h2

include D in
/-- The sides of the boxes above a level cross it. -/
theorem isCrossedSide (L : IsSweepLevel g a c v k) {i : Fin m} (hi : k ≤ (i : ℕ)) :
    IsCrossedSide φ (fun y => g y - v) (c i) := fun q h1 h2 => by
  obtain ⟨hlo, hup⟩ := D.limits_of_crossed D.regular (D.side i q h1 h2)
  refine (D.limits.mem_crossed_iff D.contMDiff D.pseudo D.isFlow L.regular).2
    ⟨fun p hp hbot => (hlo p hp hbot).trans_le L.le, fun r hr htop => ?_⟩
  by_contra! hle
  obtain ⟨j, rfl⟩ := L.centre r hr ⟨hup r hr htop, hle.lt_of_ne (L.regular r hr)⟩
  obtain rfl := (D.eq_core_of_tendsto h1 h2 htop).1
  exact absurd ((L.lt_iff i).1 (hle.lt_of_ne (L.regular _ hr))) (not_lt.2 hi)

include D in
/-- The neighbourhoods of the ascending circles of the boxes below a level cross it. -/
theorem isCrossedAxis (L : IsSweepLevel g a c v k) {i : Fin m} (hi : (i : ℕ) < k) :
    IsCrossedAxis φ (fun y => g y - v) (c i) := fun q h2 h1 => by
  have hφ := D.isFlow
  have hab : (∀ p, IsCriticalPoint (𝓡 4) g p →
        Tendsto (fun t => φ t (c i q)) atBot (𝓝 p) → g p < v) ∧
      ∀ r, IsCriticalPoint (𝓡 4) g r → Tendsto (fun t => φ t (c i q)) atTop (𝓝 r) → a < g r := by
    rcases eq_or_ne q.1 0 with h0 | h0
    · have hq : q = (0, q.2) := Prod.ext h0 rfl
      have hbot : Tendsto (fun t => φ t (c i q)) atBot (𝓝 (c i 0)) := by
        rw [hq]
        exact (D.isFlowBox i).tendsto_snd (h2.trans_lt one_lt_two)
      refine ⟨fun p _ hp => tendsto_nhds_unique hbot hp ▸ (L.lt_iff i).2 hi, fun r _ hr => ?_⟩
      have hx : ¬IsCriticalPoint (𝓡 4) g (c i q) := fun hc => by
        have e := tendsto_nhds_unique hbot
          (tendsto_const_nhds.congr fun t => (D.pseudo.flow_eq_self hφ hc t).symm)
        have hd : q ∈ boxDomain := ⟨h1.trans one_lt_two, h2.trans_lt one_lt_two⟩
        rw [← (D.isFlowBox i).injOn (by simp [boxDomain]) hd e] at h2
        simp at h2
      exact ((D.lt i).trans (lt_of_tendsto_atBot D.contMDiff D.pseudo hφ hx hbot)).trans
        (lt_of_tendsto_atTop D.contMDiff D.pseudo hφ hx hr)
    · have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
      obtain ⟨hlo, hup⟩ := D.limits_of_crossed D.regular
        (D.side i (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) (by simp [hn.ne'])
          (by simp [h2, h1]))
      simp only [← box_axis_flow_side (D.isFlowBox i) h2 h1 h0,
        (tendsto_flow_iff hφ (Real.log ‖q.1‖)).2] at hlo
      simp only [← box_axis_flow_side (D.isFlowBox i) h2 h1 h0,
        (tendsto_flow_iff hφ (Real.log ‖q.1‖)).1] at hup
      exact ⟨fun p hp h => (hlo p hp h).trans_le L.le, hup⟩
  refine (D.limits.mem_crossed_iff D.contMDiff D.pseudo hφ L.regular).2
    ⟨hab.1, fun r hr htop => ?_⟩
  by_contra! hle
  obtain ⟨j, rfl⟩ := L.centre r hr ⟨hab.2 r hr htop, hle.lt_of_ne (L.regular r hr)⟩
  exact D.not_tendsto_axis h2 h1 j htop

include D in
/-- No two points about ascending circles lie on one orbit. -/
theorem once_axis {i j : Fin m} {q q' : ℂ × ℂ} (h2 : ‖q.2‖ = 1) (h1 : ‖q.1‖ < 1)
    (h2' : ‖q'.2‖ = 1) (h1' : ‖q'.1‖ < 1) {t : ℝ} (ht : φ t (c i q) = c j q') :
    i = j ∧ q = q' := by
  have hφ := D.isFlow
  have hcase : ∀ {i j : Fin m} {q q' : ℂ × ℂ} {t : ℝ}, ‖q.2‖ = 1 → ‖q'.2‖ = 1 → ‖q'.1‖ < 1 →
      φ t (c i q) = c j q' → q.1 = 0 → q'.1 = 0 := fun {i j q q' t} h2 h2' h1' ht h0 => by
    by_contra hne
    have hn : 0 < ‖q'.1‖ := norm_pos_iff.2 hne
    refine D.not_tendsto_atBot_centre (D.side j (‖q'.1‖⁻¹ • q'.1, ‖q'.1‖ • q'.2)
      (by simp [hn.ne']) (by simp [h2', h1'])) i ?_
    rw [← box_axis_flow_side (D.isFlowBox j) h2' h1' hne, (tendsto_flow_iff hφ _).2, ← ht,
      (tendsto_flow_iff hφ _).2, show q = (0, q.2) from Prod.ext h0 rfl]
    exact (D.isFlowBox i).tendsto_snd (h2.trans_lt one_lt_two)
  rcases eq_or_ne q.1 0 with h0 | h0
  · have h0' := hcase h2 h2' h1' ht h0
    have hq : q = (0, q.2) := Prod.ext h0 rfl
    have hq' : q' = (0, q'.2) := Prod.ext h0' rfl
    rw [hq, hq'] at ht
    have h3 := (D.isFlowBox j).tendsto_snd (h2'.trans_lt one_lt_two)
    rw [← ht, (tendsto_flow_iff hφ t).2] at h3
    obtain rfl := D.strictMono.injective (congrArg g (tendsto_nhds_unique
      ((D.isFlowBox i).tendsto_snd (h2.trans_lt one_lt_two)) h3))
    obtain ⟨-, he⟩ := box_core_eq hφ.reverse (isFlowBox_swap (D.isFlowBox i)) h2 h2' (t := -t)
      (by rw [neg_neg]; exact ht)
    exact ⟨rfl, by rw [hq, hq', he]⟩
  · have h0' : q'.1 ≠ 0 := fun e =>
      h0 (hcase h2' h2 h1 (t := -t) (by rw [← ht, hφ.neg_apply]) e)
    have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
    have hn' : 0 < ‖q'.1‖ := norm_pos_iff.2 h0'
    obtain ⟨rfl, e⟩ := D.once i j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) (‖q'.1‖⁻¹ • q'.1, ‖q'.1‖ • q'.2)
      (by simp [hn.ne']) (by simp [h2, h1]) (by simp [hn'.ne'])
      (by simp [h2', h1']) (Real.log ‖q'.1‖ + (t + -Real.log ‖q.1‖)) (by
        rw [← box_axis_flow_side (D.isFlowBox i) h2 h1 h0,
          ← box_axis_flow_side (D.isFlowBox j) h2' h1' h0', ← ht]
        simp only [← hφ.map_add]
        ring_nf)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hnn : ‖q.1‖ = ‖q'.1‖ := by simpa [norm_smul, h2, h2'] using congrArg norm e2
    rw [hnn] at e1 e2
    exact ⟨rfl, Prod.ext (smul_right_injective ℂ (inv_ne_zero hn'.ne') e1)
      (smul_right_injective ℂ hn'.ne' e2)⟩

include D in
/-- The sides above a level give tubes in it. -/
theorem isTubeSystem_sideTube (L : IsSweepLevel g a c v k) {n : ℕ} {σ : Fin n → Fin m}
    (hσ : Injective σ) (hk : ∀ i, k ≤ (σ i : ℕ)) :
    IsTubeSystem {y | g y - v = 0} fun i => sideTube φ (fun y => g y - v) (c (σ i)) :=
  Cerf.isTubeSystem_sideTube (D.isFlowCut L.regular) D.isFlow (fun _ => D.isFlowBox _)
    (fun i => D.isCrossedSide L (hk i)) fun _ _ q q' h1 h2 h1' h2' t ht =>
      let ⟨e, e'⟩ := D.once _ _ q q' h1 h2 h1' h2' t ht
      ⟨hσ e, e'⟩

include D in
/-- The ascending circles below a level have tubes in it. -/
theorem isTubeSystem_lowerAxes (L : IsSweepLevel g a c v k) (hk : k ≤ m) :
    IsTubeSystem {y | g y - v = 0} (lowerAxes φ (fun y => g y - v) c hk) :=
  isTubeSystem_axisTube (D.isFlowCut L.regular) D.isFlow (fun _ => D.isFlowBox _)
    (fun i => D.isCrossedAxis L i.2) fun _ _ _ _ h2 h1 h2' h1' _ ht =>
      let ⟨e, e'⟩ := D.once_axis h2 h1 h2' h1' ht
      ⟨Fin.castLE_injective hk e, e'⟩

include D in
/-- A point of a level comes from a centre exactly on its ascending circle there. -/
theorem tendsto_atBot_iff (hv : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v) (i : Fin m)
    (hx : g x = v) : Tendsto (fun t => φ t x) atBot (𝓝 (c i 0)) ↔
      ∃ s : ℝ, axisTube φ (fun y => g y - v) (c i) (s, 0) = x := by
  have hcut := D.isFlowCut hv
  constructor
  · intro h
    obtain ⟨t, e, he, ht⟩ := exists_flow_eq_axis (D.isFlowBox i) D.isFlow (D.flow_centre i)
      (fun e => hv _ (D.critical i) (e ▸ hx)) h
    refine ⟨Complex.arg e, ?_⟩
    have hce : ((Circle.exp (Complex.arg e) : Circle) : ℂ) = e := by
      simpa [he] using Complex.norm_mul_exp_arg_mul_I e
    rw [axisTube, axisSide, squash_zero, hce, ← ht]
    exact (crossPoint_eq_of_flow_eq hcut D.isFlow (t := -t) (D.isFlow.neg_apply t x)
      (sub_eq_zero.2 hx)).2
  · rintro ⟨s, rfl⟩
    rw [axisTube, crossPoint, (tendsto_flow_iff D.isFlow _).2, axisSide, squash_zero]
    exact (D.isFlowBox i).tendsto_snd ((Circle.norm_coe _).trans_lt one_lt_two)

include D in
/-- A point of a level comes from the lowest one exactly off the ascending circles. -/
theorem mem_crossed_iff (L : IsSweepLevel g a c v k) (hk : k ≤ m) (hx : g x = v) :
    x ∈ IsFlowCut.crossed φ (fun y => g y - a) ↔
      x ∉ tubeCores (lowerAxes φ (fun y => g y - v) c hk) := by
  constructor
  · intro h hm
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    exact D.not_tendsto_atBot_centre h _ ((D.tendsto_atBot_iff L.regular _ hx).2 ⟨s, hs⟩)
  · intro hm
    refine mem_crossed_of_above D.limits D.contMDiff D.pseudo D.isFlow D.regular L.regular hx L.le
      fun p hp hpI hlim => ?_
    obtain ⟨j, rfl⟩ := L.centre p hp hpI
    have hj : (j : ℕ) < k := (L.lt_iff j).1 hpI.2
    obtain ⟨s, hs⟩ := (D.tendsto_atBot_iff L.regular j hx).1 hlim
    exact hm (mem_iUnion.2 ⟨⟨j, hj⟩, s, hs⟩)

include D in
/-- The level off the ascending circles is its part coming from the lowest level. -/
theorem setOf_sdiff_tubeCores (L : IsSweepLevel g a c v k) (hk : k ≤ m) :
    {y | g y - v = 0} \ tubeCores (lowerAxes φ (fun y => g y - v) c hk) =
      {y | g y - v = 0} ∩ IsFlowCut.crossed φ (fun y => g y - a) :=
  Set.ext fun _ => and_congr_right fun hy => (D.mem_crossed_iff L hk (sub_eq_zero.1 hy)).symm

end IsSweepData

variable {Y : M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → M → M}

/-- Two levels with the same centres below are crossed by the same orbits. -/
theorem IsSweepLevel.mem_crossed_band (L : IsSweepLevel g a c v k) (L' : IsSweepLevel g a c v' k)
    (hlim : HasOrbitLimits g ψ) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hY : IsPseudoGradient g Y)
    (hψ : IsFlowOf ψ Y) (hx : g x = v) : x ∈ IsFlowCut.crossed ψ fun y => g y - v' := by
  rcases le_total v v' with h | h
  · refine mem_crossed_of_below hlim hg hY hψ L.regular L'.regular hx h fun p hp hI _ => ?_
    obtain ⟨j, rfl⟩ := L'.centre p hp ⟨L.le.trans_lt hI.1, hI.2⟩
    exact lt_asymm hI.1 ((L.lt_iff j).2 ((L'.lt_iff j).1 hI.2))
  · refine mem_crossed_of_above hlim hg hY hψ L'.regular L.regular hx h fun p hp hI _ => ?_
    obtain ⟨j, rfl⟩ := L.centre p hp ⟨L'.le.trans_lt hI.1, hI.2⟩
    exact lt_asymm hI.1 ((L'.lt_iff j).2 ((L.lt_iff j).1 hI.2))

/-- Across one centre an orbit fails to cross only if it comes from this centre. -/
theorem IsSweepLevel.mem_crossed_step {i : Fin m} (L : IsSweepLevel g a c v ((i : ℕ) + 1))
    (L' : IsSweepLevel g a c v' i) (hlim : HasOrbitLimits g ψ) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (hY : IsPseudoGradient g Y) (hψ : IsFlowOf ψ Y) (hx : g x = v)
    (hno : ¬Tendsto (fun t => ψ t x) atBot (𝓝 (c i 0))) :
    x ∈ IsFlowCut.crossed ψ fun y => g y - v' := by
  have h1 : g (c i 0) < v := (L.lt_iff i).2 (Nat.lt_succ_self _)
  have h2 : v' ≤ g (c i 0) := not_lt.1 fun h => lt_irrefl _ ((L'.lt_iff i).1 h)
  refine mem_crossed_of_above hlim hg hY hψ L'.regular L.regular hx (h2.trans h1.le)
    fun p hp hI hlim => ?_
  obtain ⟨j, rfl⟩ := L.centre p hp ⟨L'.le.trans_lt hI.1, hI.2⟩
  have hj := (L.lt_iff j).1 hI.2
  have hj' : ¬(j : ℕ) < i := fun h => lt_asymm hI.1 ((L'.lt_iff j).2 h)
  exact hno ((Fin.ext (by omega) : j = i) ▸ hlim)

end HandleCalculus.Cerf

end
