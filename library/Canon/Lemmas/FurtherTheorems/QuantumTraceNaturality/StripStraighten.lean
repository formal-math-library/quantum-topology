/-
Simple arcs across a strip between the same components of the boundary are isotopic.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.StripArc
import Canon.Lemmas.Skein.SLnTriangle.ArcStraighten

/-!
# Simple arcs across a strip

Two simple stated arcs with vertical framing that run from the left edge of a strip to the same
interval of its right edge, or back, and have the same states are isotopic, since both can be
straightened.  First the height becomes the time.  Then the framing `velocity - F` is independent of
the velocity for every field `F` without zeros; so the field is moved from the projected velocity to
the secants through the ends, which point across the strip, and then the projection and the field
are moved linearly to a straight line.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.isotopic_of_isSimpleArc`: simple arcs across the strip.
* `FurtherTheorems.QuantumTraceNaturality.isotopic_of_isSimpleArc_back`: simple arcs back.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein Skein.SLnTriangle FurtherTheory.CornerGeneration

/-- Secants of a function which starts at its smallest and ends at its largest value. -/
theorem meanSlope_slide_nonneg {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f 0 ≤ f t ∧ f t ≤ f 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ meanSlope f (slideLo 1 r) (slideHi 1 r) := by
  have hc : Continuous fun r => meanSlope f (slideLo 1 r) (slideHi 1 r) :=
    (continuous_meanSlope hf).comp (by unfold slideLo slideHi; fun_prop :
      Continuous fun r => (slideLo 1 r, slideHi 1 r))
  refine closure_minimal (s := Ioo (0 : ℝ) 1) (fun r hr => ?_) (isClosed_le continuous_const hc)
    (by rwa [closure_Ioo zero_ne_one])
  have hm := slide_mem (u := 1) ⟨zero_le_one, le_rfl⟩ (Ioo_subset_Icc_self hr)
  have hlt : slideLo 1 r < slideHi 1 r := by
    simp only [slideLo, slideHi, sub_self, zero_mul, zero_add, one_mul]
    exact max_lt (lt_min one_pos (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
  have hle : f (slideLo 1 r) ≤ f (slideHi 1 r) := by
    rcases le_total (2 * r) 1 with h1 | h1
    · have : slideLo 1 r = 0 := by simp [slideLo, h1]
      rw [this]
      exact (h _ hm.2.1).1
    · have : slideHi 1 r = 1 := by simp [slideHi, h1]
      rw [this]
      exact (h _ hm.1).2
  have := sub_mul_meanSlope hf hm.1 hm.2.1 hm.2.2
  by_contra hneg
  exact absurd (mul_neg_of_pos_of_neg (sub_pos.2 hlt) (not_le.1 hneg)) (by linarith)

/-- The mean slope of the opposite function. -/
theorem meanSlope_neg_fun (f : ℝ → ℝ) (s t : ℝ) :
    meanSlope (fun r => -f r) s t = -meanSlope f s t := by
  rw [meanSlope, meanSlope, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [IccExtend, comp_apply]
  exact derivWithin.fun_neg

/-- The planar path `p` runs in the strip from the edge `{x₀} × ℝ` to the other edge, and its end on
the right edge is in `J`. -/
structure IsStripPath (x₀ : ℝ) (J : Set ℝ) (p : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ p (Icc 0 1)
  start : (p 0).1 = x₀
  stop : (p 1).1 = 1 - x₀
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, (p t).1 ∈ Ioo (0 : ℝ) 1
  mem : ∀ b, (p (endTime b)).1 = 1 → (p (endTime b)).2 ∈ J

/-- The path `p` at the heights `η`. -/
def pathLift (p : ℝ → ℝ × ℝ) (η : ℝ → ℝ) (r : ℝ) : ℝ × ℝ × ℝ :=
  ((p r).1, (p r).2, η r)

/-- The straight path from the edge `{x₀} × ℝ` at the position `c`. -/
def straightPath (x₀ c r : ℝ) : ℝ × ℝ :=
  (x₀ + (1 - 2 * x₀) * r, c)

variable {x₀ c : ℝ} {J M : Set ℝ} {p : ℝ → ℝ × ℝ} {η : ℝ → ℝ}

/-- The derivative of a path at given heights. -/
theorem hasDerivWithinAt_pathLift {v : ℝ × ℝ} {a r : ℝ} (hp : HasDerivWithinAt p v (Icc 0 1) r)
    (hη : HasDerivWithinAt η a (Icc 0 1) r) :
    HasDerivWithinAt (pathLift p η) (v.1, v.2, a) (Icc 0 1) r :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r hp).prodMk
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r hp).prodMk hη)

/-- A vector with a horizontal part is independent of the vertical. -/
theorem linearIndependent_vertical {v : ℝ × ℝ} (hv : v ≠ 0) (a : ℝ) :
    LinearIndependent ℝ ![((v.1, v.2, a) : ℝ × ℝ × ℝ), (0, 0, 1)] := by
  refine LinearIndependent.pair_iff.2 fun α β h => ?_
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, mul_one,
    Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hα : α = 0 := by
    by_contra hα
    exact hv (Prod.ext ((mul_eq_zero.1 h1).resolve_left hα) ((mul_eq_zero.1 h2).resolve_left hα))
  subst hα
  exact ⟨rfl, by simpa using h3⟩

/-- The vectors `(v, 1)` and `(v - f, 1)` are independent for `f ≠ 0`. -/
theorem linearIndependent_sub {v f : ℝ × ℝ} (hf : f ≠ 0) :
    LinearIndependent ℝ ![((v.1, v.2, 1) : ℝ × ℝ × ℝ), (v.1 - f.1, v.2 - f.2, 1)] := by
  refine LinearIndependent.pair_iff.2 fun α β h => ?_
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hβ : β = 0 := by
    by_contra hβ
    refine hf (Prod.ext ((mul_eq_zero.1 (?_ : β * f.1 = 0)).resolve_left hβ)
      ((mul_eq_zero.1 (?_ : β * f.2 = 0)).resolve_left hβ))
    · linear_combination v.1 * h3 - h1
    · linear_combination v.2 * h3 - h2
  subst hβ
  exact ⟨by simpa using h3, rfl⟩

/-- The straight path has constant velocity. -/
theorem hasDerivAt_straightPath (x₀ c r : ℝ) :
    HasDerivAt (straightPath x₀ c) (1 - 2 * x₀, 0) r := by
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
  simpa using ((hasDerivAt_id r).const_mul (1 - 2 * x₀)).const_add x₀

/-- The straight path is smooth. -/
theorem contDiff_straightPath (x₀ c : ℝ) : ContDiff ℝ ∞ (straightPath x₀ c) := by
  unfold straightPath
  fun_prop

/-- The straight path runs across the strip. -/
theorem isStripPath_straightPath (hx : x₀ = 0 ∨ x₀ = 1) (hc : c ∈ J) :
    IsStripPath x₀ J (straightPath x₀ c) where
  smooth := (contDiff_straightPath x₀ c).contDiffOn
  start := by simp [straightPath]
  stop := by
    simp only [straightPath]
    ring
  interior t ht := by
    rcases hx with rfl | rfl <;> simp only [straightPath, mem_Ioo] <;>
      constructor <;> linarith [ht.1, ht.2]
  mem _ _ := hc

namespace IsStripPath

/-- A combination of two paths is a path. -/
theorem combine {p' : ℝ → ℝ × ℝ} (hp : IsStripPath x₀ J p) (hp' : IsStripPath x₀ J p')
    (hJ : Convex ℝ J) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsStripPath x₀ J fun r => (1 - u) • p r + u • p' r where
  smooth := (hp.smooth.const_smul _).add (hp'.smooth.const_smul _)
  start := by
    simp only [Prod.fst_add, Prod.smul_fst, hp.start, hp'.start, smul_eq_mul]
    ring
  stop := by
    simp only [Prod.fst_add, Prod.smul_fst, hp.stop, hp'.stop, smul_eq_mul]
    ring
  interior t ht := convex_Ioo (0 : ℝ) 1 (hp.interior t ht) (hp'.interior t ht)
    (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  mem b hb := by
    have h1 : (p (endTime b)).1 = (p' (endTime b)).1 := by
      cases b
      exacts [hp.start.trans hp'.start.symm, hp.stop.trans hp'.stop.symm]
    have h2 : (p (endTime b)).1 = 1 := by
      rw [← hb]
      simp only [Prod.fst_add, Prod.smul_fst, ← h1, smul_eq_mul]
      ring
    exact hJ (hp.mem b h2) (hp'.mem b (h1 ▸ h2)) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)

/-- A simple regular path with vertical framing. -/
theorem isStripArc (hp : IsStripPath x₀ J p) (hJM : Disjoint J M) (hinj : InjOn p (Icc 0 1))
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0) (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) :
    IsStripArc x₀ M (pathLift p η) fun _ => (0, 0, 1) where
  smooth := (contDiff_fst.comp_contDiffOn hp.smooth).prodMk
    ((contDiff_snd.comp_contDiffOn hp.smooth).prodMk hη)
  continuous_framing := continuousOn_const
  start := hp.start
  stop := hp.stop
  interior := hp.interior
  avoids b hb := disjoint_left.1 hJM (hp.mem b hb)
  injOn r hr r' hr' h := hinj hr hr' (Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.1) h)
    (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h))
  independent r hr := by
    rw [(hasDerivWithinAt_pathLift ((hp.smooth r hr).differentiableWithinAt
      (by simp)).hasDerivWithinAt ((hη r hr).differentiableWithinAt
      (by simp)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
    exact linearIndependent_vertical (hreg r hr) _
  upward _ := ⟨1, one_pos, rfl⟩

/-- A path whose height is the time, with the framing `velocity - F`. -/
theorem isStripArc_sub (hp : IsStripPath x₀ J p) (hJM : Disjoint J M) {V F : ℝ → ℝ × ℝ}
    (hV : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt p (V r) (Icc 0 1) r)
    (hVc : ContinuousOn V (Icc 0 1)) (hFc : ContinuousOn F (Icc 0 1))
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, F r ≠ 0) (he : ∀ b, F (endTime b) = V (endTime b)) :
    IsStripArc x₀ M (pathLift p id) fun r => ((V r).1 - (F r).1, (V r).2 - (F r).2, 1) where
  smooth := (contDiff_fst.comp_contDiffOn hp.smooth).prodMk
    ((contDiff_snd.comp_contDiffOn hp.smooth).prodMk contDiffOn_id)
  continuous_framing := (hVc.fst.sub hFc.fst).prodMk
    ((hVc.snd.sub hFc.snd).prodMk continuousOn_const)
  start := hp.start
  stop := hp.stop
  interior := hp.interior
  avoids b hb := disjoint_left.1 hJM (hp.mem b hb)
  injOn r _ r' _ h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  independent r hr := by
    rw [(hasDerivWithinAt_pathLift (hV r hr) (hasDerivWithinAt_id r _)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r hr)]
    exact linearIndependent_sub (hF r hr)
  upward b := ⟨1, one_pos, by simp [he]⟩

end IsStripPath

/-- The secant of a planar path. -/
def pathSecant (p : ℝ → ℝ × ℝ) (u r : ℝ) : ℝ × ℝ :=
  (meanSlope (fun r => (p r).1) (slideLo u r) (slideHi u r),
    meanSlope (fun r => (p r).2) (slideLo u r) (slideHi u r))

section Secant

variable (hp : IsStripPath x₀ J p)
include hp

/-- The secants are continuous in the stage and the time. -/
theorem continuous_pathSecant : Continuous fun q : ℝ × ℝ => pathSecant p q.1 q.2 := by
  have hs : Continuous fun p : ℝ × ℝ => (slideLo p.1 p.2, slideHi p.1 p.2) := by
    unfold slideLo slideHi
    fun_prop
  exact ((continuous_meanSlope (contDiff_fst.comp_contDiffOn hp.smooth)).comp hs).prodMk
    ((continuous_meanSlope (contDiff_snd.comp_contDiffOn hp.smooth)).comp hs)

/-- A secant between a time and itself is the velocity. -/
theorem pathSecant_eq {u r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (h0 : slideLo u r = r)
    (h1 : slideHi u r = r) : pathSecant p u r = derivWithin p (Icc 0 1) r := by
  have h := ((hp.smooth r hr).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) r hr
  rw [pathSecant, h0, h1, meanSlope_self hr, meanSlope_self hr]
  exact Prod.ext
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r h).derivWithin hu)
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r h).derivWithin hu)

/-- The secants of a simple regular path do not vanish. -/
theorem pathSecant_ne_zero (hinj : InjOn p (Icc 0 1))
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0) {u r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) : pathSecant p u r ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := slide_mem hu hr
  rcases eq_or_lt_of_le h2 with he | hlt
  · intro h
    refine hreg _ h0 ?_
    have hd := ((hp.smooth _ h0).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) _ h0
    rw [pathSecant, ← he, meanSlope_self h0, meanSlope_self h0] at h
    exact (Prod.ext
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt _ hd).derivWithin hu)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt _ hd).derivWithin
        hu)).symm.trans h
  · intro h
    have h3 := sub_mul_meanSlope (contDiff_fst.comp_contDiffOn hp.smooth) h0 h1 h2
    have h4 := sub_mul_meanSlope (contDiff_snd.comp_contDiffOn hp.smooth) h0 h1 h2
    have h5 : meanSlope (Prod.fst ∘ p) (slideLo u r) (slideHi u r) = 0 := congrArg Prod.fst h
    have h6 : meanSlope (Prod.snd ∘ p) (slideLo u r) (slideHi u r) = 0 := congrArg Prod.snd h
    rw [h5, mul_zero] at h3
    rw [h6, mul_zero] at h4
    exact hlt.ne (hinj h0 h1 (Prod.ext (sub_eq_zero.1 h3.symm).symm (sub_eq_zero.1 h4.symm).symm))

/-- The secants through the ends point across the strip. -/
theorem mul_pathSecant_nonneg (hx : x₀ = 0 ∨ x₀ = 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ (1 - 2 * x₀) * (pathSecant p 1 r).1 := by
  have hf : ContDiffOn ℝ ∞ (fun r => (p r).1) (Icc 0 1) := contDiff_fst.comp_contDiffOn hp.smooth
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (p t).1 ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [hp.start]
      rcases hx with rfl | rfl <;> simp
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · rw [hp.stop]
      rcases hx with rfl | rfl <;> simp
    exact Ioo_subset_Icc_self (hp.interior t ⟨h0, h1⟩)
  have h0 := hp.start
  have h1 := hp.stop
  rcases hx with rfl | rfl
  · rw [mul_zero, sub_zero, one_mul]
    refine meanSlope_slide_nonneg hf (fun t ht => ?_) hr
    rw [h0, h1, sub_zero]
    exact hI t ht
  · have h2 := meanSlope_slide_nonneg (f := fun r => -(p r).1) hf.neg (fun t ht => ?_) hr
    · rw [meanSlope_neg_fun] at h2
      simp only [pathSecant]
      linarith
    · rw [h0, h1, sub_self, neg_zero]
      exact ⟨neg_le_neg (hI t ht).2, neg_nonpos.2 (hI t ht).1⟩

end Secant

section Straighten

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X Y : S → ℝ} {P : ℝ × ℝ → S} {n : ℕ}

/-- The heights of a simple regular path with vertical framing do not matter. -/
theorem isotopic_heights (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    (hp : IsStripPath x₀ J p) (hJM : Disjoint J M) (hinj : InjOn p (Icc 0 1))
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0) {η η' : ℝ → ℝ}
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hη' : ContDiffOn ℝ ∞ η' (Icc 0 1)) (s t : Fin n) :
    ((hp.isStripArc hJM hinj hreg hη).stripWeb hx h hM s t).Isotopic
      ((hp.isStripArc hJM hinj hreg hη').stripWeb hx h hM s t) := by
  have hs : MapsTo (fun q : ℝ × ℝ => q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun q hq => hq.2
  have i := isotopic_stripWeb (n := n) hx h hM
    (G := fun u => pathLift p fun r => (1 - u) * η r + u * η' r) (Φ := fun _ _ => (0, 0, 1))
    (((contDiff_fst.comp_contDiffOn hp.smooth).comp contDiffOn_snd hs).prodMk
      (((contDiff_snd.comp_contDiffOn hp.smooth).comp contDiffOn_snd hs).prodMk
        (((contDiffOn_const.sub contDiffOn_fst).mul (hη.comp contDiffOn_snd hs)).add
          (contDiffOn_fst.mul (hη'.comp contDiffOn_snd hs))))) continuousOn_const
    (fun u _ => hp.isStripArc hJM hinj hreg
      ((contDiffOn_const.mul hη).add (contDiffOn_const.mul hη'))) s t
  simpa only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using i

/-- Arcs which agree on `[0, 1]` give the same web. -/
theorem stripWeb_congr (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    {g g' φ φ' : ℝ → ℝ × ℝ × ℝ} (hA : IsStripArc x₀ M g φ) (hA' : IsStripArc x₀ M g' φ')
    (hg : EqOn g g' (Icc 0 1)) (hφ : EqOn φ φ' (Icc 0 1)) (s t : Fin n) :
    hA.stripWeb hx h hM s t = hA'.stripWeb hx h hM s t :=
  eq_stripWeb hx h hM hA' rfl rfl rfl (b := fun _ => 1) (fun _ _ => one_pos) fun r hr => by
    rw [hg hr, hφ hr, one_smul]

/-- The framing `velocity - secant` of a path whose height is the time. -/
def secantFraming (p : ℝ → ℝ × ℝ) (u r : ℝ) : ℝ × ℝ × ℝ :=
  ((derivWithin p (Icc 0 1) r).1 - (pathSecant p u r).1,
    (derivWithin p (Icc 0 1) r).2 - (pathSecant p u r).2, 1)

/-- The velocity of a planar path. -/
theorem hasDerivWithinAt_path (hp : IsStripPath x₀ J p) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt p (derivWithin p (Icc 0 1) r) (Icc 0 1) r :=
  ((hp.smooth r hr).differentiableWithinAt (by simp)).hasDerivWithinAt

/-- The velocity of a planar path is continuous. -/
theorem continuousOn_velocity (hp : IsStripPath x₀ J p) :
    ContinuousOn (derivWithin p (Icc 0 1)) (Icc 0 1) :=
  hp.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)

/-- At the ends all secants are the velocity. -/
theorem pathSecant_endTime (hp : IsStripPath x₀ J p) (u : ℝ) (b : Bool) :
    pathSecant p u (endTime b) = derivWithin p (Icc 0 1) (endTime b) :=
  pathSecant_eq hp (endTime_mem_Icc b) (by cases b <;> norm_num [slideLo, endTime])
    (by cases b <;> norm_num [slideHi, endTime])

/-- A simple path with the framing `velocity - secant`. -/
theorem isStripArc_secantFraming (hp : IsStripPath x₀ J p) (hJM : Disjoint J M)
    (hinj : InjOn p (Icc 0 1)) (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsStripArc x₀ M (pathLift p id) (secantFraming p u) :=
  hp.isStripArc_sub hJM (fun _ hr => hasDerivWithinAt_path hp hr) (continuousOn_velocity hp)
    ((continuous_pathSecant hp).comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ hr => pathSecant_ne_zero hp hinj hreg hu hr) (pathSecant_endTime hp u)

/-- The vertical framing becomes the framing by the secants through the ends. -/
theorem isotopic_secantFraming (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P)
    (hM : _root_.IsClosed M) (hp : IsStripPath x₀ J p) (hJM : Disjoint J M)
    (hinj : InjOn p (Icc 0 1)) (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0)
    (s t : Fin n) :
    ((hp.isStripArc hJM hinj hreg contDiffOn_id).stripWeb hx h hM s t).Isotopic
      ((isStripArc_secantFraming hp hJM hinj hreg ⟨zero_le_one, le_rfl⟩).stripWeb hx h hM s t) := by
  have hs : MapsTo (fun q : ℝ × ℝ => q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun q hq => hq.2
  have hV := (continuousOn_velocity hp).comp continuousOn_snd hs
  have hS := continuous_pathSecant hp
  have i := isotopic_stripWeb (n := n) hx h hM (G := fun _ => pathLift p id) (Φ := secantFraming p)
    (((contDiff_fst.comp_contDiffOn hp.smooth).comp contDiffOn_snd hs).prodMk
      (((contDiff_snd.comp_contDiffOn hp.smooth).comp contDiffOn_snd hs).prodMk contDiffOn_snd))
    ((hV.fst.sub hS.fst.continuousOn).prodMk ((hV.snd.sub hS.snd.continuousOn).prodMk
      continuousOn_const)) (fun u hu => isStripArc_secantFraming hp hJM hinj hreg hu) s t
  rwa [stripWeb_congr hx h hM _ (hp.isStripArc hJM hinj hreg contDiffOn_id) (fun _ _ => rfl)
    (fun r hr => ?_)] at i
  simp [secantFraming, pathSecant_eq hp hr (u := 0) (by simp [slideLo]) (by simp [slideHi])]

/-- The path, its velocity or its secants, moved to the straight path at the stage `u`. -/
def moveLine (u : ℝ) (v w : ℝ → ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  (1 - u) • v r + u • w r

/-- The framing `velocity - secant`, moved to that of the straight path. -/
def lineFraming (x₀ : ℝ) (p : ℝ → ℝ × ℝ) (u r : ℝ) : ℝ × ℝ × ℝ :=
  ((moveLine u (derivWithin p (Icc 0 1)) (fun _ => (1 - 2 * x₀, 0)) r).1 -
      (moveLine u (pathSecant p 1) (fun _ => (1 - 2 * x₀, 0)) r).1,
    (moveLine u (derivWithin p (Icc 0 1)) (fun _ => (1 - 2 * x₀, 0)) r).2 -
      (moveLine u (pathSecant p 1) (fun _ => (1 - 2 * x₀, 0)) r).2, 1)

/-- The paths between a simple path and a straight one. -/
theorem isStripArc_lineFraming (hx : x₀ = 0 ∨ x₀ = 1) (hp : IsStripPath x₀ J p) (hJ : Convex ℝ J)
    (hJM : Disjoint J M) (hinj : InjOn p (Icc 0 1))
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0) (hc : c ∈ J) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsStripArc x₀ M (pathLift (moveLine u p (straightPath x₀ c)) id) (lineFraming x₀ p u) := by
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (moveLine u p (straightPath x₀ c))
      (moveLine u (derivWithin p (Icc 0 1)) (fun _ => (1 - 2 * x₀, 0)) r) (Icc 0 1) r := fun r hr =>
    ((hasDerivWithinAt_path hp hr).fun_const_smul _).fun_add
      ((hasDerivAt_straightPath x₀ c r).hasDerivWithinAt.fun_const_smul _)
  have hV : ContinuousOn (moveLine u (derivWithin p (Icc 0 1)) fun _ => (1 - 2 * x₀, 0))
      (Icc 0 1) := ((continuousOn_velocity hp).const_smul (1 - u)).add continuousOn_const
  have hF : Continuous (moveLine u (pathSecant p 1) fun _ => (1 - 2 * x₀, 0)) :=
    (((continuous_pathSecant hp).comp (continuous_const.prodMk continuous_id)).const_smul
      (1 - u)).add continuous_const
  refine IsStripPath.isStripArc_sub (hp.combine (isStripPath_straightPath hx hc) hJ hu) hJM hd hV
    hF.continuousOn (fun r hr h0 => ?_) fun b => by rw [moveLine, moveLine, pathSecant_endTime hp]
  have he0 : (1 - 2 * x₀) * (1 - 2 * x₀) = 1 := by rcases hx with rfl | rfl <;> norm_num
  rcases eq_or_lt_of_le hu.1 with rfl | h1
  · simp only [moveLine, sub_zero, one_smul, zero_smul, add_zero] at h0
    exact pathSecant_ne_zero hp hinj hreg ⟨zero_le_one, le_rfl⟩ hr h0
  · have h2 : (1 - u) * (pathSecant p 1 r).1 + u * (1 - 2 * x₀) = 0 := congrArg Prod.fst h0
    have h3 := mul_nonneg (sub_nonneg.2 hu.2) (mul_pathSecant_nonneg hp hx hr)
    have h4 : (1 - u) * ((1 - 2 * x₀) * (pathSecant p 1 r).1) + u = 0 := by
      linear_combination (1 - 2 * x₀) * h2 - u * he0
    linarith

/-- The path with the framing by the secants through its ends becomes straight. -/
theorem isotopic_lineFraming (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P)
    (hM : _root_.IsClosed M) (hp : IsStripPath x₀ J p) (hJ : Convex ℝ J) (hJM : Disjoint J M)
    (hinj : InjOn p (Icc 0 1)) (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0)
    (hc : c ∈ J) (s t : Fin n) :
    ((isStripArc_lineFraming hx hp hJ hJM hinj hreg hc ⟨le_rfl, zero_le_one⟩).stripWeb hx h hM
      s t).Isotopic ((isStripArc_lineFraming hx hp hJ hJM hinj hreg hc
        ⟨zero_le_one, le_rfl⟩).stripWeb hx h hM s t) := by
  have hs : MapsTo (fun q : ℝ × ℝ => q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun q hq => hq.2
  have hS := continuous_pathSecant hp
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => moveLine q.1 p (straightPath x₀ c) q.2)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    ((contDiffOn_const.sub contDiffOn_fst).smul (hp.smooth.comp contDiffOn_snd hs)).add
      (contDiffOn_fst.smul ((contDiff_straightPath x₀ c).comp contDiff_snd).contDiffOn)
  have h1 : ContinuousOn (fun q : ℝ × ℝ => moveLine q.1 (derivWithin p (Icc 0 1))
      (fun _ => (1 - 2 * x₀, 0)) q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_fst).smul
      ((continuousOn_velocity hp).comp continuousOn_snd hs)).add
      (continuousOn_fst.smul continuousOn_const)
  have h2 : Continuous fun q : ℝ × ℝ => moveLine q.1 (pathSecant p 1)
      (fun _ => (1 - 2 * x₀, 0)) q.2 :=
    ((continuous_const.sub continuous_fst).smul
      (hS.comp (continuous_const.prodMk continuous_snd))).add (continuous_fst.smul continuous_const)
  exact isotopic_stripWeb (n := n) hx h hM
    (G := fun u => pathLift (moveLine u p (straightPath x₀ c)) id) (Φ := lineFraming x₀ p)
    ((contDiff_fst.comp_contDiffOn hG).prodMk ((contDiff_snd.comp_contDiffOn hG).prodMk
      contDiffOn_snd))
    ((h1.fst.sub h2.fst.continuousOn).prodMk
      ((h1.snd.sub h2.snd.continuousOn).prodMk continuousOn_const))
    (fun u hu => isStripArc_lineFraming hx hp hJ hJM hinj hreg hc hu) s t

/-- **A simple path across the strip can be straightened.** -/
theorem isotopic_straightPath (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    (hp : IsStripPath x₀ J p) (hJ : Convex ℝ J) (hJM : Disjoint J M) (hinj : InjOn p (Icc 0 1))
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0) (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    (hc : c ∈ J) (A : IsStripArc x₀ M (pathLift (straightPath x₀ c) id) fun _ => (0, 0, 1))
    (s t : Fin n) :
    ((hp.isStripArc hJM hinj hreg hη).stripWeb hx h hM s t).Isotopic (A.stripWeb hx h hM s t) := by
  refine .trans _ _ _ (isotopic_heights hx h hM hp hJM hinj hreg hη contDiffOn_id s t)
    (.trans _ _ _ (isotopic_secantFraming hx h hM hp hJM hinj hreg s t) ?_)
  rw [stripWeb_congr hx h hM (isStripArc_secantFraming hp hJM hinj hreg ⟨zero_le_one, le_rfl⟩)
      (isStripArc_lineFraming hx hp hJ hJM hinj hreg hc ⟨le_rfl, zero_le_one⟩)
      (fun r _ => by simp [pathLift, moveLine])
      (fun r _ => by simp [secantFraming, lineFraming, moveLine]),
    stripWeb_congr hx h hM A
      (isStripArc_lineFraming hx hp hJ hJM hinj hreg hc ⟨zero_le_one, le_rfl⟩)
      (fun r _ => by simp [pathLift, moveLine]) (fun r _ => by simp [lineFraming, moveLine])]
  exact isotopic_lineFraming hx h hM hp hJ hJM hinj hreg hc s t

/-- A simple arc across a strip is drawn by a simple regular path. -/
theorem exists_stripWeb_eq (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    (hJM : Disjoint J M) {V : FramedWeb (𝓡∂ 2) S n} {A B : Set S} {s t : Fin n}
    (hV : V.IsSimpleArc A B s t) (hA : ∀ z ∈ A, X z = x₀ ∧ (X z = 1 → Y z ∈ J))
    (hB : ∀ z ∈ B, X z = 1 - x₀ ∧ (X z = 1 → Y z ∈ J)) :
    ∃ (p : ℝ → ℝ × ℝ) (η : ℝ → ℝ) (hp : IsStripPath x₀ J p) (hinj : InjOn p (Icc 0 1))
      (hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0) (hη : ContDiffOn ℝ ∞ η (Icc 0 1)),
      V = (hp.isStripArc hJM hinj hreg hη).stripWeb hx h hM s t := by
  obtain ⟨γ, hγ, hf, hv, hs, h0, h1, hinj, hvert⟩ := hV
  obtain ⟨⟨hsm, -, hli⟩, hint⟩ := hγ.2.1 0
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hc : ContDiffOn ℝ ∞ (fun r => coord X Y (γ r).proj) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (h.contMDiff_coord.comp_contMDiffOn hsm)
  choose! b hb hvert using hvert
  let p : ℝ → ℝ × ℝ := fun r => (X (γ r).proj.1, Y (γ r).proj.1)
  let η : ℝ → ℝ := fun r => (γ r).proj.2
  have hsp : ContDiffOn ℝ ∞ p (Icc 0 1) := (contDiff_fst.comp_contDiffOn hc).prodMk
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hc)
  have hη : ContDiffOn ℝ ∞ η (Icc 0 1) := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hc
  have hp : IsStripPath x₀ J p :=
    { smooth := hsp
      start := (hA _ h0).1
      stop := (hB _ h1).1
      interior := fun r hr => by
        have h2 := hint r hr
        rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, h.boundary_iff, not_or] at h2
        have h3 := (h.mem_region (γ r).proj.1).1
        exact ⟨lt_of_le_of_ne h3.1 (Ne.symm h2.1), lt_of_le_of_ne h3.2 h2.2⟩
      mem := fun b hb => by
        cases b
        exacts [(hA _ h0).2 hb, (hB _ h1).2 hb] }
  have hpinj : InjOn p (Icc 0 1) := fun r hr r' hr' he =>
    hinj hr hr' ((h.point_coord _).symm.trans ((congrArg P he).trans (h.point_coord _)))
  have hreg : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin p (Icc 0 1) r ≠ 0 := by
    intro r hr hd
    have h2 := hli r hr
    rw [h.linearIndependent_iff, h.coordVector_curveVelocity (hu r hr) hr
      ((hsm r hr).mdifferentiableWithinAt (by simp))] at h2
    have h3 := (hasDerivWithinAt_pathLift ((hsp r hr).differentiableWithinAt
      (by simp)).hasDerivWithinAt ((hη r hr).differentiableWithinAt
      (by simp)).hasDerivWithinAt).derivWithin (hu r hr)
    have h4 : coordVector X Y (γ r) = (0, 0, b r) := by
      have h5 := h.coordVector_vertical (γ r).proj (b r)
      rw [← hvert r hr] at h5
      exact h5
    have h5 := LinearIndependent.pair_iff.1 h2 (b r) (-derivWithin η (Icc 0 1) r) ?_
    · exact (hb r hr).ne' h5.1
    · refine (congrArg₂ (fun v w : ℝ × ℝ × ℝ => b r • v + -derivWithin η (Icc 0 1) r • w)
        h3 h4).trans ?_
      rw [hd]
      simp [mul_comm]
  refine ⟨p, η, hp, hpinj, hreg, hη, eq_stripWeb hx h hM _ hf hv hs hb fun r hr => ?_⟩
  have h2 := h.frameAt_vertical (h.coord_mem (γ r).proj) (b r)
  rw [h.spacePoint_coord, ← hvert r hr] at h2
  have h3 : b r • ((0, 0, 1) : ℝ × ℝ × ℝ) = (0, 0, b r) := by simp
  rw [h3]
  exact h2.symm

/-- **Simple arcs from the left edge of a strip to one interval of the right edge** with the same
states are isotopic. -/
theorem isotopic_of_isSimpleArc (h : IsStrip M X Y P) (hM : _root_.IsClosed M) (hJ : Convex ℝ J)
    (hJM : Disjoint J M) {V V' : FramedWeb (𝓡∂ 2) S n} {s t : Fin n}
    (hV : V.IsSimpleArc {z | X z = 0} {z | X z = 1 ∧ Y z ∈ J} s t)
    (hV' : V'.IsSimpleArc {z | X z = 0} {z | X z = 1 ∧ Y z ∈ J} s t) : V.Isotopic V' := by
  have hx : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 := .inl rfl
  have hA : ∀ z ∈ {z | X z = 0}, X z = 0 ∧ (X z = 1 → Y z ∈ J) := fun z (hz : X z = 0) =>
    ⟨hz, fun h1 => absurd (hz.symm.trans h1) zero_ne_one⟩
  have hB : ∀ z ∈ {z | X z = 1 ∧ Y z ∈ J}, X z = 1 - 0 ∧ (X z = 1 → Y z ∈ J) := fun z hz =>
    ⟨hz.1.trans (sub_zero 1).symm, fun _ => hz.2⟩
  obtain ⟨γ, -, -, -, -, -, ⟨-, hc⟩, -⟩ := id hV
  obtain ⟨p, η, hp, hinj, hreg, hη, rfl⟩ := exists_stripWeb_eq hx h hM hJM hV hA hB
  obtain ⟨p', η', hp', hinj', hreg', hη', rfl⟩ := exists_stripWeb_eq hx h hM hJM hV' hA hB
  have hs := hasDerivAt_straightPath 0 (Y (γ 1).proj.1)
  have A := (isStripPath_straightPath hx hc).isStripArc hJM (η := id) (fun r _ r' _ he => by
    simpa [straightPath] using congrArg Prod.fst he) (fun r hr => by
    rw [(hs r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
    simp) contDiffOn_id
  exact .trans _ _ _ (isotopic_straightPath hx h hM hp hJ hJM hinj hreg hη hc A s t)
    (.symm _ _ (isotopic_straightPath hx h hM hp' hJ hJM hinj' hreg' hη' hc A s t))

/-- **Simple arcs from one interval of the right edge of a strip to the left edge** with the same
states are isotopic. -/
theorem isotopic_of_isSimpleArc_back (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    (hJ : Convex ℝ J) (hJM : Disjoint J M) {V V' : FramedWeb (𝓡∂ 2) S n} {s t : Fin n}
    (hV : V.IsSimpleArc {z | X z = 1 ∧ Y z ∈ J} {z | X z = 0} s t)
    (hV' : V'.IsSimpleArc {z | X z = 1 ∧ Y z ∈ J} {z | X z = 0} s t) : V.Isotopic V' := by
  have hx : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1 := .inr rfl
  have hA : ∀ z ∈ {z | X z = 0}, X z = 1 - 1 ∧ (X z = 1 → Y z ∈ J) := fun z (hz : X z = 0) =>
    ⟨hz.trans (sub_self 1).symm, fun h1 => absurd (hz.symm.trans h1) zero_ne_one⟩
  have hB : ∀ z ∈ {z | X z = 1 ∧ Y z ∈ J}, X z = 1 ∧ (X z = 1 → Y z ∈ J) := fun z hz =>
    ⟨hz.1, fun _ => hz.2⟩
  obtain ⟨γ, -, -, -, -, ⟨-, hc⟩, -, -⟩ := id hV
  obtain ⟨p, η, hp, hinj, hreg, hη, rfl⟩ := exists_stripWeb_eq hx h hM hJM hV hB hA
  obtain ⟨p', η', hp', hinj', hreg', hη', rfl⟩ := exists_stripWeb_eq hx h hM hJM hV' hB hA
  have hs := hasDerivAt_straightPath 1 (Y (γ 0).proj.1)
  have A := (isStripPath_straightPath hx hc).isStripArc hJM (η := id) (fun r _ r' _ he => by
    have := congrArg Prod.fst he
    simp only [straightPath] at this
    linarith) (fun r hr => by
    rw [(hs r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
    norm_num) contDiffOn_id
  exact .trans _ _ _ (isotopic_straightPath hx h hM hp hJ hJM hinj hreg hη hc A s t)
    (.symm _ _ (isotopic_straightPath hx h hM hp' hJ hJM hinj' hreg' hη' hc A s t))

end Straighten

end FurtherTheorems.QuantumTraceNaturality
