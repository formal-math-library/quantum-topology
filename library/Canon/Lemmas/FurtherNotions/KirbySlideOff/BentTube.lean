/-
The tube from one standing 1-handle through the next one.
-/
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Shapes
import Canon.Lemmas.FurtherNotions.KirbySteps.Push

/-!
# The tube through the next 1-handle

The way from the right foot of a standing 1-handle over the maxima runs down into the left foot of
the next 1-handle.  There it goes on in a cable through this handle and comes out of its other foot.
Together this is a tube in the front boundary.

## Main results

* `FurtherNotions.KirbySlideOff.exists_bentTube`.
-/

open Set Function Manifold Metric TangleB TangleB.Curve
open scoped Manifold ContDiff Topology
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {f : ℝ → ℝ} {v : ℕ} {q q' : (ℝ × ℝ) × ℝ}

/-- The points of the bent tube depend smoothly on the coordinates. -/
theorem contDiff_bentPoint (hf : IsIncrDiffeo f) (v : ℕ) : ContDiff ℝ ∞ (bentPoint f v) := by
  have h : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ =>
      bendMap f (2 * v) (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2) :=
    (contDiff_bendMap hf.contDiff _).comp
      ((contDiff_const.add contDiff_fst.fst).prodMk (contDiff_snd.sub contDiff_const))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h.fst, contDiff_fst.snd, contDiff_const.add h.snd]

/-- Where `q.1.1 < 1 / 2`, different coordinates give different points of the bent tube. -/
theorem bentPoint_eq_iff (hf : IsIncrDiffeo f) (hq : q.1.1 < 1 / 2) (hq' : q'.1.1 < 1 / 2) :
    bentPoint f v q = bentPoint f v q' ↔ q = q' := by
  refine ⟨fun e => ?_, congrArg _⟩
  have h1 := injOn_bendMap hf.strictMono.injective (2 * v)
    (by show 2 * (v : ℝ) - 1 / 2 + q.1.1 < 2 * v; linarith)
    (by show 2 * (v : ℝ) - 1 / 2 + q'.1.1 < 2 * v; linarith)
    (Prod.ext (congrArg (fun p : Space => p 0) e)
      (add_left_cancel (congrArg (fun p : Space => p 2) e)))
  exact Prod.ext (Prod.ext (add_left_cancel (congrArg Prod.fst h1))
    (congrArg (fun p : Space => p 1) e)) (sub_left_injective (congrArg Prod.snd h1))

/-- A linear map of the plane with positive determinant is injective. -/
theorem eq_zero_of_det2_pos {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (h : 0 < det2 (L (1, 0)) (L (0, 1)))
    {w : ℝ × ℝ} (hw : L w = 0) : w = 0 := by
  have e : L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (Prod.ext (by simp) (by simp))
  have h1 : w.1 * (L (1, 0)).1 + w.2 * (L (0, 1)).1 = 0 := by
    simpa [hw] using (congrArg Prod.fst e).symm
  have h2 : w.1 * (L (1, 0)).2 + w.2 * (L (0, 1)).2 = 0 := by
    simpa [hw] using (congrArg Prod.snd e).symm
  rw [det2] at h
  have h3 : w.1 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) = 0 := by
    linear_combination (L (0, 1)).2 * h1 - (L (0, 1)).1 * h2
  have h4 : w.2 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) = 0 := by
    linear_combination (L (1, 0)).1 * h2 - (L (1, 0)).2 * h1
  exact Prod.ext ((mul_eq_zero.1 h3).resolve_right h.ne') ((mul_eq_zero.1 h4).resolve_right h.ne')

/-- The differential of `bentPoint` is bijective where `q.1.1 < 1 / 2`. -/
theorem bijective_fderiv_bentPoint (hf : IsIncrDiffeo f) (hq : q.1.1 < 1 / 2) :
    Bijective (fderiv ℝ (bentPoint f v) q) := by
  have hd := ((contDiff_bendMap hf.contDiff (2 * v)).differentiable (by simp)
    (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)).hasFDerivAt.comp q
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fst.const_add (2 * (v : ℝ) - 1 / 2)).prodMk
        (hasFDerivAt_snd.sub_const (1 / 2)))
  have hA := ((contDiff_bentPoint hf v).differentiable (by simp) q).hasFDerivAt
  have hinj : Injective (fderiv ℝ (bentPoint f v) q) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hc : ∀ (i : Fin 3) (g : (ℝ × ℝ) × ℝ →L[ℝ] ℝ),
        HasFDerivAt (fun q => bentPoint f v q i) g q → g w = 0 := fun i g hg =>
      (DFunLike.congr_fun (hg.unique
        ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q hA)) w).trans
          (congrArg (fun p : Space => p i) hw)
    have h3 : (w.1.1, w.2) = 0 := eq_zero_of_det2_pos (det2_fderiv_bendMap_pos hf (by
      show 2 * (v : ℝ) - 1 / 2 + q.1.1 < 2 * v
      linarith)) (Prod.ext (hc 0 _ hd.fst) (hc 2 _ (hd.snd.const_add 1)))
    have h4 := congrArg Prod.fst h3
    have h5 := congrArg Prod.snd h3
    exact Prod.ext (Prod.ext h4 (hc 1 _ (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).snd)) h5
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (bentPoint f v) q).toLinearMap) (by simp)).1 hinj⟩

/-- Where the way over the maxima lies low, it has not yet passed the middle. -/
theorem bentPoint_zero_lt (hf : IsIncrDiffeo f) (hfv : ∀ x ≤ 2 * (v : ℝ), f x = x)
    (hq : q.1.1 < 1 / 2) (h : bentPoint f v q 2 < 5 / 2 - q.2) : bentPoint f v q 0 < 2 * v := by
  have hx : 2 * (v : ℝ) - 1 / 2 + q.1.1 < 2 * v := by linarith
  have h1 : 1 + (bendMap f (2 * v) (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)).2 < 5 / 2 - q.2 := h
  have h2 := (min_le_smoothHump (q.2 - 1 / 2)).trans (smoothHump_le_bendMap_snd f
    (p := (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)) hx.le)
  have h3 : q.2 - 1 / 2 < 1 / 2 := by
    rcases min_le_iff.1 h2 with h2 | h2 <;> linarith
  have h4 := mul_pos (sub_pos.2 hx) (cos_bendAngle_pos h3)
  exact (hf.strictMono (sub_lt_self (2 * (v : ℝ)) h4)).trans_eq (hfv _ le_rfl)

/-- The first coordinate of a point of the bent tube of half width `w` lies between `2 * v - 1` and
`2 * v + 3 / 4`. -/
theorem bentPoint_zero_mem (hf : IsIncrDiffeo f) (hfv : ∀ x ≤ 2 * (v : ℝ), f x = x) {w : ℝ}
    (hw : w < 1 / 2) (hfw : f (2 * v + 1 / 2 + w) < 2 * v + 3 / 4) (hq : |q.1.1| < w) :
    bentPoint f v q 0 ∈ Ioo (2 * v - 1 : ℝ) (2 * v + 3 / 4) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have hx : 2 * (v : ℝ) - 1 / 2 + q.1.1 ≤ 2 * v := by linarith
  obtain ⟨h3, h4⟩ := bend_abscissa_mem (p := (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)) hx
  have h5 := (hfv _ hx).symm.trans_le (hf.strictMono.monotone h3)
  have h6 := hf.strictMono.monotone (h4.trans (by
    show 2 * (2 * (v : ℝ)) - (2 * v - 1 / 2 + q.1.1) ≤ 2 * v + 1 / 2 + w
    linarith))
  exact ⟨(by linarith : 2 * (v : ℝ) - 1 < 2 * v - 1 / 2 + q.1.1).trans_le h5, h6.trans_lt hfw⟩

/-- The height of a point of the bent tube lies between `1 / 8` and `5 / 2`. -/
theorem bentPoint_two_mem (f : ℝ → ℝ) (hq : |q.1.1| < 1 / 2) (hz : q.2 ∈ Ioo (-3 / 8 : ℝ) (3 / 2)) :
    bentPoint f v q 2 ∈ Ioo (1 / 8 : ℝ) (5 / 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have hx : 2 * (v : ℝ) - 1 / 2 + q.1.1 ≤ 2 * v := by linarith
  have h3 := (min_le_smoothHump (q.2 - 1 / 2)).trans (smoothHump_le_bendMap_snd f
    (p := (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)) hx)
  have h4 := bendMap_snd_le f (p := (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)) hx
  have h5 : -7 / 8 < min (q.2 - 1 / 2) (1 - (q.2 - 1 / 2)) :=
    lt_min (by linarith [hz.1]) (by linarith [hz.2])
  show 1 + (bendMap f (2 * v) (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)).2 ∈ Ioo (1 / 8 : ℝ) (5 / 2)
  constructor <;> linarith

/-- The coordinates in the cable through the next 1-handle, on the way over the maxima. -/
def cablePlace (f : ℝ → ℝ) (v : ℕ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), 11 / 4 - q.2)

/-- Different points of the tube have different coordinates in the cable. -/
theorem injective_cablePlace (hf : IsIncrDiffeo f) (v : ℕ) : Injective (cablePlace f v) := by
  intro q q' h
  have h1 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) h
  have h2 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) h
  have h3 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.2) h
  exact Prod.ext (Prod.ext (sub_right_injective
    (hf.strictMono.injective (sub_left_injective h1))) h2) (sub_right_injective h3)

/-- The change to the coordinates in the cable is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cablePlace (hf : IsIncrDiffeo f) (v : ℕ) (q : (ℝ × ℝ) × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cablePlace f v) q := by
  have hc : ContDiff ℝ ∞ (cablePlace f v) :=
    (((hf.contDiff.comp (contDiff_const.sub contDiff_fst.fst)).sub contDiff_const).prodMk
      contDiff_fst.snd).prodMk (contDiff_const.sub contDiff_snd)
  have hd := ((((hf.hasDerivAt (2 * (v : ℝ) + 1 / 2 - q.1.1)).comp_hasFDerivAt q
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fst.const_sub _)).sub_const (2 * (v : ℝ) + 1 / 2)).prodMk
      (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).snd).prodMk (hasFDerivAt_snd.const_sub (11 / 4))
  have hinj : Injective (fderiv ℝ (cablePlace f v) q) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [show fderiv ℝ (cablePlace f v) q = _ from hd.fderiv] at hw
    have h1 := congrArg (fun w : (ℝ × ℝ) × ℝ => w.1.1) hw
    have h2 := congrArg (fun w : (ℝ × ℝ) × ℝ => w.1.2) hw
    have h3 := congrArg (fun w : (ℝ × ℝ) × ℝ => w.2) hw
    simp [(hf.deriv_pos _).ne'] at h1 h2 h3
    exact Prod.ext (Prod.ext h1 h2) h3
  exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => hc.contDiffAt)
    (hc.differentiable (by simp) q).hasFDerivAt ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ (cablePlace f v) q).toLinearMap) rfl).1 hinj⟩

/-- At its end the way over the maxima runs in the cable on the left foot of the next 1-handle. -/
theorem bentPoint_eq_standardFoot (f : ℝ → ℝ) (v : ℕ) (hz : q.2 ∈ Icc (7 / 6 : ℝ) (31 / 20)) :
    bentPoint f v q = standardFoot v (1 / 2) false (cableRay 1 (cablePlace f v q)) := by
  have h1 : cableHeight (cablePlace f v q) = 2 - q.2 := by
    rw [cableHeight_of_ge (by
      show (6 : ℝ) / 5 ≤ 11 / 4 - q.2
      linarith [hz.2])]
    show 11 / 4 - q.2 - 3 / 4 = 2 - q.2
    ring
  have h2 : 2 * (2 * (v : ℝ)) - (2 * v - 1 / 2 + q.1.1) = 2 * v + 1 / 2 - q.1.1 := by ring
  rw [standardFoot_cableRay, legPoint, h1, spread_of_ge (by linarith [hz.2]), bentPoint,
    bendMap_of_ge _ _ (by
      show (2 : ℝ) / 3 ≤ q.2 - 1 / 2
      linarith [hz.1]), h2]
  ext j
  fin_cases j <;> simp [standardFoot, cablePlace]
  ring

/-- **The tube through the next 1-handle.** -/
theorem exists_bentTube {R : Region} {v : ℕ} (hv : standardFoot v (1 / 2) ∈ R.feet)
    (hfree : ∀ p : Space, 2 * (v : ℝ) - 1 < p 0 → 1 / 8 < p 2 → p 2 < 7 → p ∈ R.carrier ∧
      ∀ ψ ∈ R.feet, ∀ b, ∀ u ∈ closedBall (0 : Space) 2, ψ b u = p → ψ = standardFoot v (1 / 2))
    {f : ℝ → ℝ} (hf : IsIncrDiffeo f) (hfv : ∀ x ≤ 2 * (v : ℝ), f x = x) {w : ℝ}
    (hw : w < 1 / 2) (hfw : 2 * v + 1 / 4 < f (2 * v + 1 / 2 - w))
    (hfw' : f (2 * v + 1 / 2 + w) < 2 * v + 3 / 4) (x₀ : R.Front) :
    ∃ e : (ℝ × ℝ) × ℝ → R.Front,
      (∀ q ∈ {x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (-3 / 8 : ℝ) 10,
        IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ e q) ∧
      InjOn e ({x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (-3 / 8 : ℝ) 10) ∧
      (∀ q ∈ {x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2),
        e q = R.point x₀ (bentPoint f v q)) ∧
      ∀ q ∈ {x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (7 / 6 : ℝ) 10,
        e q = R.cableChart x₀ (fun b q => standardFoot v (1 / 2) b (cableRay 1 q))
          ((f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2), q.1.2), 11 / 4 - q.2) := by
  set ℓ : Bool → (ℝ × ℝ) × ℝ → Space := fun b q => standardFoot v (1 / 2) b (cableRay 1 q)
  set O : Set (ℝ × ℝ) := {x | |x.1| < w ∧ |x.2| < 1 / 3}
  -- the cable through the next handle
  have hS : R.IsCable {x | |x.1| < 1 / 4} 1 (29 / 4) ℓ := by
    refine isCable_standardFoot (one_pow 2) (by norm_num) hv fun b p h1 h2 h3 => ?_
    have h4 := abs_lt.1 h1
    have h5 : 2 * (v : ℝ) + 1 / 2 ≤ standardFoot v (1 / 2) b 0 0 := by
      cases b <;> simp [standardFoot]
      linarith
    obtain ⟨h6, h7⟩ := hfree p (by linarith) (by linarith) (by linarith)
    refine ⟨h6, fun ψ hψ c u hu e => ⟨h7 ψ hψ c u hu e, ?_⟩⟩
    obtain rfl := h7 ψ hψ c u hu e
    have h8 := abs_le.1 (abs_apply_le hu 0)
    rw [← e] at h4
    cases b <;> cases c <;> simp [standardFoot] at h4 ⊢ <;> linarith
  have hG : ∀ q ∈ O ×ˢ Ioo (7 / 6 : ℝ) 10,
      cablePlace f v q ∈ {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-(29 / 4) : ℝ) (29 / 4) := by
    rintro q ⟨⟨h1, -⟩, h2, h3⟩
    obtain ⟨h4, h5⟩ := abs_lt.1 h1
    have h6 := hf.strictMono (show 2 * (v : ℝ) + 1 / 2 - q.1.1 < 2 * v + 1 / 2 + w by linarith)
    have h7 := hf.strictMono (show 2 * (v : ℝ) + 1 / 2 - w < 2 * v + 1 / 2 - q.1.1 by linarith)
    refine ⟨?_, ?_, ?_⟩
    · show |f (2 * v + 1 / 2 - q.1.1) - (2 * v + 1 / 2)| < 1 / 4
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    all_goals
      simp only [cablePlace]
      linarith
  have hB0 : ∀ q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) 10,
      bentPoint f v q 0 ∈ Ioo (2 * v - 1 : ℝ) (2 * v + 3 / 4) := fun q hq =>
    bentPoint_zero_mem hf hfv hw hfw' hq.1.1
  have hlt : ∀ q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) 10, q.1.1 < 1 / 2 := fun q hq =>
    ((le_abs_self _).trans_lt hq.1.1).trans hw
  -- the way over the maxima is free
  have hB : ∀ q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2), bentPoint f v q ∈ R.carrier ∧
      ∀ ψ ∈ R.feet, ∀ b, ∀ u ∈ closedBall (0 : Space) 2, ψ b u ≠ bentPoint f v q := by
    intro q hq
    have hq' : q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) 10 := ⟨hq.1, hq.2.1, hq.2.2.trans (by norm_num)⟩
    have h1 := bentPoint_two_mem (v := v) f (hq.1.1.trans hw) hq.2
    obtain ⟨h2, h3⟩ := hfree _ (hB0 q hq').1 h1.1 (h1.2.trans (by norm_num))
    refine ⟨h2, fun ψ hψ b u hu e => ?_⟩
    obtain rfl := h3 ψ hψ b u hu e
    have h4 := abs_le.1 (abs_apply_le hu 0)
    have h5 := abs_le.1 (abs_apply_le hu 2)
    have h6 : standardFoot v (1 / 2) b u 2 = 1 / 2 + u 2 / 8 := standardFoot_apply_two ..
    have h7 := bentPoint_zero_lt hf hfv (hlt q hq') (by
      rw [← e, h6]
      linarith [hq.2.2])
    rw [← e] at h7
    cases b <;> simp [standardFoot] at h7 <;> linarith
  have hout : ∀ q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2), bentPoint f v q ∈ R.outside := fun q hq => by
    refine ⟨(hB q hq).1, fun h => ?_⟩
    obtain ⟨ψ, hψ, b, u, hu, e⟩ := by simpa only [mem_iUnion, exists_prop] using h
    exact (hB q hq).2 ψ hψ b u (closedBall_subset_closedBall (by norm_num) hu) e
  have hO : IsOpen O := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  let e : (ℝ × ℝ) × ℝ → R.Front := fun q =>
    if q.2 < 4 / 3 then R.point x₀ (bentPoint f v q) else R.cableChart x₀ ℓ (cablePlace f v q)
  have key : ∀ q : (ℝ × ℝ) × ℝ, q.2 ∈ Icc (7 / 6 : ℝ) (3 / 2) →
      R.cableChart x₀ ℓ (cablePlace f v q) = R.point x₀ (bentPoint f v q) := fun q hq => by
    rw [bentPoint_eq_standardFoot f v ⟨hq.1, hq.2.trans (by norm_num)⟩]
    exact if_pos (by
      show 0 ≤ 11 / 4 - q.2
      linarith [hq.2])
  have e1 : ∀ q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2), e q = R.point x₀ (bentPoint f v q) := by
    intro q hq
    by_cases h : q.2 < 4 / 3
    · exact if_pos h
    · exact (if_neg h).trans (key q ⟨by linarith, hq.2.2.le⟩)
  have e2 : ∀ q ∈ O ×ˢ Ioo (7 / 6 : ℝ) 10, e q = R.cableChart x₀ ℓ (cablePlace f v q) := by
    intro q hq
    by_cases h : q.2 < 4 / 3
    · exact (if_pos h).trans (key q ⟨hq.2.1.le, by linarith⟩).symm
    · exact if_neg h
  refine ⟨e, fun q hq => ?_, fun q hq q' hq' h => ?_, e1, e2⟩
  · rcases lt_or_ge q.2 (3 / 2) with h | h
    · have hq' : q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2) := ⟨hq.1, hq.2.1, h⟩
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 3) _
        (isLocalDiffeomorphAt_of_hasFDerivAt_bijective
          (.of_forall fun _ => (contDiff_bentPoint hf v).contDiffAt)
          ((contDiff_bentPoint hf v).differentiable (by simp) q).hasFDerivAt
          (bijective_fderiv_bentPoint hf (hlt q hq)))
        (Region.isLocalDiffeomorphAt_point (x₀ := x₀) (hout q hq'))) ?_
      exact ((hO.prod isOpen_Ioo).eventually_mem hq').mono fun q hq => (e1 q hq).symm
    · have hq' : q ∈ O ×ˢ Ioo (7 / 6 : ℝ) 10 := ⟨hq.1, by linarith, hq.2.2⟩
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 3) _
        (isLocalDiffeomorphAt_cablePlace hf v q)
        (hS.isLocalDiffeomorphAt_cableChart x₀ (hG q hq'))) ?_
      exact ((hO.prod isOpen_Ioo).eventually_mem hq').mono fun q hq => (e2 q hq).symm
  · wlog hle : q.2 ≤ q'.2 generalizing q q'
    · exact (this q' hq' q hq h.symm (le_of_not_ge hle)).symm
    rcases lt_or_ge q'.2 (3 / 2) with h1 | h1
    · have h2 : q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2) := ⟨hq.1, hq.2.1, hle.trans_lt h1⟩
      have h3 : q' ∈ O ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2) := ⟨hq'.1, hq'.2.1, h1⟩
      rw [e1 q h2, e1 q' h3, Region.point_eq_point_iff (hout q h2) (hout q' h3)] at h
      obtain h | ⟨ψ, hψ, b, u, hu, h, -⟩ := h
      · exact (bentPoint_eq_iff hf (hlt q hq) (hlt q' hq')).1 h
      · exact ((hB q h2).2 ψ hψ b u (mem_closedBall_of_mem_shell hu) h.symm).elim
    have h3 : q' ∈ O ×ˢ Ioo (7 / 6 : ℝ) 10 := ⟨hq'.1, by linarith, hq'.2.2⟩
    rcases lt_or_ge (7 / 6) q.2 with h2 | h2
    · have h4 : q ∈ O ×ˢ Ioo (7 / 6 : ℝ) 10 := ⟨hq.1, h2, hq.2.2⟩
      rw [e2 q h4, e2 q' h3] at h
      exact injective_cablePlace hf v (hS.injOn_cableChart x₀ (hG q h4) (hG q' h3) h)
    exfalso
    have h4 : q ∈ O ×ˢ Ioo (-3 / 8 : ℝ) (3 / 2) := ⟨hq.1, hq.2.1, by linarith⟩
    obtain ⟨b, hb⟩ := hS.exists_eq_cableTurn (hG q' h3)
    have h5 := hS.cableChart_cableTurn x₀ b hb
    rw [Region.cableTurn_cableTurn] at h5
    rw [e1 q h4, e2 q' h3, h5, Region.point_eq_point_iff (hout q h4) (hS.mem_outside b _ hb)] at h
    obtain h | ⟨ψ, hψ, c, u, hu, h, -⟩ := h
    · set r := Region.cableTurn b (cablePlace f v q')
      have h6 := standardFoot_cableRay_apply_zero (σ := 1) (q := r) v (1 / 2) b
      rw [abs_mul, abs_of_pos (spread_pos (cableHeight_pos hb.2.1))] at h6
      have h7 := abs_lt.1 (h6.trans_lt
        ((mul_le_of_le_one_right (abs_nonneg _) (spread_le_one _)).trans_lt hb.1))
      rw [← show bentPoint f v q = standardFoot v (1 / 2) b (cableRay 1 r) from h] at h7
      cases b
      · have h8 := standardFoot_cableRay_apply_two (σ := 1) (q := r) (one_pow 2) v (1 / 2) false
        have h9 : cableHeight (r.1, r.2) < 3 / 5 := (cableHeight_lt_iff (by norm_num)).2 (by
          show 11 / 4 - q'.2 < 3 / 5 + 3 / 4
          linarith)
        rw [← show bentPoint f v q = standardFoot v (1 / 2) false (cableRay 1 r) from h] at h8
        have h10 := bentPoint_zero_lt hf hfv (hlt q hq) (by linarith)
        simp [standardFoot] at h7
        linarith
      · have h8 := (hB0 q hq).2
        simp [standardFoot] at h7
        linarith
    · exact (hB q h4).2 ψ hψ c u (mem_closedBall_of_mem_shell hu) h.symm

end FurtherNotions.KirbySlideOff

end
