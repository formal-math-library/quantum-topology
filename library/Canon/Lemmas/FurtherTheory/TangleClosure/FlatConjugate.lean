/-
Isotopies of the cylinder that fix the boundary, conjugated by a flattening, glue to isotopies of
the solid torus.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FurtherTheory.TangleClosure.FlatHeight
import Canon.Lemmas.Knot.TangleClosure.ArcFamily
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Flattened isotopies of the solid torus

A diffeomorphism `C` of the cylinder `D × I` that fixes the boundary extends to `D × ℝ`, whole
height by whole height, but it is not smooth at the whole heights.  Conjugated by a flattening of
the height it is, and agrees there with the identity to infinite order: near the bottom the height
of `C (z, y)` is `y k (z, y)` with a positive smooth factor `k`, and the double exponential turns
such factors into smooth changes of the height.

## Main definitions

* `FurtherTheory.TangleClosure.IsFixingFamily`: families of diffeomorphisms fixing the boundary.
* `FurtherTheory.TangleClosure.wrap`: the extension to `D × ℝ`.
* `FurtherTheory.TangleClosure.flatConj`: the conjugate by a flattening.

## Main results

* `FurtherTheory.TangleClosure.contDiffAt_flatConj`: the conjugates form a smooth family.
* `FurtherTheory.TangleClosure.flatConj_flatConj`: the conjugate of the inverse is the inverse.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot

/-- A smooth family over `[0, 1]` of diffeomorphisms of the cylinder that fix its boundary. -/
structure IsFixingFamily (A : (ℂ × ℝ) × ℝ → ℂ × ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ A (cylinder ×ˢ Icc (0 : ℝ) 1)
  diffeo : ∀ u ∈ Icc (0 : ℝ) 1, BalancedTangle.IsCylinderDiffeomorphism fun x => A (x, u)
  fix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ cylinder \ openCylinder, A (x, u) = x

/-- A point of the cylinder over the open disc. -/
theorem mk_mem_cylinder {z : ℂ} {y : ℝ} (hz : ‖z‖ < 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (z, y) ∈ cylinder := ⟨mem_closedBall_zero_iff.2 hz.le, hy⟩

/-- The cylinder times the interval of the parameter is convex with unique differentials. -/
theorem convex_cylinder_prod : Convex ℝ (cylinder ×ˢ Icc (0 : ℝ) 1) ∧
    UniqueDiffOn ℝ (cylinder ×ˢ Icc (0 : ℝ) 1) := by
  have hI := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  refine ⟨((convex_closedBall 0 1).prod (convex_Icc 0 1)).prod (convex_Icc 0 1),
    (UniqueDiffOn.prod (uniqueDiffOn_convex (convex_closedBall 0 1) ?_) hI).prod hI⟩
  exact ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩

namespace IsFixingFamily

variable {A : (ℂ × ℝ) × ℝ → ℂ × ℝ} (hA : IsFixingFamily A)
include hA

/-- The members keep the interior of the cylinder. -/
theorem mem_openCylinder {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x : ℂ × ℝ} (hx : x ∈ openCylinder) :
    A (x, u) ∈ openCylinder := by
  obtain ⟨-, hmaps, g, -, -, hinv⟩ := hA.diffeo u hu
  have hxc : x ∈ cylinder := ⟨ball_subset_closedBall hx.1, Ioo_subset_Icc_self hx.2⟩
  by_contra hno
  have hy : A (x, u) ∈ cylinder \ openCylinder := ⟨hmaps hxc, hno⟩
  exact hno (hinv.1.injOn hxc hy.1 (hA.fix u hu _ hy).symm ▸ hx)

/-- The inverse of a member, as a constant family. -/
theorem exists_inverse {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ g : ℂ × ℝ → ℂ × ℝ, IsFixingFamily (fun q => g q.1) ∧
      InvOn g (fun x => A (x, u)) cylinder cylinder := by
  obtain ⟨hs, hmaps, g, hg, hgmaps, hinv⟩ := hA.diffeo u hu
  refine ⟨g, ⟨hg.comp contDiff_fst.contDiffOn fun q hq => hq.1, fun _ _ =>
    ⟨hg, hgmaps, _, hs, hmaps, hinv.symm⟩, fun _ _ x hx => ?_⟩, hinv⟩
  have := hinv.1 hx.1
  simp only [hA.fix u hu x hx] at this
  exact this

/-- **The height after the motion is a smooth multiple of the height before.** -/
theorem exists_factor : ∃ k : (ℂ × ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ k (cylinder ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ z : ℂ, ‖z‖ < 1 → ∀ y ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (A ((z, y), u)).2 = y * k ((z, y), u) := by
  obtain ⟨hKc, hKu⟩ := convex_cylinder_prod
  set K := cylinder ×ˢ Icc (0 : ℝ) 1 with hK
  set D : (ℂ × ℝ) × ℝ → (ℂ × ℝ) × ℝ →L[ℝ] ℂ × ℝ := fderivWithin ℝ A K with hD
  have hDs : ContDiffOn ℝ ∞ D K := hA.contDiffOn.fderivWithin hKu (by simp)
  set ψ : (ℂ × ℝ) × ℝ → ℝ → ℝ := fun q s => (D ((q.1.1, s * q.1.2), q.2) ((0, 1), 0)).2 with hψ
  have hin : ∀ q ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ((q.1.1, s * q.1.2), q.2) ∈ K := fun q hq s hs =>
    ⟨⟨hq.1.1, mul_nonneg hs.1 hq.1.2.1, mul_le_one₀ hs.2 hq.1.2.1 hq.1.2.2⟩, hq.2⟩
  have hψs : ContDiffOn ℝ ∞ (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContDiff ℝ ∞ fun r : ((ℂ × ℝ) × ℝ) × ℝ => ((r.1.1.1, r.2 * r.1.1.2), r.1.2) :=
      (contDiff_fst.fst.fst.prodMk (contDiff_snd.mul contDiff_fst.fst.snd)).prodMk
        contDiff_fst.snd
    have h2 := (hDs.comp h1.contDiffOn fun r (hr : r ∈ K ×ˢ Icc (0 : ℝ) 1) =>
      hin r.1 hr.1 r.2 hr.2).clm_apply (contDiffOn_const (c := (((0 : ℂ), (1 : ℝ)), (0 : ℝ))))
    exact h2.snd
  refine ⟨fun q => ∫ s in (0 : ℝ)..1, ψ q s, contDiffOn_intervalIntegral_of_convex hKc hKu hψs,
    fun z hz y hy u hu => ?_⟩
  have hq : ((z, y), u) ∈ K := ⟨mk_mem_cylinder hz hy, hu⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (A ((z, s * y), u)).2)
      (y * ψ ((z, y), u) s) (Icc 0 1) s := fun s hs => by
    have h1 : HasDerivWithinAt (fun s : ℝ => (((z, s * y), u) : (ℂ × ℝ) × ℝ)) ((0, y), 0)
        (Icc 0 1) s := by
      have h := (((hasDerivAt_const s z).prodMk ((hasDerivAt_id s).mul_const y)).prodMk
        (hasDerivAt_const s u)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      simpa using h
    have h2 := ((hA.contDiffOn.differentiableOn (by simp) _ (hin _ hq s hs)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt s h1 fun r hr => hin _ hq r hr)
    have h3 := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h2
    refine h3.congr_deriv ?_
    have : (((0 : ℂ), y), (0 : ℝ)) = y • (((0 : ℂ), (1 : ℝ)), (0 : ℝ)) := by simp
    rw [this, map_smul, map_smul]
    rfl
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (zero_le_one' ℝ)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hψs.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hq, hs⟩)))
  rw [intervalIntegral.integral_const_mul, one_mul, zero_mul, hA.fix u hu (z, 0)
    ⟨mk_mem_cylinder hz (left_mem_Icc.2 zero_le_one), fun h => lt_irrefl _ h.2.1⟩, sub_zero] at hint
  exact hint.symm

/-- **The factor is positive at the bottom.** -/
theorem factor_pos {k : (ℂ × ℝ) × ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (cylinder ×ˢ Icc (0 : ℝ) 1))
    (hkA : ∀ z : ℂ, ‖z‖ < 1 → ∀ y ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (A ((z, y), u)).2 = y * k ((z, y), u)) {z : ℂ} (hz : ‖z‖ < 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 < k ((z, 0), u) := by
  obtain ⟨g, hg, hinv⟩ := hA.exists_inverse hu
  obtain ⟨k', hk', hkg⟩ := hg.exists_factor
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : ∀ y ∈ Icc (0 : ℝ) 1, (z, y) ∈ cylinder := fun y hy => mk_mem_cylinder hz hy
  have hbot : A ((z, 0), u) = (z, 0) := hA.fix u hu _ ⟨hmem 0 h0, fun h => lt_irrefl _ h.2.1⟩
  have hc : ContinuousOn (fun y => k ((z, y), u)) (Icc (0 : ℝ) 1) :=
    hk.continuousOn.comp (by fun_prop) fun y hy => ⟨hmem y hy, hu⟩
  have hcA : ContinuousOn (fun y => A ((z, y), u)) (Icc (0 : ℝ) 1) :=
    hA.contDiffOn.continuousOn.comp (by fun_prop) fun y hy => ⟨hmem y hy, hu⟩
  have hc' : ContinuousOn (fun y => k' (A ((z, y), u), 0)) (Icc (0 : ℝ) 1) :=
    hk'.continuousOn.comp (hcA.prodMk continuousOn_const) fun y hy =>
      ⟨(hA.diffeo u hu).2.1 (hmem y hy), h0⟩
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hnn : 0 ≤ k ((z, 0), u) := by
    refine ge_of_tendsto ((hc 0 h0).tendsto.mono_left hmono) ?_
    filter_upwards [hev] with y hy
    have h1 := hkA z hz y (Ioo_subset_Icc_self hy) u hu
    have h2 := (hA.mem_openCylinder hu (x := (z, y)) ⟨mem_ball_zero_iff.2 hz, hy⟩).2.1
    rw [h1] at h2
    exact (pos_of_mul_pos_right h2 hy.1.le).le
  have hprod : k ((z, 0), u) * k' (A ((z, 0), u), 0) = 1 := by
    refine tendsto_nhds_unique (((hc 0 h0).mul (hc' 0 h0)).tendsto.mono_left hmono)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with y hy
    have h1 := hkA z hz y (Ioo_subset_Icc_self hy) u hu
    have h2 := hA.mem_openCylinder hu (x := (z, y)) ⟨mem_ball_zero_iff.2 hz, hy⟩
    have h3 := hkg (A ((z, y), u)).1 (mem_ball_zero_iff.1 h2.1) (A ((z, y), u)).2
      (Ioo_subset_Icc_self h2.2) 0 h0
    have h4 : g (A ((z, y), u)) = (z, y) := hinv.1 (hmem y (Ioo_subset_Icc_self hy))
    simp only [Prod.mk.eta] at h3
    rw [h4, h1] at h3
    simp only at h3
    refine mul_left_cancel₀ hy.1.ne' ?_
    rw [mul_one]
    exact h3.trans (mul_assoc _ _ _)
  refine hnn.lt_of_ne fun h => ?_
  rw [← h, zero_mul] at hprod
  exact zero_ne_one hprod

/-- The family seen from the top is again such a family. -/
theorem turn : IsFixingFamily fun q =>
    ((A ((q.1.1, 1 - q.1.2), q.2)).1, 1 - (A ((q.1.1, 1 - q.1.2), q.2)).2) := by
  set f : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, 1 - p.2) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hff : ∀ p, f (f p) = p := fun p => Prod.ext rfl (sub_sub_cancel 1 p.2)
  have hfc : MapsTo f cylinder cylinder := fun p hp =>
    ⟨hp.1, by simp [hf, hp.2.2], by simp [hf, hp.2.1]⟩
  have hfo : MapsTo f openCylinder openCylinder := fun p hp =>
    ⟨hp.1, by simp [hf, hp.2.2], by simp [hf, hp.2.1]⟩
  refine ⟨hfs.comp_contDiffOn (hA.contDiffOn.comp
    ((hfs.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun q hq => ⟨hfc hq.1, hq.2⟩),
    fun u hu => ?_, fun u hu x hx => ?_⟩
  · obtain ⟨hs, hmaps, g, hg, hgmaps, hinv⟩ := hA.diffeo u hu
    refine ⟨hfs.comp_contDiffOn (hs.comp hfs.contDiffOn hfc), fun x hx => hfc (hmaps (hfc hx)),
      fun x => f (g (f x)), hfs.comp_contDiffOn (hg.comp hfs.contDiffOn hfc),
      fun x hx => hfc (hgmaps (hfc hx)), fun x hx => ?_, fun x hx => ?_⟩
    · show f (g (f (f (A (f x, u))))) = x
      rw [hff]
      exact (congrArg f (hinv.1 (hfc hx))).trans (hff x)
    · show f (A (f (f (g (f x))), u)) = x
      rw [hff]
      exact (congrArg f (hinv.2 (hfc hx))).trans (hff x)
  · have := hA.fix u hu (f x) ⟨hfc hx.1, fun h => hx.2 (hff x ▸ hfo h)⟩
    show f (A (f x, u)) = x
    rw [this, hff]

end IsFixingFamily

/-- The extension of a map of the cylinder to `D × ℝ`, whole height by whole height. -/
def wrap (C : ℂ × ℝ → ℂ × ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  ((C (p.1, Int.fract p.2)).1, (C (p.1, Int.fract p.2)).2 + ⌊p.2⌋)

/-- The extension conjugated by the change `θ` of the height with the inverse `η`. -/
def flatConj (θ η : ℝ → ℝ) (C : ℂ × ℝ → ℂ × ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  ((wrap C (p.1, θ p.2)).1, η (wrap C (p.1, θ p.2)).2)

section Wrap

variable {A : (ℂ × ℝ) × ℝ → ℂ × ℝ} (hA : IsFixingFamily A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
include hA hu

/-- The extension keeps the open disc and the whole parts of the heights, and is the identity at
the whole heights. -/
theorem wrap_spec {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) : ‖(wrap (fun x => A (x, u)) p).1‖ < 1 ∧
    ⌊(wrap (fun x => A (x, u)) p).2⌋ = ⌊p.2⌋ ∧
    (wrap (fun x => A (x, u)) p).2 - ⌊p.2⌋ = (A ((p.1, Int.fract p.2), u)).2 ∧
    (Int.fract p.2 = 0 → wrap (fun x => A (x, u)) p = p) := by
  rcases (Int.fract_nonneg p.2).eq_or_lt with h | h
  · have h0 : A ((p.1, Int.fract p.2), u) = (p.1, 0) := by
      rw [← h]
      exact hA.fix u hu _ ⟨mk_mem_cylinder hp (left_mem_Icc.2 zero_le_one),
        fun h => lt_irrefl _ h.2.1⟩
    have hw : wrap (fun x => A (x, u)) p = p := by
      refine Prod.ext ?_ ?_
      · simp only [wrap, h0]
      · simp only [wrap, h0]
        linarith [Int.fract_add_floor p.2]
    exact ⟨by rwa [hw], by rw [hw], by rw [hw, h0, Int.self_sub_floor, ← h], fun _ => hw⟩
  · have ho := hA.mem_openCylinder hu (x := (p.1, Int.fract p.2))
      ⟨mem_ball_zero_iff.2 hp, h, Int.fract_lt_one _⟩
    refine ⟨mem_ball_zero_iff.1 ho.1, ?_, by simp [wrap], fun h' => absurd h' h.ne'⟩
    rw [wrap, Int.floor_add_intCast, Int.floor_eq_zero_iff.2 (Ioo_subset_Ico_self ho.2), zero_add]

/-- The extension of the inverse is the inverse of the extension. -/
theorem wrap_wrap {g : ℂ × ℝ → ℂ × ℝ} (hg : LeftInvOn g (fun x => A (x, u)) cylinder)
    {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) : wrap g (wrap (fun x => A (x, u)) p) = p := by
  obtain ⟨-, hfl, hsub, -⟩ := wrap_spec hA hu hp
  set q := wrap (fun x => A (x, u)) p with hq
  have h1 : (q.1, Int.fract q.2) = A ((p.1, Int.fract p.2), u) := by
    refine Prod.ext rfl ?_
    rw [← hsub, Int.fract, hfl]
  have h2 := hg (mk_mem_cylinder hp ⟨Int.fract_nonneg p.2, (Int.fract_lt_one p.2).le⟩)
  rw [wrap, h1, hfl]
  simp only at h2
  rw [h2]
  exact Prod.ext rfl (Int.fract_add_floor p.2)

end Wrap

section Smooth

variable {A : (ℂ × ℝ) × ℝ → ℂ × ℝ} {δ : ℝ} {θ η : ℝ → ℝ}

/-- The conjugate respects the whole translations of the height. -/
theorem flatConj_add_int (hθ : IsFlattening δ θ) (hη : ∀ y, η (θ y) = y) (hη' : ∀ y, θ (η y) = y)
    (C : ℂ × ℝ → ℂ × ℝ) (p : ℂ × ℝ) (k : ℤ) :
    flatConj θ η C (p.1, p.2 + k) = ((flatConj θ η C p).1, (flatConj θ η C p).2 + k) := by
  have hk : ∀ y, η (y + k) = η y + k := fun y => by rw [← hη (η y + k), hθ.add_int, hη']
  simp only [flatConj, wrap, hθ.add_int, Int.fract_add_intCast, Int.floor_add_intCast,
    Int.cast_add, ← add_assoc, hk]

/-- Seen from the top the conjugate is the conjugate of the family seen from the top. -/
theorem flatConj_turn (hθ : IsFlattening δ θ) (hη : ∀ y, η (θ y) = y) (hη' : ∀ y, θ (η y) = y)
    (C : ℂ × ℝ → ℂ × ℝ) {p : ℂ × ℝ} (h0 : p.2 < 0) (h1 : -1 < p.2) : flatConj θ η C p =
      ((flatConj θ η (fun q => ((C (q.1, 1 - q.2)).1, 1 - (C (q.1, 1 - q.2)).2)) (p.1, -p.2)).1,
        -(flatConj θ η (fun q => ((C (q.1, 1 - q.2)).1, 1 - (C (q.1, 1 - q.2)).2))
          (p.1, -p.2)).2) := by
  have hneg : ∀ y, η (-y) = -η y := fun y => by rw [← hη (-η y), hθ.neg, hη']
  have ha := hθ.strictMono h0
  have hb := hθ.strictMono h1
  have h0' := hθ.apply_int 0
  have h1' := hθ.apply_int (-1)
  push_cast at h0' h1'
  rw [h0'] at ha
  rw [h1'] at hb
  have hf : ⌊θ p.2⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hf' : ⌊-θ p.2⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  simp only [flatConj, wrap, hθ.neg, Int.fract, hf, hf', Int.cast_zero, sub_zero, add_zero,
    Int.cast_neg, Int.cast_one, sub_neg_eq_add, ← hneg, neg_sub]
  rw [add_comm (θ p.2) 1]
  rfl

/-- The double exponential stays below one. -/
theorem flatExp_mem (x : ℝ) : flatExp x ∈ Ico (0 : ℝ) 1 := by
  rcases le_or_gt x 0 with h | h
  · simp [flatExp_of_nonpos h]
  refine ⟨(flatExp_pos h).le, ?_⟩
  have hG := expNegInvGlue.pos_of_pos h
  rw [flatExp, expNegInvGlue_of_pos hG, Real.exp_lt_one_iff]
  linarith [inv_pos.2 hG]

/-- **The bottom side of the conjugate continues smoothly by the identity.** -/
theorem exists_side (hA : IsFixingFamily A) (hθ : IsFlattening δ θ) (hη : ∀ y, η (θ y) = y)
    (v₀ : ℝ) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ∃ W : ℝ × ℂ × ℝ → ℂ × ℝ, ContDiffAt ℝ ∞ W (v₀, z₀, 0) ∧
      ∀ᶠ x in 𝓝 ((v₀, z₀, 0) : ℝ × ℂ × ℝ), (x.2.2 ≤ 0 → W x = x.2) ∧
        (0 ≤ x.2.2 → W x = flatConj θ η (fun p => A (p, Real.smoothTransition x.1)) x.2) := by
  obtain ⟨k, hk, hkA⟩ := hA.exists_factor
  obtain ⟨ε, hε, hεθ⟩ := hθ.eq_flat
  have hτ : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  set x₀ : ℝ × ℂ × ℝ := (v₀, z₀, 0) with hx₀
  set j : ℝ × ℂ × ℝ → (ℂ × ℝ) × ℝ := fun x =>
    ((x.2.1, flatExp x.2.2), Real.smoothTransition x.1) with hj
  have hjs : ContDiff ℝ ∞ j := (contDiff_snd.fst.prodMk
    (contDiff_flatExp.comp contDiff_snd.snd)).prodMk
      (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hopen : {x : ℝ × ℂ × ℝ | ‖x.2.1‖ < 1} ∈ 𝓝 x₀ :=
    (isOpen_lt continuous_snd.fst.norm continuous_const).mem_nhds hz₀
  have hjK : ∀ x : ℝ × ℂ × ℝ, ‖x.2.1‖ < 1 → j x ∈ cylinder ×ˢ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨mk_mem_cylinder hx (Ico_subset_Icc_self (flatExp_mem _)), hτ _⟩
  have hAj : ContDiffAt ℝ ∞ (fun x => A (j x)) x₀ :=
    ((hA.contDiffOn _ (hjK x₀ hz₀)).comp x₀ hjs.contDiffAt.contDiffWithinAt hjK).contDiffAt hopen
  have hkj : ContDiffAt ℝ ∞ (fun x => k (j x)) x₀ :=
    ((hk _ (hjK x₀ hz₀)).comp x₀ hjs.contDiffAt.contDiffWithinAt hjK).contDiffAt hopen
  have hk0 : 0 < k (j x₀) := by
    simpa only [hj, hx₀, flatExp_of_nonpos le_rfl] using hA.factor_pos hk hkA hz₀ (hτ v₀)
  have hy : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => x.2.2 := contDiff_snd.snd
  have hG : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => expNegInvGlue x.2.2 := expNegInvGlue.contDiff.comp hy
  have hin : ContDiffAt ℝ ∞ (fun x => 1 - expNegInvGlue x.2.2 * Real.log (k (j x))) x₀ :=
    contDiffAt_const.sub (hG.contDiffAt.mul (hkj.log hk0.ne'))
  have hin0 : 1 - expNegInvGlue x₀.2.2 * Real.log (k (j x₀)) = 1 := by
    simp [hx₀, expNegInvGlue.zero]
  have hout : ContDiffAt ℝ ∞ (fun x =>
      1 + x.2.2 * Real.log (1 - expNegInvGlue x.2.2 * Real.log (k (j x)))) x₀ :=
    contDiffAt_const.add (hy.contDiffAt.mul (hin.log (by rw [hin0]; exact one_ne_zero)))
  have hout0 : 1 + x₀.2.2 * Real.log (1 - expNegInvGlue x₀.2.2 * Real.log (k (j x₀))) = 1 := by
    simp [hx₀]
  have hS : ContDiffAt ℝ ∞ (fun x => flatScale (k (j x)) x.2.2) x₀ :=
    hy.contDiffAt.div hout (by rw [hout0]; exact one_ne_zero)
  refine ⟨fun x => ((A (j x)).1, flatScale (k (j x)) x.2.2), hAj.fst.prodMk hS, ?_⟩
  filter_upwards [hopen, hkj.continuousAt.eventually (lt_mem_nhds hk0),
    hin.continuousAt.eventually (lt_mem_nhds (zero_lt_one.trans_eq hin0.symm)),
    hout.continuousAt.eventually (lt_mem_nhds (zero_lt_one.trans_eq hout0.symm)),
    hS.continuousAt.eventually (gt_mem_nhds ((flatScale_of_nonpos le_rfl).trans_lt hε)),
    hy.continuous.continuousAt.eventually (gt_mem_nhds (show x₀.2.2 < ε from hε))]
    with x hx1 hx2 hx3 hx4 hx5 hx6
  have hfix : A ((x.2.1, 0), Real.smoothTransition x.1) = (x.2.1, 0) :=
    hA.fix _ (hτ _) _ ⟨mk_mem_cylinder hx1 (left_mem_Icc.2 zero_le_one), fun h => lt_irrefl _ h.2.1⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [flatScale_of_nonpos h]
    simp only [hj, flatExp_of_nonpos h, hfix]
  · have hθx : θ x.2.2 = flatExp x.2.2 := hεθ _ ⟨h, hx6.le⟩
    have hfl : ⌊flatExp x.2.2⌋ = 0 := Int.floor_eq_zero_iff.2 (flatExp_mem _)
    have hfr : Int.fract (flatExp x.2.2) = flatExp x.2.2 := Int.fract_eq_self.2 (flatExp_mem _)
    have hhe := hkA x.2.1 hx1 _ (Ico_subset_Icc_self (flatExp_mem x.2.2)) _ (hτ x.1)
    simp only [flatConj, wrap, hθx, hfl, hfr, Int.cast_zero, add_zero]
    refine Prod.ext rfl ?_
    show flatScale (k (j x)) x.2.2 = η _
    rw [hhe]
    rcases h.eq_or_lt with h0 | h0
    · rw [← h0, flatScale_of_nonpos le_rfl, flatExp_of_nonpos le_rfl, zero_mul]
      have := hη 0
      have h00 := hθ.apply_int 0
      rw [Int.cast_zero] at h00
      rw [h00] at this
      exact this.symm
    · have hpos : 0 < flatScale (k (j x)) x.2.2 := div_pos h0 hx4
      rw [mul_comm, ← flatExp_flatScale hx2 h0 hx3 hx4, ← hεθ _ ⟨hpos.le, hx5.le⟩, hη]

/-- **The conjugates of a family by a flattening form a smooth family of maps of the open solid
torus.** -/
theorem contDiffAt_flatConj (hA : IsFixingFamily A) (hθ : IsFlattening δ θ)
    (hη : ∀ y, η (θ y) = y) (hη' : ∀ y, θ (η y) = y)
    (hηs : ∀ y : ℝ, (∀ k : ℤ, y ≠ k) → ContDiffAt ℝ ∞ η y) {x : ℝ × ℂ × ℝ} (hx : ‖x.2.1‖ < 1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ =>
      flatConj θ η (fun p => A (p, Real.smoothTransition x.1)) x.2) x := by
  obtain ⟨v₀, z₀, y₀⟩ := x
  have hτ : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  by_cases hint : ∃ k : ℤ, y₀ = k
  · obtain ⟨k, rfl⟩ := hint
    obtain ⟨W, hW, hWev⟩ := exists_side hA hθ hη v₀ hx
    obtain ⟨V, hV, hVev⟩ := exists_side hA.turn hθ hη v₀ hx
    set r : ℝ × ℂ × ℝ → ℝ × ℂ × ℝ := fun x => (x.1, x.2.1, -x.2.2) with hr
    have hrs : ContDiff ℝ ∞ r := contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.neg)
    have hr0 : r (v₀, z₀, 0) = (v₀, z₀, 0) := by simp [hr]
    have hVr : ContDiffAt ℝ ∞ (fun x => V (r x)) (v₀, z₀, 0) :=
      ContDiffAt.comp _ (by rw [hr0]; exact hV) hrs.contDiffAt
    set Φ : ℝ × ℂ × ℝ → ℂ × ℝ := fun x => W x + ((V (r x)).1, -(V (r x)).2) - x.2 with hΦ
    have hΦs : ContDiffAt ℝ ∞ Φ (v₀, z₀, 0) :=
      (hW.add (hVr.fst.prodMk hVr.snd.neg)).sub contDiff_snd.contDiffAt
    have hev : ∀ᶠ x in 𝓝 ((v₀, z₀, 0) : ℝ × ℂ × ℝ),
        flatConj θ η (fun p => A (p, Real.smoothTransition x.1)) x.2 = Φ x := by
      have hrc : Tendsto r (𝓝 (v₀, z₀, 0)) (𝓝 (v₀, z₀, 0)) := by
        have := hrs.continuous.tendsto (v₀, z₀, 0)
        rwa [hr0] at this
      filter_upwards [hWev, hrc.eventually hVev,
        (continuous_snd.snd.tendsto ((v₀, z₀, 0) : ℝ × ℂ × ℝ)).eventually
          (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with x hx1 hx2 hx3
      rcases le_or_gt 0 x.2.2 with h | h
      · have h2 : V (r x) = (x.2.1, -x.2.2) := hx2.1 (neg_nonpos.2 h)
        simp only [hΦ, hx1.2 h, h2, neg_neg, add_sub_cancel_right]
      · have h2 := hx2.2 (neg_nonneg.2 h.le)
        rw [flatConj_turn hθ hη hη' _ h hx3, hΦ]
        simp only [hx1.1 h.le, h2, add_sub_cancel_left]
        rfl
    have hshift : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => (x.1, x.2.1, x.2.2 - k) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.sub contDiff_const))
    have hs0 : ((v₀, z₀, (k : ℝ) - k) : ℝ × ℂ × ℝ) = (v₀, z₀, 0) := by simp
    have hc : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ => Φ (x.1, x.2.1, x.2.2 - k)) (v₀, z₀, (k : ℝ)) :=
      ContDiffAt.comp (v₀, z₀, (k : ℝ)) (by simpa only [hs0] using hΦs) hshift.contDiffAt
    refine (hc.fst.prodMk (hc.snd.add contDiffAt_const)).congr_of_eventuallyEq
      (f := fun x => ((Φ (x.1, x.2.1, x.2.2 - k)).1, (Φ (x.1, x.2.1, x.2.2 - k)).2 + (k : ℝ))) ?_
    have ht := hshift.continuous.tendsto (v₀, z₀, (k : ℝ))
    simp only [hs0] at ht
    filter_upwards [ht.eventually hev] with x hx1
    rw [← hx1, ← flatConj_add_int hθ hη hη', sub_add_cancel]
  · rw [not_exists] at hint
    have hθint : ∀ k : ℤ, θ y₀ ≠ k := fun k hk =>
      hint k (hθ.strictMono.injective (hk.trans (hθ.apply_int k).symm))
    set N := ⌊θ y₀⌋ with hN
    have hN1 : (N : ℝ) < θ y₀ := (Int.floor_le _).lt_of_ne (hθint N).symm
    have hN2 : θ y₀ < N + 1 := Int.lt_floor_add_one _
    set j : ℝ × ℂ × ℝ → (ℂ × ℝ) × ℝ := fun x =>
      ((x.2.1, θ x.2.2 - N), Real.smoothTransition x.1) with hj
    have hθy : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => θ x.2.2 := hθ.contDiff.comp contDiff_snd.snd
    have hjs : ContDiff ℝ ∞ j := (contDiff_snd.fst.prodMk (hθy.sub contDiff_const)).prodMk
      (Real.smoothTransition.contDiff.comp contDiff_fst)
    have hopen : {x : ℝ × ℂ × ℝ | ‖x.2.1‖ < 1 ∧ θ x.2.2 ∈ Ioo (N : ℝ) (N + 1)} ∈
        𝓝 ((v₀, z₀, y₀) : ℝ × ℂ × ℝ) :=
      ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
        (isOpen_Ioo.preimage hθy.continuous)).mem_nhds ⟨hx, hN1, hN2⟩
    have hjo : ∀ x : ℝ × ℂ × ℝ, ‖x.2.1‖ < 1 ∧ θ x.2.2 ∈ Ioo (N : ℝ) (N + 1) →
        (x.2.1, θ x.2.2 - N) ∈ openCylinder := fun x hx =>
      ⟨mem_ball_zero_iff.2 hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hjK : ∀ x : ℝ × ℂ × ℝ, ‖x.2.1‖ < 1 ∧ θ x.2.2 ∈ Ioo (N : ℝ) (N + 1) →
        j x ∈ cylinder ×ˢ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨mk_mem_cylinder hx.1 (Ioo_subset_Icc_self (hjo x hx).2), hτ _⟩
    have hAj : ContDiffAt ℝ ∞ (fun x => A (j x)) (v₀, z₀, y₀) :=
      ((hA.contDiffOn _ (hjK (v₀, z₀, y₀) ⟨hx, hN1, hN2⟩)).comp _
        hjs.contDiffAt.contDiffWithinAt hjK).contDiffAt hopen
    have hAo := hA.mem_openCylinder (hτ v₀) (hjo (v₀, z₀, y₀) ⟨hx, hN1, hN2⟩)
    have hηA : ContDiffAt ℝ ∞ η ((A (j (v₀, z₀, y₀))).2 + N) := hηs _ fun k hk => by
      have h1 : ((k - N : ℤ) : ℝ) = (A (j (v₀, z₀, y₀))).2 := by push_cast; linarith
      have h2 := hAo.2.1
      have h3 := hAo.2.2
      change 0 < (A (j (v₀, z₀, y₀))).2 at h2
      change (A (j (v₀, z₀, y₀))).2 < 1 at h3
      rw [← h1] at h2 h3
      have a : 0 < k - N := by exact_mod_cast h2
      have b : k - N < 1 := by exact_mod_cast h3
      omega
    have hsm : ContDiffAt ℝ ∞ (fun x => ((A (j x)).1, η ((A (j x)).2 + N))) (v₀, z₀, y₀) :=
      hAj.fst.prodMk (ContDiffAt.comp _ hηA (hAj.snd.add contDiffAt_const))
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with x hx1
    have hfl : ⌊θ x.2.2⌋ = N := Int.floor_eq_iff.2 ⟨hx1.2.1.le, hx1.2.2⟩
    simp only [flatConj, wrap, Int.fract, hfl, hj]

/-- **The conjugate of the inverse is the inverse of the conjugate.** -/
theorem flatConj_flatConj (hA : IsFixingFamily A) (hη : ∀ y, η (θ y) = y)
    (hη' : ∀ y, θ (η y) = y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {g : ℂ × ℝ → ℂ × ℝ}
    (hg : LeftInvOn g (fun x => A (x, u)) cylinder) {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) :
    flatConj θ η g (flatConj θ η (fun x => A (x, u)) p) = p := by
  have h := wrap_wrap hA hu hg (p := (p.1, θ p.2)) hp
  simp only [flatConj, hη', Prod.mk.eta, h, hη]

end Smooth

end TangleClosure

end FurtherTheory

end
