/-
Motions of the points of the strands in the discs.
-/
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyPiece
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Motions of the points of the strands

Paths of the points of the strands in the unit disc, with nonzero complex numbers along them,
extend to supported families of the disc, one for each component and all in the same time, which
near the points are the affine maps so given.

## Main definitions

* `Lasagna.bumpShift`: affine displacements cut off around finitely many points.

## Main results

* `Lasagna.exists_strandMotion`: the families.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

section Bump

variable {A : Type*} [Fintype A]

/-- The displacements `(v a).1 + (v a).2 * (x - p a)`, each cut off by `B` around its point. -/
def bumpShift (B : ContDiffBump (0 : ℂ)) (p : A → ℂ) (v : A → ℂ × ℂ) (x : ℂ) : ℂ :=
  ∑ a, B (x - p a) • ((v a).1 + (v a).2 * (x - p a))

variable {B : ContDiffBump (0 : ℂ)} {p : A → ℂ}

/-- The cut-off displacements are smooth in the parameters and the point. -/
theorem contDiff_bumpShift : ContDiff ℝ ∞ (uncurry (bumpShift B p)) := by
  refine ContDiff.sum fun a _ => ?_
  have hd : ContDiff ℝ ∞ fun q : (A → ℂ × ℂ) × ℂ => q.2 - p a := contDiff_snd.sub contDiff_const
  have hv : ContDiff ℝ ∞ fun q : (A → ℂ × ℂ) × ℂ => q.1 a :=
    (contDiff_apply ℝ (ℂ × ℂ) a).comp contDiff_fst
  exact (B.contDiff.comp hd).smul (hv.fst.add (hv.snd.mul hd))

/-- The parameters `0` displace nothing. -/
theorem bumpShift_zero (x : ℂ) : bumpShift B p 0 x = 0 := by simp [bumpShift]

/-- Nothing is displaced away from the points. -/
theorem bumpShift_eq_zero (v : A → ℂ × ℂ) {x : ℂ} (hx : x ∉ ⋃ a, closedBall (p a) B.rOut) :
    bumpShift B p v x = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [B.zero_of_le_dist, zero_smul]
  rw [dist_zero_right, ← dist_eq_norm]
  exact (not_le.1 fun h => hx (mem_iUnion.2 ⟨a, h⟩)).le

/-- Close to one of separated points only its displacement is seen. -/
theorem bumpShift_apply {a : A} (hsep : ∀ b ≠ a, B.rOut + B.rIn ≤ dist (p a) (p b))
    (v : A → ℂ × ℂ) {x : ℂ} (hx : x ∈ ball (p a) B.rIn) :
    bumpShift B p v x = (v a).1 + (v a).2 * (x - p a) := by
  classical
  unfold bumpShift
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb => ?_,
    B.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (mem_ball_iff_norm.1 hx).le), one_smul]
  rw [B.zero_of_le_dist, zero_smul]
  rw [dist_zero_right, ← dist_eq_norm]
  linarith [hsep b hb, dist_triangle (p a) x (p b), dist_comm x (p a), mem_ball.1 hx]

end Bump

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The centres of disjoint copies of the disc, one for each component. -/
private def copyCentre (i : Fin m) : ℂ := ((3 * (i : ℕ) : ℝ) : ℂ)

/-- The copies are disjoint. -/
private theorem copyCentre_inj {i j : Fin m} {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (h : x + copyCentre i = y + copyCentre j) : i = j ∧ x = y := by
  have hij : i = j := by
    have e := congrArg Complex.re h
    simp only [copyCentre, Complex.add_re, Complex.ofReal_re] at e
    have h1 := (Complex.abs_re_le_norm x).trans_lt hx
    have h2 := (Complex.abs_re_le_norm y).trans_lt hy
    rw [abs_lt] at h1 h2
    have l1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith
    have l2 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by linarith
    exact Fin.ext (le_antisymm (Nat.lt_add_one_iff.1 (by exact_mod_cast l1))
      (Nat.lt_add_one_iff.1 (by exact_mod_cast l2)))
  subst hij
  exact ⟨rfl, add_right_cancel h⟩

/-- A family of the copies of the disc gives one of each disc. -/
private theorem exists_copy {Ω : ℝ → ℂ → ℂ}
    (hΩ : Manifold.IsSupportedFamily (⋃ i : Fin m, ball (copyCentre i) 1) Ω) (i : Fin m) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) Θ ∧
      ∀ t, ∀ x ∈ ball (0 : ℂ) 1, Θ t x = Ω t (x + copyCentre i) - copyCentre i := by
  have hd : MapsTo (fun x => x + copyCentre i) (ball (0 : ℂ) 1) (ball (copyCentre i) 1) :=
    fun x hx => by simpa [mem_ball_iff_norm] using hx
  let U' : Set ℂ := ⋃ j ∈ {j | j ≠ i}, ball (copyCentre j) 1
  obtain ⟨Ξ, hΞ, hΞΩ⟩ := (hΩ.mono (O' := ball (copyCentre i) 1 ∪ U') (iUnion_subset fun j => by
    rcases eq_or_ne j i with rfl | hj
    · exact subset_union_left
    · exact fun x hx => Or.inr (mem_biUnion hj hx))).exists_piece isOpen_ball
    (isOpen_biUnion fun _ _ => isOpen_ball) (disjoint_left.2 fun x hx hx' => by
      simp only [U', mem_iUnion] at hx'
      obtain ⟨j, hj, hxj⟩ := hx'
      exact hj (copyCentre_inj (mem_ball_iff_norm.1 hxj) (mem_ball_iff_norm.1 hx) (by ring)).1)
  have hder : ∀ x : ℂ, HasFDerivAt (fun y => y - copyCentre i) (ContinuousLinearMap.id ℝ ℂ) x :=
    fun x => (hasFDerivAt_id x).sub_const _
  obtain ⟨Θ, hΘ, hΘΞ⟩ := hΞ.exists_conj (φ := fun y => y - copyCentre i) isOpen_ball
    (contDiff_id.sub contDiff_const).contDiffOn (fun _ _ _ _ h => sub_left_inj.1 h)
    fun x _ => by rw [(hder x).fderiv]; exact bijective_id
  refine ⟨Θ, hΘ.mono ?_, fun t x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hx)
  · rw [← hΞΩ t (hd hx)]
    simpa using hΘΞ t _ (hd hx)

/-- A map which near a point is affine with a nonzero complex factor has bijective differential
there. -/
private theorem bijective_fderiv_affine {f : ℂ → ℂ} {x c μ : ℂ} {U : Set ℂ} (hμ : μ ≠ 0)
    (hU : U ∈ 𝓝 x) (hf : ∀ y ∈ U, f y = c + μ * (y - x)) : Bijective (fderiv ℝ f x) := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x).const_mul μ).const_add c).congr_of_eventuallyEq
    (Filter.eventually_of_mem hU hf : f =ᶠ[𝓝 x] fun y => c + μ * (y - x))
  rw [h.fderiv]
  exact mulLeft_bijective₀ μ hμ

/-- **Motions of the points of the strands.**  The points move along `z` and the discs around
them turn and stretch by `μ`, in the time `τ` which is the same for all components. -/
theorem exists_strandMotion {z μ : ℝ → Strand k → ℂ} (hz : ∀ a, ContDiff ℝ ∞ fun s => z s a)
    (hμ : ∀ a, ContDiff ℝ ∞ fun s => μ s a) (hμ0 : ∀ s a, μ s a ≠ 0)
    (hlt : ∀ s a, ‖z s a‖ < 1) (hinj : ∀ s a b, a.1 = b.1 → z s a = z s b → a = b)
    (h0 : ∀ a : Strand k, z 0 a = a.point ∧ μ 0 a = 1) :
    ∃ (B : ContDiffBump (0 : ℂ)) (Θ : Fin m → ℝ → ℂ → ℂ) (τ : ℝ → ℝ),
      (∀ a : Strand k, B.rOut < 1 - ‖a.point‖) ∧
      (∀ a b : Strand k, a.1 = b.1 → a ≠ b → B.rOut + B.rIn ≤ dist a.point b.point) ∧
      (∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Θ i)) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ a : Strand k, ∀ᶠ y in 𝓝 a.point, ∀ t,
        Θ a.1 t y = z (τ t) a + μ (τ t) a * (y - a.point) := by
  classical
  set q : Strand k → ℂ := fun a => a.point + copyCentre a.1 with hq
  have hqinj : Injective q := fun a b e => by
    obtain ⟨hi, hp⟩ := copyCentre_inj a.norm_point_lt b.norm_point_lt e
    exact Strand.point_injective hi hp
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ : ∃ r, ((∀ a : Strand k, 2 * r < 1 - ‖a.point‖) ∧
      ∀ a b : Strand k, a ≠ b → 3 * r < dist (q a) (q b)) ∧ 0 < r := by
    have key : ∀ᶠ r in 𝓝 (0 : ℝ), (∀ a : Strand k, 2 * r < 1 - ‖a.point‖) ∧
        ∀ a b : Strand k, a ≠ b → 3 * r < dist (q a) (q b) := by
      refine Eventually.and ?_ ?_
      · refine eventually_all.2 fun a => ?_
        filter_upwards [eventually_lt_nhds (half_pos (sub_pos.2 a.norm_point_lt))] with r h
        linarith
      · refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
        by_cases hab : a = b
        · exact Eventually.of_forall fun r h => absurd hab h
        · filter_upwards [eventually_lt_nhds
            (div_pos (dist_pos.2 (hqinj.ne hab)) (show (0 : ℝ) < 3 by norm_num))] with r h _
          linarith
    exact ((key.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  let B : ContDiffBump (0 : ℂ) := ⟨r, 2 * r, hr, by linarith⟩
  have hsep : ∀ a b, b ≠ a → B.rOut + B.rIn ≤ dist (q a) (q b) := fun a b hb =>
    show 2 * r + r ≤ _ by linarith [hr2 a b hb.symm]
  let f : ℝ → ℂ → ℂ := fun s y => y + bumpShift B q (fun a => (z s a - a.point, μ s a - 1)) y
  have hfa : ∀ s a, ∀ y ∈ ball (q a) r,
      f s y = z s a + copyCentre a.1 + μ s a * (y - q a) := fun s a y hy => by
    simp only [f]
    rw [bumpShift_apply (a := a) (hsep a) _ hy]
    simp only [hq]
    ring
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℂ => fun a : Strand k =>
      (z p.1 a - a.point, μ p.1 a - 1) := by
    refine contDiff_pi.2 fun a => ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => z p.1 a := (hz a).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => μ p.1 a := (hμ a).comp contDiff_fst
    exact (h1.sub contDiff_const).prodMk (h2.sub contDiff_const)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      uncurry (bumpShift B q) (fun a : Strand k => (z p.1 a - a.point, μ p.1 a - 1), p.2) :=
    ContDiff.comp (g := uncurry (bumpShift B q))
      (f := fun p : ℝ × ℂ => (fun a : Strand k => (z p.1 a - a.point, μ p.1 a - 1), p.2))
      contDiff_bumpShift (hv.prodMk contDiff_snd)
  have hf : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add hc
  have hd : ∀ i : Fin m, MapsTo (fun x => x + copyCentre i) (ball (0 : ℂ) 1)
      (ball (copyCentre i) 1) :=
    fun i x hx => by simpa [mem_ball_iff_norm] using hx
  obtain ⟨Ω, τ, hΩ, -, hτ, hτ0, hτ1, hτI, hev⟩ := Manifold.exists_supportedFamily_extending
    (f := f) (finite_range q).isCompact (W := ⋃ a, ball (q a) r) (isOpen_iUnion fun _ => isOpen_ball)
    (by rintro _ ⟨a, rfl⟩; exact mem_iUnion.2 ⟨a, mem_ball_self hr⟩) hf.contDiffOn
    (fun y _ => by
      have e : (fun a : Strand k => (z 0 a - a.point, μ 0 a - 1)) = 0 := funext fun a => by
        simp [(h0 a).1, (h0 a).2]
      simp [f, e, bumpShift_zero])
    (O := ⋃ i : Fin m, ball (copyCentre i) 1) (isOpen_iUnion fun _ => isOpen_ball) (V := ∅) isOpen_empty
    (fun _ y hy => hy.1.elim)
    (fun s _ => by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
      rw [hfa s a _ (mem_ball_self hr), hfa s b _ (mem_ball_self hr), sub_self, sub_self,
        mul_zero, mul_zero, add_zero, add_zero] at e
      obtain ⟨hi, he⟩ := copyCentre_inj (hlt s a) (hlt s b) e
      rw [hinj s a b hi he])
    (fun s _ => by
      rintro _ ⟨a, rfl⟩
      exact bijective_fderiv_affine (hμ0 s a) (ball_mem_nhds (q a) hr) (hfa s a))
    (fun s _ => by
      rintro _ ⟨a, rfl⟩
      refine Or.inl (mem_iUnion.2 ⟨a.1, ?_⟩)
      rw [hfa s a _ (mem_ball_self hr), sub_self, mul_zero, add_zero]
      exact hd a.1 (mem_ball_zero_iff.2 (hlt s a)))
  have hΘ := fun i => exists_copy hΩ i
  choose Θ hΘ hΘΩ using hΘ
  refine ⟨B, Θ, τ, fun a => hr1 a, fun a b hab hne => ?_, hΘ, hτ, hτ0, hτ1, hτI, fun a => ?_⟩
  · have h := hsep a b hne.symm
    simp only [hq, ← hab, dist_add_right] at h
    exact h
  · have hc : ContinuousAt (fun y => y + copyCentre a.1) a.point := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (eventually_nhdsSet_iff_forall.1 hev (q a) ⟨a, rfl⟩),
      hc.preimage_mem_nhds (ball_mem_nhds (q a) hr),
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 a.norm_point_lt)] with y hy hyr hy1 t
    rw [hΘΩ a.1 t y hy1, show Ω t (y + copyCentre a.1) = _ from hy t, hfa _ a _ hyr]
    simp only [hq]
    ring

end Lasagna

end
