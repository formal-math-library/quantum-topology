/-
The plane less a torus and one level.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneOrientation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Triple
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The plane less a torus and one level

Complex conjugation keeps the levels of the projective plane less a torus.  The points that are not
real are connected, also if one level is left out.

## Main results

* `FurtherProofs.SkeinTriangle.conjugate_eq_iff`: the real points in the coordinates of the solid
  tori.
* `FurtherProofs.SkeinTriangle.isPreconnected_cutPlane`: the other points are connected.
-/

open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (mk mk_mem_affine surjective_mk continuous_mk)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {p : ProjectivePlane}

theorem imbalance_conjugate (p : ProjectivePlane) : imbalance (conjugate p) = imbalance p := by
  simp only [imbalance, share_conjugate]

theorem angle_conjugate (p : ProjectivePlane) : angle (conjugate p) = angle p := by
  rw [angle, imbalance_conjugate, angle]

theorem conjugate_mem_cutPlane (hp : p ∈ cutPlane) : conjugate p ∈ cutPlane := by
  rwa [cutPlane, mem_ofPred_eq, imbalance_conjugate, angle_conjugate]

theorem contMDiffAt_angle (hp : imbalance p ≠ 0) : ContMDiffAt (𝓡 4) (𝓡 1) ∞ angle p :=
  ContMDiffAt.comp (g := FurtherProofs.InstantonKnot.direction) p
    (InstantonKnot.contMDiffAt_direction (neg_ne_zero.2 hp)) contMDiff_imbalance.neg.contMDiffAt

theorem isOpen_cutPlane : IsOpen cutPlane := isOpen_iff_mem_nhds.2 fun _ hp =>
  (continuous_imbalance.continuousAt.eventually_ne hp.1).and
    ((contMDiffAt_angle hp.1).continuousAt.eventually_ne hp.2)

theorem direction_conj (z : ℂ) : direction (conj z) = (direction z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [direction]
  · simpa using direction_real_mul_conj one_pos hz

theorem tube_conjugate (k : Fin 3) (p : ProjectivePlane) :
    tube k (conjugate p) = ((tube k p).1⁻¹, conj (tube k p).2) := by
  simp only [tube, pairing_conjugate, share_conjugate, imbalance_conjugate, direction_conj, map_mul,
    Complex.conj_ofReal]

/-- The real points in the coordinates of the solid tori. -/
theorem conjugate_eq_iff {k : Fin 3} {p : ProjectivePlane} (hp : p ∈ (chart k).source) :
    conjugate p = p ↔ (tube k p).1⁻¹ = (tube k p).1 ∧ conj (tube k p).2 = (tube k p).2 := by
  have h1 : conjugate p ∈ (chart k).source := by
    rw [chart_source] at hp ⊢
    simpa only [mem_ofPred_eq, share_conjugate, imbalance_conjugate] using hp
  rw [← (chart k).injOn.eq_iff h1 hp, chart_apply, chart_apply, angle_conjugate, tube_conjugate,
    Prod.ext_iff, Prod.ext_iff]
  simp

/-- Almost all points are on none of the coordinate lines. -/
theorem dense_share_ne_zero : Dense {p : ProjectivePlane | ∀ k, share k p ≠ 0} := by
  intro p
  obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_mk p
  let f (t : ℝ) (k : Fin 3) : ℂ := v k + t * if v k = 0 then 1 else 0
  have h1 {t : ℝ} (ht : t ≠ 0) (k : Fin 3) : f t k ≠ 0 := by
    by_cases h : v k = 0 <;> simp [f, h, ht]
  have h2 (t : ℝ) : f t ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa [f] using hv
    · exact fun h => h1 ht 0 (congrFun h 0)
  have h3 : Continuous fun t => mk ⟨f t, h2 t⟩ :=
    continuous_mk.comp (Continuous.subtype_mk (by fun_prop) _)
  have h4 : mk ⟨f 0, h2 0⟩ = mk ⟨v, hv⟩ := congrArg mk (Subtype.ext (by simp [f]))
  refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℝ)) (f := fun t => mk ⟨f t, h2 t⟩) ?_ ?_
  · exact h4 ▸ h3.continuousAt.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht k
    exact share_ne_zero_iff.2 (mk_mem_affine.2 (h1 ht k))

/-- **The points that are not real are connected.** -/
theorem isPreconnected_cutPlane : IsPreconnected (cutPlane ∩ {p | conjugate p ≠ p}) := by
  -- the phases
  let T : Set (ℝ × ℝ) := {x | ¬(Real.sin x.1 = 0 ∧ Real.sin x.2 = 0)}
  have hT : IsPreconnected T := by
    have h1 : {s | Real.sin s = 0}.Countable :=
      (countable_range fun n : ℤ => n * Real.pi).mono fun s hs => Real.sin_eq_zero_iff.1 hs
    exact ((h1.prod h1).isPathConnected_compl_of_one_lt_rank
      (by simp [one_add_one_eq_two])).isConnected.isPreconnected
  let g (x : ℝ × ℝ × ℝ × ℝ) : ℝ × (ℝ × ℂ) := (x.1, (x.2.2.1, x.2.1 * Circle.exp x.2.2.2))
  let S : Set (ℝ × ℝ × ℝ × ℝ) := Ioo (-Real.pi) Real.pi ×ˢ (Ioi 0 ×ˢ T)
  have hS : IsPreconnected S := isPreconnected_Ioo.prod (isPreconnected_Ioi.prod hT)
  have hg (x) (hx : x ∈ S) : (g x).2.2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hx.2.1.ne') (Circle.exp _).coe_ne_zero
  have hw (x) (hx : x ∈ S) : wrap (g x) ∈ (chart 0).source ∧
      chart 0 (wrap (g x)) = Prod.map Circle.exp torusWind (g x) :=
    have h1 := (chart_target 0).ge (Or.inl (hg x hx))
    ⟨(chart 0).map_target h1, (chart 0).right_inv h1⟩
  have hπ : Circle.exp Real.pi = -1 := Circle.ext (by simp)
  refine (hS.image (fun x => wrap (g x))
    fun x hx => ContinuousAt.continuousWithinAt ?_).subset_closure ?_ ?_
  · exact (isLocalDiffeomorphAt_wrap (Or.inl (hg x hx))).contMDiffAt.continuousAt.comp
      (by fun_prop : Continuous g).continuousAt
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hw x hx
    rw [chart_apply] at h2
    refine ⟨⟨((chart_source 0).le h1).2.2, fun h3 => ?_⟩, fun h3 => hx.2.2 ?_⟩
    · have h4 : Circle.exp x.1 = Circle.exp Real.pi :=
        (congrArg Prod.fst h2).symm.trans (h3.trans hπ.symm)
      have h5 := congrArg (fun z : Circle => (z : ℂ).arg) h4
      simp only [Circle.arg_exp hx.1.1 hx.1.2.le,
        Circle.arg_exp (neg_lt_self Real.pi_pos) le_rfl] at h5
      exact hx.1.2.ne h5
    · obtain ⟨h4, h5⟩ := (conjugate_eq_iff h1).1 h3
      have h6 : tube 0 (wrap (g x)) = torusWind (g x).2 := congrArg Prod.snd h2
      rw [h6] at h4 h5
      have h7 := congrArg (fun z : Circle => (z : ℂ).im) h4
      have h8 := congrArg Complex.im h5
      simp only [Circle.coe_inv_eq_conj, Complex.conj_im] at h7
      simp [g, torusWind, Complex.exp_ofReal_mul_I_im] at h7 h8
      have h9 : 0 < x.2.1 := hx.2.1
      exact ⟨by linarith, by nlinarith⟩
  · have h1 : IsOpen (cutPlane ∩ {p | conjugate p ≠ p}) := isOpen_cutPlane.inter
      (isClosed_eq contMDiff_conjugate.continuous continuous_id).isOpen_compl
    refine (dense_share_ne_zero.open_subset_closure_inter h1).trans (closure_mono ?_)
    rintro p ⟨⟨hp, hp'⟩, h2⟩
    have h3 : p ∈ (chart 0).source := (chart_source 0).ge ⟨h2 1, h2 2, hp.1⟩
    have h4 : g ((angle p : ℂ).arg, ‖(tube 0 p).2‖, ((tube 0 p).1 : ℂ).arg, (tube 0 p).2.arg) =
        ((angle p : ℂ).arg, ((tube 0 p).1 : ℂ).arg, (tube 0 p).2) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      exact norm_mul_direction (tube 0 p).2
    have h5 : wrap (g ((angle p : ℂ).arg, ‖(tube 0 p).2‖, ((tube 0 p).1 : ℂ).arg,
        (tube 0 p).2.arg)) = p := by
      rw [h4]
      refine (congrArg (chart 0).symm ?_).trans ((chart 0).left_inv h3)
      rw [chart_apply]
      exact Prod.ext (Circle.exp_arg _) (Prod.ext (Circle.exp_arg _) rfl)
    refine ⟨_, ⟨⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun h6 => hp.2 ?_⟩,
      norm_pos_iff.2 ?_, fun h6 => hp' ?_⟩, h5⟩
    · rw [← Circle.exp_arg (angle p), h6, hπ]
    · rw [← norm_pos_iff, norm_tube]
      have h6 (k) : 0 < share k p := (share_nonneg k p).lt_of_ne' (h2 k)
      exact div_pos (Real.sqrt_pos.2 (mul_pos (mul_pos (h6 0) (h6 1)) (h6 2)))
        (norm_pos_iff.2 hp.1)
    · have h7 {z : ℂ} (hz : Real.sin z.arg = 0) : conj z = z := by
        rw [Complex.conj_eq_iff_im, ← Complex.norm_mul_sin_arg, hz, mul_zero]
      refine (conjugate_eq_iff h3).2 ⟨Circle.ext ?_, h7 h6.2⟩
      rw [Circle.coe_inv_eq_conj, h7 h6.1]

end FurtherProofs.SkeinTriangle
