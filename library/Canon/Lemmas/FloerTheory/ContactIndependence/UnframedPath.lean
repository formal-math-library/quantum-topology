/-
A path of endomorphisms over which no Cauchy-Riemann operator of the strip has a framing.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.HeegaardFloer.StripObstruction
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# A system of orientations without disks

Let `J s` be the identity for rational `s` and zero for irrational `s`.  If the operator of a
representative at `J` carries a section to a smooth right-hand side then the section does not
depend on the time, so it vanishes; the image of the operator is zero and no border of finitely
many vectors frames it.  Hence the systems of orientations over the set of this one path exist for
all pairs of subsets, and give no disk a sign.

## Main results

* `FloerTheory.UnframedPath.not_isFraming`: no operator at this path has a framing.
* `FloerTheory.UnframedPath.exists_orientation_diskSign_eq_zero`: a system of orientations at this
  path, with all signs of disks zero.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer SingularInstanton Filter

noncomputable section

namespace FloerTheory.UnframedPath

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A bump of the strip about `(1/2, 3 k)` times a vector is an admitted right-hand side. -/
theorem exists_bump_mem_stripTargets (v : Fin d → ℂ) (k : ℕ) :
    ∃ f ∈ stripTargets d, f (1 / 2, 3 * (k : ℝ)) = v ∧
      ∀ i : ℕ, i ≠ k → f (1 / 2, 3 * (i : ℝ)) = 0 := by
  let c : ℝ × ℝ := (1 / 2, 3 * (k : ℝ))
  let ρ : ContDiffBump c := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set f : ℝ × ℝ → Fin d → ℂ := fun p => ρ p • v with hf
  have hρ : ∀ p, ρ p ≠ 0 → dist p.1 (1 / 2) < 1 / 4 ∧ dist p.2 (3 * (k : ℝ)) < 1 / 4 := fun p hp => by
    have h : dist p c < 1 / 4 := not_le.1 fun h => hp (ρ.zero_of_le_dist h)
    rw [Prod.dist_eq] at h
    exact max_lt_iff.1 h
  have hfd : ContDiff ℝ ∞ f := ρ.contDiff.smul contDiff_const
  refine ⟨f, ⟨fun p hp => ?_, hfd.contDiffOn, fun n => ?_⟩, ?_, fun i hi => ?_⟩
  · by_contra h
    obtain ⟨h1, -⟩ := hρ p fun h0 => h (show ρ p • v = 0 by rw [h0, zero_smul])
    rw [Real.dist_eq, abs_lt] at h1
    exact hp ⟨⟨by linarith, by linarith⟩, trivial⟩
  · obtain ⟨C, hC⟩ := (hfd.continuous_iteratedFDeriv (m := n)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (ρ.hasCompactSupport.smul_right.iteratedFDeriv n)
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC c)
    refine ⟨1, one_pos, C * Real.exp (3 * k + 1), fun p hp => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv StripObstruction.uniqueDiffOn_strip
      (hfd.of_le (by exact_mod_cast le_top)).contDiffAt hp]
    by_cases ht : p ∈ tsupport (iteratedFDeriv ℝ n f)
    · have h1 : p ∈ Metric.closedBall c (1 / 4) :=
        ρ.tsupport_eq ▸ tsupport_smul_subset_left _ _ (tsupport_iteratedFDeriv_subset n ht)
      have h2 : |p.2| ≤ 3 * k + 1 := by
        have h := (max_le_iff.1 (by rwa [Metric.mem_closedBall, Prod.dist_eq] at h1)).2
        rw [Real.dist_eq, abs_le] at h
        rw [abs_le]
        have : (0 : ℝ) ≤ 3 * k := by positivity
        constructor <;> linarith
      calc ‖iteratedFDeriv ℝ n f p‖ ≤ C := hC p
        _ = C * Real.exp (3 * k + 1) * Real.exp (-(3 * k + 1)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ C * Real.exp (3 * k + 1) * Real.exp (-1 * |p.2|) := by
          gcongr
          linarith
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      positivity
  · show ρ c • v = v
    rw [ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)), one_smul]
  · by_contra h
    obtain ⟨-, h2⟩ := hρ (1 / 2, 3 * (i : ℝ)) fun h0 =>
      h (show ρ (1 / 2, 3 * (i : ℝ)) • v = 0 by rw [h0, zero_smul])
    rw [Real.dist_eq, abs_lt] at h2
    rcases lt_or_gt_of_ne hi with h' | h'
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h'
      linarith
    · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h'
      linarith

open Classical in
/-- The identity at rational times and zero at the others. -/
def path : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun s _ =>
  if s ∈ range ((↑) : ℚ → ℝ) then ContinuousLinearMap.id ℝ _ else 0

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}

/-- No operator at this path along a representative over a class has a framing. -/
theorem not_isFraming (hd : 0 < d) {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
    (hr : r.IsOver φ) (b : StripBorder d) :
    ¬ b.IsFraming (r.operator path) (stripSections d) (stripTargets d) (stripForms d) := by
  classical
  obtain ⟨-, hinv, -, hB, -, -, -⟩ := hr
  rintro ⟨hψ, -, -, -, hsolve⟩
  have hu := StripObstruction.uniqueDiffOn_strip
  -- a section carried to a continuous function vanishes
  have hzero : ∀ ξ ∈ stripSections d, ∀ g : ℝ × ℝ → Fin d → ℂ, ContinuousOn g strip →
      (∀ p ∈ strip, r.operator path ξ p = g p) → ξ = 0 := by
    rintro ξ ⟨⟨hoff, hξ, hdec⟩, -⟩ g hg hop
    have hD := hξ.continuousOn_fderivWithin hu (by simp)
    set w : ℝ × ℝ → Fin d → ℂ := fun p => fderivWithin ℝ ξ strip p (0, 1) with hw
    have hwc : ContinuousOn w strip := hD.clm_apply continuousOn_const
    set h : ℝ × ℝ → Fin d → ℂ :=
      fun p => g p - fderivWithin ℝ ξ strip p (1, 0) - r.potential p (ξ p) with hh
    have hhc : ContinuousOn h strip :=
      (hg.sub (hD.clm_apply continuousOn_const)).sub (hB.continuousOn.clm_apply hξ.continuousOn)
    have heq : ∀ p ∈ strip, h p = if p.1 ∈ range ((↑) : ℚ → ℝ) then w p else 0 := fun p hp => by
      have hc := DFunLike.congr_fun (hinv p hp).2 (w p)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
      have e := hop p hp
      unfold StripRep.operator path at e
      rw [if_pos hp] at e
      by_cases hq : p.1 ∈ range ((↑) : ℚ → ℝ)
      · rw [if_pos hq]
        rw [if_pos hq] at e
        have e' : fderivWithin ℝ ξ strip p (1, 0) + r.coframe p (r.frame p (w p)) +
            r.potential p (ξ p) = g p := e
        rw [hc] at e'
        simp only [hh, ← e']
        abel
      · rw [if_neg hq]
        rw [if_neg hq] at e
        have e' : fderivWithin ℝ ξ strip p (1, 0) + r.coframe p (0 : Fin d → ℂ) +
            r.potential p (ξ p) = g p := e
        rw [map_zero] at e'
        simp only [hh, ← e']
        abel
    -- a continuous function of the time is zero if it is zero on a dense set of times
    have hslice : ∀ (F : ℝ × ℝ → Fin d → ℂ), ContinuousOn F strip → ∀ D : Set ℝ, Dense D →
        (∀ p ∈ strip, p.1 ∈ D → F p = 0) → ∀ p ∈ strip, F p = 0 := by
      intro F hF D hD hFD p hp
      have hc : ContinuousOn (fun s : ℝ => F (s, p.2)) (Icc 0 1) :=
        hF.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, trivial⟩
      have hs : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1 ∩ D) := by
        rw [← closure_Ioo (zero_ne_one' ℝ)]
        exact closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure
      exact EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ∩ D) (g := fun _ => (0 : Fin d → ℂ))
        (fun s hs' => hFD (s, p.2) ⟨Ioo_subset_Icc_self hs'.1, trivial⟩ hs'.2) hc
        continuousOn_const (inter_subset_left.trans Ioo_subset_Icc_self) hs hp.1
    have hh0 := hslice h hhc {s | Irrational s} dense_irrational fun p hp hq => by
      rw [heq p hp, if_neg hq]
    have hw0 := hslice w hwc (range ((↑) : ℚ → ℝ)) Rat.denseRange_cast fun p hp hq => by
      rw [← hh0 p hp, heq p hp, if_pos hq]
    -- so it does not depend on the time, and it decays
    funext p
    by_cases hp : p ∈ strip
    · have hderiv : ∀ t, HasDerivAt (fun t : ℝ => ξ (p.1, t)) 0 t := fun t => by
        have hin : (p.1, t) ∈ strip := ⟨hp.1, trivial⟩
        have h1 := ((hξ.differentiableOn (by simp)) _ hin).hasFDerivWithinAt.comp_hasDerivWithinAt
          (f := fun t : ℝ => (p.1, t)) (s := univ) t
          ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)).hasDerivWithinAt
          fun t' _ => ⟨hp.1, trivial⟩
        rw [hasDerivWithinAt_univ] at h1
        have h2 : fderivWithin ℝ ξ strip (p.1, t) (0, 1) = 0 := hw0 _ hin
        rwa [h2] at h1
      have hconst : ∀ t, ξ (p.1, t) = ξ p := fun t =>
        is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
          (fun t => (hderiv t).deriv) t p.2
      obtain ⟨δ, hδ, C, hC⟩ := hdec 0
      refine norm_le_zero_iff.1 (le_of_tendsto_of_tendsto tendsto_const_nhds
        ((Real.tendsto_exp_atBot.comp
          (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C |>.trans
            (by rw [mul_zero])) (Eventually.of_forall fun t : ℝ => ?_))
      have := hC (p.1, t) ⟨hp.1, trivial⟩
      rw [norm_iteratedFDerivWithin_zero, hconst] at this
      exact this
    · exact hoff p hp
  -- hence the vectors of the border span the right-hand sides
  have hspan : ∀ f ∈ stripTargets d, ∃ c : Fin b.m → ℝ, ∀ p ∈ strip, f p = ∑ j, c j • b.ψ j p := by
    intro f hf
    obtain ⟨⟨ξ, c⟩, ⟨hξ, hx⟩, -⟩ := hsolve f hf 0
    have h1 : r.operator path ξ + ∑ j, c j • b.ψ j = f := congrArg Prod.fst hx
    have hop : ∀ p, r.operator path ξ p = f p - ∑ j, c j • b.ψ j p := fun p => by
      rw [eq_sub_iff_add_eq, ← h1]
      simp [Finset.sum_apply]
    have h0 := hzero ξ hξ _ (hf.2.1.continuousOn.sub (continuousOn_finsetSum _ fun j _ =>
      (hψ j).2.1.continuousOn.const_smul (c j))) fun p _ => hop p
    refine ⟨c, fun p hp => ?_⟩
    have e := hop p
    subst h0
    have : r.operator path (0 : ℝ × ℝ → Fin d → ℂ) p = 0 := by
      unfold StripRep.operator
      rw [if_pos hp, show (0 : ℝ × ℝ → Fin d → ℂ) = fun _ => 0 from rfl, fderivWithin_fun_const]
      simp
      erw [map_zero, map_zero]
    exact (sub_eq_zero.1 (e.symm.trans this))
  let v : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
  choose f hf h1 h0 using fun k : Fin (b.m + 1) => exists_bump_mem_stripTargets v (k : ℕ)
  choose c hc using fun k => hspan (f k) (hf k)
  have hli : LinearIndependent ℝ c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hp : ((1 / 2 : ℝ), 3 * ((i : ℕ) : ℝ)) ∈ strip := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    have e : ∑ k, a k • f k (1 / 2, 3 * ((i : ℕ) : ℝ)) = 0 := by
      simp only [fun k => hc k _ hp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_smul, show ∑ k, a k * c k j = 0 from by
        simpa [Finset.sum_apply] using congrFun ha j, zero_smul]
    rw [Finset.sum_eq_single i (fun k _ hk => by
      rw [h0 k _ (fun h => hk (Fin.ext h.symm)), smul_zero]) (by simp), h1] at e
    simpa [v] using congrFun e ⟨0, hd⟩
  simpa using hli.fintype_card_le_finrank

/-- A system of orientations at this path alone, for which no disk has a sign. -/
theorem exists_orientation_diskSign_eq_zero (hd : 0 < d) (Tα Tβ : Set X) :
    ∃ o : CoherentOrientation ({path} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ,
      ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
        (O : Set C(Metric.closedBall (0 : ℂ) 1, X)), o.diskSign path φ O = 0 := by
  refine ⟨{
    sign := fun _ _ _ _ _ _ => 1
    sign_eq_one_or := fun _ _ _ _ _ _ hJ hr hb => ?_
    sign_mul_relSign := fun _ _ _ _ _ _ _ hJ hr hb _ => ?_
    sign_transport := fun _ _ _ _ _ _ _ _ h _ _ hb _ _ => ?_
    sign_reframe := fun _ _ _ _ _ _ _ hJ hr _ _ _ hb => ?_
    sign_glue := fun _ _ _ _ _ _ _ _ _ _ _ hJ hr _ _ _ _ hb _ => ?_
    sign_sphereSum := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hr _ _ _ hb _ => ?_ }, fun x y φ O => ?_⟩
  · exact Or.inl rfl
  · exact absurd hb (mem_singleton_iff.1 hJ ▸ not_isFraming hd hr _)
  · obtain ⟨hJ, hr⟩ := h 0 (left_mem_Icc.2 zero_le_one)
    exact absurd hb (mem_singleton_iff.1 hJ ▸ not_isFraming hd hr _)
  · rfl
  · exact absurd hb (mem_singleton_iff.1 hJ ▸ not_isFraming hd hr _)
  · exact absurd hb (mem_singleton_iff.1 hJ ▸ not_isFraming hd hr _)
  · unfold CoherentOrientation.diskSign
    rw [if_neg fun h => ?_, if_neg fun h => ?_]
    all_goals
      obtain ⟨-, -, u, -, r, b, hr, -, -, -, -, hb, -, -⟩ := h
      exact not_isFraming hd hr.1 b hb

end FloerTheory.UnframedPath

end
