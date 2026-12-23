/-
Curves showing a positive crossing, mirrored inside the cube.
-/
import Canon.Lemmas.Homfly.Writhe.Crossing

/-!
# Changing the crossing of curves

If framed curves show the positive crossing in the standard cube, mirroring them inside the cube
gives framed curves that show the negative crossing and are unchanged outside.

## Main results

* `Homfly.Writhe.Shows.mirrorInside`: the changed curves.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter Skein
open Knot (mirrorMap)
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {c N : Fin n → ℝ → R3}

open scoped Classical in
/-- Curves mirrored inside the cube. -/
def mirrorInside (c : Fin n → ℝ → R3) (i : Fin n) (t : ℝ) : R3 :=
  if c i t ∈ standardBall then mirrorMap (c i t) else c i t

/-- The side vectors of a picture of a crossing are horizontal. -/
theorem mirrorMap_crossNormal (r : Fin 2) (t : ℝ) :
    mirrorMap (crossNormal r t) = crossNormal r t := by
  fin_cases r <;> simp [crossNormal, mirrorMap_vec]

/-- The velocities of the strands of the crossing are horizontal at the ends. -/
theorem mirrorMap_deriv_crossArcs_end (r : Fin 2) {t : ℝ} (ht : |t| = 3) :
    mirrorMap (deriv (crossArcs r) t) = deriv (crossArcs r) t := by
  have h : deriv hill t = 0 := by
    have e : hill =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt
        (show 2 < |t| by rw [ht]; norm_num)] with s hs
      exact hill_eq_zero (by nlinarith [sq_abs s, abs_nonneg s])
    rw [e.deriv_eq, deriv_const]
  fin_cases r <;>
    simp [crossArcs, (hasDerivAt_crossArcs t).1.deriv, (hasDerivAt_crossArcs t).2.deriv, h,
      mirrorMap_vec]

/-- The velocity of a mirrored curve. -/
theorem deriv_mirrorMap_comp {γ : ℝ → R3} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    deriv (fun s => mirrorMap (γ s)) t = mirrorMap (deriv γ t) :=
  (mirrorMap.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- **Mirroring inside the cube** changes the positive crossing into the negative one and keeps
everything else. -/
theorem Shows.mirrorInside (hs : Shows crossArcs crossNormal c N) (h : IsFramed c N) :
    IsFramed (mirrorInside c) N ∧
      Shows (fun r t => mirrorMap (crossArcs r t)) crossNormal (mirrorInside c) N ∧
      Agree (mirrorInside c) N c N ∧ Agree c N (mirrorInside c) N := by
  set C := Writhe.mirrorInside c with hC
  have hinball : ∀ i t, C i t ∈ standardBall ↔ c i t ∈ standardBall := fun i t => by
    simp only [hC, Writhe.mirrorInside]
    split_ifs with hb
    · exact ⟨fun _ => hb, fun _ => Knot.mirrorMap_mem_standardBall hb⟩
    · exact Iff.rfl
  have hcl : IsClosed standardBall := by
    simp only [standardBall, ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
  -- near each parameter one of two formulas applies
  have key : ∀ i t, (C i =ᶠ[𝓝 t] c i ∧ ∀ r x, x ∈ Icc (-3 : ℝ) 3 → c i t = crossArcs r x →
      |x| = 3) ∨ (C i =ᶠ[𝓝 t] (fun s => mirrorMap (c i s))) ∧ c i t ∈ standardBall := by
    intro i t
    by_cases hb : c i t ∈ standardBall
    · obtain ⟨r, x, hx, e⟩ := hs.mem i t hb
      rcases (abs_le.2 ⟨hx.1, hx.2⟩ : |x| ≤ 3).lt_or_eq with hlt | heq
      · refine Or.inr ?_
        have ho : IsOpen {p : R3 | ∀ k, |p k| < 3} := by
          simp only [ofPred_forall]
          exact isOpen_iInter_of_finite fun k =>
            isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
        have hp : c i t ∈ {p : R3 | ∀ k, |p k| < 3} := by
          have h0 := hill_nonneg x
          have h1 := hill_le_one x
          have hh : |hill x| < 3 := by rw [abs_of_nonneg h0]; linarith
          rw [e]
          intro k
          fin_cases r <;> fin_cases k <;>
            simp [crossArcs, Knot.overArc, Knot.underArc, hlt, hh, abs_neg]
        refine ⟨?_, hb⟩
        filter_upwards [(h.contDiff i).continuous.continuousAt.preimage_mem_nhds
          (ho.mem_nhds hp)] with s hs'
        have hbs : c i s ∈ standardBall := fun k => (hs' k).le
        simp [hC, Writhe.mirrorInside, hbs]
      · refine Or.inl ⟨?_, fun r' x' hx' e' => ?_⟩
        · have hc0 : ∀ k : Fin 3, Continuous fun s => |c i s k| := fun k =>
            (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k)).comp
              (h.contDiff i).continuous
          have hmax : 2 < max |c i t 0| |c i t 1| := by
            rw [e]
            fin_cases r <;> simp [crossArcs, Knot.overArc, Knot.underArc, heq] <;> norm_num
          filter_upwards [((hc0 0).max (hc0 1)).continuousAt.eventually_const_lt hmax] with s hs'
          simp only [hC, Writhe.mirrorInside]
          split_ifs with hbs
          · obtain ⟨r', x', -, e'⟩ := hs.mem i s hbs
            rw [e'] at hs' ⊢
            have hx' : 2 < |x'| := by
              fin_cases r' <;> simpa [crossArcs, Knot.overArc, Knot.underArc] using hs'
            have hz : hill x' = 0 := hill_eq_zero (by nlinarith [sq_abs x', abs_nonneg x'])
            ext k
            fin_cases r' <;> fin_cases k <;>
              simp [crossArcs, Knot.overArc, Knot.underArc, hz, Knot.mirrorMap_apply]
          · rfl
        · obtain ⟨hr, hxx⟩ := isPicture_crossArcs.inj r' r x' hx' x hx (e'.symm.trans e)
          rw [hxx, heq]
    · refine Or.inl ⟨?_, fun r x hx e => absurd (e ▸ (crossArcs_mem_iff r x).2 hx) hb⟩
      filter_upwards [(h.contDiff i).continuous.continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds hb)] with s hs'
      simp only [hC, Writhe.mirrorInside, if_neg (show c i s ∉ standardBall from hs')]
  have hd : ∀ i, Differentiable ℝ (c i) := fun i => (h.contDiff i).differentiable (by simp)
  have hshow : ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, ∀ i u, c i u = crossArcs r x →
      C i u = mirrorMap (crossArcs r x) ∧ ∀ p : ℝ, deriv (c i) u = p • deriv (crossArcs r) x →
        deriv (C i) u = p • mirrorMap (deriv (crossArcs r) x) := by
    intro r x hx i u e
    have hb : c i u ∈ standardBall := e ▸ (crossArcs_mem_iff r x).2 hx
    refine ⟨by simp only [hC, Writhe.mirrorInside, if_pos hb, e], fun p hp => ?_⟩
    rcases key i u with ⟨e', hend⟩ | ⟨e', -⟩
    · rw [e'.deriv_eq, hp, mirrorMap_deriv_crossArcs_end r (hend r x hx e)]
    · rw [e'.deriv_eq, deriv_mirrorMap_comp (hd i u), hp, map_smul]
  refine ⟨⟨fun i => ?_, h.contDiff_field, fun i t => ?_, h.periodic_field, fun i j s t e => ?_,
    fun i t => ?_⟩, ⟨fun j u hu => ?_, fun r x hx => ?_⟩, fun i t ht => ?_, fun i t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    rcases key i t with ⟨e', -⟩ | ⟨e', -⟩
    · exact (h.contDiff i).contDiffAt.congr_of_eventuallyEq e'
    · exact (mirrorMap.contDiff.comp (h.contDiff i)).contDiffAt.congr_of_eventuallyEq e'
  · unfold Writhe.mirrorInside at hC
    simp only [hC]
    rw [h.periodic i t]
  · have hiff : c i s ∈ standardBall ↔ c j t ∈ standardBall := by
      rw [← hinball, ← hinball, e]
    simp only [hC, Writhe.mirrorInside] at e
    by_cases hb : c i s ∈ standardBall
    · rw [if_pos hb, if_pos (hiff.1 hb)] at e
      exact h.inj i j s t (mirrorMap.injective e)
    · rw [if_neg hb, if_neg (mt hiff.2 hb)] at e
      exact h.inj i j s t e
  · by_cases hb : c i t ∈ standardBall
    · obtain ⟨r, x, hx, e⟩ := hs.mem i t hb
      obtain ⟨i', t', e₁, ⟨p, -, hp⟩, hN⟩ := hs.exists_eq r x hx
      obtain ⟨-, hd', hN', -⟩ := h.eq_of_eq (e.trans e₁.symm)
      rw [(hshow r x hx i t e).2 p (hd'.trans hp), hN', hN, ← mirrorMap_crossNormal,
        LinearIndependent.pair_iff]
      intro a b hab
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add,
        ← map_zero (mirrorMap : R3 ≃L[ℝ] R3)] at hab
      have h2 := mirrorMap.injective hab
      rw [← hp, ← hd', ← hN, ← hN'] at h2
      exact LinearIndependent.pair_iff.1 (h.indep i t) a b h2
    · rcases key i t with ⟨e', -⟩ | ⟨-, h'⟩
      · rw [e'.deriv_eq]; exact h.indep i t
      · exact absurd h' hb
  · have hb := (hinball j u).1 hu
    obtain ⟨r, x, hx, e⟩ := hs.mem j u hb
    exact ⟨r, x, hx, (hshow r x hx j u e).1⟩
  · obtain ⟨j, u, e, ⟨p, hp, hd'⟩, hN⟩ := hs.exists_eq r x hx
    refine ⟨j, u, (hshow r x hx j u e).1, ⟨p, hp, ?_⟩, hN⟩
    rw [(hshow r x hx j u e).2 p hd', deriv_mirrorMap_comp
      ((isPicture_crossArcs.contDiff r).differentiable (by simp) x)]
  · rcases key i t with ⟨e', -⟩ | ⟨-, h'⟩
    · exact ⟨i, t, e'.eq_of_nhds, ⟨1, one_pos, by rw [e'.deriv_eq, one_smul]⟩, rfl⟩
    · exact absurd ((hinball i t).2 h') ht
  · rcases key i t with ⟨e', -⟩ | ⟨-, h'⟩
    · exact ⟨i, t, e'.eq_of_nhds.symm, ⟨1, one_pos, by rw [e'.deriv_eq, one_smul]⟩, rfl⟩
    · exact absurd h' ht

end Homfly.Writhe
