/-
Lemmas only: the axis links every closed strand of a twisted closure, so such a link is not split.
-/
import Canon.Lemmas.FloerLinks.Detection.SplitOfFree
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.AxisTube
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.TwistedClosure
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereLinkingClass

/-!
# Twisted closures with the axis are not split

The height of a closed strand is the angle about the axis, so the strand links the axis as often
as its period.  Components on different sides of a splitting sphere have linking number zero.

## Main results

* `FloerLinks.GrigsbyNi.sphereLinkingNumber_eq_zero_of_isSplit`
* `FloerLinks.GrigsbyNi.IsTwistedClosure.sphereLinkingNumber_axis_ne_zero`
* `FloerLinks.GrigsbyNi.IsTwistedClosure.exists_sphereLinkingNumber_ne_zero`
* `FloerLinks.GrigsbyNi.IsTwistedClosure.not_isSplit`
-/

noncomputable section

open Metric Set Function Knot Braid.ClosedBraid FloerLinks.Detection
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- Components on the two sides of a round sphere have linking number zero: the inner one shrinks
to the centre. -/
theorem linkingNumber_eq_zero_of_dist {l : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    {i j : Fin l} {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hi : ∀ t, dist (L i t) p < r)
    (hj : ∀ t, r < dist (L j t) p) : L.linkingNumber j i = 0 := by
  refine Link.linkingNumber_eq_zero_of_linkingIntegral_eq_zero _ ?_
  have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hr : 0 < r := dist_nonneg.trans_lt (hi 0)
  have := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun _ u => L j u)
    (g₂ := fun u t => (1 - Real.smoothTransition u) • L i t + Real.smoothTransition u • p)
    (((L.contDiff j).comp contDiff_snd).of_le h2)
    ((((contDiff_const.sub hφ).smul ((L.contDiff i).comp contDiff_snd)).add
      (hφ.smul contDiff_const)).of_le h2)
    (fun _ => L.periodic j) (fun u t => by show _ = _; simp [L.periodic i t])
    (fun u a b e => (hj a).not_ge (e ▸ ((convex_ball p r) (mem_ball.2 (hi b)) (mem_ball_self hr)
      (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
      (sub_add_cancel _ _)).le)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at this
  rw [this, linkingIntegral_const_right]

/-- In a split link some components are unlinked from all the others. -/
theorem sphereLinkingNumber_eq_zero_of_isSplit {l : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (h : IsSplit L) :
    ∃ S : Set (Fin l), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ i ∈ S, ∀ j ∉ S, L.sphereLinkingNumber j i = 0 := by
  obtain ⟨L₀, hiso, L₁, p, r, S, hL₁, hS, hS', hin, hout⟩ := h
  refine ⟨S, hS, hS', fun i hi j hj => ?_⟩
  rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hL₁.linkingNumber_eq]
  exact linkingNumber_eq_zero_of_dist L₁ (hin i hi) (hout j hj)

namespace IsTwistedClosure

variable {n : ℕ} {E : StrandFamily n} {a : ℤ} {rev : Bool}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (numCycles E.next + 1)}

/-- **A closed strand links the axis as often as its period.** -/
theorem sphereLinkingNumber_axis (hL : IsTwistedClosure E a rev L)
    (j : Fin (numCycles E.next)) :
    L.sphereLinkingNumber 0 j.succ =
      (bif rev then -1 else 1) * (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ) := by
  set i := cycleMin E.next j with hidef
  set d : ℕ := Function.minimalPeriod E.next i with hd
  set ε : Fin (numCycles E.next + 1) → Bool := Fin.cons rev fun _ => false with hε
  -- the axis turned to the great circle and run forwards
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv pairSwap
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv pairSwap).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv pairSwap.symm).of_le le_top }
  set W := (L.reorient ε).mapDiffeo Φ with hW
  have hWv : ∀ k t, (W k t : EuclideanSpace ℝ (Fin 4)) =
      pairSwap (L k (Link.flip (ε k) t) : EuclideanSpace ℝ (Fin 4)) := fun k t => rfl
  have haxis : ∀ t, (W 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] := by
    intro t
    have hflip : (bif rev then -Link.flip (ε 0) t else Link.flip (ε 0) t) = t := by
      simp [hε]; cases rev <;> simp [Link.flip]
    rw [hWv, hL.axis, hflip]
    obtain ⟨hz, hw⟩ := coords_pairSwap !₂[0, 0, Real.cos t, Real.sin t]
    simp only [SphereTube.zCoord, SphereTube.wCoord, Complex.ext_iff] at hz hw
    ext k
    fin_cases k
    · simpa using hz.1
    · simpa using hz.2
    · simpa using hw.1
    · simpa using hw.2
  have hne : (0 : Fin (numCycles E.next + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  -- the angle about the axis is the height
  let h : ℝ → ℝ := fun t => 2 * π * (E.curve 0 i ((d : ℝ) / (2 * π) * t)).2
  let ρ : ℝ → ℝ := fun t => (SphereTube.rho (h t, (E.curve 0 i ((d : ℝ) / (2 * π) * t)).1))⁻¹
  have hρ : ∀ t, 0 < ρ t := fun t => inv_pos.2 (SphereTube.rho_pos _)
  have hcoord : ∀ t, (W j.succ t).1 2 = ρ t * Real.cos (h t) ∧
      (W j.succ t).1 3 = ρ t * Real.sin (h t) := by
    intro t
    have hv : (W j.succ t : EuclideanSpace ℝ (Fin 4)) = pairSwap (SphereTube.tubeFun a
        (h t, (E.curve 0 i ((d : ℝ) / (2 * π) * t)).1)) := by
      rw [hWv, show Link.flip (ε j.succ) t = t by simp [hε, Link.flip], hL.strand,
        SphereTube.coe_tubeMap]
    have hc := (coords_pairSwap (SphereTube.tubeFun a
      (h t, (E.curve 0 i ((d : ℝ) / (2 * π) * t)).1))).2
    rw [SphereTube.zCoord_tubeFun, ← hv] at hc
    simp only [SphereTube.wCoord, Complex.ext_iff] at hc
    constructor
    · simpa [ρ, Complex.exp_ofReal_mul_I_re] using hc.1
    · simpa [ρ, Complex.exp_ofReal_mul_I_im] using hc.2
  have hend : h (2 * π) = h 0 + (d : ℤ) * (2 * π) := by
    have hraise := E.curve_add_int 0 (d : ℤ) i 0
    rw [zpow_natCast, pow_minimalPeriod_apply, zero_add] at hraise
    change 2 * π * (E.curve 0 i ((d : ℝ) / (2 * π) * (2 * π))).2 = _
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne', show ((d : ℝ)) = ((d : ℤ) : ℝ) by push_cast; rfl,
      hraise]
    change _ = 2 * π * (E.curve 0 i ((d : ℝ) / (2 * π) * 0)).2 + _
    rw [mul_zero]
    push_cast
    ring
  have hmem : ∀ t, W j.succ t ∈ SphereTube.greatCircle.complement := fun t =>
    Kirby.mem_complement_greatCircle_of_notMem_range haxis fun ⟨s, hs⟩ =>
      hne (W.injective hs).1
  let y : SphereTube.greatCircle.complement := ⟨W j.succ 0, hmem 0⟩
  let l : Path y y :=
    { toFun := fun s => ⟨W j.succ (2 * π * s), hmem _⟩
      continuous_toFun := ((W.contMDiff j.succ).continuous.comp (by fun_prop)).subtype_mk _
      source' := by apply Subtype.ext; simp [y]
      target' := by
        apply Subtype.ext
        simpa [y] using W.periodic j.succ 0 }
  have hh : Continuous h := continuous_const.mul (continuous_snd.comp
    ((E.contDiff_curve 0 i).continuous.comp (continuous_const.mul continuous_id)))
  have h1 := Kirby.groupEquiv_component_eq_sphereLinkingNumber haxis hne l fun s => rfl
  rw [(SphereTube.groupEquiv_eq_iff l ⟨fun s => h (2 * π * s), hh.comp (by fun_prop)⟩
    (fun s => ρ (2 * π * s)) (fun s => hρ _) (fun s => (hcoord _).1) (fun s => (hcoord _).2)
    (d : ℤ)).2 (by simpa using hend)] at h1
  have h2 := (Multiplicative.ofAdd.injective h1).symm
  rw [hW, Link.sphereLinkingNumber_mapDiffeo _ _
    (Skein.preserves_sphereEquiv_of_det_pos _ pairSwap det_pairSwap_pos),
    Link.sphereLinkingNumber_reorient] at h2
  simp only [hε, Fin.cons_zero, Fin.cons_succ, Bool.cond_false, mul_one] at h2
  cases rev
  · simpa [hd] using h2
  · simp only [Bool.cond_true, hd] at h2 ⊢
    linarith

/-- The axis and a closed strand are linked. -/
theorem sphereLinkingNumber_axis_ne_zero (hL : IsTwistedClosure E a rev L)
    (j : Fin (numCycles E.next)) : L.sphereLinkingNumber 0 j.succ ≠ 0 := by
  rw [hL.sphereLinkingNumber_axis j]
  have := (minimalPeriod_pos E.next (cycleMin E.next j)).ne'
  cases rev <;> simp [this]

/-- **A twisted closure with its axis is not split.** -/
theorem not_isSplit (hL : IsTwistedClosure E a rev L) : ¬ IsSplit L := fun h => by
  obtain ⟨S, ⟨i, hi⟩, ⟨k, hk⟩, hlk⟩ := sphereLinkingNumber_eq_zero_of_isSplit h
  by_cases h0 : (0 : Fin (numCycles E.next + 1)) ∈ S
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show k ≠ 0 from fun e => hk (e ▸ h0))
    refine hL.sphereLinkingNumber_axis_ne_zero j ?_
    rw [Link.sphereLinkingNumber_symm]
    exact hlk 0 h0 j.succ hk
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show i ≠ 0 from fun e => h0 (e ▸ hi))
    exact hL.sphereLinkingNumber_axis_ne_zero j (hlk j.succ hi 0 h0)

/-- **Every component of a twisted closure links another one.** -/
theorem exists_sphereLinkingNumber_ne_zero (hL : IsTwistedClosure E a rev L) (hn : 0 < n)
    (i : Fin (numCycles E.next + 1)) : ∃ j ≠ i, L.sphereLinkingNumber j i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · obtain ⟨j, -, -⟩ := existsUnique_sameCycle_cycleMin E.next ⟨0, hn⟩
    exact ⟨j.succ, Fin.succ_ne_zero j,
      fun h => hL.sphereLinkingNumber_axis_ne_zero j ((L.sphereLinkingNumber_symm _ _).trans h)⟩
  · exact ⟨0, (Fin.succ_ne_zero j).symm, hL.sphereLinkingNumber_axis_ne_zero j⟩

end IsTwistedClosure

/-- A twisted closure of strands has two components at least. -/
theorem two_le_numCycles_add_one {n : ℕ} (E : StrandFamily n) (hn : 0 < n) :
    2 ≤ numCycles E.next + 1 := by
  obtain ⟨j, -, -⟩ := existsUnique_sameCycle_cycleMin E.next ⟨0, hn⟩
  have := j.pos
  omega

end FloerLinks.GrigsbyNi

end
