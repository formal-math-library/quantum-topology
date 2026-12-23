/-
The oriented link of the closed strands and circles of a tangle.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.StrandDirections

/-!
# The oriented link of a closed tangle

The closed strands and the closed components of an upward oriented tangle with straight matched
ends form an annular link that runs along each arc and each circle of the tangle in its direction.

## Main results

* `FurtherTheory.TangleClosure.exists_link_components`: the link, component by component.
* `FurtherTheory.TangleClosure.runsAlong_arc`, `FurtherTheory.TangleClosure.runsAlong_circle`:
  its directions.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi Braid.ClosedBraid

variable {n c : ℕ} {T : BalancedTangle n c} {D : ClosingData n}

/-- Two circles of a tangle meet under the gluing map only trivially. -/
theorem circle_eq_of_closureMap_eq (T : BalancedTangle n c) {j j' : Fin c} {x x' : ℝ}
    (h : closureMap (T.circle j x) = closureMap (T.circle j' x')) :
    j = j' ∧ ∃ k : ℤ, x - x' = k := by
  have he := eq_of_closureMap_eq (mem_ball_zero_iff.1 (T.circle_mem_openCylinder j x).1)
    (mem_ball_zero_iff.1 (T.circle_mem_openCylinder j' x').1)
    (Ioo_subset_Ico_self (T.circle_mem_openCylinder j x).2)
    (Ioo_subset_Ico_self (T.circle_mem_openCylinder j' x').2) h
  have hc : ∀ l y, T.circle l y = T.circle l (Int.fract y) := fun l y => by
    conv_lhs => rw [← Int.fract_add_floor y]
    simpa using (T.circle_periodic l).int_mul ⌊y⌋ (Int.fract y)
  rw [hc j, hc j'] at he
  obtain ⟨rfl, hfr⟩ := T.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ he
  exact ⟨rfl, Int.fract_eq_fract.1 hfr⟩

/-- **The link whose components are the closed strands and the circles.** -/
theorem exists_link_components (E : StrandFamily n)
    (hdisj : ∀ j t, closureMap (T.circle j t) ∉ closureMap '' E.carrier 0) :
    ∃ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), L.IsAnnular ∧
      L.carrier = closureMap '' E.carrier 0 ∪ closureMap '' ⋃ j, range (T.circle j) ∧
      ∀ a, (∃ i, L a = closedStrand E i) ∨ ∃ j, L a = closedCircle T.circle j := by
  have hf := existsUnique_sameCycle_cycleMin E.next
  set f := cycleMin E.next
  set C : Fin (numCycles E.next + c) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.append (fun a => closedStrand E (f a)) (closedCircle T.circle) with hC
  have hcase : ∀ a, (∃ b, a = Fin.castAdd c b ∧ C a = closedStrand E (f b)) ∨
      ∃ j, a = Fin.natAdd _ j ∧ C a = closedCircle T.circle j := fun a =>
    Fin.addCases (fun b => Or.inl ⟨b, rfl, Fin.append_left _ _ b⟩)
      (fun j => Or.inr ⟨j, rfl, Fin.append_right _ _ j⟩) a
  have hdisc : ∀ j t, ‖(T.circle j t).1‖ < 1 := fun j t =>
    mem_ball_zero_iff.1 (T.circle_mem_openCylinder j t).1
  have hcs : ∀ i s, closedStrand E i s ∈ closureMap '' E.carrier 0 := fun i s =>
    E.mem_image_carrier_iff.2 ⟨_, _, rfl⟩
  have h2π : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hsc : ∀ j, ContDiff ℝ ∞ fun t => T.circle j ((2 * Real.pi)⁻¹ * t) := fun j =>
    (T.circle_contDiff j).comp (contDiff_const.mul contDiff_id)
  have hsmooth : ∀ a, ContDiff ℝ ∞ (C a) := fun a => by
    rcases hcase a with ⟨b, -, h⟩ | ⟨j, -, h⟩ <;> rw [h]
    exacts [contDiff_closedStrand E _, contDiff_closureMap.comp (hsc j)]
  have hperiod : ∀ a, Function.Periodic (C a) (2 * Real.pi) := fun a => by
    rcases hcase a with ⟨b, -, h⟩ | ⟨j, -, h⟩ <;> rw [h]
    · exact periodic_closedStrand E _
    · intro t
      rw [closedCircle, closedCircle, mul_add, inv_mul_cancel₀ (by positivity),
        T.circle_periodic j]
  have himm : ∀ a t, deriv (C a) t ≠ 0 := fun a t => by
    rcases hcase a with ⟨b, -, h⟩ | ⟨j, -, h⟩ <;> rw [h]
    · exact deriv_closedStrand_ne_zero E _ t
    · refine deriv_closureMap_comp_ne_zero (e := fun t => T.circle j ((2 * Real.pi)⁻¹ * t))
        ((hsc j).differentiable (by simp) t) (hdisc j _) ?_
      rw [deriv_comp_mul_left (2 * Real.pi)⁻¹ (T.circle j)]
      exact smul_ne_zero h2π (T.circle_deriv_ne_zero j _)
  have hembed : ∀ a b s t, C a s = C b t → a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro a b s t
    rcases hcase a with ⟨a', rfl, h⟩ | ⟨j, rfl, h⟩ <;>
      rcases hcase b with ⟨b', rfl, h'⟩ | ⟨j', rfl, h'⟩ <;> rw [h, h'] <;> intro e
    · obtain ⟨rfl, hk⟩ := closedStrand_eq_imp E hf e
      exact ⟨rfl, hk⟩
    · exact absurd (e ▸ hcs _ s) (hdisj j' _)
    · exact absurd (e.symm ▸ hcs _ t) (hdisj j _)
    · obtain ⟨rfl, k, hk⟩ := circle_eq_of_closureMap_eq T e
      refine ⟨rfl, k, ?_⟩
      field_simp at hk
      linarith
  refine ⟨_, Link.ofContDiff C hsmooth hperiod himm hembed, fun a t => ?_, ?_, fun a => ?_⟩
  · show C a t ∈ thickenedAnnulus
    rcases hcase a with ⟨b, -, h⟩ | ⟨j, -, h⟩ <;> rw [h]
    exacts [closureMap_mem_thickenedAnnulus (E.mem_disc _ _ _),
      closureMap_mem_thickenedAnnulus (hdisc j _)]
  · refine Subset.antisymm (iUnion_subset fun a => ?_) (union_subset (fun q hq => ?_) ?_)
    · rintro _ ⟨t, rfl⟩
      show C a t ∈ _
      rcases hcase a with ⟨b, -, h⟩ | ⟨j, -, h⟩ <;> rw [h]
      exacts [Or.inl (hcs _ _), Or.inr ⟨_, mem_iUnion.2 ⟨j, _, rfl⟩, rfl⟩]
    · obtain ⟨i, s, rfl⟩ := E.mem_image_carrier_iff.1 hq
      obtain ⟨b, ⟨k, hk⟩, -⟩ := hf i
      refine mem_iUnion.2 ⟨Fin.castAdd c b,
        ((Function.minimalPeriod E.next (f b) : ℝ) / (2 * Real.pi))⁻¹ * (s + k), ?_⟩
      show C _ _ = _
      rw [hC, Fin.append_left, closedStrand, mul_inv_cancel_left₀ (div_ne_zero
        (Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne') (by positivity)), E.point_add_int, hk]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      refine mem_iUnion.2 ⟨Fin.natAdd _ j, 2 * Real.pi * t, ?_⟩
      show C _ _ = _
      rw [hC, Fin.append_right, closedCircle, inv_mul_cancel_left₀ (by positivity)]
  · rcases hcase a with ⟨b, -, h⟩ | ⟨j, -, h⟩
    exacts [Or.inl ⟨f b, h⟩, Or.inr ⟨j, h⟩]

variable {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- A link of closed strands and circles runs along the arcs in their directions. -/
theorem runsAlong_arc (hT : T.IsUpwardOriented)
    (hD : D.family.carrier 0 = ⋃ i, T.arc i '' Icc (0 : ℝ) 1)
    (hdisj : ∀ j t, closureMap (T.circle j t) ∉ closureMap '' D.strandFamily.carrier 0)
    (hL : ∀ a, (∃ i, L a = closedStrand D.strandFamily i) ∨ ∃ j, L a = closedCircle T.circle j)
    (i : Fin n) : BalancedTangle.RunsAlong L (closureMap ∘ T.arc i) (Ioo 0 1) := by
  intro t ht k s hks
  have htI := Ioo_subset_Icc_self ht
  have hop := T.arc_mem_openCylinder i t ht
  rcases hL k with ⟨r, hr⟩ | ⟨j, hj⟩
  swap
  · refine absurd ?_ (hdisj j ((2 * Real.pi)⁻¹ * s))
    rw [D.image_carrier_zero, hD]
    exact ⟨_, mem_iUnion.2 ⟨i, t, htI, rfl⟩, ((congrFun hj s).symm.trans hks).symm⟩
  set a : ℝ := (Function.minimalPeriod D.strandFamily.next r : ℝ) / (2 * Real.pi)
  have ha0 : 0 < a := div_pos (Nat.cast_pos.2 (minimalPeriod_pos _ _)) (by positivity)
  set i' := (D.strandFamily.next ^ ⌊a * s⌋) r with hi'
  set y := Int.fract (a * s)
  have hyI : y ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have he : D.curve 0 i' y = T.arc i t :=
    eq_of_closureMap_eq (D.strandFamily.mem_disc 0 i' y) (T.norm_arc_lt i htI)
      (D.strandFamily.height_mem 0 i' y hyI) (Ioo_subset_Ico_self hop.2)
      ((D.strandFamily.point_eq_point_key 0 r (a * s)).symm.trans
        ((congrFun hr s).symm.trans hks))
  have hy' : y ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hyI.1 fun h0 => ?_, hyI.2⟩
    rw [← h0] at he
    exact hop.2.1.ne ((height_curve_ends D i').1.symm.trans (congrArg Prod.snd he))
  obtain ⟨q, hq, l, t', ht', het, hd⟩ := exists_arc_direction D hT hD i' hy'
  obtain ⟨rfl, rfl⟩ := T.arc_injective l i t' ht' t htI (het.symm.trans he)
  have hγ : DifferentiableAt ℝ (T.arc l) t' := (T.arc_contDiff l).differentiable (by simp) _
  have hF : DifferentiableAt ℝ closureMap (T.arc l t') :=
    contDiff_closureMap.differentiable (by simp) _
  have hp : HasDerivAt (D.strandFamily.point 0 i') (q • deriv (closureMap ∘ T.arc l) t') y := by
    rw [fderiv_comp_deriv t' hF hγ, ← map_smul]
    exact hF.hasFDerivAt.comp_hasDerivAt_of_eq y hd het.symm
  have hshift : D.strandFamily.point 0 r =
      fun z => D.strandFamily.point 0 i' (z - ⌊a * s⌋) := funext fun z => by
    rw [hi', ← D.strandFamily.point_add_int, sub_add_cancel]
  have hp' : HasDerivAt (D.strandFamily.point 0 r) (q • deriv (closureMap ∘ T.arc l) t')
      (a * s) := by
    rw [hshift]
    exact HasDerivAt.comp_sub_const (a * s) _ hp
  rw [hr, show closedStrand D.strandFamily r = fun z => D.strandFamily.point 0 r (a * z) from rfl,
    deriv_comp_mul_left, hp'.deriv, smul_smul]
  exact SameRay.sameRay_pos_smul_left _ (mul_pos ha0 hq)

/-- A link of closed strands and circles runs along the circles in their directions. -/
theorem runsAlong_circle {E : StrandFamily n}
    (hdisj : ∀ j x, closureMap (T.circle j x) ∉ closureMap '' E.carrier 0)
    (hL : ∀ a, (∃ i, L a = closedStrand E i) ∨ ∃ j, L a = closedCircle T.circle j)
    (j : Fin c) : BalancedTangle.RunsAlong L (closureMap ∘ T.circle j) univ := by
  intro t _ k s hks
  rcases hL k with ⟨r, hr⟩ | ⟨j', hj'⟩
  · exact absurd (E.mem_image_carrier_iff.2 ⟨r, _, (congrFun hr s).symm.trans hks⟩) (hdisj j t)
  obtain ⟨rfl, q, hq⟩ := circle_eq_of_closureMap_eq T ((congrFun hj' s).symm.trans hks)
  set f := closureMap ∘ T.circle j'
  have hfp : (fun z => f (z + q)) = f := funext fun z => congrArg closureMap
    (by simpa using (T.circle_periodic j').int_mul q z)
  have hdq : deriv f ((2 * Real.pi)⁻¹ * s) = deriv f t := by
    conv_rhs => rw [← hfp, deriv_comp_add_const]
    rw [show t + (q : ℝ) = (2 * Real.pi)⁻¹ * s by linarith]
  rw [hj', show closedCircle T.circle j' = fun z => f ((2 * Real.pi)⁻¹ * z) from rfl,
    deriv_comp_mul_left, hdq]
  exact SameRay.sameRay_pos_smul_left _ (by positivity)

end TangleClosure

end FurtherTheory
