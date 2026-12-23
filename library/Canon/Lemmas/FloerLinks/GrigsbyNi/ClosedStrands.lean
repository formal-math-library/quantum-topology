/-
The link of a strand family and further closed curves.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Knot.TangleClosure.StrandFamily

/-!
# The link of closed strands and circles

The strands of one member of a strand family close to one curve for each cycle of the permutation
of the strands.  Together with disjoint closed curves they form an annular link.

## Main results

* `FloerLinks.GrigsbyNi.exists_link_strands_circles`: the link.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot Braid.ClosedBraid

variable {n : ℕ} (E : StrandFamily n)

/-- The closed curve of the strands through one slot: as many turns as the period of the slot. -/
def closedStrand (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  E.point 0 i ((Function.minimalPeriod E.next i : ℝ) / (2 * Real.pi) * t)

/-- A closed strand is periodic. -/
theorem periodic_closedStrand (i : Fin n) :
    Function.Periodic (closedStrand E i) (2 * Real.pi) := fun t => by
  have h : (Function.minimalPeriod E.next i : ℝ) / (2 * Real.pi) * (t + 2 * Real.pi) =
      (Function.minimalPeriod E.next i : ℝ) / (2 * Real.pi) * t +
        ((Function.minimalPeriod E.next i : ℤ) : ℝ) := by
    field_simp
    push_cast
    ring
  rw [closedStrand, closedStrand, h, E.point_add_int, zpow_natCast, pow_minimalPeriod_apply]

/-- A closed strand is smooth. -/
theorem contDiff_closedStrand (i : Fin n) : ContDiff ℝ ∞ (closedStrand E i) :=
  (E.contDiff_point i).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))

/-- A closed strand is immersed. -/
theorem deriv_closedStrand_ne_zero (i : Fin n) (t : ℝ) : deriv (closedStrand E i) t ≠ 0 := by
  have h0 : (Function.minimalPeriod E.next i : ℝ) / (2 * Real.pi) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 (minimalPeriod_pos E.next i).ne') (by positivity)
  show deriv (fun t => E.point 0 i ((Function.minimalPeriod E.next i : ℝ) / (2 * Real.pi) * t)) t ≠ 0
  rw [deriv_comp_mul_left ((Function.minimalPeriod E.next i : ℝ) / (2 * Real.pi)) (E.point 0 i)]
  exact smul_ne_zero h0 (E.deriv_point_ne_zero _ _ _)

/-- Closed strands through base slots meet only trivially. -/
theorem closedStrand_eq_imp {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! a : Fin m, E.next.SameCycle (f a) k) {a b : Fin m} {s t : ℝ}
    (h : closedStrand E (f a) s = closedStrand E (f b) t) :
    a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hkey := (E.point_eq_iff 0 _ _ _ _).1 h
  set x := (Function.minimalPeriod E.next (f a) : ℝ) / (2 * Real.pi) * s
  set y := (Function.minimalPeriod E.next (f b) : ℝ) / (2 * Real.pi) * t
  have h1 : (E.next ^ ⌊x⌋) (f a) = (E.next ^ ⌊y⌋) (f b) := congrArg Prod.fst hkey
  have h2 : Int.fract x = Int.fract y := congrArg Prod.snd hkey
  have hk : (E.next ^ (-⌊y⌋ + ⌊x⌋)) (f a) = f b := by
    rw [zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
      zpow_zero, Equiv.Perm.one_apply]
  obtain rfl : a = b := eq_of_sameCycle_base hf ⟨_, hk⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨j, hj⟩ := minimalPeriod_dvd_of_zpow_apply E.next (f a) hk
  refine ⟨j, ?_⟩
  have hxy : x - y = ((-⌊y⌋ + ⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    linarith [Int.fract_add_floor x, Int.fract_add_floor y]
  rw [hj] at hxy
  push_cast at hxy
  have hd : (0 : ℝ) < Function.minimalPeriod E.next (f a) :=
    Nat.cast_pos.2 (minimalPeriod_pos E.next (f a))
  have hx : (Function.minimalPeriod E.next (f a) : ℝ) * (s - t) =
      Function.minimalPeriod E.next (f a) * (j * (2 * Real.pi)) := by
    have h2π : (2 * Real.pi) ≠ 0 := by positivity
    have e : x - y = (Function.minimalPeriod E.next (f a) : ℝ) / (2 * Real.pi) * (s - t) := by
      simp only [x, y]; ring
    rw [e, div_mul_eq_mul_div, div_eq_iff h2π] at hxy
    linear_combination hxy
  exact mul_left_cancel₀ hd.ne' hx

/-- A closed curve of period `1` in the cylinder, run with period `2π`. -/
def closedCircle {c : ℕ} (γ : Fin c → ℝ → ℂ × ℝ) (j : Fin c) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  closureMap (γ j ((2 * Real.pi)⁻¹ * t))

/-- **The link of closed strands and circles.**  Closed curves of period `1` in the open disc
times `(0, 1)`, embedded and missing the strands of the member at time `0`, form with the closed
strands an annular link. -/
theorem exists_link_strands_circles {c : ℕ} (γ : Fin c → ℝ → ℂ × ℝ)
    (hγ : ∀ j, ContDiff ℝ ∞ (γ j)) (hper : ∀ j, Function.Periodic (γ j) 1)
    (hderiv : ∀ j t, deriv (γ j) t ≠ 0) (hmem : ∀ j t, γ j t ∈ openCylinder)
    (hinj : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (hdisj : ∀ j t, closureMap (γ j t) ∉ closureMap '' E.carrier 0) :
    ∃ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), L.IsAnnular ∧
      L.carrier = closureMap '' E.carrier 0 ∪ closureMap '' ⋃ j, range (γ j) := by
  have hf := existsUnique_sameCycle_cycleMin E.next
  set f := cycleMin E.next
  have hdisc : ∀ j t, ‖(γ j t).1‖ < 1 := fun j t => mem_ball_zero_iff.1 (hmem j t).1
  have hIco : ∀ j t, (γ j t).2 ∈ Ico (0 : ℝ) 1 := fun j t =>
    Ioo_subset_Ico_self (hmem j t).2
  have h2π : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hcs : ∀ i s, closedStrand E i s ∈ closureMap '' E.carrier 0 := fun i s =>
    E.mem_image_carrier_iff.2 ⟨_, _, rfl⟩
  set curve : Fin (numCycles E.next + c) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.addCases (fun a => closedStrand E (f a)) (fun j => closedCircle γ j) with hcurve
  have hsmooth : ∀ a, ContDiff ℝ ∞ (curve a) := fun a => Fin.addCases
    (fun a => by simpa [hcurve] using contDiff_closedStrand E (f a))
    (fun j => by
      simp only [hcurve, Fin.addCases_right]
      exact contDiff_closureMap.comp ((hγ j).comp (contDiff_const.mul contDiff_id))) a
  have hperiod : ∀ a, Function.Periodic (curve a) (2 * Real.pi) := fun a => Fin.addCases
    (fun a => by simpa [hcurve] using periodic_closedStrand E (f a))
    (fun j t => by
      simp only [hcurve, Fin.addCases_right, closedCircle]
      rw [mul_add, inv_mul_cancel₀ (by positivity), hper j]) a
  have himm : ∀ a t, deriv (curve a) t ≠ 0 := fun a t => Fin.addCases
    (fun a => by simpa [hcurve] using deriv_closedStrand_ne_zero E (f a) t)
    (fun j => by
      simp only [hcurve, Fin.addCases_right]
      show deriv (fun t => closureMap (γ j ((2 * Real.pi)⁻¹ * t))) t ≠ 0
      refine deriv_closureMap_comp_ne_zero (e := fun t => γ j ((2 * Real.pi)⁻¹ * t))
        (((hγ j).comp (contDiff_const.mul contDiff_id)).differentiable (by simp) t) (hdisc j _) ?_
      rw [deriv_comp_mul_left (2 * Real.pi)⁻¹ (γ j)]
      exact smul_ne_zero h2π (hderiv j _)) a
  have hembed : ∀ a b s t, curve a s = curve b t →
      a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro a b s t
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [hcurve, Fin.addCases_left]
        intro h
        obtain ⟨rfl, hk⟩ := closedStrand_eq_imp E hf h
        exact ⟨rfl, hk⟩
      | right j =>
        simp only [hcurve, Fin.addCases_left, Fin.addCases_right]
        exact fun h => absurd (h ▸ hcs (f a) s) (hdisj j _)
    | right j =>
      induction b using Fin.addCases with
      | left b =>
        simp only [hcurve, Fin.addCases_left, Fin.addCases_right]
        exact fun h => absurd (h.symm ▸ hcs (f b) t) (hdisj j _)
      | right j' =>
        simp only [hcurve, Fin.addCases_right, closedCircle]
        intro h
        have h' := eq_of_closureMap_eq (hdisc j _) (hdisc j' _) (hIco j _) (hIco j' _) h
        have hj : ∀ j x, γ j x = γ j (Int.fract x) := fun j x => by
          conv_lhs => rw [← Int.fract_add_floor x]
          have := (hper j).int_mul ⌊x⌋ (Int.fract x)
          simpa using this
        rw [hj j, hj j'] at h'
        obtain ⟨rfl, hfr⟩ := hinj j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h'
        obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 hfr
        refine ⟨rfl, k, ?_⟩
        field_simp at hk
        linarith
  refine ⟨_, Link.ofContDiff curve hsmooth hperiod himm hembed, fun a t => ?_, ?_⟩
  · show curve a t ∈ thickenedAnnulus
    induction a using Fin.addCases with
    | left a =>
      simp only [hcurve, Fin.addCases_left]
      exact closureMap_mem_thickenedAnnulus (E.mem_disc _ _ _)
    | right j =>
      simp only [hcurve, Fin.addCases_right]
      exact closureMap_mem_thickenedAnnulus (hdisc j _)
  refine Subset.antisymm (iUnion_subset fun a => ?_) (union_subset ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    show curve a t ∈ _
    induction a using Fin.addCases with
    | left a =>
      simp only [hcurve, Fin.addCases_left]
      exact Or.inl (hcs _ _)
    | right j =>
      simp only [hcurve, Fin.addCases_right]
      exact Or.inr ⟨_, mem_iUnion.2 ⟨j, _, rfl⟩, rfl⟩
  · intro q hq
    obtain ⟨i, s, rfl⟩ := E.mem_image_carrier_iff.1 hq
    obtain ⟨a, ⟨k, hk⟩, -⟩ := hf i
    refine mem_iUnion.2 ⟨Fin.castAdd c a,
      ((Function.minimalPeriod E.next (f a) : ℝ) / (2 * Real.pi))⁻¹ * (s + k), ?_⟩
    show curve _ _ = _
    simp only [hcurve, Fin.addCases_left, closedStrand]
    rw [mul_inv_cancel_left₀ (div_ne_zero (Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne')
      (by positivity)), E.point_add_int, hk]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨Fin.natAdd _ j, 2 * Real.pi * t, ?_⟩
    show curve _ _ = _
    simp only [hcurve, Fin.addCases_right, closedCircle]
    rw [inv_mul_cancel_left₀ (by positivity)]

end GrigsbyNi

end FloerLinks
