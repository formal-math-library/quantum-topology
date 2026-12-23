/-
Stabilisation and a straight strand in the plane, by the crossing and curl relations alone.
-/
import Canon.Lemmas.Homfly.CrossingCurlForms
import Canon.Lemmas.Homfly.SplitCircleSkein
import Canon.Lemmas.Homfly.PlaneValue.Twist

/-!
# A circle beside a closed braid by the crossing and curl relations alone

A stabilisation of a closed braid is a curl, and the crossing relation between the two
stabilisations and the braid with one straight strand more gives this strand the value
`(v⁻¹ - v) / z`.  No relation of a circle is used, so there has to be a strand to stabilise on.

## Main results

* `Homfly.CrossingCurlSkein.proj_turnedClass`: a change of framing is a power of `x v⁻¹`.
* `Homfly.CrossingCurlSkein.proj_stabilised`: a stabilisation is `(x v⁻¹)^±1`.
* `Homfly.CrossingCurlSkein.smul_proj_inclSucc`: a straight strand beside a non-empty closed
  braid is worth `(v⁻¹ - v) / z`.
-/

noncomputable section

namespace Homfly.CrossingCurlSkein

open Set AnnulusLoop
open Braid (BraidGroup strandPerm IsConfLoop ConfHomotopic)
open Braid.ClosedBraid (cycleMin isConfLoop_strandPos existsUnique_sameCycle_cycleMin)

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- A field with the turns `K` multiplies the class of a loop by `(x v⁻¹) ^ (∑ a, K a)`, by the
curl relation alone. -/
theorem proj_turnedClass {F : Set ℂ} {hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F} {n : ℕ}
    {π : Equiv.Perm (Fin n)} {r h' : Fin n → ℝ → ℝ} {K : Fin n → ℤ} {α : Fin n → ℝ → ℝ}
    (h : IsConfLoop π r h') (hα : IsTurning π K α) :
    proj F x v z (Finsupp.single (turnedClass hF h hα) 1) =
      (((x * v⁻¹) ^ (∑ a, K a) : Rˣ) : R) •
        proj F x v z (Finsupp.single (loopClass hF h) 1) := by
  classical
  let G : (Fin n → ℤ) → CrossingCurlSkein F x v z := fun L =>
    proj F x v z (Finsupp.single (turnedClass hF h (isTurning_stdTurning π L)) 1)
  have hG : ∀ {L : Fin n → ℤ} {β : Fin n → ℝ → ℝ} (hβ : IsTurning π L β),
      proj F x v z (Finsupp.single (turnedClass hF h hβ) 1) = G L := fun hβ => by
    rw [turnedClass_eq_of_confHomotopic (ConfHomotopic.refl h) h h hβ (isTurning_stdTurning π _)]
  have hstep : ∀ L a, G (L + Pi.single a 1) = ((x * v⁻¹ : Rˣ) : R) • G L := fun L a => by
    rw [← hG ((isTurning_stdTurning π L).add (isTurning_bumpTurning π a)), ← sub_eq_zero,
      ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, ← map_sub, proj_eq_zero_iff,
      Units.val_mul]
    exact Submodule.subset_span (single_turnedClass_add_single_mem x v z h L a)
  have hpow : ∀ (a : Fin n) (j : ℤ) L,
      G (L + Pi.single a j) = (((x * v⁻¹) ^ j : Rˣ) : R) • G L := fun a j => by
    induction j using Int.induction_on with
    | zero => intro L; simp
    | succ i ih =>
      intro L
      rw [Pi.single_add, ← add_assoc, hstep, ih, smul_smul, ← Units.val_mul, zpow_add_one,
        mul_comm]
    | pred i ih =>
      intro L
      have e := hstep (L + Pi.single a (-(i : ℤ) - 1)) a
      rw [add_assoc, ← Pi.single_add, sub_add_cancel, ih L] at e
      have e' := congrArg (fun y => (((x * v⁻¹)⁻¹ : Rˣ) : R) • y) e
      simp only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at e'
      rw [← e', zpow_sub_one, mul_comm]
  have hsum : ∀ s : Finset (Fin n),
      G (∑ a ∈ s, Pi.single a (K a)) = (((x * v⁻¹) ^ (∑ a ∈ s, K a) : Rˣ) : R) • G 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm _ (∑ b ∈ s, Pi.single b (K b)),
        hpow, ih, smul_smul, ← Units.val_mul, ← zpow_add]
  rw [hG hα, ← turnedClass_eq_loopClass h (isTurning_stdTurning π 0), hG, ← hsum Finset.univ,
    Finset.univ_sum_single K]

/-- A stabilisation of a closed braid in the plane is `x v⁻¹` times the braid for a positive
crossing and `x⁻¹ v` for a negative one, by the curl relation alone. -/
theorem proj_stabilised {n : ℕ} (β : BraidGroup n) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n)
    (b : Bool) :
    proj univ x v z (Finsupp.single (braidClass mem_interior_univ
        (BraidGroup.inclSucc n β * if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)) 1) =
      (((x * v⁻¹) ^ (if b then (1 : ℤ) else -1) : Rˣ) : R) •
        proj univ x v z (Finsupp.single (braidClass mem_interior_univ β) 1) := by
  obtain ⟨w, rfl⟩ := exists_word β
  have h₀ := Braid.ClosedBraid.isClosedBraidFrom_closedBraid w (cycleMin (strandPerm w))
    (existsUnique_sameCycle_cycleMin _)
  have hb : Braid.IsBraided _ := Braid.IsClosedBraid.isBraided ⟨_, h₀⟩
  obtain ⟨L', hL', hiso⟩ := h₀.exists_isotopic_stabilised i hi b
  have hb' : Braid.IsBraided L' := Braid.IsClosedBraid.isBraided ⟨_, hL'⟩
  obtain ⟨K', hK', hiso'⟩ :=
    (Braid.upright L' hb').exists_isotopic_of_link_isotopic hiso.symm
  obtain ⟨k, hk⟩ := K'.exists_isotopic_twist (Braid.upright _ hb) fun j t => by
    rw [hK']
    rfl
  obtain ⟨K, -, hK⟩ := exists_mk_ofFramedLink_twist_eq h₀ hb k
  have e : braidClass mem_interior_univ (BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w)) *
        if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) =
      turnedClass mem_interior_univ (isConfLoop_strandPos w)
        (isTurning_stdTurning (strandPerm w) K) := by
    rw [← Braid.BraidGroup.mk_map_liftLetter_append, ← hK,
      ← mk_ofFramedLink_eq_of_isotopicB (hiso'.trans hk), mk_ofFramedLink_upright hL' hb']
  -- the number of turns is read off from the writhe
  have hsum : ∑ a, K a = if b then (1 : ℤ) else -1 := by
    obtain ⟨f, hf⟩ := exists_writheForm (F := (univ : Set ℂ)) (Units.mk0 (2 : ℚ) two_ne_zero) 1
      (z := (0 : ℚ)) (by simp)
    have e' := congrArg (fun q => f (ClosedSkein.proj univ _ _ _ (Finsupp.single q 1))) e
    simp only [AnnulusLoop.proj_turnedClass, map_smul, smul_eq_mul] at e'
    rw [← Braid.BraidGroup.mk_map_liftLetter_append, braidClass_mk] at e'
    change f (ClosedSkein.mk _ _ _ _) = _ * f (ClosedSkein.mk _ _ _ _) at e'
    rw [hf, hf, writhe_curves_strandPos, writhe_curves_strandPos,
      Braid.BraidGroup.mk_map_liftLetter_append, map_mul, BraidGroup.exponentSum_inclSucc] at e'
    simp only [inv_one, mul_one, ← Units.val_mul, ← zpow_add] at e'
    have e'' := Units.ext e'
    have h2 : ∀ p q : ℤ, (Units.mk0 (2 : ℚ) two_ne_zero) ^ p =
        (Units.mk0 (2 : ℚ) two_ne_zero) ^ q → p = q := fun p q h =>
      zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)
        (by simpa using congrArg Units.val h)
    have e3 := h2 _ _ e''
    cases b <;> simp [BraidGroup.exponentSum] at e3 ⊢ <;> omega
  rw [e, proj_turnedClass, hsum, braidClass_mk]
  rfl

/-- By the crossing and curl relations alone, a straight strand beside a closed braid with at
least one strand is worth `(v⁻¹ - v) / z`: this is the relation of the null-homotopic circle,
derived where the diagram has a strand. -/
theorem smul_proj_inclSucc {n : ℕ} (hn : 0 < n) (β : BraidGroup n) :
    z • proj univ x v z (Finsupp.single (braidClass mem_interior_univ
        (BraidGroup.inclSucc n β)) 1) =
      ((↑v⁻¹ : R) - v) • proj univ x v z (Finsupp.single (braidClass mem_interior_univ β) 1) := by
  let i : Fin (n + 1 - 1) := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ep, em, ez⟩ :=
    exists_crossing_triple (F := univ) (hF := mem_interior_univ) i (BraidGroup.inclSucc n β)
  have h := proj_eq_zero_iff.2 (Submodule.subset_span
    (Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, rfl⟩ :
      Finsupp.single (Quot.mk _ Tp) (↑x⁻¹ : R) - Finsupp.single (Quot.mk _ Tm) (x : R) -
        Finsupp.single (Quot.mk _ Tz) z ∈
          skeinRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) x v z))
  rw [ep, em, ez, braidClass_mul_comm, braidClass_mul_comm _ (BraidGroup.σ i)⁻¹] at h
  have scale : ∀ (c : R) (q : Quot (FramedCurves.Isotopic (IsSurfaceTangle (univ : Set ℂ) ∅ ∅))),
      proj univ x v z (Finsupp.single q c) = c • proj univ x v z (Finsupp.single q 1) :=
    fun c q => by rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [map_sub, scale (↑x⁻¹ : R), scale (x : R), scale z] at h
  have e1 := proj_stabilised x v z β i hi true
  have e2 := proj_stabilised x v z β i hi false
  simp only [if_true, Bool.false_eq_true, if_false] at e1 e2
  rw [e1, e2, smul_smul, smul_smul, sub_eq_zero] at h
  rw [← h, ← sub_smul]
  congr 1
  rw [zpow_one, zpow_neg_one, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul,
    Units.inv_mul_cancel_left, ← mul_assoc, mul_comm (x : R), mul_assoc, Units.mul_inv, mul_one]

end Homfly.CrossingCurlSkein
