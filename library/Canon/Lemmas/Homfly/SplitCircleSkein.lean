/-
A circle beside a circle in the skein of the plane, by the two local relations alone.
-/
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Canon.Lemmas.Homfly.PlaneValue.Twist
import Canon.Lemmas.Homfly.Writhe.ClosedBraid
import Canon.Lemmas.Homfly.WritheForm
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation

/-!
# A circle beside a circle

The closures of `σ` and of `σ⁻¹` on two strands are one circle with one positive and one negative
turn of the field, so the crossing relation between them and the closure of two straight strands
gives the value `(v⁻¹ - v) / z` of a circle beside a circle.  No relation of a trivial circle is
used.

## Main results

* `Homfly.single_two_sub_single_one_mem`: the combination lies in the span of the crossing and
  curl relators.
-/

noncomputable section

namespace Homfly

open Set Function AnnulusLoop
open Braid (BraidGroup strandPerm IsClosedBraidFrom)
open Braid.ClosedBraid (cycleMin isConfLoop_strandPos existsUnique_sameCycle_cycleMin)

/-- The closure of one crossing on two strands is one circle with as many turns of the field as
the exponent of the crossing. -/
theorem braidClass_crossing_eq_turnedClass (b : Bool) :
    braidClass mem_interior_univ
        (if b then BraidGroup.σ (n := 2) 0 else (BraidGroup.σ (n := 2) 0)⁻¹) =
      turnedClass mem_interior_univ (isConfLoop_strandPos ([] : List (Fin (1 - 1) × Bool)))
        (isTurning_stdTurning (strandPerm ([] : List (Fin (1 - 1) × Bool)))
          fun _ => if b then 1 else -1) := by
  let w : List (Fin (1 - 1) × Bool) := []
  have h₀ := Braid.ClosedBraid.isClosedBraidFrom_closedBraid w (cycleMin (strandPerm w))
    (existsUnique_sameCycle_cycleMin _)
  obtain ⟨L', hL', hiso⟩ := h₀.exists_isotopic_stabilised (⟨0, by norm_num⟩ : Fin (1 + 1 - 1)) rfl b
  have hb : Braid.IsBraided _ := Braid.IsClosedBraid.isBraided ⟨_, h₀⟩
  have hb' : Braid.IsBraided L' := Braid.IsClosedBraid.isBraided ⟨_, hL'⟩
  obtain ⟨K', hK', hiso'⟩ :=
    (Braid.upright L' hb').exists_isotopic_of_link_isotopic hiso.symm
  obtain ⟨k, hk⟩ := K'.exists_isotopic_twist (Braid.upright _ hb) fun i t => by
    rw [hK']
    rfl
  obtain ⟨K, -, hK⟩ := exists_mk_ofFramedLink_twist_eq h₀ hb k
  have e : braidClass mem_interior_univ
      (if b then BraidGroup.σ (n := 2) 0 else (BraidGroup.σ (n := 2) 0)⁻¹) =
      turnedClass mem_interior_univ (isConfLoop_strandPos w)
        (isTurning_stdTurning (strandPerm w) K) := by
    rw [← hK, ← mk_ofFramedLink_eq_of_isotopicB (hiso'.trans hk), mk_ofFramedLink_upright hL' hb']
    congr 1
    rw [Braid.BraidGroup.mk_map_liftLetter_append]
    cases b <;> simp [w, ← FreeGroup.one_eq_mk]
  suffices hK1 : K = fun _ => if b then 1 else -1 by
    subst hK1
    exact e
  -- the number of turns is read off from the writhe
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨f, hf⟩ := exists_writheForm (F := (univ : Set ℂ)) (Units.mk0 (2 : ℚ) two_ne_zero) 1
    (z := (0 : ℚ)) (by simp)
  have e' := congrArg (fun q => f (ClosedSkein.proj univ _ _ _ (Finsupp.single q 1))) e
  simp only [proj_turnedClass, map_smul, smul_eq_mul] at e'
  rw [show (if b then BraidGroup.σ (n := 2) 0 else (BraidGroup.σ (n := 2) 0)⁻¹) =
      BraidGroup.mk 2 (FreeGroup.mk [(0, b)]) by cases b <;> rfl, braidClass_mk] at e'
  change f (ClosedSkein.mk _ _ _ _) = _ * f (ClosedSkein.mk _ _ _ _) at e'
  rw [hf, hf, writhe_curves_strandPos, writhe_curves_strandPos] at e'
  have hb2 : BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), b)]) =
      if b then BraidGroup.σ (n := 2) 0 else (BraidGroup.σ (n := 2) 0)⁻¹ := by cases b <;> rfl
  simp [hb2, w, ← FreeGroup.one_eq_mk] at e'
  rw [← e']
  cases b <;> simp [BraidGroup.exponentSum]

variable {R : Type*} [CommRing R]

/-- Two circles about the origin are `(v⁻¹ - v) / z` times one circle, by the crossing relation and
the curl relation alone. -/
theorem single_two_sub_single_one_mem (x v : Rˣ) (z : R) :
    Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 2)) z -
        Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 1)) ((↑v⁻¹ : R) - v) ∈
      Submodule.span R (skeinRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) x v z) := by
  let w : List (Fin (1 - 1) × Bool) := []
  have hc := isConfLoop_strandPos w
  have h1 : braidClass mem_interior_univ (1 : BraidGroup 1) = loopClass mem_interior_univ hc := by
    rw [show (1 : BraidGroup 1) = BraidGroup.mk 1 (FreeGroup.mk w) from (map_one _).symm,
      braidClass_mk]
    rfl
  have hstep : ∀ K : Fin 1 → ℤ,
      Finsupp.single (turnedClass (F := univ) mem_interior_univ hc
          (isTurning_stdTurning (strandPerm w) (K + Pi.single 0 1))) (1 : R) -
        Finsupp.single (turnedClass mem_interior_univ hc (isTurning_stdTurning (strandPerm w) K))
          ((x : R) * (v⁻¹ : Rˣ)) ∈
      skeinRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) x v z := fun K => by
    rw [turnedClass_eq_of_confHomotopic (Braid.ConfHomotopic.refl hc) hc hc
      (isTurning_stdTurning _ _) ((isTurning_stdTurning _ K).add (isTurning_bumpTurning _ 0))]
    exact single_turnedClass_add_single_mem x v z hc K 0
  have h0 : turnedClass mem_interior_univ hc (isTurning_stdTurning (strandPerm w) 0) =
      loopClass mem_interior_univ hc :=
    turnedClass_eq_loopClass hc _
  have hp := hstep 0
  have hm := hstep fun _ => -1
  rw [show (0 : Fin 1 → ℤ) + Pi.single 0 1 = fun _ => if true then 1 else -1 by
      ext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp,
    ← braidClass_crossing_eq_turnedClass true, h0, ← h1] at hp
  rw [show (fun _ : Fin 1 => (-1 : ℤ)) + Pi.single 0 1 = 0 by
      ext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp,
    h0, ← h1, show (fun _ : Fin 1 => (-1 : ℤ)) = fun _ => if false then 1 else -1 from rfl,
    ← braidClass_crossing_eq_turnedClass false] at hm
  obtain ⟨φ, Tp, Tm, Tz, hφ, hp', hm', hz', hpm, hpz, ep, em, ez⟩ :=
    exists_crossing_triple (n := 2) (F := univ) (hF := mem_interior_univ) (0 : Fin 1) 1
  rw [mul_one] at ep em
  have hc' : Finsupp.single (braidClass mem_interior_univ (BraidGroup.σ (n := 2) 0)) (↑x⁻¹ : R) -
      Finsupp.single (braidClass mem_interior_univ (BraidGroup.σ (n := 2) 0)⁻¹) (x : R) -
      Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 2)) z ∈
      skeinRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) x v z :=
    Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp', hm', hz', hpm, hpz, by rw [ep, em, ez]⟩
  simp only [if_true, Bool.false_eq_true, if_false] at hp hm
  refine Eq.subst (motive := (· ∈ _)) ?_ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span hc'))
      (Submodule.smul_mem _ (↑x⁻¹ : R) (Submodule.subset_span hp)))
    (Submodule.smul_mem _ ((x : R) * ↑(x * v⁻¹)⁻¹) (Submodule.subset_span hm)))
  simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Units.val_mul, mul_inv,
    inv_inv]
  have e1 : (↑x⁻¹ : R) * ((x : R) * ↑v⁻¹) = ↑v⁻¹ := x.inv_mul_cancel_left _
  have e2 : (x : R) * ((↑x⁻¹ : R) * v) = v := x.mul_inv_cancel_left _
  have e3 : (v : R) * ((x : R) * ↑v⁻¹) = x := by rw [mul_left_comm, v.mul_inv, mul_one]
  rw [e1, e2, e3, Finsupp.single_sub]
  abel

end Homfly

end
