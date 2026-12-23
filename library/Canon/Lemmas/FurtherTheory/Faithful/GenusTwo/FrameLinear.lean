/-
The coordinates of a moving frame are homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameOperator

/-!
# Moving frames as homogeneous coordinates

If the moduli space has homogeneous coordinates for the complex structure of one point of
Teichmüller space, the sections of a moving frame over this point are homogeneous coordinates too:
they are linear functions of the given ones.

## Main results

* `FurtherTheory.Faithful.ProjectiveFrame.dense_eval_ne_zero`
* `FurtherTheory.Faithful.IsMovingFrame.exists_projectiveFrame`
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The zeros of a homogeneous polynomial in the coordinates are nowhere dense. -/
theorem ProjectiveFrame.dense_eval_ne_zero {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh m)
    (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {k : ℕ} {P : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    Dense {p | MvPolynomial.eval (F.toFun p) P ≠ 0} := by
  set S := closure {p | MvPolynomial.eval (F.toFun p) P ≠ 0} with hS
  have hclosed : IsClosed ((fun q : ℂ × Q.Total => q.1 • F.toFun q.2) '' (Set.univ ×ˢ S)) :=
    isClosedMap_smul F.continuous_toFun F.ne_zero _ (isClosed_univ.prod isClosed_closure)
  have hall : (fun q : ℂ × Q.Total => q.1 • F.toFun q.2) '' (Set.univ ×ˢ S) = Set.univ := by
    rw [← hclosed.closure_eq]
    refine (Dense.mono ?_ (FurtherTheory.Faithful.dense_eval_ne_zero h0)).closure_eq
    intro z hz
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
    refine ⟨(a, p), ⟨trivial, subset_closure fun hp => hz ?_⟩, rfl⟩
    rw [eval_smul_of_isHomogeneous hP, hp, mul_zero]
  refine dense_closure.1 (F.dense_base.mono fun p hp => ?_)
  obtain ⟨⟨a, q⟩, ⟨-, hq⟩, hqp⟩ := hall.symm ▸ Set.mem_univ (F.toFun p)
  have hqp' : F.toFun p = a • F.toFun q := hqp.symm
  obtain ⟨c, rfl⟩ := (Q.proj_eq_iff q p).1 (F.proj_eq q p a (fun h0 => hp (by
    rw [hqp', Pi.smul_apply, h0, smul_zero])) hqp').symm
  have hmaps : Set.MapsTo (fun x : Q.Total => c • x) {p | MvPolynomial.eval (F.toFun p) P ≠ 0}
      {p | MvPolynomial.eval (F.toFun p) P ≠ 0} := fun x hx h1 => hx (by
    rw [F.toFun_smul hm c x, eval_smul_of_isHomogeneous hP, h1, mul_zero])
  exact hmaps.closure (continuous_const_smul c) hq

variable {C : TeichmullerCoordinates g N} {W : Set (EuclideanSpace ℝ (Fin N))}
  {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}

/-- Where the moduli space has homogeneous coordinates `F`, the coordinates of a moving frame are
homogeneous coordinates in the same sense. -/
theorem IsMovingFrame.exists_projectiveFrame (hZ : IsMovingFrame Q C W Z)
    (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ W) (F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) m) :
    ∃ F' : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) m, F'.toFun = Z y := by
  choose A hA hAZ using fun a => F.exists_isHomogeneous hm (hZ.mem_verlindeFibre y hy a)
  choose B hB hBZ using fun a => hZ.exists_isHomogeneous y hy 1 _ (F.mem_verlindeFibre a)
  have hc : ∀ (R : MvPolynomial (Fin m) ℂ) {f : Q.Total → Fin m → ℂ}, Continuous f →
      Continuous fun p => MvPolynomial.eval (f p) R := fun R _ hf =>
    (MvPolynomial.continuous_eval R).comp hf
  have hAZ' : ∀ a p, Z y p a = MvPolynomial.eval (F.toFun p) (A a) := fun a => congrFun <|
    Continuous.ext_on (F.dense_irreducible hm)
      ((continuous_apply a).comp (hZ.continuous_frame y hy)) (hc _ F.continuous_toFun)
      fun q hq => hAZ a ⟨q, hq⟩
  have hBZ' : ∀ a p, F.toFun p a = MvPolynomial.eval (Z y p) (B a) := fun a => congrFun <|
    Continuous.ext_on (F.dense_irreducible hm)
      ((continuous_apply a).comp F.continuous_toFun) (hc _ (hZ.continuous_frame y hy))
      fun q hq => hBZ a ⟨q, hq⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hZ.ne_zero y hy (Classical.arbitrary (IrrTotal Q)).1)
  have hAj : A j ≠ 0 := fun h => hj (by rw [hAZ', h, map_zero, Pi.zero_apply])
  obtain ⟨l, P, hP, hPl, hP0⟩ := F.exists_equation
  have hev : ∀ z, MvPolynomial.eval z (MvPolynomial.aeval B P) =
      MvPolynomial.eval (fun a => MvPolynomial.eval z (B a)) P := fun z => by
    simpa only [MvPolynomial.aeval_eq_eval] using
      MvPolynomial.comp_aeval_apply B (MvPolynomial.aeval z) P
  refine ⟨{
    toFun := Z y
    base := j
    continuous_toFun := hZ.continuous_frame y hy
    mem_verlindeFibre := hZ.mem_verlindeFibre y hy
    ne_zero := hZ.ne_zero y hy
    dense_base := by
      simp only [hAZ']
      exact F.dense_eval_ne_zero hm (hA j) hAj
    proj_eq := fun p q a _ h => hZ.proj_eq y hy p q a h
    dproj_eq_zero := fun p v a _ h => hZ.dproj_eq_zero y hy p v a (funext fun i => by
      rw [hZ.mfderiv_frame_apply hy, h, Pi.smul_apply, smul_eq_mul])
    exists_polynomial := ⟨_, MvPolynomial.aeval B P, fun h => hP (MvPolynomial.funext fun w => ?_),
      hPl.aeval B hB, fun p hp _ => ?_⟩ }, rfl⟩
  · obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm w
    rw [eval_smul_of_isHomogeneous hPl, funext fun a => hBZ' a p, ← hev, h, map_zero, mul_zero,
      map_zero]
  · rw [hev, ← funext fun a => hBZ' a p]
    by_contra h
    exact hp (hP0 1 p (by rwa [one_smul])).2.1

end FurtherTheory.Faithful

end
