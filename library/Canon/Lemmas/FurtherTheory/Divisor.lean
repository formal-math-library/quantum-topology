import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation

/-!
# Divisors on an affine scheme

For an element `p` of a commutative algebra `A` the complex `p : A → A` is a semifree module over
`A`. If `p` is no zero divisor, it resolves the functions `A / p` on the divisor `p = 0`, and its
extensions by itself are the classes of the maps `e₁ ↦ c e₀`.

* `FurtherTheory.Divisor.functions p`: the complex;
* `FurtherTheory.Divisor.homClass_eq_zero_iff_dvd`: the class of `e₁ ↦ c e₀` vanishes exactly when
  `p` divides `c`.
-/

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.DGModule

namespace FurtherTheory.Divisor

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (p : A)

/-- The differential of the complex `p : A → A` on the generators `e₀` and `e₁`. -/
noncomputable def differential (p : (CommDGAlgCat.ofAlgebra k A).obj.carrier) (i : Fin 2) :
    Fin 2 →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier :=
  if i = 1 then Finsupp.single 0 p else 0

theorem extendD_differential (p : (CommDGAlgCat.ofAlgebra k A).obj.carrier)
    (y : Fin 2 →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier) :
    SemifreeModule.extendD (CommDGAlgCat.ofAlgebra k A).obj (differential p) y =
      Finsupp.single (0 : Fin 2) (y 1 * p) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, hy, hz, ← Finsupp.single_add, Finsupp.add_apply, add_mul]
  | single i a =>
    rw [SemifreeModule.extendD_single, Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero a)]
    fin_cases i
    · simp [differential]
    · simp [differential]

/-- The complex `p : A → A`, with a generator `e₁` of degree one whose differential is `p e₀`. -/
noncomputable def functions (k : Type) [CommRing k] [Algebra k A] (p : A) :
    SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj where
  basis := Fin 2
  degree i := i.val
  rank i := i.val
  differential := differential (k := k) p
  differential_mem i j := by
    fin_cases i
    · simp [differential]
    · fin_cases j
      · simpa [differential] using CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) p
      · simp [differential]
  rank_lt i j h := by
    fin_cases i
    · simp [differential] at h
    · fin_cases j
      · simp
      · simp [differential] at h
  differential_sq i := by
    rw [extendD_differential]
    fin_cases i <;> simp [differential]

variable {p}

/-- The coefficient at `e₀` of the value at `e₁` of a map of degree `-1`. -/
noncomputable def coefficient
    (f : (functions k p).toDGModule.carrier →+ (functions k p).toDGModule.carrier) : A :=
  (show Fin 2 →₀ A from f (Finsupp.single 1 1 : Fin 2 →₀ A)) 0

/-- An element of `A` outside degree zero vanishes. -/
theorem eq_zero_of_mem {n : ℤ} (hn : n ≠ 0) {a : (CommDGAlgCat.ofAlgebra k A).obj.carrier}
    (ha : a ∈ (CommDGAlgCat.ofAlgebra k A).obj.deg n) : a = 0 :=
  CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn ha

variable (k p) in
/-- The map `e₀ ↦ c e₀`, `e₁ ↦ 0`. -/
noncomputable def scale (c : A) :
    (functions k p).toDGModule.carrier →+ (functions k p).toDGModule.carrier :=
  show (Fin 2 →₀ A) →+ (Fin 2 →₀ A) from
    AddMonoidHom.mk' (fun x => Finsupp.single 0 (c * x 0)) fun x y => by
      rw [← Finsupp.single_add, Finsupp.add_apply, mul_add]

theorem scale_mem (c : A) :
    scale k p c ∈ gradedHom (functions k p).toDGModule (functions k p).toDGModule 0 := by
  refine ⟨fun {m} (x : Fin 2 →₀ A) hx (i : Fin 2) => ?_, fun {e a} _ (x : Fin 2 →₀ A) => ?_⟩
  · rw [add_zero]
    change (Finsupp.single 0 (c * x 0) : Fin 2 →₀ A) i ∈ _
    obtain rfl | h := eq_or_ne i 0
    · have h := SetLike.GradedMul.mul_mem (A := (CommDGAlgCat.ofAlgebra k A).obj.deg)
        (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) c) (hx (0 : Fin 2))
      rw [Finsupp.single_eq_same]
      rwa [zero_add] at h
    · rw [Finsupp.single_eq_of_ne h]
      exact zero_mem _
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    change (Finsupp.single 0 (c * (a * x 0)) : Fin 2 →₀ A) = (a : A) • Finsupp.single 0 (c * x 0)
    rw [Finsupp.smul_single, smul_eq_mul, mul_left_comm]

/-- The class of `e₁ ↦ c e₀` vanishes exactly when `p` divides `c`. -/
theorem homClass_eq_zero_iff_dvd
    (f : homCycles (functions k p).toDGModule (functions k p).toDGModule (-1)) :
    homClass f = 0 ↔ p ∣ coefficient f.1 := by
  let d : (Fin 2 →₀ A) →+ (Fin 2 →₀ A) := (functions k p).toDGModule.d
  have hd : ∀ y, d y = Finsupp.single 0 (y 1 * p) := extendD_differential (k := k) p
  let f' : (Fin 2 →₀ A) →+ (Fin 2 →₀ A) := f.1
  rw [homClass_eq_zero_iff, neg_add_cancel]
  constructor
  · rintro ⟨g, hg, hf⟩
    let g' : (Fin 2 →₀ A) →+ (Fin 2 →₀ A) := g
    have h0 : g' (Finsupp.single 0 p) = p • g' (Finsupp.single 0 1) := by
      have h := hg.2 (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) p)
        ((functions k p).gen (0 : Fin 2)).val
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
      refine Eq.trans (congrArg g' ?_) h
      exact ((Finsupp.smul_single p (0 : Fin 2) (1 : A)).trans (by rw [smul_eq_mul, mul_one])).symm
    have h := DFunLike.congr_fun hf ((functions k p).gen (1 : Fin 2)).val
    rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul] at h
    have h1 : (d (g' (Finsupp.single 1 1)) - g' (d (Finsupp.single 1 1))) 0 =
      f' (Finsupp.single 1 1) 0 := congrArg (fun z : Fin 2 →₀ A => z 0) h
    rw [hd, hd, Finsupp.single_eq_same, one_mul, h0, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.smul_apply, smul_eq_mul] at h1
    exact ⟨g' (Finsupp.single 1 1) 1 - g' (Finsupp.single 0 1) 0, h1.symm.trans (by ring)⟩
  · rintro ⟨c, hc⟩
    have hc' : f' (Finsupp.single 1 1) 0 = p * c := hc
    have hg : homD (functions k p).toDGModule (functions k p).toDGModule 0 (scale k p (-c)) ∈
        gradedHom (functions k p).toDGModule (functions k p).toDGModule (-1) := by
      rw [← zero_sub (1 : ℤ)]
      exact homD_mem _ _ (scale_mem (-c))
    refine ⟨scale k p (-c), scale_mem _, (functions k p).gradedHom_ext hg f.2.1
      fun (i : Fin 2) => ?_⟩
    rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul]
    have hf : ∀ i j : Fin 2, i.val ≠ j.val + 1 → f' (Finsupp.single i 1) j = 0 := fun i j h =>
      eq_zero_of_mem (k := k) (n := i.val + -1 - j.val) (by omega)
        (f.2.1.1 ((functions k p).gen i).mem j)
    change d (Finsupp.single 0 (-c * (Finsupp.single i 1 : Fin 2 →₀ A) 0)) -
      (Finsupp.single 0 (-c * d (Finsupp.single i 1) 0) : Fin 2 →₀ A) = f' (Finsupp.single i 1)
    refine Finsupp.ext fun j => ?_
    rw [hd, hd, Finsupp.sub_apply]
    fin_cases i <;> fin_cases j
    · simp [hf]
    · simp [hf]
    · simpa [mul_comm] using hc'.symm
    · simp [hf]

end FurtherTheory.Divisor
