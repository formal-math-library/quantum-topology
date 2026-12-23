/-
The cap of the field theory for `SL₃`: the group times the slice of the regular nilpotent.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBundle
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlThreeLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.KostantSlice
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SliceBundle
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The cap for `SL₃`

The forms `ξ ↦ tr (!![0, 1, 0; p, 0, 1; q, p, 0] ξ)` form a plane in the dual of the Lie algebra,
and `SL₃` times this plane is a symplectic subvariety of `T*SL₃`.  Its functions are the
polynomials in the two parameters with coefficients in the functions on the group.  The plane is
cut out by six affine functions of the fibre whose brackets form an invertible matrix along it, so
every function has a tangent extension.  Functions of the last column of the group commute.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.IsCapCoordinates Z ε`: the functions on the cap as
  polynomials in the parameters, with the action, the moment map and the bracket that is needed.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_cap`: the cap exists.
* `GarsideBaxter.MooreTachikawa.SlThree.finiteType_of_capEquiv`,
  `GarsideBaxter.MooreTachikawa.SlThree.isReduced_of_capEquiv`: its functions are of finite type
  and reduced.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open SlThree (Lie mat mat_injective mat_lie trace_mat)
open HopfAlgebra.SpecialLinearFunctions (entry)

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- Polynomials in the two parameters of the slice over the functions on the group. -/
abbrev CapFunctions : Type := MvPolynomial (Fin 2) (specialLinear 3).functions

/-- The slice point with parameters `p`. -/
def capForm (p : ℂ × ℂ) : Module.Dual ℂ Lie :=
  traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]

/-- The value of a slice point. -/
theorem capForm_apply (p : ℂ × ℂ) (ξ : Lie) :
    capForm p ξ = mat ξ 1 0 + mat ξ 2 1 + p.1 * (mat ξ 0 1 + mat ξ 1 2) + p.2 * mat ξ 0 2 := by
  change (!![0, 1, 0; p.1, 0, 1; p.2, p.1, 0] * mat ξ).trace = _
  simp [Matrix.trace_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  ring

/-- The value of a fibre coordinate along the slice, as a polynomial in the parameters. -/
def capFibre : Lie →ₗ[ℂ] CapFunctions where
  toFun ξ := algebraMap ℂ _ (mat ξ 1 0 + mat ξ 2 1) +
    algebraMap ℂ _ (mat ξ 0 1 + mat ξ 1 2) * MvPolynomial.X 0 +
      algebraMap ℂ _ (mat ξ 0 2) * MvPolynomial.X 1
  map_add' ξ η := by
    simp only [map_add, Matrix.add_apply]
    ring
  map_smul' c ξ := by
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def,
      map_mul, map_add]
    ring

/-- Restriction of functions to `SL₃` times the slice. -/
def restrictCap : (specialLinear 3).CotangentFunctions →ₐ[ℂ] CapFunctions :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom ℂ _ _)
    (SymmetricAlgebra.lift capFibre)

/-- The restriction of a function on the group. -/
theorem restrictCap_base (f : (specialLinear 3).functions) :
    restrictCap (baseFunction f) = MvPolynomial.C f := by
  simp [restrictCap]

/-- The restriction of a fibre coordinate. -/
theorem restrictCap_fibre (ξ : Lie) : restrictCap (fibreFunction ξ) = capFibre ξ := by
  simp [restrictCap]

/-- Evaluation at a point of the group and values of the parameters. -/
def capEval (g : (specialLinear 3).Point) (p : ℂ × ℂ) : CapFunctions →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval ![p.1, p.2]).comp (MvPolynomial.mapAlgHom g)

/-- The value of a constant polynomial. -/
@[simp]
theorem capEval_C (g : (specialLinear 3).Point) (p : ℂ × ℂ) (f : (specialLinear 3).functions) :
    capEval g p (MvPolynomial.C f) = g f := by
  simp [capEval]

/-- The value of a parameter. -/
@[simp]
theorem capEval_X (g : (specialLinear 3).Point) (p : ℂ × ℂ) (i : Fin 2) :
    capEval g p (MvPolynomial.X i) = ![p.1, p.2] i := by
  simp [capEval]

/-- The special linear group of degree three is smooth. -/
theorem smooth_functions : Algebra.Smooth ℂ (specialLinear 3).functions :=
  SpecialLinearFunctions.smooth

/-- A polynomial with all values zero is zero. -/
theorem eq_zero_of_capEval {u : CapFunctions} (h : ∀ g p, capEval g p u = 0) : u = 0 := by
  have := smooth_functions
  refine MvPolynomial.ext _ _ fun n ↦ eq_of_forall_point fun g ↦ ?_
  have hz : MvPolynomial.mapAlgHom g u = 0 := MvPolynomial.funext fun x ↦ by
    rw [map_zero, show MvPolynomial.eval x (MvPolynomial.mapAlgHom g u) =
      MvPolynomial.aeval x (MvPolynomial.mapAlgHom g u) from rfl,
      show x = ![x 0, x 1] from List.ofFn_inj.1 rfl]
    exact h g (x 0, x 1)
  simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff n) hz

/-- The restriction evaluates as the function at the point of the slice. -/
theorem capEval_restrictCap (g : (specialLinear 3).Point) (p : ℂ × ℂ)
    (x : (specialLinear 3).CotangentFunctions) :
    capEval g p (restrictCap x) = cotangentEval g (capForm p) x := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (capEval g p).comp restrictCap) (fun f ↦ ?_) fun ξ ↦ ?_) x
  · rw [AlgHom.comp_apply, restrictCap_base, capEval_C]
    simp [cotangentEval, restrictFibre]
  · rw [AlgHom.comp_apply, restrictCap_fibre]
    simp [capFibre, cotangentEval, restrictFibre, capForm_apply]
    ring

/-- A function restricts to zero exactly when it vanishes on `SL₃` times the slice. -/
theorem restrictCap_eq_zero_iff (x : (specialLinear 3).CotangentFunctions) :
    restrictCap x = 0 ↔ ∀ g, ∀ ν ∈ Set.range capForm, cotangentEval g ν x = 0 := by
  refine ⟨?_, fun h ↦ eq_zero_of_capEval fun g p ↦ ?_⟩
  · rintro h g _ ⟨p, rfl⟩
    rw [← capEval_restrictCap, h, map_zero]
  · rw [capEval_restrictCap]
    exact h g _ ⟨p, rfl⟩

/-- The isomorphism `ε` gives the coordinates of the cap: its functions are polynomials in the
parameters over the functions on the group, the group translating on the left, with the moment
map of the slice and with commuting functions of the last column. -/
structure IsCapCoordinates (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3)
    (ε : Z.carrier ≃ₐ[ℂ] CapFunctions) : Prop where
  /-- The group translates on the left. -/
  act_base : ∀ g f, ε ((Z.action ()).act g (ε.symm (MvPolynomial.C f))) =
    MvPolynomial.C (leftShift (pointInv g) f)
  /-- The parameters are invariant. -/
  act_param : ∀ g i, (Z.action ()).act g (ε.symm (MvPolynomial.X i)) = ε.symm (MvPolynomial.X i)
  /-- The moment map at `g` and `p` is the slice point moved by `g`. -/
  capEval_comoment : ∀ g p ξ, capEval g p (ε ((Z.action ()).comoment ξ)) =
    capForm p (PointDerivation.adjoint (pointInv g) ξ)
  /-- The entries of the last column commute. -/
  bracket_column : ∀ i j, Z.poisson.bracket (ε.symm (MvPolynomial.C (entry ℂ 3 i 2)))
    (ε.symm (MvPolynomial.C (entry ℂ 3 j 2))) = 0

/-- An algebra that is polynomial over the functions on `SL₃` is of finite type. -/
theorem finiteType_of_capEquiv {A : Type} [CommRing A] [Algebra ℂ A]
    (ε : A ≃ₐ[ℂ] CapFunctions) : Algebra.FiniteType ℂ A :=
  haveI : Algebra.FiniteType ℂ CapFunctions :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ (specialLinear 3).functions)
      inferInstance
  Algebra.FiniteType.equiv inferInstance ε.symm

/-- An algebra that is polynomial over the functions on `SL₃` is reduced. -/
theorem isReduced_of_capEquiv {A : Type} [CommRing A] [Algebra ℂ A]
    (ε : A ≃ₐ[ℂ] CapFunctions) : IsReduced A := by
  refine ⟨fun x ⟨n, hx⟩ ↦ ε.injective ?_⟩
  rw [map_zero]
  refine eq_zero_of_capEval fun g p ↦ IsReduced.eq_zero _ ⟨n, ?_⟩
  rw [← map_pow, ← map_pow, hx, map_zero, map_zero]

/-- The matrices of the six directions transverse to the slice and of the two parameters. -/
def frameMatrix : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1, 0, 0; 0, -1, 0; 0, 0, 0], !![0, 0, 0; 0, 1, 0; 0, 0, -1],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![0, 0, 0; 0, 0, 0; 1, 0, 0], !![0, -1, 0; 0, 0, 1; 0, 0, 0],
    !![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 0, 0, 0]]

/-- The tangent vectors with these matrices. -/
theorem exists_frame : ∃ v : Fin 8 → Lie, ∀ k, mat (v k) = frameMatrix k := by
  choose v hv using fun k ↦ SpecialLinearFunctions.exists_tangent (k := ℂ) (n := 3)
    (M := frameMatrix k) (by fin_cases k <;> simp [frameMatrix, Matrix.trace_fin_three])
  exact ⟨v, hv⟩

/-- A tangent vector in the frame. -/
theorem eq_sum_frame {v : Fin 8 → Lie} (hv : ∀ k, mat (v k) = frameMatrix k) (ξ : Lie) :
    ξ = mat ξ 0 0 • v 0 + (mat ξ 0 0 + mat ξ 1 1) • v 1 + mat ξ 1 0 • v 2 + mat ξ 2 1 • v 3 +
      mat ξ 2 0 • v 4 + mat ξ 1 2 • v 5 + (mat ξ 0 1 + mat ξ 1 2) • v 6 + mat ξ 0 2 • v 7 := by
  have h22 : mat ξ 2 2 = -(mat ξ 0 0 + mat ξ 1 1) := by linear_combination trace_mat ξ
  refine mat_injective ?_
  simp only [map_add, map_smul, hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameMatrix, h22]

/-- The brackets of the six transverse directions along the slice. -/
def transverseMatrix : Matrix (Fin 6) (Fin 6) CapFunctions :=
  !![0, 0, 2, -1, 0, 3 * MvPolynomial.X 0; 0, 0, -1, 2, 0, -(3 * MvPolynomial.X 0);
    -2, 1, 0, 0, 0, 0; 1, -2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2;
    -(3 * MvPolynomial.X 0), 3 * MvPolynomial.X 0, 0, 0, -2, 0]

/-- The values of minus the brackets along the slice. -/
theorem neg_capFibre_lie {v : Fin 8 → Lie} (hv : ∀ k, mat (v k) = frameMatrix k) (k l : Fin 6) :
    -capFibre ⁅v (Fin.castLE (by norm_num) k), v (Fin.castLE (by norm_num) l)⁆ =
      transverseMatrix k l := by
  fin_cases k <;> fin_cases l <;>
    simp [capFibre, mat_lie, hv, frameMatrix, transverseMatrix] <;>
    norm_num [map_ofNat]

/-- The row whose product with the matrix of the brackets is minus `t`. -/
def transverseSolve (t : Fin 6 → CapFunctions) : Fin 6 → CapFunctions :=
  let q : ℂ → CapFunctions := algebraMap ℂ _
  ![-(q 3⁻¹ * (2 * t 2 + t 3)), -(q 3⁻¹ * (t 2 + 2 * t 3)),
    q 3⁻¹ * (2 * t 0 + t 1) - MvPolynomial.X 0 * (q 2⁻¹ * t 4),
    q 3⁻¹ * (t 0 + 2 * t 1) + MvPolynomial.X 0 * (q 2⁻¹ * t 4),
    q 2⁻¹ * (-t 5 + MvPolynomial.X 0 * (t 2 - t 3)), q 2⁻¹ * t 4]

/-- The matrix of the brackets is invertible. -/
theorem transverseSolve_spec (t : Fin 6 → CapFunctions) (m : Fin 6) :
    t m + ∑ l, transverseSolve t l * transverseMatrix l m = 0 := by
  let p₀ : CapFunctions := MvPolynomial.X 0
  have h3 : MvPolynomial.C (algebraMap ℂ (specialLinear 3).functions 3⁻¹) * (3 : CapFunctions) =
      1 := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← map_ofNat (algebraMap ℂ CapFunctions) 3, ← map_mul]
    norm_num
  have h2 : MvPolynomial.C (algebraMap ℂ (specialLinear 3).functions 2⁻¹) * (2 : CapFunctions) =
      1 := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← map_ofNat (algebraMap ℂ CapFunctions) 2, ← map_mul]
    norm_num
  fin_cases m <;> simp [Fin.sum_univ_six, transverseSolve, transverseMatrix]
  · linear_combination (-(t 0)) * h3
  · linear_combination (-(t 1)) * h3
  · linear_combination (-(t 2)) * h3
  · linear_combination (-(t 3)) * h3
  · linear_combination (-(t 4)) * h2
  · linear_combination (-(t 5) + p₀ * (t 2 - t 3)) * h2 - p₀ * (t 2 - t 3) * h3

/-- The cap: `SL₃` times the slice inside the cotangent bundle. -/
theorem exists_cap :
    ∃ (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3) (ε : Z.carrier ≃ₐ[ℂ] CapFunctions),
      HamiltonianAlgebra.IsSliceBundle
        (Set.range fun p : ℂ × ℂ ↦ traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) Z ∧
        IsCapCoordinates Z ε := by
  have := smooth_functions
  obtain ⟨T, hcot, -⟩ := HamiltonianAlgebra.exists_isCotangent_of_smooth (specialLinear 3)
  obtain ⟨e, hT⟩ := isCotangent_iff.1 hcot
  obtain ⟨v, hv⟩ := exists_frame
  let ρ : T.carrier →ₐ[ℂ] CapFunctions := restrictCap.comp e.symm.toAlgHom
  let I : Ideal T.carrier := RingHom.ker ρ
  have hI : ∀ x, x ∈ I ↔ ρ x = 0 := fun x ↦ RingHom.mem_ker
  let η : Lie → T.carrier := fun ξ ↦ e (fibreFunction ξ)
  let b : (specialLinear 3).functions →ₐ[ℂ] T.carrier :=
    e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  have hρb : ∀ f, ρ (b f) = MvPolynomial.C f := fun f ↦ by simp [ρ, b, restrictCap]
  have hρf : ∀ ξ, ρ (η ξ) = capFibre ξ := fun ξ ↦ by simp [ρ, η, restrictCap_fibre]
  have hadd : ∀ ξ ζ, η (ξ + ζ) = η ξ + η ζ := fun ξ ζ ↦ by
    simp [η, fibreFunction, tmul_add]
  have hsmul : ∀ (c : ℂ) ξ, η (c • ξ) = c • η ξ := fun c ξ ↦ by
    simp [η, fibreFunction, tmul_smul]
  let back : CapFunctions →+* T.carrier := MvPolynomial.eval₂Hom b.toRingHom ![η (v 6), η (v 7)]
  have hρback : ∀ u, ρ (back u) = u := fun u ↦ by
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := ρ.toRingHom.comp back)
      (g := RingHom.id _) (fun f ↦ by simp [back, hρb]) fun i ↦ ?_) u
    fin_cases i <;> simp [back, hρf, capFibre, hv, frameMatrix]
  let ψ : Fin 6 → T.carrier := fun k ↦
    η (v (Fin.castLE (by norm_num) k)) - algebraMap ℂ _ (![0, 0, 1, 1, 0, 0] k : ℂ)
  let s : Set T.carrier := Set.range ψ
  have hψ : ∀ k, ψ k ∈ I := fun k ↦ by
    rw [hI]
    fin_cases k <;> simp [ψ, hρf, capFibre, hv, frameMatrix]
  have hspan : I = Ideal.span s := by
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.2 (Set.range_subset_iff.2 hψ))
    have key : ((Ideal.Quotient.mk (Ideal.span s)).comp (back.comp ρ.toRingHom)).comp
        e.toAlgHom.toRingHom = (Ideal.Quotient.mk (Ideal.span s)).comp e.toAlgHom.toRingHom := by
      let back' : CapFunctions →ₐ[ℂ] T.carrier :=
        { back with
          commutes' := fun c ↦ by
            show back (MvPolynomial.C (algebraMap ℂ _ c)) = _
            simp [back] }
      refine congrArg AlgHom.toRingHom (cotangentFunctions_algHom_ext
        (F := ((Ideal.Quotient.mkₐ ℂ (Ideal.span s)).comp (back'.comp ρ)).comp e.toAlgHom)
        (F' := (Ideal.Quotient.mkₐ ℂ (Ideal.span s)).comp e.toAlgHom) (fun f ↦ ?_) fun ξ ↦ ?_)
      · change Ideal.Quotient.mkₐ ℂ _ (back (ρ (b f))) = Ideal.Quotient.mkₐ ℂ _ (b f)
        rw [hρb]
        simp [back]
      · change Ideal.Quotient.mkₐ ℂ _ (back (ρ (η ξ))) = Ideal.Quotient.mkₐ ℂ _ (η ξ)
        rw [hρf]
        refine (Ideal.Quotient.eq.2 ?_).symm
        have e1 : η ξ - back (capFibre ξ) = mat ξ 0 0 • ψ 0 + (mat ξ 0 0 + mat ξ 1 1) • ψ 1 +
            mat ξ 1 0 • ψ 2 + mat ξ 2 1 • ψ 3 + mat ξ 2 0 • ψ 4 + mat ξ 1 2 • ψ 5 := by
          conv_lhs => arg 1; rw [eq_sum_frame hv ξ]
          simp only [hadd, hsmul, Algebra.smul_def, ψ]
          simp [back, capFibre, MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℂ
              (specialLinear 3).functions CapFunctions]
          ring
        change η ξ - back (capFibre ξ) ∈ Ideal.span s
        rw [e1]
        repeat' apply add_mem
        all_goals exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨_, rfl⟩)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := RingHom.congr_fun key (e.symm x)
    simpa [(hI x).1 hx] using this.symm
  -- the brackets of the six affine functions along the slice
  have hbc : ∀ (c : ℂ) a, T.poisson.bracket a (algebraMap ℂ T.carrier c) = 0 := fun c a ↦ by
    have h1 : T.poisson.bracket a (1 : T.carrier) = 0 := by simpa using T.poisson.leibniz a 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hcb : ∀ (c : ℂ) a, T.poisson.bracket (algebraMap ℂ T.carrier c) a = 0 := fun c a ↦ by
    rw [T.poisson.bracket_swap, hbc, neg_zero]
  have hM : ∀ k l, ρ (T.poisson.bracket (ψ k) (ψ l)) = transverseMatrix k l := fun k l ↦ by
    simp only [ψ, map_sub, LinearMap.sub_apply, hbc, hcb, sub_zero]
    rw [show T.poisson.bracket (η (v (Fin.castLE _ k))) (η (v (Fin.castLE _ l))) = _ from
      hT.bracket_fibre _ _, map_neg]
    exact (congrArg Neg.neg (hρf _)).trans (neg_capFibre_lie hv k l)
  have hml : ∀ x y z, T.poisson.bracket (x * y) z =
      x * T.poisson.bracket y z + y * T.poisson.bracket x z := fun x y z ↦ by
    rw [T.poisson.bracket_swap, T.poisson.leibniz, T.poisson.bracket_swap z x,
      T.poisson.bracket_swap z y]
    ring
  -- representatives tangent to the slice
  let c : T.carrier → Fin 6 → CapFunctions := fun z ↦
    transverseSolve fun k ↦ ρ (T.poisson.bracket z (ψ k))
  let lift : T.carrier → T.carrier := fun z ↦ z + ∑ l, back (c z l) * ψ l
  have hlift : ∀ z, ∀ i ∈ I, T.poisson.bracket (lift z) i ∈ I := fun z i hi ↦ by
    rw [hspan] at hi ⊢
    refine T.poisson.bracket_mem_span (fun x hx ↦ ?_) hi
    obtain ⟨m, rfl⟩ := hx
    rw [← hspan, hI, ← transverseSolve_spec (fun k ↦ ρ (T.poisson.bracket z (ψ k))) m]
    simp only [lift, c, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hml, map_mul,
      hρback, (hI _).1 (hψ _), zero_mul, add_zero, hM]
  have htan : ∀ z, ∃ a, a - z ∈ I ∧ ∀ i ∈ I, T.poisson.bracket a i ∈ I := fun z ↦ by
    refine ⟨lift z, ?_, hlift z⟩
    rw [show lift z - z = ∑ l, back (c z l) * ψ l from add_sub_cancel_left _ _]
    exact sum_mem fun l _ ↦ I.mul_mem_left _ (hψ l)
  have hstable : ∀ g, ∀ x ∈ I, (T.action (.inl ())).act g x ∈ I := fun g x hx ↦ by
    have hle : Ideal.span s ≤ I.comap ((T.action (.inl ())).act g) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      simp only [ψ, map_sub, AlgHom.commutes,
        show ∀ ξ, (T.action (.inl ())).act g (η ξ) = η ξ from fun ξ ↦ hT.act_left_fibre g ξ]
      exact hψ k
    exact hle (hspan ▸ hx)
  obtain ⟨Z, ε, hZ, hact, hμ, hbr⟩ := exists_isSliceBundle hT (ρ := ρ) (S := Set.range capForm)
    (hK := isKostantSlice_specialLinear_three)
    (fun u ↦ ⟨back u, hρback u⟩) (fun x ↦ by simpa [ρ] using restrictCap_eq_zero_iff x)
    hstable htan
  have hbackC : ∀ f, back (MvPolynomial.C f) = b f := fun f ↦ by simp [back]
  refine ⟨Z, ε, hZ, ⟨fun g f ↦ ?_, fun g i ↦ ?_, fun g p ξ ↦ ?_, fun i j ↦ ?_⟩⟩
  · rw [← hρback (MvPolynomial.C f), hact, AlgEquiv.apply_symm_apply, hbackC]
    exact (congrArg ρ (hT.act_left_base g f)).trans (hρb _)
  · rw [← hρback (MvPolynomial.X i), hact]
    refine congrArg (fun x ↦ ε.symm (ρ x)) ?_
    fin_cases i <;> simpa [back] using hT.act_left_fibre g _
  · rw [hμ]
    change capEval g p (restrictCap (e.symm _)) = _
    rw [capEval_restrictCap]
    exact (congrArg (SymmetricAlgebra.lift (capForm p)) (hT.comoment_left g ξ)).trans
      (SymmetricAlgebra.lift_ι_apply _ _)
  · let u : (specialLinear 3).functions := entry ℂ 3 i 2
    let w : (specialLinear 3).functions := entry ℂ 3 j 2
    change Z.poisson.bracket (ε.symm (MvPolynomial.C u)) (ε.symm (MvPolynomial.C w)) = 0
    have hmem : ρ (lift (b u)) = MvPolynomial.C u := by
      simp only [lift, map_add, map_sum, map_mul, (hI _).1 (hψ _), mul_zero,
        Finset.sum_const_zero, add_zero, hρb]
    rw [← hmem, ← hρb w, hbr (lift (b u)) (hlift _) (b w), map_eq_zero_iff ε.symm ε.symm.injective]
    have hfb : ∀ ξ f, T.poisson.bracket (η ξ) (b f) = -b (PointDerivation.leftInvariant ξ f) :=
      fun ξ f ↦ hT.bracket_fibre_base ξ f
    have hbf : ∀ ξ f, T.poisson.bracket (b f) (η ξ) = b (PointDerivation.leftInvariant ξ f) :=
      fun ξ f ↦ by
        rw [T.poisson.bracket_swap, hfb, neg_neg]
    have hbb : ∀ f f', T.poisson.bracket (b f) (b f') = 0 := hT.bracket_base
    let x : Fin 3 → Fin 3 → (specialLinear 3).functions := entry ℂ 3
    let d₂ : Fin 3 → Fin 6 → (specialLinear 3).functions := fun i ↦ ![0, -x i 2, 0, 0, 0, x i 1]
    have hD : ∀ l : Fin 6, ∀ i : Fin 3,
        PointDerivation.leftInvariant (v (Fin.castLE (by norm_num) l)) (x i 2) =
          d₂ i l := fun l i ↦ by
      rw [leftInvariant_entry, Fin.sum_univ_three]
      show mat _ 0 2 • entryFunction 3 i 0 + mat _ 1 2 • entryFunction 3 i 1 +
        mat _ 2 2 • entryFunction 3 i 2 = d₂ i l
      fin_cases l <;> simp [hv, frameMatrix, d₂, x]
    have ht : ∀ k, ρ (T.poisson.bracket (b u) (ψ k)) =
        MvPolynomial.C (d₂ i k) := fun k ↦ by
      simp only [ψ, map_sub, hbc, sub_zero]
      exact (congrArg ρ (hbf _ u)).trans ((hρb _).trans (congrArg _ (hD k i)))
    have hc : c (b u) 1 = 0 ∧ c (b u) 5 = 0 := by
      simp only [c, transverseSolve, ht]
      simp [d₂]
    have hψw : ∀ l, ρ (T.poisson.bracket (ψ l) (b w)) =
        -MvPolynomial.C (d₂ j l) := fun l ↦ by
      simp only [ψ, map_sub, LinearMap.sub_apply, hcb, sub_zero]
      exact (congrArg ρ (hfb _ w)).trans
        ((map_neg _ _).trans (congrArg Neg.neg ((hρb _).trans (congrArg _ (hD l j)))))
    simp only [lift, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hml, map_mul,
      hρback, (hI _).1 (hψ _), zero_mul, add_zero, hψw, hbb, zero_add]
    simp [Fin.sum_univ_six, hc.1, hc.2, d₂]

end GarsideBaxter.MooreTachikawa.SlThree

end
