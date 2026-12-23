/-
The slice through the unit of the zero locus of the pair of pants glued to the cap.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Cap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Pants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearPoints
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.FiniteStability

/-!
# The slice of the pants glued to the cap

A point of the pants is a pair of matrices `m₀`, `m₁`, the two values of its third index.  Where
the cap's factor on the group is the unit, the moment maps of the third leg and of the cap cancel
exactly when `det m₀ = 1`, `m₀` and `m₁` are polar to each other and the parameter is `-det m₁`.
These points are `m₀ = -γ ω`, `m₁ = γ N ω` for `γ` in `SL₂` and `N` traceless, so the functions on
them are those of `T*SL₂`.  A function fixed by the diagonal group of the third leg and the cap
vanishes on the zero locus exactly when it restricts to zero on the slice.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlTwo.sliceValue γ N`: the point `(-γ ω, γ N ω)` of the pants.
* `GarsideBaxter.MooreTachikawa.SlTwo.sliceMap ε`: restriction to the slice.

## Main results

* `GarsideBaxter.MooreTachikawa.SlTwo.mem_radical_iff_sliceMap_eq_zero`: the kernel of the
  restriction on invariant functions.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv
open SlTwo (Lie mat tangentE tangentH tangentF smooth_functions)
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa.SlTwo

/-- A variable of the pants. -/
abbrev pantsVar (u : Fin 3 → Fin 2) : pants.carrier :=
  (MvPolynomial.X u : MvPolynomial (Fin 3 → Fin 2) ℂ)

/-- The map out of the functions on the pants with given values at the variables. -/
def pantsEval {A : Type} [CommRing A] [Algebra ℂ A] (v : (Fin 3 → Fin 2) → A) :
    pants.carrier →ₐ[ℂ] A :=
  (MvPolynomial.aeval v : MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ] A)

/-- The value at a variable. -/
theorem pantsEval_var {A : Type} [CommRing A] [Algebra ℂ A] (v : (Fin 3 → Fin 2) → A)
    (u : Fin 3 → Fin 2) : pantsEval v (pantsVar u) = v u :=
  MvPolynomial.aeval_X v u

/-- The value of the comoment map of a leg at the point with coordinates `x`. -/
def momentValue (r : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : (Fin 3 → Fin 2) → ℂ) : ℂ :=
  (1 / 2) * ∑ u, ∑ w, legForm w u * (x u * legMap r M x w)

/-- The comoment map at a point of the pants. -/
theorem apply_pants_comoment (χ : pants.carrier →ₐ[ℂ] ℂ) (r : Fin 3) (ξ : Lie) :
    χ ((pants.action r).comoment ξ) = momentValue r (mat ξ) fun u ↦ χ (pantsVar u) := by
  let χ' : MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ] ℂ := χ
  rw [pants_comoment]
  change χ' _ = _
  simp only [legPairing, map_smul, map_sum, map_mul, map_legMap, smul_eq_mul]
  rfl

/-- The two matrices of a point of the pants. -/
def legMatrix {R : Type*} (x : (Fin 3 → Fin 2) → R) (a : Fin 2) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ x ![i, j, a]

/-- The comoment map of the third leg. -/
theorem momentValue_two (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M 1 1 = -M 0 0)
    (x : (Fin 3 → Fin 2) → ℂ) :
    momentValue 2 M x = M 0 1 * (legMatrix x 1).det - M 1 0 * (legMatrix x 0).det +
      M 0 0 * ((legMatrix x 0).adjugate * legMatrix x 1).trace := by
  simp [momentValue, legMap, legForm, planeForm, sum_legs, update_two_eq, legMatrix,
    Fin.prod_univ_three, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two,
    Matrix.adjugate_fin_two, Matrix.vecHead, Matrix.vecTail, hM]
  ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The point `(-γ ω, γ N ω)` of the pants, `ω` being the standard skew matrix. -/
def sliceValue (γ N : Matrix (Fin 2) (Fin 2) R) (u : Fin 3 → Fin 2) : R :=
  ![![γ (u 0) 1, -γ (u 0) 0],
    ![-(γ (u 0) 0 * N 0 1 + γ (u 0) 1 * N 1 1), γ (u 0) 0 * N 0 0 + γ (u 0) 1 * N 1 0]] (u 2) (u 1)

/-- A slice point at a point of the ring. -/
theorem map_sliceValue (f : R →+* S) (γ N : Matrix (Fin 2) (Fin 2) R) (u : Fin 3 → Fin 2) :
    f (sliceValue γ N u) = sliceValue (γ.map f) (N.map f) u := by
  rcases (show u 2 = 0 ∨ u 2 = 1 by omega) with h | h <;>
    rcases (show u 1 = 0 ∨ u 1 = 1 by omega) with h' | h' <;> simp [sliceValue, h, h']

/-- Every point of the pants with values in a ring, with `det m₀ = 1` and polar `m₁`, is a slice
point. -/
theorem exists_sliceValue (x : (Fin 3 → Fin 2) → R) (h0 : (legMatrix x 0).det = 1)
    (hp : ((legMatrix x 0).adjugate * legMatrix x 1).trace = 0) :
    ∃ γ N : Matrix (Fin 2) (Fin 2) R, γ.det = 1 ∧ N 1 1 = -N 0 0 ∧ x = sliceValue γ N ∧
      N.det = (legMatrix x 1).det := by
  simp [legMatrix, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two,
    Matrix.vecHead, Matrix.vecTail] at h0 hp
  refine ⟨!![-x ![0, 1, 0], x ![0, 0, 0]; -x ![1, 1, 0], x ![1, 0, 0]],
    !![x ![1, 0, 0] * x ![0, 1, 1] - x ![0, 0, 0] * x ![1, 1, 1],
      x ![0, 0, 0] * x ![1, 0, 1] - x ![1, 0, 0] * x ![0, 0, 1];
      x ![1, 1, 0] * x ![0, 1, 1] - x ![0, 1, 0] * x ![1, 1, 1],
      x ![0, 1, 0] * x ![1, 0, 1] - x ![1, 1, 0] * x ![0, 0, 1]], ?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
    linear_combination h0
  · simp
    linear_combination -hp
  · funext u
    rw [show u = ![u 0, u 1, u 2] by ext r; fin_cases r <;> rfl]
    rcases (show u 0 = 0 ∨ u 0 = 1 by omega) with h | h <;>
      rcases (show u 1 = 0 ∨ u 1 = 1 by omega) with h' | h' <;>
      rcases (show u 2 = 0 ∨ u 2 = 1 by omega) with h'' | h'' <;>
      simp [sliceValue, h, h', h'']
    · linear_combination -(x ![0, 0, 1]) * h0
    · linear_combination -(x ![0, 1, 1]) * h0
    · linear_combination -(x ![1, 0, 1]) * h0
    · linear_combination -(x ![1, 1, 1]) * h0
  · simp [legMatrix, Matrix.det_fin_two]
    linear_combination (x ![0, 0, 1] * x ![1, 1, 1] - x ![0, 1, 1] * x ![1, 0, 1]) * h0

/-- The first matrix of a slice point has determinant one. -/
theorem det_legMatrix_sliceValue_zero {γ : Matrix (Fin 2) (Fin 2) ℂ} (hγ : γ.det = 1)
    (N : Matrix (Fin 2) (Fin 2) ℂ) : (legMatrix (sliceValue γ N) 0).det = 1 := by
  simp [legMatrix, sliceValue, Matrix.det_fin_two] at hγ ⊢
  linear_combination hγ

/-- The second matrix of a slice point has the determinant of `N`. -/
theorem det_legMatrix_sliceValue_one {γ : Matrix (Fin 2) (Fin 2) ℂ} (hγ : γ.det = 1)
    (N : Matrix (Fin 2) (Fin 2) ℂ) : (legMatrix (sliceValue γ N) 1).det = N.det := by
  simp [legMatrix, sliceValue, Matrix.det_fin_two] at hγ ⊢
  linear_combination (N 0 0 * N 1 1 - N 0 1 * N 1 0) * hγ

/-- The comoment map of the first leg on the slice. -/
theorem momentValue_zero_sliceValue (γ N M : Matrix (Fin 2) (Fin 2) ℂ) (hN : N 1 1 = -N 0 0)
    (hM : M 1 1 = -M 0 0) :
    momentValue 0 M (sliceValue γ N) = (N * (γ.adjugate * M * γ)).trace := by
  simp [momentValue, legMap, legForm, planeForm, sum_legs, sliceValue,
    Fin.prod_univ_three, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, hN, hM]
  ring

/-- The comoment map of the second leg on the slice. -/
theorem momentValue_one_sliceValue {γ : Matrix (Fin 2) (Fin 2) ℂ} (hγ : γ.det = 1)
    (N M : Matrix (Fin 2) (Fin 2) ℂ) (hN : N 1 1 = -N 0 0) (hM : M 1 1 = -M 0 0) :
    momentValue 1 M (sliceValue γ N) = -(N * M).trace := by
  simp [momentValue, legMap, legForm, planeForm, sum_legs, sliceValue,
    Fin.prod_univ_three, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.mul_apply, hN, hM] at hγ ⊢
  linear_combination (-(2 * N 0 0 * M 0 0 + N 0 1 * M 1 0 + N 1 0 * M 0 1)) * hγ

/-- The matrix of the fibre coordinates, dual to the Lie algebra by the trace. -/
def fibreMatrix : Matrix (Fin 2) (Fin 2) (specialLinear 2).CotangentFunctions :=
  !![(1 / 2 : ℂ) • fibreFunction tangentH, fibreFunction tangentF;
    fibreFunction tangentE, -((1 / 2 : ℂ) • fibreFunction tangentH)]

/-- The matrix of a form on the Lie algebra. -/
def formMatrix (ν : Module.Dual ℂ Lie) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2) * ν tangentH, ν tangentF; ν tangentE, -((1 / 2) * ν tangentH)]

/-- The form of a matrix is its trace pairing. -/
theorem trace_formMatrix_mul (ν : Module.Dual ℂ Lie) (ξ : Lie) :
    (formMatrix ν * mat ξ).trace = ν ξ := by
  conv_rhs => rw [SlTwo.eq_combination ξ]
  simp [formMatrix, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    SlTwo.mat_one_one]
  ring

/-- Every traceless matrix is the matrix of a form. -/
theorem exists_formMatrix_eq {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N 1 1 = -N 0 0) :
    ∃ ν, formMatrix ν = N := by
  let ν : Module.Dual ℂ Lie :=
    { toFun := fun ξ ↦ (N * mat ξ).trace
      map_add' := fun ξ η ↦ by rw [map_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c ξ ↦ by
        rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  refine ⟨ν, Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [formMatrix, ν, SlTwo.mat_e, SlTwo.mat_h, SlTwo.mat_f, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, hN] <;> ring

/-- The fibre matrix at a point of the cotangent bundle. -/
theorem map_fibreMatrix (g : (specialLinear 2).Point) (ν : Module.Dual ℂ Lie) :
    fibreMatrix.map (cotangentEval g ν : _ →+* ℂ) = formMatrix ν := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fibreMatrix, formMatrix, cotangentEval, restrictFibre]

/-- The group matrix at a point of the cotangent bundle. -/
theorem map_baseMatrix (g : (specialLinear 2).Point) (ν : Module.Dual ℂ Lie) :
    ((Matrix.of fun i j ↦ baseFunction (entryFunction 2 i j)).map
      (cotangentEval g ν : _ →+* ℂ)) = (pointMatrix g).1 := by
  ext i j
  simp [cotangentEval, restrictFibre]
  rfl

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2}
  (ε : Z.carrier ≃ₐ[ℂ] Polynomial (specialLinear 2).functions)

/-- The pants beside the cap. -/
abbrev pantsCap (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2) :
    HamiltonianAlgebra fun _ : Fin 3 ⊕ Unit ↦ specialLinear 2 :=
  prod pants Z

/-- A function on the pants, on the product with the cap. -/
def inPants : pants.carrier →ₐ[ℂ] (pantsCap Z).carrier :=
  Algebra.TensorProduct.includeLeft

/-- A function on the cap, on the product with the pants. -/
def inCap : Z.carrier →ₐ[ℂ] (pantsCap Z).carrier :=
  Algebra.TensorProduct.includeRight

/-- Maps out of the product with the cap are determined on the two factors. -/
theorem pantsCap_algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B]
    {F F' : (pantsCap Z).carrier →ₐ[ℂ] B}
    (hp : ∀ u, F (inPants (pantsVar u)) = F' (inPants (pantsVar u)))
    (hb : ∀ f, F (inCap (ε.symm (Polynomial.C f))) = F' (inCap (ε.symm (Polynomial.C f))))
    (ht : F (inCap (ε.symm Polynomial.X)) = F' (inCap (ε.symm Polynomial.X))) : F = F' := by
  refine Algebra.TensorProduct.ext ?_ ?_
  · exact MvPolynomial.algHom_ext (R := ℂ) hp
  · have : ((F.comp inCap).comp ε.symm.toAlgHom) = (F'.comp inCap).comp ε.symm.toAlgHom :=
      Polynomial.algHom_ext' (AlgHom.ext hb) ht
    refine AlgHom.ext fun c ↦ ?_
    have h := DFunLike.congr_fun this (ε c)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
    exact h

/-- Restriction to the slice: the pants at the slice point, the cap at the unit of the group with
parameter `-det N`. -/
def sliceMap : (pantsCap Z).carrier →ₐ[ℂ] (specialLinear 2).CotangentFunctions :=
  Algebra.TensorProduct.productMap
    (pantsEval (sliceValue (Matrix.of fun i j ↦ baseFunction (entryFunction 2 i j)) fibreMatrix))
    (((Polynomial.aeval (-fibreMatrix.det)).comp
      (Polynomial.mapAlgHom (unitPoint (G := specialLinear 2)))).comp ε.toAlgHom)

/-- The value of the restriction of a variable. -/
theorem sliceMap_inPants (u : Fin 3 → Fin 2) :
    sliceMap ε (inPants (pantsVar u)) =
      sliceValue (Matrix.of fun i j ↦ baseFunction (entryFunction 2 i j)) fibreMatrix u := by
  refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
  rw [map_one, mul_one]
  exact pantsEval_var _ u

/-- The restriction of a function on the cap at a point. -/
theorem cotangentEval_sliceMap_inCap (g : (specialLinear 2).Point) (ν : Module.Dual ℂ Lie)
    (c : Z.carrier) :
    cotangentEval g ν (sliceMap ε (inCap c)) = capEval unitPoint (-(formMatrix ν).det) (ε c) := by
  refine (congrArg (cotangentEval g ν)
    (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _)).trans ?_
  rw [map_one, one_mul]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, capEval]
  refine (Polynomial.aeval_algHom_apply (cotangentEval g ν) _ _).symm.trans ?_
  rw [map_neg, ← map_fibreMatrix g ν, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

/-- The restriction of a variable at a point. -/
theorem cotangentEval_sliceMap_inPants (g : (specialLinear 2).Point) (ν : Module.Dual ℂ Lie)
    (u : Fin 3 → Fin 2) :
    cotangentEval g ν (sliceMap ε (inPants (pantsVar u))) =
      sliceValue (pointMatrix g).1 (formMatrix ν) u := by
  rw [sliceMap_inPants, ← map_baseMatrix g ν, ← map_fibreMatrix g ν]
  exact map_sliceValue _ _ _ u

/-- The comoment map of a leg of the pants, on the slice. -/
theorem cotangentEval_sliceMap_comoment (g : (specialLinear 2).Point) (ν : Module.Dual ℂ Lie)
    (r : Fin 3) (ξ : Lie) :
    cotangentEval g ν (sliceMap ε (inPants ((pants.action r).comoment ξ))) =
      momentValue r (mat ξ) (sliceValue (pointMatrix g).1 (formMatrix ν)) := by
  simpa only [AlgHom.comp_apply, cotangentEval_sliceMap_inPants] using
    apply_pants_comoment (((cotangentEval g ν).comp (sliceMap ε)).comp inPants) r ξ

/-- The comoment maps of the third leg and of the cap, as an element of the product. -/
theorem comoment_add_comoment (ξ : Lie) :
    ((pantsCap Z).action (.inl 2)).comoment ξ + ((pantsCap Z).action (.inr ())).comoment ξ =
      inPants ((pants.action 2).comoment ξ) + inCap ((Z.action ()).comoment ξ) := by
  rw [prod_comoment_inl, prod_comoment_inr]
  rfl

variable {ε}

/-- The ideal of the moment maps of the third leg and the cap restricts to zero on the slice. -/
theorem sliceMap_eq_zero_of_mem_pairIdeal (hZ : IsCapCoordinates Z ε) {z : (pantsCap Z).carrier}
    (hz : z ∈ pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()) :
    sliceMap ε z = 0 := by
  refine eq_of_cotangentEval fun g ν ↦ ?_
  rw [map_zero]
  suffices pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) ≤
      RingHom.ker ((cotangentEval g ν).comp (sliceMap ε)) from this hz
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨⟨⟩, ξ⟩, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  refine (congrArg ((cotangentEval g ν).comp (sliceMap ε)) (comoment_add_comoment ξ)).trans ?_
  rw [map_add, AlgHom.comp_apply,
    AlgHom.comp_apply, cotangentEval_sliceMap_comoment, cotangentEval_sliceMap_inCap,
    hZ.capEval_comoment, momentValue_two _ (SlTwo.mat_one_one ξ), capForm_apply]
  rw [det_legMatrix_sliceValue_zero (pointMatrix g).2,
    det_legMatrix_sliceValue_one (pointMatrix g).2,
    show pointInv (unitPoint (G := specialLinear 2)) =
        (1 : WithConv (specialLinear 2).Point).ofConv from
      (congrArg WithConv.ofConv inv_one : _)]
  rw [show PointDerivation.adjoint (1 : WithConv (specialLinear 2).Point).ofConv ξ = ξ from
    PointDerivation.adjoint_one ξ]
  have hp : ((legMatrix (sliceValue (pointMatrix g).1 (formMatrix ν)) 0).adjugate *
      legMatrix (sliceValue (pointMatrix g).1 (formMatrix ν)) 1).trace = 0 := by
    simp [legMatrix, sliceValue, formMatrix, Matrix.trace_fin_two, Matrix.vecHead,
      Matrix.vecTail, Matrix.adjugate_fin_two]
    ring
  rw [hp]
  ring

/-- **The kernel of the restriction to the slice on the invariants** is the radical of the ideal
of the moment maps of the third leg and the cap. -/
theorem mem_radical_iff_sliceMap_eq_zero (hZ : IsCapCoordinates Z ε) {z : (pantsCap Z).carrier}
    (hz : z ∈ pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()) :
    z ∈ (pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).radical ↔
      sliceMap ε z = 0 := by
  refine ⟨fun hrad ↦ eq_of_cotangentEval fun g ν ↦ ?_, fun h0 ↦ ?_⟩
  · rw [map_zero]
    obtain ⟨n, hn⟩ := hrad
    have := congrArg (cotangentEval g ν) (sliceMap_eq_zero_of_mem_pairIdeal hZ hn)
    rw [map_zero, map_pow, map_pow] at this
    exact (pow_eq_zero_iff' (n := n)).1 this |>.1
  · by_contra hrad
    have hfin : Algebra.FiniteType ℂ (pantsCap Z).carrier :=
      haveI : Algebra.FiniteType ℂ Z.carrier := finiteType_of_capEquiv ε
      haveI := finiteType_pants
      finiteType_prod
    set J := (pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).radical with hJ
    have : IsReduced ((pantsCap Z).carrier ⧸ J) :=
      (Ideal.isRadical_iff_quotient_reduced J).1 (Ideal.radical_isRadical _)
    have : Algebra.FiniteType ℂ ((pantsCap Z).carrier ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ_surjective ℂ J)
    obtain ⟨f, hf⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) (Z := _ ⧸ J)
      (c := Ideal.Quotient.mk J z) fun h ↦ hrad (Ideal.Quotient.eq_zero_iff_mem.1 h)
    let χ : (pantsCap Z).carrier →ₐ[ℂ] ℂ := f.comp (Ideal.Quotient.mkₐ ℂ J)
    let g₀ : (specialLinear 2).Point :=
      ((χ.comp inCap).comp ε.symm.toAlgHom).comp (IsScalarTower.toAlgHom ℂ _ _)
    let χ' : (pantsCap Z).carrier →ₐ[ℂ] ℂ :=
      χ.comp (pairAct (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) () g₀)
    have hχI : ∀ ξ, χ (((pantsCap Z).action (.inl 2)).comoment ξ +
        ((pantsCap Z).action (.inr ())).comoment ξ) = 0 := fun ξ ↦ by
      have hmem : ((pantsCap Z).action (.inl 2)).comoment ξ +
          ((pantsCap Z).action (.inr ())).comoment ξ ∈
          pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () :=
        Ideal.subset_span ⟨((), ξ), rfl⟩
      exact (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical hmem))).trans
        (map_zero f)
    have hχ'I : ∀ ξ, χ' (inPants ((pants.action 2).comoment ξ)) +
        χ' (inCap ((Z.action ()).comoment ξ)) = 0 := fun ξ ↦ by
      rw [← map_add, ← comoment_add_comoment]
      refine Eq.trans ?_ (hχI (PointDerivation.adjoint g₀ ξ))
      show χ (((pantsCap Z).action (.inl 2)).act g₀ (((pantsCap Z).action (.inr ())).act g₀ _)) = _
      rw [map_add, (pantsCap Z).act_comoment _ _ Sum.inr_ne_inl,
        HamiltonianAction.act_comoment_adjoint, map_add,
        HamiltonianAction.act_comoment_adjoint, (pantsCap Z).act_comoment _ _ Sum.inl_ne_inr]
    have hinCap : ∀ c, pairAct (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) () g₀
        (inCap c) = inCap ((Z.action ()).act g₀ c) := fun c ↦ by
      refine (DFunLike.congr_fun (prod_act_inl (X := pants) (Y := Z) 2 g₀) _).trans ?_
      refine (congrArg _ ((DFunLike.congr_fun (prod_act_inr (X := pants) (Y := Z) () g₀) _).trans
        (Algebra.TensorProduct.map_tmul _ _ _ _))).trans ?_
      refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) ((congrArg _ (map_one _)).trans (map_one _)) rfl
    set t := χ' (inCap (ε.symm Polynomial.X)) with ht
    have hbase : ∀ q, χ' (inCap (ε.symm (Polynomial.C q))) = unitPoint q := fun q ↦ by
      refine (congrArg χ ((hinCap _).trans (congrArg inCap
        ((ε.eq_symm_apply).2 (hZ.act_base g₀ q))))).trans ?_
      refine (apply_leftShift_pointInv g₀ g₀ q).trans ?_
      rw [inv_mul_cancel]
      rfl
    have hcap : ∀ c, χ' (inCap c) = capEval unitPoint t (ε c) := fun c ↦ by
      have : (χ'.comp inCap).comp ε.symm.toAlgHom = capEval unitPoint t :=
        Polynomial.algHom_ext' (AlgHom.ext fun q ↦ by simpa using hbase q) (by simp [ht])
      simpa using DFunLike.congr_fun this (ε c)
    let x : (Fin 3 → Fin 2) → ℂ := fun u ↦ χ' (inPants (pantsVar u))
    have heq : ∀ ξ, momentValue 2 (mat ξ) x + (mat ξ 1 0 + t * mat ξ 0 1) = 0 := fun ξ ↦ by
      have h := hχ'I ξ
      rw [show χ' (inPants ((pants.action 2).comoment ξ)) = momentValue 2 (mat ξ) x from
        apply_pants_comoment (χ'.comp inPants) 2 ξ, hcap, hZ.capEval_comoment, capForm_apply,
        show pointInv (unitPoint (G := specialLinear 2))
          = (1 : WithConv (specialLinear 2).Point).ofConv from
          (congrArg WithConv.ofConv inv_one : _),
        show PointDerivation.adjoint (1 : WithConv (specialLinear 2).Point).ofConv ξ = ξ from
          PointDerivation.adjoint_one ξ] at h
      exact h
    have hE := heq tangentE
    have hF := heq tangentF
    have hH := heq tangentH
    rw [momentValue_two _ (SlTwo.mat_one_one _)] at hE hF hH
    simp only [SlTwo.mat_e, SlTwo.mat_f, SlTwo.mat_h] at hE hF hH
    simp at hE hF hH
    obtain ⟨γ, N, hγ, hN, hx, hdet⟩ := exists_sliceValue x (by linear_combination -hF) hH
    obtain ⟨ν, rfl⟩ := exists_formMatrix_eq hN
    let g : (specialLinear 2).Point := SpecialLinearFunctions.lift γ hγ
    have hg : (pointMatrix g).1 = γ := pointMatrix_lift γ hγ
    have key : χ' = (cotangentEval g ν).comp (sliceMap ε) := by
      refine pantsCap_algHom_ext ε (fun u ↦ ?_) (fun q ↦ ?_) ?_
      · refine Eq.trans ?_ (cotangentEval_sliceMap_inPants ε g ν u).symm
        rw [hg]
        exact congrFun hx u
      · refine ((hcap _).trans ?_).trans (cotangentEval_sliceMap_inCap ε g ν _).symm
        simp
      · refine ((hcap _).trans ?_).trans (cotangentEval_sliceMap_inCap ε g ν _).symm
        simp only [AlgEquiv.apply_symm_apply, capEval_X]
        linear_combination hdet + hE
    refine hf ?_
    have hfix := mem_pairInvariants.1 hz () g₀
    calc f (Ideal.Quotient.mk J z) = χ z := rfl
      _ = χ' z := (congrArg χ hfix).symm
      _ = 0 := by rw [key, AlgHom.comp_apply, h0, map_zero]

end GarsideBaxter.MooreTachikawa.SlTwo
