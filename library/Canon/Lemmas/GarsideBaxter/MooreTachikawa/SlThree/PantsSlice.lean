/-
The slice through the unit of the zero locus of the trinion of `SL₃` glued to the cap.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Twisted
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearTwist
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CapMoment
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Pants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.SliceChart
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.FiniteStability

/-!
# The slice of the trinion glued to the cap

The cap is glued to the third leg through the inverse transpose.  Where the cap's factor on the
group is the unit, the two moment maps cancel exactly when the third moment matrix is the slice
matrix of the parameters, and then the point is the one over the slice with coordinates `γ` and
`N`.  So the functions on these points are those of `T*SL₃`, and a function fixed by the diagonal
group of the third leg and the cap vanishes on the zero locus exactly when it restricts to zero
on the slice.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.pantsCap Z`: the trinion beside the twisted cap.
* `GarsideBaxter.MooreTachikawa.SlThree.sliceMap ε`: restriction to the slice.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.mem_radical_iff_sliceMap_eq_zero`: the kernel of the
  restriction on invariant functions.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup Matrix
open SlThree (Lie mat mat_injective trace_mat)
open HopfAlgebra.SpecialLinearFunctions (entry)

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The trace pairing of a traceless matrix with a dual vector is the entry. -/
theorem trace_mul_dualVector_of_trace_eq_zero {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.trace = 0)
    (i j : Fin 3) : (M * mat (dualVector i j)).trace = M i j := by
  rw [trace_mul_dualVector, hM, mul_zero, sub_zero]

/-- The fibre coordinates, as a matrix dual to the Lie algebra by the trace. -/
def fibreMatrix : Matrix (Fin 3) (Fin 3) (specialLinear 3).CotangentFunctions :=
  Matrix.of fun i j ↦ fibreFunction (dualVector i j)

/-- The entries of the group, as functions on the cotangent bundle. -/
def baseMatrix : Matrix (Fin 3) (Fin 3) (specialLinear 3).CotangentFunctions :=
  Matrix.of fun i j ↦ baseFunction (entryFunction 3 i j)

/-- The matrix of a form on the Lie algebra. -/
def formMatrix (ν : Module.Dual ℂ Lie) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ ν (dualVector i j)

/-- The matrix of a form is traceless. -/
theorem trace_formMatrix (ν : Module.Dual ℂ Lie) : (formMatrix ν).trace = 0 := by
  have h : dualVector 0 0 + dualVector 1 1 + dualVector 2 2 = 0 := mat_injective (by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mat_dualVector, Matrix.single] <;> norm_num)
  simpa [formMatrix, Matrix.trace_fin_three, ← map_add] using congrArg ν h

/-- The form of a matrix is its trace pairing. -/
theorem trace_formMatrix_mul (ν : Module.Dual ℂ Lie) (ξ : Lie) :
    (formMatrix ν * mat ξ).trace = ν ξ := by
  conv_rhs => rw [eq_sum_dualVector ξ]
  simp [formMatrix, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Every traceless matrix is the matrix of a form. -/
theorem exists_formMatrix_eq {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : N.trace = 0) :
    ∃ ν, formMatrix ν = N := by
  exact ⟨traceDual N, Matrix.ext fun i j ↦ trace_mul_dualVector_of_trace_eq_zero hN i j⟩

/-- The fibre matrix at a point of the cotangent bundle. -/
theorem map_fibreMatrix (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie) :
    fibreMatrix.map (cotangentEval g ν) = formMatrix ν := by
  ext i j
  simp [fibreMatrix, formMatrix, cotangentEval, restrictFibre]

/-- The group matrix at a point of the cotangent bundle. -/
theorem map_baseMatrix (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie) :
    baseMatrix.map (cotangentEval g ν) = (pointMatrix g).1 := by
  ext i j
  simp [baseMatrix, cotangentEval, restrictFibre, pointMatrix, SpecialLinearFunctions.generic]
  rfl

/-- The values of the slice at a point of the cotangent bundle. -/
theorem cotangentEval_sliceVar (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie) (x : Var) :
    cotangentEval g ν (sliceVar baseMatrix fibreMatrix x) =
      sliceVar (pointMatrix g).1 (formMatrix ν) x := by
  rw [map_sliceVar, map_baseMatrix, map_fibreMatrix]

/-- The functions on the trinion over the slice, as functions on the cotangent bundle. -/
def pantsSlice : pants.carrier →ₐ[ℂ] (specialLinear 3).CotangentFunctions :=
  Ideal.Quotient.liftₐ pantsIdeal (MvPolynomial.aeval (sliceVar baseMatrix fibreMatrix))
    fun f hf ↦ eq_of_cotangentEval fun g ν ↦ by
      rw [MvPolynomial.comp_aeval_apply, map_zero,
        show (fun x ↦ cotangentEval g ν (sliceVar baseMatrix fibreMatrix x)) = _ from
          funext (cotangentEval_sliceVar g ν)]
      exact aeval_sliceVar_eq_zero hf (pointMatrix g).2 (trace_formMatrix ν)

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3}
  (ε : Z.carrier ≃ₐ[ℂ] CapFunctions)

/-- The trinion beside the cap, whose group acts through the inverse transpose. -/
abbrev pantsCap (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3) :
    HamiltonianAlgebra fun _ : Fin 3 ⊕ Unit ↦ specialLinear 3 :=
  twist (GroupInvolution.inverseTranspose 3) (prod pants Z) (mark fun _ : Unit ↦ Sum.inr ())

/-- A function on the trinion, on the product with the cap. -/
def inPants : pants.carrier →ₐ[ℂ] (pantsCap Z).carrier :=
  Algebra.TensorProduct.includeLeft

/-- A function on the cap, on the product with the trinion. -/
def inCap : Z.carrier →ₐ[ℂ] (pantsCap Z).carrier :=
  Algebra.TensorProduct.includeRight

/-- A coordinate of the trinion, on the product with the cap. -/
abbrev inPantsCoord (x : Var) : (pantsCap Z).carrier :=
  inPants (coord x : PantsFunctions)

/-- The comoment map of a leg of the trinion. -/
theorem pantsCap_comoment_inl (r : Fin 3) (ξ : Lie) :
    ((pantsCap Z).action (.inl r)).comoment ξ = inPants ((pants.action r).comoment ξ) := by
  refine (twistIf_comoment ..).trans ?_
  rw [mark_eq_false fun _ ↦ Sum.inr_ne_inl]
  exact prod_comoment_inl (X := pants) (Y := Z) r ξ

/-- The comoment map of the cap, read through the inverse transpose. -/
theorem pantsCap_comoment_inr (ξ : Lie) : ((pantsCap Z).action (.inr ())).comoment ξ =
    inCap ((Z.action ()).comoment ((GroupInvolution.inverseTranspose 3).lie ξ)) := by
  refine (twistIf_comoment ..).trans ?_
  rw [mark_apply (fun _ : Unit ↦ (Sum.inr () : Fin 3 ⊕ Unit)) ()]
  exact prod_comoment_inr (X := pants) (Y := Z) () _

/-- A leg of the trinion acts on its functions. -/
theorem pantsCap_act_inl_inPants (r : Fin 3) (g : (specialLinear 3).Point) (p : pants.carrier) :
    ((pantsCap Z).action (.inl r)).act g (inPants p) = inPants ((pants.action r).act g p) := by
  refine (DFunLike.congr_fun (twistIf_act ..) _).trans ?_
  rw [mark_eq_false fun _ ↦ Sum.inr_ne_inl]
  exact (DFunLike.congr_fun (prod_act_inl r g) _).trans (Algebra.TensorProduct.map_tmul _ _ _ _)

/-- A leg of the trinion fixes the functions on the cap. -/
theorem pantsCap_act_inl_inCap (r : Fin 3) (g : (specialLinear 3).Point) (c : Z.carrier) :
    ((pantsCap Z).action (.inl r)).act g (inCap c) = inCap c := by
  refine (DFunLike.congr_fun (twistIf_act ..) _).trans ?_
  rw [mark_eq_false fun _ ↦ Sum.inr_ne_inl]
  exact (DFunLike.congr_fun (prod_act_inl r g) _).trans
    ((Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[ℂ] c) (map_one _)))

/-- The cap fixes the functions on the trinion. -/
theorem pantsCap_act_inr_inPants (g : (specialLinear 3).Point) (p : pants.carrier) :
    ((pantsCap Z).action (.inr ())).act g (inPants p) = inPants p := by
  refine (DFunLike.congr_fun (twistIf_act ..) _).trans ?_
  exact (DFunLike.congr_fun (prod_act_inr () _) _).trans
    ((Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (p ⊗ₜ[ℂ] ·) (map_one _)))

/-- The cap acts on its functions through the inverse transpose. -/
theorem pantsCap_act_inr_inCap (g : (specialLinear 3).Point) (c : Z.carrier) :
    ((pantsCap Z).action (.inr ())).act g (inCap c) =
      inCap ((Z.action ()).act ((GroupInvolution.inverseTranspose 3).point g) c) := by
  refine (DFunLike.congr_fun (twistIf_act ..) _).trans ?_
  rw [mark_apply (fun _ : Unit ↦ (Sum.inr () : Fin 3 ⊕ Unit)) ()]
  exact (DFunLike.congr_fun (prod_act_inr () _) _).trans (Algebra.TensorProduct.map_tmul _ _ _ _)

/-- A comoment map of the trinion at a point. -/
theorem apply_pants_comoment (χ : pants.carrier →ₐ[ℂ] ℂ) (r : Fin 3) (ξ : Lie) :
    χ ((pants.action r).comoment ξ) =
      ((Matrix.of fun i j ↦ χ (coord (.moment r i j) : PantsFunctions)) * mat ξ).trace := by
  rw [pants_comoment]
  let χ' : PantsFunctions →ₐ[ℂ] ℂ := χ
  change χ' _ = ((Matrix.of fun i j ↦ χ' (coord (.moment r i j))) * mat ξ).trace
  simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Restriction to the slice: the trinion at the point over the slice, the cap at the unit of the
group with the parameters of that point. -/
def sliceMap : (pantsCap Z).carrier →ₐ[ℂ] (specialLinear 3).CotangentFunctions :=
  Algebra.TensorProduct.productMap pantsSlice
    (((MvPolynomial.aeval ![sliceParam fibreMatrix, fibreMatrix.det]).comp
      (MvPolynomial.mapAlgHom (unitPoint (G := specialLinear 3)))).comp ε.toAlgHom)

/-- The restriction of a coordinate of the trinion. -/
theorem sliceMap_inPantsCoord (x : Var) :
    sliceMap ε (inPantsCoord x) = sliceVar baseMatrix fibreMatrix x := by
  refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
  rw [map_one, mul_one]
  exact MvPolynomial.aeval_X _ x

/-- The restriction of a coordinate of the trinion at a point. -/
theorem cotangentEval_sliceMap_inPantsCoord (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie)
    (x : Var) : cotangentEval g ν (sliceMap ε (inPantsCoord x)) =
      sliceVar (pointMatrix g).1 (formMatrix ν) x := by
  rw [sliceMap_inPantsCoord, cotangentEval_sliceVar]

/-- The restriction of a function on the cap at a point. -/
theorem cotangentEval_sliceMap_inCap (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie)
    (c : Z.carrier) : cotangentEval g ν (sliceMap ε (inCap c)) =
      capEval unitPoint (sliceParam (formMatrix ν), (formMatrix ν).det) (ε c) := by
  refine (congrArg (cotangentEval g ν)
    (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _)).trans ?_
  rw [map_one, one_mul]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, capEval]
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  fin_cases i
  · simp [map_sliceParam, map_fibreMatrix]
  · simp [AlgHom.map_det, map_fibreMatrix]

/-- A comoment map of the trinion, on the slice. -/
theorem cotangentEval_sliceMap_comoment (g : (specialLinear 3).Point) (ν : Module.Dual ℂ Lie)
    (r : Fin 3) (ξ : Lie) :
    cotangentEval g ν (sliceMap ε (inPants ((pants.action r).comoment ξ))) =
      (sliceMoment (pointMatrix g).1 (formMatrix ν) r * mat ξ).trace := by
  refine (apply_pants_comoment (((cotangentEval g ν).comp (sliceMap ε)).comp inPants) r ξ).trans ?_
  congr 2
  ext i j
  exact cotangentEval_sliceMap_inPantsCoord ε g ν (.moment r i j)

/-- A matrix is fixed by the unit of the group. -/
theorem adjoint_unitPoint (ξ : Lie) :
    PointDerivation.adjoint (pointInv (unitPoint (G := specialLinear 3))) ξ = ξ := by
  rw [show pointInv (unitPoint (G := specialLinear 3)) =
      (1 : WithConv (specialLinear 3).Point).ofConv from (congrArg WithConv.ofConv inv_one : _)]
  exact PointDerivation.adjoint_one ξ

/-- The comoment map of the cap at the unit, read through the inverse transpose. -/
theorem capEval_comoment_twist (hZ : IsCapCoordinates Z ε) (p : ℂ × ℂ) (ξ : Lie) :
    capEval unitPoint p (ε ((Z.action ()).comoment ((GroupInvolution.inverseTranspose 3).lie ξ))) =
      -(sliceMatrix p.1 p.2 * mat ξ).trace := by
  rw [hZ.capEval_comoment, adjoint_unitPoint, capForm]
  refine (GroupInvolution.traceDual_inverseTranspose (n := 3) _ ξ).trans ?_
  change (_ * mat ξ).trace = _
  rw [← Matrix.trace_neg, ← Matrix.neg_mul]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sliceMatrix]

/-- **A point of the trinion with the third moment on the slice is a point over the slice.** -/
theorem exists_eq_sliceVar (χ : PantsFunctions →ₐ[ℂ] ℂ) {p q : ℂ}
    (h : ∀ i j, χ (coord (.moment 2 i j)) = sliceMatrix p q i j) :
    ∃ γ N : Matrix (Fin 3) (Fin 3) ℂ, γ.det = 1 ∧ N.trace = 0 ∧
      (∀ x, χ (coord x) = sliceVar γ N x) ∧ sliceParam N = p ∧ N.det = q := by
  have hR := (relations_ofCoord χ).1
  set t := Triple.ofCoord (χ ∘ coord)
  let Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k ↦ slice t.tensor (Pi.single k 1)
  let D : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k ↦ slice t.cotensor (Pi.single k 1)
  have hμ : t.moment 2 = sliceMatrix p q := Matrix.ext h
  have hlin : ∀ (T : Fin 3 → Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ),
      slice T v = ∑ l, v l • slice T (Pi.single l 1) := fun T v ↦ by
    ext i j
    simp [slice, Fin.sum_univ_three, dotProduct, Matrix.sum_apply]
    ring
  have h1 : (sliceMatrix p q)ᵀ *ᵥ Pi.single 2 1 = Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [sliceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : (Pi.single 2 1 : Fin 3 → ℂ) ⨯₃ Pi.single 1 1 = -Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [cross_apply]
  have hadj : (Q 2).adjugateᵀ = -D 0 := by
    have := hR.adjugate_slice (Pi.single 2 1)
    rw [hμ, h1, h2] at this
    rw [this]
    ext i j
    simp [D, slice, dotProduct]
  have hdet : (Q 2).det = 1 := by
    rw [hR.det_slice, hμ, h1, h2]
    simp [sliceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨γ, N, hγ, hN, hm, hQ, hD, hp, hq⟩ := exists_sliceValue (μ := t.moment) (Q := Q) (D := D)
    hμ (hR.trace_moment 1) (fun k ↦ (hR.moment_mul_slice _).trans ((hlin _ _).trans
      (Finset.sum_congr rfl fun l _ ↦ by simp [Q])))
    ((hR.moment_mul_slice _).trans (hR.slice_mul_moment _).symm)
    (fun k ↦ (hR.moment_mul_coslice _).trans ((hlin _ _).trans
      (Finset.sum_congr rfl fun l _ ↦ by simp [D])))
    hadj hdet (hR.trace_sq_moment 2).symm (hR.det_moment 2).symm
  refine ⟨γ, N, hγ, hN, fun x ↦ ?_, hp, hq⟩
  cases x with
  | moment l i j => exact congrFun (congrFun (congrFun hm l) i) j
  | tensor u =>
    refine Eq.trans ?_ (congrFun (congrFun (congrFun hQ (u 2)) (u 0)) (u 1))
    simp only [Q, slice, Matrix.of_apply, dotProduct_single_one, t, Triple.ofCoord,
      Function.comp_apply]
    exact congrArg (fun w ↦ χ (coord (.tensor w))) (funext fun r ↦ by fin_cases r <;> rfl)
  | cotensor u =>
    refine Eq.trans ?_ (congrFun (congrFun (congrFun hD (u 2)) (u 0)) (u 1))
    simp only [D, slice, Matrix.of_apply, dotProduct_single_one, t, Triple.ofCoord,
      Function.comp_apply]
    exact congrArg (fun w ↦ χ (coord (.cotensor w))) (funext fun r ↦ by fin_cases r <;> rfl)

/-- Maps out of the product with the cap are determined on the two factors. -/
theorem pantsCap_algHom_ext {F F' : (pantsCap Z).carrier →ₐ[ℂ] ℂ}
    (hp : ∀ x, F (inPantsCoord x) = F' (inPantsCoord x))
    (hc : ∀ c, F (inCap c) = F' (inCap c)) : F = F' := by
  refine Algebra.TensorProduct.ext ?_ (AlgHom.ext hc)
  exact Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun x ↦ hp x)

variable {ε}

/-- **The kernel of the restriction to the slice on the invariants** is the radical of the ideal
of the moment maps of the third leg and the cap. -/
theorem mem_radical_iff_sliceMap_eq_zero (hZ : IsCapCoordinates Z ε) {z : (pantsCap Z).carrier}
    (hz : z ∈ pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()) :
    z ∈ (pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).radical ↔
      sliceMap ε z = 0 := by
  refine ⟨fun hrad ↦ eq_of_cotangentEval fun g ν ↦ ?_, fun h0 ↦ ?_⟩
  · rw [map_zero]
    have hI : pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) ≤
        RingHom.ker ((cotangentEval g ν).comp (sliceMap ε)) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨⟨⟨⟩, ξ⟩, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change (cotangentEval g ν).comp (sliceMap ε) (((pantsCap Z).action (.inl 2)).comoment ξ +
        ((pantsCap Z).action (.inr ())).comoment ξ) = 0
      rw [map_add, pantsCap_comoment_inl, pantsCap_comoment_inr, AlgHom.comp_apply,
        AlgHom.comp_apply, cotangentEval_sliceMap_comoment, cotangentEval_sliceMap_inCap,
        capEval_comoment_twist ε hZ]
      simp [sliceMoment]
    obtain ⟨n, hn⟩ := hrad
    have := hI hn
    rw [RingHom.mem_ker, map_pow] at this
    exact (pow_eq_zero_iff' (n := n)).1 this |>.1
  · by_contra hrad
    have hfin : Algebra.FiniteType ℂ (pantsCap Z).carrier :=
      haveI : Algebra.FiniteType ℂ Z.carrier := finiteType_of_capEquiv ε
      haveI : Algebra.FiniteType ℂ pants.carrier := finiteType_pantsFunctions
      finiteType_prod (X := pants) (Y := Z)
    set J := (pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).radical with hJ
    have : IsReduced ((pantsCap Z).carrier ⧸ J) :=
      (Ideal.isRadical_iff_quotient_reduced J).1 (Ideal.radical_isRadical _)
    have : Algebra.FiniteType ℂ ((pantsCap Z).carrier ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ_surjective ℂ J)
    obtain ⟨f, hf⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) (Z := _ ⧸ J)
      (c := Ideal.Quotient.mk J z) fun h ↦ hrad (Ideal.Quotient.eq_zero_iff_mem.1 h)
    let χ : (pantsCap Z).carrier →ₐ[ℂ] ℂ := f.comp (Ideal.Quotient.mkₐ ℂ J)
    let g₀ : (specialLinear 3).Point :=
      ((χ.comp inCap).comp ε.symm.toAlgHom).comp (IsScalarTower.toAlgHom ℂ _ _)
    let h₀ : (specialLinear 3).Point := (GroupInvolution.inverseTranspose 3).point g₀
    let χ' : (pantsCap Z).carrier →ₐ[ℂ] ℂ :=
      χ.comp (pairAct (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) () h₀)
    have hχI : ∀ ξ, χ (((pantsCap Z).action (.inl 2)).comoment ξ +
        ((pantsCap Z).action (.inr ())).comoment ξ) = 0 := fun ξ ↦ by
      have hmem : ((pantsCap Z).action (.inl 2)).comoment ξ +
          ((pantsCap Z).action (.inr ())).comoment ξ ∈
          pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () :=
        Ideal.subset_span ⟨((), ξ), rfl⟩
      exact (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical hmem))).trans
        (map_zero f)
    have hχ'I : ∀ ξ, χ' (((pantsCap Z).action (.inl 2)).comoment ξ) +
        χ' (((pantsCap Z).action (.inr ())).comoment ξ) = 0 := fun ξ ↦ by
      rw [← map_add]
      refine Eq.trans ?_ (hχI (PointDerivation.adjoint h₀ ξ))
      show χ (((pantsCap Z).action (.inl 2)).act h₀ (((pantsCap Z).action (.inr ())).act h₀ _)) = _
      rw [map_add, (pantsCap Z).act_comoment _ _ Sum.inr_ne_inl,
        HamiltonianAction.act_comoment_adjoint, map_add,
        HamiltonianAction.act_comoment_adjoint, (pantsCap Z).act_comoment _ _ Sum.inl_ne_inr]
    have hpair : ∀ c, pairAct (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) () h₀
        (inCap c) = inCap ((Z.action ()).act g₀ c) := fun c ↦ by
      change ((pantsCap Z).action (.inl 2)).act h₀ (((pantsCap Z).action (.inr ())).act h₀ _) = _
      rw [pantsCap_act_inr_inCap, pantsCap_act_inl_inCap,
        show (GroupInvolution.inverseTranspose 3).point h₀ = g₀ from
          (GroupInvolution.inverseTranspose 3).point_point g₀]
    set p : ℂ × ℂ := (χ' (inCap (ε.symm (MvPolynomial.X 0))),
      χ' (inCap (ε.symm (MvPolynomial.X 1)))) with hp
    have hbase : ∀ q, χ' (inCap (ε.symm (MvPolynomial.C q))) = unitPoint q := fun q ↦ by
      refine (congrArg χ ((hpair _).trans (congrArg inCap
        ((ε.eq_symm_apply).2 (hZ.act_base g₀ q))))).trans ?_
      refine (apply_leftShift_pointInv g₀ g₀ q).trans ?_
      rw [inv_mul_cancel]
      rfl
    have hcap : ∀ c, χ' (inCap c) = capEval unitPoint p (ε c) := fun c ↦ by
      have : (χ'.comp inCap).comp ε.symm.toAlgHom = capEval unitPoint p :=
        MvPolynomial.algHom_ext' (AlgHom.ext fun q ↦ by simpa using hbase q) fun i ↦ by
          fin_cases i <;> simp [hp]
      simpa using DFunLike.congr_fun this (ε c)
    have hμ : ∀ i j, χ' (inPantsCoord (.moment 2 i j)) = sliceMatrix p.1 p.2 i j := fun i j ↦ by
      have h := hχ'I (dualVector i j)
      rw [pantsCap_comoment_inl, pantsCap_comoment_inr, hcap, capEval_comoment_twist ε hZ] at h
      let ψ : PantsFunctions →ₐ[ℂ] ℂ := χ'.comp inPants
      have htr := (relations_ofCoord ψ).1.trace_moment 2
      rw [show χ' (inPants ((pants.action 2).comoment (dualVector i j))) =
          ((Triple.ofCoord (ψ ∘ coord)).moment 2 * mat (dualVector i j)).trace from
          apply_pants_comoment (χ'.comp inPants) 2 (dualVector i j),
        trace_mul_dualVector_of_trace_eq_zero htr,
        trace_mul_dualVector_of_trace_eq_zero (by simp [sliceMatrix, Matrix.trace_fin_three])] at h
      exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)
    obtain ⟨γ, N, hγ, hN, hx, hp₁, hp₂⟩ := exists_eq_sliceVar (χ'.comp inPants) hμ
    obtain ⟨ν, rfl⟩ := exists_formMatrix_eq hN
    let g : (specialLinear 3).Point := SpecialLinearFunctions.lift γ hγ
    have hg : (pointMatrix g).1 = γ :=
      Matrix.ext fun i j ↦ SpecialLinearFunctions.lift_entry γ hγ i j
    have key : χ' = (cotangentEval g ν).comp (sliceMap ε) := by
      refine pantsCap_algHom_ext (fun x ↦ ?_) fun c ↦ ?_
      · refine Eq.trans ?_ (cotangentEval_sliceMap_inPantsCoord ε g ν x).symm
        rw [hg]
        exact hx x
      · refine (hcap c).trans ((cotangentEval_sliceMap_inCap ε g ν c).trans ?_).symm
        rw [hp₁, hp₂]
    refine hf ?_
    have hfix := mem_pairInvariants.1 hz () h₀
    calc f (Ideal.Quotient.mk J z) = χ z := rfl
      _ = χ' z := (congrArg χ hfix).symm
      _ = 0 := by rw [key, AlgHom.comp_apply, h0, map_zero]

end GarsideBaxter.MooreTachikawa.SlThree

end
