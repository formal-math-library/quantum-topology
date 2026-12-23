/-
The pair of pants glued to the cap is the cotangent bundle of `SL₂`.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Pairs
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsSlice

/-!
# The pants glued to the cap

The invariant functions `x_{ik0} g₁₁ - x_{ik1} g₀₁` restrict on the slice to the entries of the
group and the comoment map of the second leg to minus the fibre coordinates.  So the contraction
of the pants with the cap along the third leg is the cotangent bundle, the first leg translating
on the left and the second on the right.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlTwo.groupLift ε i j`: the invariant lift of an entry.

## Main results

* `GarsideBaxter.MooreTachikawa.SlTwo.pants_cap`: the contraction is the cotangent bundle.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv
open SlTwo (Lie mat tangentE tangentH tangentF smooth_functions)
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa.SlTwo

/-- A point acts on a variable by the adjugate of its matrix on the index of the leg. -/
theorem pants_act_pantsVar (r : Fin 3) (g : (specialLinear 2).Point) (u : Fin 3 → Fin 2) :
    (pants.action r).act g (pantsVar u) = legMap r (pointMatrix g).1.adjugate pantsVar u :=
  pants_act_X r g u

/-- The comoment map of a leg differentiates a variable by its matrix on the index of the leg. -/
theorem bracket_comoment_pantsVar (r : Fin 3) (ξ : Lie) (u : Fin 3 → Fin 2) :
    pants.poisson.bracket ((pants.action r).comoment ξ) (pantsVar u) =
      -legMap r (mat ξ) pantsVar u :=
  bracket_legComoment_X r ξ u

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2}
  (ε : Z.carrier ≃ₐ[ℂ] Polynomial (specialLinear 2).functions)

/-- A leg of the pants acts on the functions on the pants. -/
theorem act_inl_inPants (r : Fin 3) (g : (specialLinear 2).Point) (p : pants.carrier) :
    ((pantsCap Z).action (.inl r)).act g (inPants p) = inPants ((pants.action r).act g p) :=
  (DFunLike.congr_fun (prod_act_inl r g) _).trans (Algebra.TensorProduct.map_tmul _ _ _ _)

/-- A leg of the pants fixes the functions on the cap. -/
theorem act_inl_inCap (r : Fin 3) (g : (specialLinear 2).Point) (c : Z.carrier) :
    ((pantsCap Z).action (.inl r)).act g (inCap c) = inCap c :=
  (DFunLike.congr_fun (prod_act_inl r g) _).trans
    ((Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[ℂ] c) (map_one _)))

/-- The cap fixes the functions on the pants. -/
theorem act_inr_inPants (g : (specialLinear 2).Point) (p : pants.carrier) :
    ((pantsCap Z).action (.inr ())).act g (inPants p) = inPants p :=
  (DFunLike.congr_fun (prod_act_inr () g) _).trans
    ((Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (p ⊗ₜ[ℂ] ·) (map_one _)))

/-- The cap acts on its functions. -/
theorem act_inr_inCap (g : (specialLinear 2).Point) (c : Z.carrier) :
    ((pantsCap Z).action (.inr ())).act g (inCap c) = inCap ((Z.action ()).act g c) :=
  (DFunLike.congr_fun (prod_act_inr () g) _).trans (Algebra.TensorProduct.map_tmul _ _ _ _)

/-- Brackets of functions on the pants. -/
theorem bracket_inPants_inPants (p q : pants.carrier) :
    (pantsCap Z).poisson.bracket (inPants p) (inPants q) =
      inPants (pants.poisson.bracket p q) :=
  prod_bracket_inl (X := pants) (Y := Z) p q

/-- Brackets of functions on the cap. -/
theorem bracket_inCap_inCap (c d : Z.carrier) :
    (pantsCap Z).poisson.bracket (inCap c) (inCap d) = inCap (Z.poisson.bracket c d) :=
  prod_bracket_inr (X := pants) (Y := Z) c d

/-- The two factors commute. -/
theorem bracket_inPants_inCap (p : pants.carrier) (c : Z.carrier) :
    (pantsCap Z).poisson.bracket (inPants p) (inCap c) = 0 :=
  prod_bracket_inl_inr (X := pants) (Y := Z) p c

/-- An entry of the second column of the group, on the product with the pants. -/
def capColumn (a : Fin 2) : (pantsCap Z).carrier :=
  inCap (ε.symm (Polynomial.C (entryFunction 2 a 1)))

/-- The invariant function `x_{ik0} g₁₁ - x_{ik1} g₀₁`. -/
def glueEntry (i k : Fin 2) : (pantsCap Z).carrier :=
  inPants (pantsVar ![i, k, 0]) * capColumn ε 1 - inPants (pantsVar ![i, k, 1]) * capColumn ε 0

/-- The invariant lift of an entry of the group. -/
def groupLift (i j : Fin 2) : (pantsCap Z).carrier :=
  ![-glueEntry ε i 1, glueEntry ε i 0] j

/-- The invariant lift of a fibre coordinate. -/
def fibreLift (η : Lie) : (pantsCap Z).carrier :=
  -((pantsCap Z).action (.inl 1)).comoment η

/-- The lift of a fibre coordinate as a function on the pants. -/
theorem fibreLift_eq (η : Lie) :
    (fibreLift η : (pantsCap Z).carrier) = -inPants ((pants.action 1).comoment η) :=
  congrArg Neg.neg (prod_comoment_inl 1 η)

/-- The lift of a fibre coordinate is invariant. -/
theorem fibreLift_mem (η : Lie) :
    (fibreLift η : (pantsCap Z).carrier) ∈
      pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () :=
  neg_mem (comoment_mem_pairInvariants (fun _ ↦ ⟨by simp, Sum.inl_ne_inr⟩) _)

variable {ε}

/-- The first leg moves the first index of the invariant functions. -/
theorem act_zero_glueEntry (g : (specialLinear 2).Point) (i k : Fin 2) :
    ((pantsCap Z).action (.inl 0)).act g (glueEntry ε i k) =
      (pointMatrix g).1.adjugate i 0 • glueEntry ε 0 k +
        (pointMatrix g).1.adjugate i 1 • glueEntry ε 1 k := by
  simp only [glueEntry, capColumn, map_sub, map_mul, act_inl_inPants, act_inl_inCap,
    pants_act_pantsVar, legMap, map_add, Fin.sum_univ_two, update_zero_eq,
    Matrix.cons_val, Algebra.smul_def, AlgHom.commutes]
  ring

/-- The second leg moves the second index of the invariant functions. -/
theorem act_one_glueEntry (g : (specialLinear 2).Point) (i k : Fin 2) :
    ((pantsCap Z).action (.inl 1)).act g (glueEntry ε i k) =
      (pointMatrix g).1.adjugate k 0 • glueEntry ε i 0 +
        (pointMatrix g).1.adjugate k 1 • glueEntry ε i 1 := by
  simp only [glueEntry, capColumn, map_sub, map_mul, act_inl_inPants, act_inl_inCap,
    pants_act_pantsVar, legMap, map_add, Fin.sum_univ_two, update_one_eq,
    Matrix.cons_val, Algebra.smul_def, AlgHom.commutes]
  ring

/-- The first leg translates the lifts of the entries on the left. -/
theorem act_zero_groupLift (g : (specialLinear 2).Point) (i j : Fin 2) :
    ((pantsCap Z).action (.inl 0)).act g (groupLift ε i j) =
      (pointMatrix g).1.adjugate i 0 • groupLift ε 0 j +
        (pointMatrix g).1.adjugate i 1 • groupLift ε 1 j := by
  fin_cases j <;> simp [groupLift, act_zero_glueEntry, add_comm]

/-- The second leg translates the lifts of the entries on the right. -/
theorem act_one_groupLift (g : (specialLinear 2).Point) (i j : Fin 2) :
    ((pantsCap Z).action (.inl 1)).act g (groupLift ε i j) =
      (pointMatrix g).1 0 j • groupLift ε i 0 + (pointMatrix g).1 1 j • groupLift ε i 1 := by
  fin_cases j <;> simp [groupLift, act_one_glueEntry, Matrix.adjugate_fin_two]
  abel

/-- The comoment map of the second leg differentiates the invariant functions. -/
theorem bracket_fibreLift_glueEntry (η : Lie) (i k : Fin 2) :
    (pantsCap Z).poisson.bracket (fibreLift η) (glueEntry ε i k) =
      mat η k 0 • glueEntry ε i 0 + mat η k 1 • glueEntry ε i 1 := by
  simp only [fibreLift_eq, glueEntry, capColumn, map_sub, map_neg, LinearMap.neg_apply,
    (pantsCap Z).poisson.leibniz, bracket_inPants_inPants, bracket_inPants_inCap,
    bracket_comoment_pantsVar, legMap, map_neg, map_add, Fin.sum_univ_two,
    update_one_eq, Matrix.cons_val, Algebra.smul_def, map_mul,
    AlgHom.commutes]
  ring

/-- The comoment map of the second leg differentiates the lifts of the entries along the group. -/
theorem bracket_fibreLift_groupLift (η : Lie) (i j : Fin 2) :
    (pantsCap Z).poisson.bracket (fibreLift η) (groupLift ε i j) =
      -(mat η 0 j • groupLift ε i 0 + mat η 1 j • groupLift ε i 1) := by
  fin_cases j <;> simp [groupLift, bracket_fibreLift_glueEntry, SlTwo.mat_one_one]
  abel

variable (hZ : IsCapCoordinates Z ε)
include hZ

/-- The entries of the second column of the cap commute. -/
theorem bracket_capColumn (a b : Fin 2) :
    (pantsCap Z).poisson.bracket (capColumn ε a) (capColumn ε b) = 0 := by
  rw [capColumn, capColumn, bracket_inCap_inCap, show Z.poisson.bracket
    (ε.symm (Polynomial.C (entryFunction 2 a 1)))
    (ε.symm (Polynomial.C (entryFunction 2 b 1))) = 0 from ?_, map_zero]
  fin_cases a <;> fin_cases b
  · exact Z.poisson.bracket_self _
  · exact hZ.bracket_column
  · rw [Z.poisson.bracket_swap]
    exact neg_eq_zero.2 hZ.bracket_column
  · exact Z.poisson.bracket_self _

/-- The invariant functions commute. -/
theorem bracket_glueEntry (i k i' k' : Fin 2) :
    (pantsCap Z).poisson.bracket (glueEntry ε i k) (glueEntry ε i' k') = 0 := by
  have hX : ∀ u w, pants.poisson.bracket (pantsVar u) (pantsVar w) =
      algebraMap ℂ pants.carrier (legForm u w) := fun u w ↦ pants_bracket_X u w
  have hPC : ∀ p a, (pantsCap Z).poisson.bracket (inPants p) (capColumn ε a) = 0 :=
    fun p a ↦ bracket_inPants_inCap p _
  have hCP : ∀ p a, (pantsCap Z).poisson.bracket (capColumn ε a) (inPants p) = 0 := fun p a ↦ by
    rw [(pantsCap Z).poisson.bracket_swap, hPC, neg_zero]
  have h00 : legForm ![i, k, 0] ![i', k', 0] = 0 := by
    simp [legForm, planeForm, Fin.prod_univ_three]
  have h11 : legForm ![i, k, 1] ![i', k', 1] = 0 := by
    simp [legForm, planeForm, Fin.prod_univ_three]
  have h10 : legForm ![i, k, 1] ![i', k', 0] = -legForm ![i, k, 0] ![i', k', 1] := by
    simp [legForm, planeForm, Fin.prod_univ_three]
  simp only [glueEntry, map_sub, LinearMap.sub_apply, (pantsCap Z).poisson.leibniz,
    (pantsCap Z).poisson.bracket_skew_and_leibniz.2, bracket_inPants_inPants, hX, hPC, hCP,
    bracket_capColumn hZ, AlgHom.commutes, h00, h11, h10, map_neg, map_zero, mul_zero, zero_add,
    add_zero]
  ring

/-- The lifts of the entries commute. -/
theorem bracket_groupLift (i j i' j' : Fin 2) :
    (pantsCap Z).poisson.bracket (groupLift ε i j) (groupLift ε i' j') = 0 := by
  fin_cases j <;> fin_cases j' <;> simp [groupLift, bracket_glueEntry hZ]

/-- The invariant functions are invariant. -/
theorem glueEntry_mem (i k : Fin 2) :
    glueEntry ε i k ∈ pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () := by
  refine mem_pairInvariants.2 fun _ g ↦ ?_
  show ((pantsCap Z).action (.inl 2)).act g (((pantsCap Z).action (.inr ())).act g
    (glueEntry ε i k)) = glueEntry ε i k
  have hC : ∀ a, ((pantsCap Z).action (.inr ())).act g (capColumn ε a) =
      (pointMatrix g).1.adjugate a 0 • capColumn ε 0 +
        (pointMatrix g).1.adjugate a 1 • capColumn ε 1 := fun a ↦ by
    refine (act_inr_inCap g _).trans ?_
    rw [(ε.eq_symm_apply).2 (hZ.act_base g _), leftShift_entryFunction, Fin.sum_univ_two,
      pointMatrix_pointInv]
    simp only [capColumn, ← Polynomial.smul_C, map_add, map_smul]
  have hdet := congrArg (algebraMap ℂ (pantsCap Z).carrier) (pointMatrix g).2
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one] at hdet
  simp only [glueEntry, map_sub, map_mul, act_inr_inPants, hC, map_add, map_smul]
  simp only [capColumn, act_inl_inPants, act_inl_inCap, pants_act_pantsVar, legMap, map_add,
    Fin.sum_univ_two, update_two_eq, Matrix.cons_val, Algebra.smul_def,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
    map_mul, AlgHom.commutes]
  linear_combination
    (inPants (pantsVar ![i, k, 0]) * inCap (ε.symm (Polynomial.C (entryFunction 2 1 1))) -
      inPants (pantsVar ![i, k, 1]) * inCap (ε.symm (Polynomial.C (entryFunction 2 0 1)))) * hdet

/-- The lifts of the entries are invariant. -/
theorem groupLift_mem (i j : Fin 2) :
    groupLift ε i j ∈ pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () := by
  fin_cases j
  · exact neg_mem (glueEntry_mem hZ i 1)
  · exact glueEntry_mem hZ i 0

omit hZ

/-- The lifts of the entries restrict to the entries. -/
theorem sliceMap_groupLift (i j : Fin 2) :
    sliceMap ε (groupLift ε i j) = baseFunction (entryFunction 2 i j) := by
  refine eq_of_cotangentEval fun g ν ↦ ?_
  have hcol : ∀ a, cotangentEval g ν (sliceMap ε (capColumn ε a)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) a 1 := fun a ↦ by
    rw [capColumn, cotangentEval_sliceMap_inCap, ε.apply_symm_apply, capEval_C]
    exact SpecialLinearFunctions.counitAlg_entry ℂ 2 a 1
  have hR : ∀ k, cotangentEval g ν (sliceMap ε (glueEntry ε i k)) =
      ![(pointMatrix g).1 i 1, -(pointMatrix g).1 i 0] k := fun k ↦ by
    simp only [glueEntry, map_sub, map_mul, cotangentEval_sliceMap_inPants, hcol]
    fin_cases k <;> simp [sliceValue]
  have hb : cotangentEval g ν (baseFunction (entryFunction 2 i j)) = (pointMatrix g).1 i j := by
    simp [cotangentEval, restrictFibre]
    rfl
  rw [hb]
  fin_cases j <;> simp [groupLift, hR]

/-- The lifts of the fibre coordinates restrict to the fibre coordinates. -/
theorem sliceMap_fibreLift (η : Lie) : sliceMap ε (fibreLift η) = fibreFunction η := by
  refine eq_of_cotangentEval fun g ν ↦ ?_
  rw [fibreLift_eq, map_neg, map_neg, cotangentEval_sliceMap_comoment,
    momentValue_one_sliceValue (pointMatrix g).2 _ _ (by simp [formMatrix])
      (SlTwo.mat_one_one η), neg_neg, trace_formMatrix_mul]
  simp [cotangentEval, restrictFibre]

include hZ

/-- Restriction to the slice is onto on the invariant functions. -/
theorem sliceMap_invariants_surjective :
    Function.Surjective ((sliceMap ε).comp
      (pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).val) :=
  surjective_of_entryFunction _
    (fun i j ↦ ⟨⟨_, groupLift_mem hZ i j⟩, sliceMap_groupLift i j⟩)
    fun η ↦ ⟨⟨_, fibreLift_mem η⟩, sliceMap_fibreLift η⟩

/-- **The pants glued to the cap are the cotangent bundle**, the first leg translating on the
left and the second on the right. -/
theorem pants_cap {T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ specialLinear 2}
    (hT : IsContraction (pantsCap Z) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ())
      (Sum.elim (fun _ ↦ .inl 0) fun _ ↦ .inl 1) T) :
    T.split.IsCotangent := by
  set S := pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()
  obtain ⟨π, hπ⟩ := hT
  have hΦ : RightComodule.IsInvariantQuotient S
      (pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).radical
      ((sliceMap ε).comp S.val) :=
    ⟨sliceMap_invariants_surjective hZ, fun x ↦ (mem_radical_iff_sliceMap_eq_zero hZ x.2).symm⟩
  obtain ⟨σ, hσ⟩ := hπ.isInvariantQuotient.exists_algEquiv hΦ
  let e : (specialLinear 2).CotangentFunctions ≃ₐ[ℂ] T.carrier := σ.symm
  have he : ∀ z : S, e (sliceMap ε z) = π z := fun z ↦ σ.symm_apply_eq.2 (hσ z).symm
  let b : (specialLinear 2).functions →ₐ[ℂ] T.carrier :=
    e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let Γ : Fin 2 → Fin 2 → S := fun i j ↦ ⟨_, groupLift_mem hZ i j⟩
  let F : Lie → S := fun η ↦ ⟨_, fibreLift_mem η⟩
  have hb : ∀ i j, b (entryFunction 2 i j) = π (Γ i j) := fun i j ↦
    (congrArg e (sliceMap_groupLift i j)).symm.trans (he (Γ i j))
  have hη : ∀ η, e (fibreFunction η) = π (F η) := fun η ↦
    (congrArg e (sliceMap_fibreLift η)).symm.trans (he (F η))
  have hμ : ∀ η, (T.action (.inr ())).comoment η = -e (fibreFunction η) := fun η ↦ by
    obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inr ()) η
    rw [hη, ← hr', ← map_neg]
    exact congrArg π
      (Subtype.ext (hr.trans (neg_neg (((pantsCap Z).action (.inl 1)).comoment η)).symm))
  have hη' : ∀ η, e (fibreFunction η) = -(T.action (.inr ())).comoment η := fun η ↦ by
    rw [hμ, neg_neg]
  have hleib : ∀ (x : T.carrier) f f', T.poisson.bracket x (b (f * f')) =
      b f * T.poisson.bracket x (b f') + b f' * T.poisson.bracket x (b f) := fun x f f' ↦ by
    rw [map_mul, T.poisson.leibniz]
    ring
  refine isCotangent_iff.2
      ⟨e, ⟨fun f f' ↦ ?_, fun η f ↦ ?_, fun η η' ↦ ?_, fun g f ↦ ?_, fun g η ↦ ?_,
    fun g f ↦ ?_, fun g η ↦ ?_, fun g ξ ↦ ?_, hμ⟩⟩
  · have key : ∀ x, (∀ i j, T.poisson.bracket x (b (entryFunction 2 i j)) = 0) →
        ∀ f, T.poisson.bracket x (b f) = 0 := fun x hx ↦
      LinearMap.congr_fun (eq_of_leibniz_entry b
        (D := T.poisson.bracket x ∘ₗ b.toLinearMap) (D' := 0) (hleib x) (by simp) hx)
    change T.poisson.bracket (b f) (b f') = 0
    refine key _ (fun i j ↦ ?_) f'
    rw [T.poisson.bracket_swap]
    refine neg_eq_zero.2 (key _ (fun i' j' ↦ ?_) f)
    obtain ⟨r, hr, hr'⟩ := hπ.bracket (Γ i j) (Γ i' j')
    rw [hb, hb, ← hr', show r = 0 from Subtype.ext (hr.trans (bracket_groupLift hZ i j i' j')),
      map_zero]
  · refine LinearMap.congr_fun (eq_of_leibniz_entry b
      (D := T.poisson.bracket (e (fibreFunction η)) ∘ₗ b.toLinearMap)
      (D' := -(b.toLinearMap ∘ₗ (PointDerivation.leftInvariant η).toLinearMap))
      (hleib _) (fun f f' ↦ ?_) fun i j ↦ ?_) f
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Derivation.coeFn_coe]
      refine Eq.trans ?_ (congrArg Neg.neg (congrArg b (leftInvariant_entry η i j))).symm
      rw [Fin.sum_univ_two, hη, hb]
      obtain ⟨r, hr, hr'⟩ := hπ.bracket (F η) (Γ i j)
      rw [← hr', show r = -(mat η 0 j • Γ i 0 + mat η 1 j • Γ i 1) from
        Subtype.ext (hr.trans (bracket_fibreLift_groupLift η i j)), map_neg, map_add, map_smul,
        map_smul, ← hb, ← hb, ← map_smul b, ← map_smul b, ← map_add b]
      rfl
  · change T.poisson.bracket (e (fibreFunction η)) (e (fibreFunction η')) =
      -e (fibreFunction ⁅η, η'⁆)
    rw [hη', hη', hη', map_neg, map_neg, LinearMap.neg_apply, neg_neg, neg_neg]
    exact ((T.action (.inr ())).comoment_lie η η').symm
  · refine DFunLike.congr_fun (SpecialLinearFunctions.algHom_ext
      (f := ((T.action (.inl ())).act g).comp b)
      (g := b.comp (leftShift (pointInv g))) fun i j ↦ ?_) f
    change (T.action (.inl ())).act g (b (entryFunction 2 i j)) =
      b (leftShift (pointInv g) (entryFunction 2 i j))
    obtain ⟨r, hr, hr'⟩ := hπ.act (.inl ()) g (Γ i j)
    rw [leftShift_entryFunction, Fin.sum_univ_two, pointMatrix_pointInv, map_add, map_smul,
      map_smul, hb, hb, hb, ← hr',
      show r = (pointMatrix g).1.adjugate i 0 • Γ 0 j + (pointMatrix g).1.adjugate i 1 • Γ 1 j from
        Subtype.ext (hr.trans (act_zero_groupLift g i j)), map_add, map_smul, map_smul]
  · change (T.action (.inl ())).act g (e (fibreFunction η)) = e (fibreFunction η)
    rw [hη', map_neg, T.act_comoment _ _ Sum.inl_ne_inr]
  · refine DFunLike.congr_fun (SpecialLinearFunctions.algHom_ext
      (f := ((T.action (.inr ())).act g).comp b) (g := b.comp (rightShift g)) fun i j ↦ ?_) f
    change (T.action (.inr ())).act g (b (entryFunction 2 i j)) =
      b (rightShift g (entryFunction 2 i j))
    obtain ⟨r, hr, hr'⟩ := hπ.act (.inr ()) g (Γ i j)
    rw [rightShift_entryFunction, Fin.sum_univ_two, map_add, map_smul, map_smul, hb, hb, hb, ← hr',
      show r = (pointMatrix g).1 0 j • Γ i 0 + (pointMatrix g).1 1 j • Γ i 1 from
        Subtype.ext (hr.trans (act_one_groupLift g i j)), map_add, map_smul, map_smul]
  · change (T.action (.inr ())).act g (e (fibreFunction η)) =
      e (fibreFunction (PointDerivation.adjoint g η))
    rw [hη', hη', map_neg, HamiltonianAction.act_comoment_adjoint]
  · change restrictFibre g (e.symm ((T.action (.inl ())).comoment ξ)) = _
    obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inl ()) ξ
    rw [← hr', show e.symm (π r) = sliceMap ε r from hσ r]
    refine eq_of_forall_lift fun ν ↦ ?_
    change cotangentEval g ν (sliceMap ε r) = _
    have hN : formMatrix ν 1 1 = -formMatrix ν 0 0 := by simp [formMatrix]
    have hM : mat (PointDerivation.adjoint (pointInv g) ξ) =
        (pointMatrix g).1.adjugate * mat ξ * (pointMatrix g).1 :=
      (SpecialLinearFunctions.tangentMatrix_adjoint_point (pointInv g) ξ).trans (by
        change (pointMatrix (pointInv g)).1 * mat ξ * ((pointMatrix (pointInv g)).1).adjugate = _
        rw [show (pointMatrix (pointInv g)).1 = _ from pointMatrix_pointInv g,
          Matrix.adjugate_adjugate', (pointMatrix g).2, one_pow, one_smul])
    rw [show (r : (pantsCap Z).carrier) = inPants ((pants.action 0).comoment ξ) from
        hr.trans (prod_comoment_inl 0 ξ), cotangentEval_sliceMap_comoment,
      momentValue_zero_sliceValue _ _ _ hN (SlTwo.mat_one_one ξ), ← hM, trace_formMatrix_mul,
      SymmetricAlgebra.lift_ι_apply]

end GarsideBaxter.MooreTachikawa.SlTwo
