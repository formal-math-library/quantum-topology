/-
The trinion of `SL₃` glued to the cap is the cotangent bundle of `SL₃`.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Join
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsSlice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket

/-!
# The trinion of `SL₃` glued to the cap

The cap is read through the inverse transpose, so the invariant functions include
`∑ k, Q (i, j, k) g (k, 2)` and minus the comoment map of the second leg read through the inverse
transpose.  They restrict on the slice to the entries of the group and to the fibre coordinates.
So the twisted contraction of the trinion with the cap along the third leg is the cotangent
bundle, the first leg translating on the left and the second, read through the inverse transpose,
on the right.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.groupLift ε i j`: the invariant lift of an entry.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.pants_cap`: the twisted contraction is the cotangent
  bundle.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv Function
open SlThree (Lie mat)
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa.SlThree

open GroupInvolution (inverseTranspose)
open scoped Matrix

/-- The matrix of the differential of the inverse transpose. -/
theorem mat_twist (ξ : Lie) : mat ((inverseTranspose 3).lie ξ) = -(mat ξ).transpose :=
  GroupInvolution.tangentMatrix_inverseTranspose ξ

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3}

/-- A leg acts on a tensor coordinate by the inverse matrix on the index of the leg. -/
theorem pantsCap_act_inl_tensor (r : Fin 3) (g : (specialLinear 3).Point) (u : Fin 3 → Fin 3) :
    ((pantsCap Z).action (.inl r)).act g (inPantsCoord (.tensor u)) =
      ∑ k, (pointMatrix g).1.adjugate (u r) k • inPantsCoord (.tensor (update u r k)) := by
  have hadj : ((pointMatrix g).1.map (algebraMap ℂ PantsFunctions)).adjugate =
      (pointMatrix g).1.adjugate.map (algebraMap ℂ PantsFunctions) :=
    ((algebraMap ℂ PantsFunctions).map_adjugate _).symm
  have h : (pants.action r).act g (coord (.tensor u) : PantsFunctions) =
      (∑ k, (pointMatrix g).1.adjugate (u r) k • coord (.tensor (update u r k)) :
        PantsFunctions) := by
    refine (pants_act_coord r g _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [hadj, Matrix.map_apply, ← Algebra.smul_def]
  refine (pantsCap_act_inl_inPants r g _).trans ((congrArg inPants h).trans ?_)
  exact (map_sum inPants _ _).trans (Finset.sum_congr rfl fun k _ ↦ map_smul inPants _ _)

/-- Brackets of functions on the trinion. -/
theorem bracket_inPants_inPants (p q : pants.carrier) :
    (pantsCap Z).poisson.bracket (inPants p) (inPants q) =
      inPants (pants.poisson.bracket p q) :=
  prod_bracket_inl (X := pants) (Y := Z) p q

/-- The comoment map of a leg differentiates a tensor coordinate on the index of the leg. -/
theorem bracket_comoment_tensor (r : Fin 3) (ξ : Lie) (u : Fin 3 → Fin 3) :
    (pantsCap Z).poisson.bracket (inPants ((pants.action r).comoment ξ))
        (inPantsCoord (.tensor u)) =
      -∑ k, mat ξ (u r) k • inPantsCoord (.tensor (update u r k)) := by
  have hb : ∀ i j, pantsPoisson.bracket (coord (.moment r i j)) (coord (.tensor u)) =
      (kronecker i j * 3⁻¹) • coord (.tensor u) -
        kronecker (u r) j • coord (.tensor (update u r i)) := fun i j ↦ by
    rw [pantsPoisson_coord, (bracketTable_moment_tensor r i j u).1]
    exact map_sub (Ideal.Quotient.mkₐ ℂ pantsIdeal) _ _ |>.trans (congrArg₂ (· - ·)
      (map_smul (Ideal.Quotient.mkₐ ℂ pantsIdeal) _ _)
      (map_smul (Ideal.Quotient.mkₐ ℂ pantsIdeal) _ _))
  have h1 : ∑ i, ∑ j, (mat ξ j i * (kronecker i j * 3⁻¹)) • coord (.tensor u) = 0 := by
    simp only [← Finset.sum_smul]
    rw [show ∑ i, ∑ j, mat ξ j i * (kronecker i j * 3⁻¹) = 0 from ?_, zero_smul]
    simp [kronecker, Fin.sum_univ_three]
    linear_combination (3⁻¹ : ℂ) * SlThree.trace_mat ξ
  have h : pantsPoisson.bracket (∑ i, ∑ j, mat ξ j i • coord (.moment r i j))
      (coord (.tensor u)) = -∑ k, mat ξ (u r) k • coord (.tensor (update u r k)) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_sub,
      Finset.sum_sub_distrib, smul_smul]
    rw [h1, zero_sub]
    simp only [mul_comm _ (kronecker (u r) _), ← smul_smul, sum_kronecker_smul]
  refine (bracket_inPants_inPants _ _).trans ?_
  rw [pants_comoment]
  refine (congrArg inPants h).trans ?_
  exact (map_neg inPants _).trans (congrArg Neg.neg
    ((map_sum inPants _ _).trans (Finset.sum_congr rfl fun k _ ↦ map_smul inPants _ _)))

/-- Two tensor coordinates whose last indices are exchanged have opposite brackets. -/
theorem bracket_tensor_swap (i j i' j' k k' : Fin 3) :
    (pantsCap Z).poisson.bracket (inPantsCoord (.tensor ![i, j, k]))
        (inPantsCoord (.tensor ![i', j', k'])) =
      -(pantsCap Z).poisson.bracket (inPantsCoord (.tensor ![i, j, k']))
        (inPantsCoord (.tensor ![i', j', k])) := by
  have h : ∀ w, legSign ![i, j, k] ![i', j', k'] w = -legSign ![i, j, k'] ![i', j', k] w :=
    fun w ↦ by simp [legSign_eq, sign_swap k k']
  refine (bracket_inPants_inPants _ _).trans (Eq.trans ?_ ((map_neg inPants _).trans
    (congrArg Neg.neg (bracket_inPants_inPants _ _).symm)))
  refine congrArg inPants ((pantsPoisson_coord _ _).trans ((Eq.trans ?_ (congrArg Neg.neg
    (pantsPoisson_coord _ _).symm))))
  simp only [bracketTable, h, neg_smul, Finset.sum_neg_distrib, map_neg, neg_neg]
  exact (neg_neg _).symm

/-- Brackets of functions on the cap. -/
theorem bracket_inCap_inCap (c d : Z.carrier) :
    (pantsCap Z).poisson.bracket (inCap c) (inCap d) = inCap (Z.poisson.bracket c d) :=
  prod_bracket_inr (X := pants) (Y := Z) c d

/-- The two factors commute. -/
theorem bracket_inPants_inCap (p : pants.carrier) (c : Z.carrier) :
    (pantsCap Z).poisson.bracket (inPants p) (inCap c) = 0 :=
  prod_bracket_inl_inr (X := pants) (Y := Z) p c

variable (ε : Z.carrier ≃ₐ[ℂ] CapFunctions)

/-- An entry of the last column of the group, on the product with the trinion. -/
def capColumn (a : Fin 3) : (pantsCap Z).carrier :=
  inCap (ε.symm (MvPolynomial.C (entryFunction 3 a 2)))

/-- The invariant lift `∑ k, Q (i, j, k) g (k, 2)` of an entry of the group. -/
def groupLift (i j : Fin 3) : (pantsCap Z).carrier :=
  ∑ k, inPantsCoord (.tensor ![i, j, k]) * capColumn ε k

/-- The invariant lift of a fibre coordinate. -/
def fibreLift (η : Lie) : (pantsCap Z).carrier :=
  -((pantsCap Z).action (.inl 1)).comoment ((inverseTranspose 3).lie η)

/-- The lift of a fibre coordinate as a function on the trinion. -/
theorem fibreLift_eq (η : Lie) :
    (fibreLift η : (pantsCap Z).carrier) =
      -inPants ((pants.action 1).comoment ((inverseTranspose 3).lie η)) :=
  congrArg Neg.neg (pantsCap_comoment_inl 1 _)

/-- The lift of a fibre coordinate is invariant. -/
theorem fibreLift_mem (η : Lie) :
    (fibreLift η : (pantsCap Z).carrier) ∈
      pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () :=
  neg_mem (comoment_mem_pairInvariants (fun _ ↦ ⟨by simp, Sum.inl_ne_inr⟩) _)

/-- The first leg translates the lifts of the entries on the left. -/
theorem act_zero_groupLift (g : (specialLinear 3).Point) (i j : Fin 3) :
    ((pantsCap Z).action (.inl 0)).act g (groupLift ε i j) =
      ∑ k, (pointMatrix g).1.adjugate i k • groupLift ε k j := by
  have hu : ∀ k m, update ![i, j, k] 0 m = ![m, j, k] := fun k m ↦ by
    funext r; fin_cases r <;> rfl
  rw [groupLift, map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun m _ ↦ (Finset.smul_sum).symm))
  rw [map_mul, capColumn, pantsCap_act_inl_inCap, pantsCap_act_inl_tensor, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_mul_assoc, hu]; rfl

/-- The second leg, read through the inverse transpose, translates the lifts on the right. -/
theorem act_one_groupLift (g : (specialLinear 3).Point) (i j : Fin 3) :
    ((pantsCap Z).action (.inl 1)).act ((inverseTranspose 3).point g) (groupLift ε i j) =
      ∑ k, (pointMatrix g).1 k j • groupLift ε i k := by
  have hu : ∀ k m, update ![i, j, k] 1 m = ![i, m, k] := fun k m ↦ by
    funext r; fin_cases r <;> rfl
  have hM : (pointMatrix ((inverseTranspose 3).point g)).1.adjugate = (pointMatrix g).1ᵀ := by
    rw [pointMatrix_inverseTranspose, ← Matrix.adjugate_transpose,
      Matrix.adjugate_adjugate _ (by simp), (pointMatrix g).2,
      one_pow, one_smul]
  rw [groupLift, map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun m _ ↦ (Finset.smul_sum).symm))
  rw [map_mul, capColumn, pantsCap_act_inl_inCap, pantsCap_act_inl_tensor, Finset.sum_mul, hM]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_mul_assoc, hu]; rfl

/-- The lifts of the fibre coordinates differentiate the lifts of the entries along the group. -/
theorem bracket_fibreLift_groupLift (η : Lie) (i j : Fin 3) :
    (pantsCap Z).poisson.bracket (fibreLift η) (groupLift ε i j) =
      -∑ k, mat η k j • groupLift ε i k := by
  have hu : ∀ k m, update ![i, j, k] 1 m = ![i, m, k] := fun k m ↦ by
    funext r; fin_cases r <;> rfl
  rw [fibreLift_eq, groupLift, map_neg, LinearMap.neg_apply, map_sum]
  refine congrArg Neg.neg ((Finset.sum_congr rfl fun k _ ↦ ?_).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun m _ ↦ (Finset.smul_sum).symm)))
  rw [(pantsCap Z).poisson.leibniz, capColumn, bracket_inPants_inCap, bracket_comoment_tensor,
    mul_zero, add_zero, ← Finset.sum_neg_distrib, mul_comm (∑ _, _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [mat_twist, hu, mul_comm]

variable {ε} (hZ : IsCapCoordinates Z ε)
include hZ

/-- The entries of the last column of the cap commute. -/
theorem bracket_capColumn (a b : Fin 3) :
    (pantsCap Z).poisson.bracket (capColumn ε a) (capColumn ε b) = 0 := by
  rw [capColumn, capColumn, bracket_inCap_inCap]
  exact (congrArg inCap (hZ.bracket_column a b)).trans (map_zero _)

/-- The lifts of the entries commute. -/
theorem bracket_groupLift (i j i' j' : Fin 3) :
    (pantsCap Z).poisson.bracket (groupLift ε i j) (groupLift ε i' j') = 0 := by
  set T := fun k k' ↦ (pantsCap Z).poisson.bracket (inPantsCoord (.tensor ![i, j, k]))
    (inPantsCoord (.tensor ![i', j', k'])) with hT
  have hPC : ∀ x a, (pantsCap Z).poisson.bracket (inPantsCoord x) (capColumn ε a) = 0 :=
    fun x a ↦ bracket_inPants_inCap _ _
  have hCP : ∀ x a, (pantsCap Z).poisson.bracket (capColumn ε a) (inPantsCoord x) = 0 :=
    fun x a ↦ by rw [(pantsCap Z).poisson.bracket_swap, hPC, neg_zero]
  have hsum : (pantsCap Z).poisson.bracket (groupLift ε i j) (groupLift ε i' j') =
      ∑ k, ∑ k', T k k' * (capColumn ε k * capColumn ε k') := by
    rw [groupLift, groupLift, map_sum]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [(pantsCap Z).poisson.leibniz, (pantsCap Z).poisson.bracket_skew_and_leibniz.2,
      (pantsCap Z).poisson.bracket_skew_and_leibniz.2, hPC, hCP, bracket_capColumn hZ]
    simp only [hT]
    ring
  have hanti : ∀ k k', T k k' = -T k' k := fun k k' ↦ bracket_tensor_swap i j i' j' k k'
  have hdiag : ∀ k, T k k = 0 := fun k ↦ by
    have h : (2 : ℂ) • T k k = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (hanti k k)
    exact (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 h
  rw [hsum]
  simp only [Fin.sum_univ_three, hdiag, hanti 1 0, hanti 2 0, hanti 2 1]
  ring

/-- The lifts of the entries are invariant. -/
theorem groupLift_mem (i j : Fin 3) :
    groupLift ε i j ∈ pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () := by
  refine mem_pairInvariants.2 fun _ g ↦ ?_
  show ((pantsCap Z).action (.inl 2)).act g (((pantsCap Z).action (.inr ())).act g
    (groupLift ε i j)) = groupLift ε i j
  have hu : ∀ k m, update ![i, j, k] 2 m = ![i, j, m] := fun k m ↦ by
    funext r; fin_cases r <;> rfl
  have hC : ∀ a, ((pantsCap Z).action (.inr ())).act g (capColumn ε a) =
      ∑ b, (pointMatrix g).1 b a • capColumn ε b := fun a ↦ by
    refine (pantsCap_act_inr_inCap g _).trans ?_
    rw [(ε.eq_symm_apply).2 (hZ.act_base _ _), leftShift_entryFunction]
    have hs : ∀ (c : ℂ) f, ε.symm (MvPolynomial.C (c • f)) = c • ε.symm (MvPolynomial.C f) :=
      fun c f ↦ (congrArg ε.symm (map_smul (IsScalarTower.toAlgHom ℂ _ CapFunctions) c f)).trans
        (map_smul ε.symm c _)
    simp only [map_sum, hs, map_smul]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg (· • capColumn ε b) ?_
    refine (congrFun (congrFun ((pointMatrix_pointInv _).trans
      (congrArg Matrix.adjugate (pointMatrix_inverseTranspose g))) a) b).trans ?_
    rw [← Matrix.adjugate_transpose, Matrix.adjugate_adjugate _ (by simp), (pointMatrix g).2,
      one_pow, one_smul, Matrix.transpose_apply]
  have hk : ∀ a b, ∑ k, (pointMatrix g).1.adjugate k a * (pointMatrix g).1 b k =
      if b = a then (1 : ℂ) else 0 := fun a b ↦ by
    have := congrFun (congrFun (Matrix.mul_adjugate (pointMatrix g).1) b) a
    rw [(pointMatrix g).2, one_smul, Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  calc _ = ∑ k, (∑ a, (pointMatrix g).1.adjugate k a • inPantsCoord (.tensor ![i, j, a])) *
        ∑ b, (pointMatrix g).1 b k • capColumn ε b := by
        rw [groupLift, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, map_mul,
          show ((pantsCap Z).action (.inr ())).act g (inPantsCoord (.tensor ![i, j, k])) =
            inPantsCoord (.tensor ![i, j, k]) from pantsCap_act_inr_inPants g _,
          hC, map_sum, pantsCap_act_inl_tensor]
        exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun a _ ↦ by rw [hu]; rfl)
          (Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, capColumn, pantsCap_act_inl_inCap])
    _ = ∑ a, ∑ b, (∑ k, (pointMatrix g).1.adjugate k a * (pointMatrix g).1 b k) •
        (inPantsCoord (.tensor ![i, j, a]) * capColumn ε b) := by
        simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = groupLift ε i j := by simp [hk, groupLift]

omit hZ

/-- The lifts of the entries restrict to the entries. -/
theorem sliceMap_groupLift (i j : Fin 3) :
    sliceMap ε (groupLift ε i j) = baseFunction (entryFunction 3 i j) := by
  refine eq_of_cotangentEval fun g ν ↦ ?_
  have hcol : ∀ a, cotangentEval g ν (sliceMap ε (capColumn ε a)) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) a 2 := fun a ↦ by
    rw [capColumn, cotangentEval_sliceMap_inCap, ε.apply_symm_apply, capEval_C]
    exact SpecialLinearFunctions.counitAlg_entry ℂ 3 a 2
  have hb : cotangentEval g ν (baseFunction (entryFunction 3 i j)) = (pointMatrix g).1 i j :=
    congrFun (congrFun (map_baseMatrix g ν) i) j
  rw [hb, groupLift, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun k _ ↦ show cotangentEval g ν (sliceMap ε
      (inPantsCoord (.tensor ![i, j, k]) * capColumn ε k)) =
      sliceVar (pointMatrix g).1 (formMatrix ν) (.tensor ![i, j, k]) *
        (1 : Matrix (Fin 3) (Fin 3) ℂ) k 2 by
      rw [map_mul, map_mul, hcol, cotangentEval_sliceMap_inPantsCoord]]
  rw [Fin.sum_univ_three]
  simp only [Matrix.one_apply, Fin.reduceEq, if_false, if_true, mul_zero, mul_one, zero_add]
  rfl

/-- The lifts of the fibre coordinates restrict to the fibre coordinates. -/
theorem sliceMap_fibreLift (η : Lie) : sliceMap ε (fibreLift η) = fibreFunction η := by
  refine eq_of_cotangentEval fun g ν ↦ ?_
  rw [fibreLift_eq, map_neg, map_neg, cotangentEval_sliceMap_comoment, mat_twist]
  change -((formMatrix ν).transpose * -(mat η).transpose).trace = _
  rw [Matrix.mul_neg, Matrix.trace_neg, neg_neg, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm, trace_formMatrix_mul]
  simp [cotangentEval, restrictFibre]

include hZ

/-- Restriction to the slice is onto on the invariant functions. -/
theorem sliceMap_invariants_surjective :
    Surjective ((sliceMap ε).comp
      (pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).val) :=
  surjective_of_entryFunction _
    (fun i j ↦ ⟨⟨_, groupLift_mem hZ i j⟩, sliceMap_groupLift i j⟩)
    fun η ↦ ⟨⟨_, fibreLift_mem η⟩, sliceMap_fibreLift η⟩

/-- **The trinion glued to the cap is the cotangent bundle**, the first leg translating on the
left and the second, read through the inverse transpose, on the right. -/
theorem pants_cap {T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ specialLinear 3}
    (hT : IsJoin (inverseTranspose 3) pants Z 2 () (Sum.elim (fun _ ↦ .inl 0) fun _ ↦ .inl 1) T) :
    (twist (inverseTranspose 3) T Sum.isRight).split.IsCotangent := by
  set S := pairInvariants (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()
  obtain ⟨π, hπ⟩ := hT
  set W := twist (inverseTranspose 3) T Sum.isRight
  have hΦ : RightComodule.IsInvariantQuotient S
      (pairIdeal (pantsCap Z) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).radical
      ((sliceMap ε).comp S.val) :=
    ⟨sliceMap_invariants_surjective hZ, fun x ↦ (mem_radical_iff_sliceMap_eq_zero hZ x.2).symm⟩
  obtain ⟨σ, hσ⟩ := hπ.isInvariantQuotient.exists_algEquiv hΦ
  let e : (specialLinear 3).CotangentFunctions ≃ₐ[ℂ] T.carrier := σ.symm
  have he : ∀ z : S, e (sliceMap ε z) = π z := fun z ↦ σ.symm_apply_eq.2 (hσ z).symm
  let b : (specialLinear 3).functions →ₐ[ℂ] T.carrier :=
    e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let Γ : Fin 3 → Fin 3 → S := fun i j ↦ ⟨_, groupLift_mem hZ i j⟩
  let F : Lie → S := fun η ↦ ⟨_, fibreLift_mem η⟩
  have hb : ∀ i j, b (entryFunction 3 i j) = π (Γ i j) := fun i j ↦
    (congrArg e (sliceMap_groupLift i j)).symm.trans (he (Γ i j))
  have hη : ∀ η, e (fibreFunction η) = π (F η) := fun η ↦
    (congrArg e (sliceMap_fibreLift η)).symm.trans (he (F η))
  have hact : ∀ g (z : T.carrier),
      (W.action (.inr ())).act g z = (T.action (.inr ())).act ((inverseTranspose 3).point g) z :=
    fun g z ↦
    DFunLike.congr_fun (twistIf_act ..) z
  have hact₀ : ∀ g (z : T.carrier),
      (W.action (.inl ())).act g z = (T.action (.inl ())).act g z := fun g z ↦
    DFunLike.congr_fun (twistIf_act ..) z
  have hμ : ∀ η, (W.action (.inr ())).comoment η = -e (fibreFunction η) := fun η ↦ by
    obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inr ()) ((inverseTranspose 3).lie η)
    refine ((twistIf_comoment ..).trans hr'.symm).trans (Eq.trans ?_
      ((map_neg π (F η)).trans (congrArg Neg.neg (hη η).symm)))
    refine congrArg π (Subtype.ext (hr.trans ?_))
    exact (neg_neg (((pantsCap Z).action (.inl 1)).comoment ((inverseTranspose 3).lie η))).symm
  have hη' : ∀ η, e (fibreFunction η) = -(W.action (.inr ())).comoment η := fun η ↦ by
    rw [hμ, neg_neg]
  have hleib : ∀ (x : T.carrier) f f', T.poisson.bracket x (b (f * f')) =
      b f * T.poisson.bracket x (b f') + b f' * T.poisson.bracket x (b f) := fun x f f' ↦ by
    rw [map_mul, T.poisson.leibniz]
    ring
  refine isCotangent_iff.2
      ⟨e, ⟨fun f f' ↦ ?_, fun η f ↦ ?_, fun η η' ↦ ?_, fun g f ↦ ?_, fun g η ↦ ?_,
    fun g f ↦ ?_, fun g η ↦ ?_, fun g ξ ↦ ?_, hμ⟩⟩
  · have key : ∀ x, (∀ i j, T.poisson.bracket x (b (entryFunction 3 i j)) = 0) →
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
      rw [Fin.sum_univ_three]
      rw [hη, hb]
      obtain ⟨r, hr, hr'⟩ := hπ.bracket (F η) (Γ i j)
      rw [← hr', show r = -∑ k, mat η k j • Γ i k from Subtype.ext <|
        (hr.trans (bracket_fibreLift_groupLift ε η i j)).trans (congrArg Neg.neg
          (map_sum S.val (fun k ↦ mat η k j • Γ i k) Finset.univ).symm)]
      rw [map_neg, map_sum, Fin.sum_univ_three, map_smul π, map_smul π, map_smul π, ← hb, ← hb,
        ← hb, ← map_smul b, ← map_smul b, ← map_smul b, ← map_add b, ← map_add b]
      rfl
  · change T.poisson.bracket (e (fibreFunction η)) (e (fibreFunction η')) =
      -e (fibreFunction ⁅η, η'⁆)
    rw [hη', hη', hη', map_neg, map_neg, LinearMap.neg_apply, neg_neg, neg_neg]
    exact ((W.action (.inr ())).comoment_lie η η').symm
  · refine DFunLike.congr_fun (SpecialLinearFunctions.algHom_ext
      (f := ((W.action (.inl ())).act g).comp b)
      (g := b.comp (leftShift (pointInv g))) fun i j ↦ ?_) f
    change (W.action (.inl ())).act g (b (entryFunction 3 i j)) =
      b (leftShift (pointInv g) (entryFunction 3 i j))
    obtain ⟨r, hr, hr'⟩ := hπ.act (.inl ()) g (Γ i j)
    rw [hact₀, hb, ← hr']
    rw [show r = ∑ k, (pointMatrix g).1.adjugate i k • Γ k j from Subtype.ext <|
      (hr.trans (act_zero_groupLift ε g i j)).trans
        (map_sum S.val (fun k ↦ (pointMatrix g).1.adjugate i k • Γ k j) Finset.univ).symm,
      leftShift_entryFunction, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, hb]
    exact congrArg (· • π (Γ k j)) (congrFun (congrFun (pointMatrix_pointInv g) i) k).symm
  · change (W.action (.inl ())).act g (e (fibreFunction η)) = e (fibreFunction η)
    rw [hη', map_neg, W.act_comoment _ _ Sum.inl_ne_inr]
  · refine DFunLike.congr_fun (SpecialLinearFunctions.algHom_ext
      (f := ((W.action (.inr ())).act g).comp b) (g := b.comp (rightShift g)) fun i j ↦ ?_) f
    change (W.action (.inr ())).act g (b (entryFunction 3 i j)) =
      b (rightShift g (entryFunction 3 i j))
    obtain ⟨r, hr, hr'⟩ := hπ.act (.inr ()) ((inverseTranspose 3).point g) (Γ i j)
    rw [hact, hb, ← hr']
    rw [show r = ∑ k, (pointMatrix g).1 k j • Γ i k from Subtype.ext <|
      (hr.trans (act_one_groupLift ε g i j)).trans
        (map_sum S.val (fun k ↦ (pointMatrix g).1 k j • Γ i k) Finset.univ).symm,
      rightShift_entryFunction, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, hb]
  · change (W.action (.inr ())).act g (e (fibreFunction η)) =
      e (fibreFunction (PointDerivation.adjoint g η))
    rw [hη', hη', map_neg, HamiltonianAction.act_comoment_adjoint]
  · change restrictFibre g (e.symm ((W.action (.inl ())).comoment ξ)) = _
    obtain ⟨r, hr, hr'⟩ := hπ.comoment (.inl ()) ξ
    rw [show e.symm ((W.action (.inl ())).comoment ξ) = sliceMap ε (S.val r) from
      (congrArg e.symm ((twistIf_comoment ..).trans hr'.symm)).trans (hσ r)]
    refine eq_of_forall_lift fun ν ↦ ?_
    change cotangentEval g ν (sliceMap ε (S.val r)) = _
    have hM : mat (PointDerivation.adjoint (pointInv g) ξ) =
        (pointMatrix g).1.adjugate * mat ξ * (pointMatrix g).1 :=
      (SpecialLinearFunctions.tangentMatrix_adjoint_point (pointInv g) ξ).trans (by
        change (pointMatrix (pointInv g)).1 * mat ξ * (pointMatrix (pointInv g)).1.adjugate = _
        rw [show (pointMatrix (pointInv g)).1 = _ from pointMatrix_pointInv g,
          Matrix.adjugate_adjugate _ (by simp), (pointMatrix g).2, one_pow,
          one_smul])
    rw [show S.val r = inPants ((pants.action 0).comoment ξ) from
        hr.trans (pantsCap_comoment_inl 0 ξ), cotangentEval_sliceMap_comoment]
    simp only [sliceMoment, Matrix.cons_val_zero]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, SymmetricAlgebra.lift_ι_apply,
      ← trace_formMatrix_mul ν (PointDerivation.adjoint (pointInv g) ξ), hM,
      Matrix.trace_mul_comm (formMatrix ν)]
    simp only [Matrix.mul_assoc]

end GarsideBaxter.MooreTachikawa.SlThree

end
