/-
The actions and comoment maps on two trinions of SL₃ glued through the inverse transpose.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Join
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairInvariants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Pants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearTwist

/-!
# Two trinions of `SL₃` glued through the inverse transpose

In the product of two trinions with the first leg of the second read through `g ↦ (g⁻¹)ᵀ`, the
points of the glued pair act on the coordinates by the matrices of the points, the ideal of the
glued moment map is spanned by the differences of the two glued moments, and the legs left act on
the contractions of the glued index through their own index.

## Main definitions

* `SlThree.pantsPair`: the product with the glued leg twisted.

## Main results

* `SlThree.pantsPair_pairIdeal`: the ideal of the glued moment map.
* `SlThree.pairAct_fourGenerator`: the generators are invariant.
* `SlThree.act_fourGenerator`: the actions on the contractions.
-/

noncomputable section

open MvPolynomial TensorProduct Matrix Sum HopfAlgebra ComplexAlgebraicGroup
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa.SlThree

-- the default of Mathlib, needed for the instances of a tensor product of quotient algebras
set_option maxSynthPendingDepth 3

/-- The product of two trinions, the first leg of the second read through the inverse
transpose. -/
abbrev pantsPair : HamiltonianAlgebra fun _ : Fin 3 ⊕ Fin 3 ↦ specialLinear 3 :=
  twist (GroupInvolution.inverseTranspose 3) (prod pants pants) (mark fun _ : Unit ↦ inr 0)

/-- Every matrix of determinant one is that of a point. -/
theorem exists_pointMatrix_eq (M : SpecialLinearGroup (Fin 3) ℂ) :
    ∃ g : (specialLinear 3).Point, pointMatrix g = M :=
  ⟨SpecialLinearFunctions.lift M.1 M.2, Subtype.ext <| Matrix.ext fun i j ↦
    SpecialLinearFunctions.lift_entry _ M.2 i j⟩

/-- A point on a leg of the first trinion. -/
theorem prod_act_inl_coord (r : Fin 3) (g : (specialLinear 3).Point) (x : Var) :
    (((prod pants pants).action (inl r)).act g (leftCoord x) : GluedFunctions) =
        legVar r ((pointMatrix g).1.map (algebraMap ℂ GluedFunctions)) leftCoord x ∧
      (((prod pants pants).action (inl r)).act g (rightCoord x) : GluedFunctions) =
        rightCoord x := by
  refine ⟨(DFunLike.congr_fun (prod_act_inl (X := pants) (Y := pants) r g) _).trans ?_,
    (DFunLike.congr_fun (prod_act_inl (X := pants) (Y := pants) r g) _).trans ?_⟩
  · refine (congrArg (fun a : PantsFunctions ↦ (a ⊗ₜ[ℂ] (1 : PantsFunctions) : GluedFunctions))
      (pants_act_coord r g x)).trans ?_
    refine (map_legVar (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) :
      PantsFunctions →ₐ[ℂ] GluedFunctions) r _ coord x).trans ?_
    rw [Matrix.map_map]
    exact congrArg (fun N ↦ legVar r N _ x) (Matrix.ext fun i j ↦
      (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) :
        PantsFunctions →ₐ[ℂ] GluedFunctions).commutes _)
  · exact congrArg (fun a : PantsFunctions ↦ (a ⊗ₜ[ℂ] coord x : GluedFunctions))
      (map_one ((pants.action r).act g))

/-- A point on a leg of the second trinion. -/
theorem prod_act_inr_coord (r : Fin 3) (g : (specialLinear 3).Point) (x : Var) :
    (((prod pants pants).action (inr r)).act g (rightCoord x) : GluedFunctions) =
        legVar r ((pointMatrix g).1.map (algebraMap ℂ GluedFunctions)) rightCoord x ∧
      (((prod pants pants).action (inr r)).act g (leftCoord x) : GluedFunctions) =
        leftCoord x := by
  refine ⟨(DFunLike.congr_fun (prod_act_inr (X := pants) (Y := pants) r g) _).trans ?_,
    (DFunLike.congr_fun (prod_act_inr (X := pants) (Y := pants) r g) _).trans ?_⟩
  · refine (congrArg (fun a : PantsFunctions ↦ ((1 : PantsFunctions) ⊗ₜ[ℂ] a : GluedFunctions))
      (pants_act_coord r g x)).trans ?_
    refine (map_legVar (Algebra.TensorProduct.includeRight :
      PantsFunctions →ₐ[ℂ] GluedFunctions) r _ coord x).trans ?_
    rw [Matrix.map_map]
    exact congrArg (fun N ↦ legVar r N _ x) (Matrix.ext fun i j ↦
      (Algebra.TensorProduct.includeRight :
        PantsFunctions →ₐ[ℂ] GluedFunctions).commutes _)
  · exact congrArg (fun a : PantsFunctions ↦ (coord x ⊗ₜ[ℂ] a : GluedFunctions))
      (map_one ((pants.action r).act g))

/-- The legs other than the first of the second trinion are not twisted. -/
theorem mark_glued :
    (∀ r : Fin 3, mark (fun _ : Unit ↦ (inr 0 : Fin 3 ⊕ Fin 3)) (inl r) = false) ∧
      ∀ r : Fin 3, r ≠ 0 → mark (fun _ : Unit ↦ (inr 0 : Fin 3 ⊕ Fin 3)) (inr r) = false :=
  ⟨fun _ ↦ mark_eq_false fun _ ↦ Sum.inr_ne_inl,
    fun _ hr ↦ mark_eq_false fun _ h ↦ hr (Sum.inr_injective h).symm⟩

/-- The factor of a leg left. -/
def fourLeg : Fin 4 → Fin 3 ⊕ Fin 3 :=
  ![inl 0, inl 1, inr 1, inr 2]

/-- The legs left are not twisted. -/
theorem pantsPair_act_fourLeg (b : Fin 4) (g : (specialLinear 3).Point) :
    (pantsPair.action (fourLeg b)).act g = ((prod pants pants).action (fourLeg b)).act g := by
  refine (twistIf_act ..).trans ?_
  have : mark (fun _ : Unit ↦ (inr 0 : Fin 3 ⊕ Fin 3)) (fourLeg b) = false := by
    fin_cases b
    exacts [mark_glued.1 0, mark_glued.1 1, mark_glued.2 1 (by decide), mark_glued.2 2 (by decide)]
  rw [this]
  rfl

/-- A point of the glued pair on the coordinates. -/
theorem pairAct_coord (g : (specialLinear 3).Point) (x : Var) :
    (pairAct pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) () g (leftCoord x) :
        GluedFunctions) =
        legVar 2 ((pointMatrix g).1.map (algebraMap ℂ GluedFunctions)) leftCoord x ∧
      (pairAct pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) () g (rightCoord x) :
        GluedFunctions) =
        legVar 0 ((pointMatrix g).1.adjugateᵀ.map (algebraMap ℂ GluedFunctions)) rightCoord x := by
  have h₁ : (pantsPair.action (inl 2)).act g = ((prod pants pants).action (inl 2)).act g :=
    (twistIf_act ..).trans (by rw [mark_glued.1 2]; rfl)
  have h₂ : (pantsPair.action (inr 0)).act g = ((prod pants pants).action (inr 0)).act
      ((GroupInvolution.inverseTranspose 3).point g) :=
    (twistIf_act ..).trans (by rw [mark_apply (fun _ : Unit ↦ (inr 0 : Fin 3 ⊕ Fin 3)) ()]; rfl)
  have hc : ∀ z, (pairAct pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) () g z :
      GluedFunctions) = ((prod pants pants).action (inl 2)).act g
        (((prod pants pants).action (inr 0)).act
          ((GroupInvolution.inverseTranspose 3).point g) z) := fun z ↦
    DFunLike.congr_fun (congrArg₂ AlgHom.comp h₁ h₂) z
  refine ⟨(hc _).trans ((congrArg _ (prod_act_inr_coord 0 _ x).2).trans
    (prod_act_inl_coord 2 g x).1), (hc _).trans ((congrArg _ (prod_act_inr_coord 0 _ x).1).trans
      ?_)⟩
  rw [pointMatrix_inverseTranspose]
  refine (map_legVar (((prod pants pants).action (inl 2)).act g :
    GluedFunctions →ₐ[ℂ] GluedFunctions) 0 _ rightCoord x).trans ?_
  refine congrFun (congrArg₂ (legVar 0) ?_ (funext fun y ↦ (prod_act_inl_coord 2 g y).2)) x
  rw [Matrix.map_map]
  exact Matrix.ext fun i j ↦
    (((prod pants pants).action (inl 2)).act g : GluedFunctions →ₐ[ℂ] GluedFunctions).commutes _

/-- The product of a vector moved by a matrix and a covector moved by its inverse. -/
theorem sum_mul_moved {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A)
    (hM : M.det = 1) (v w : Fin 3 → A) :
    ∑ k, (∑ a, M.adjugate k a * v a) * ∑ a, M a k * w a = ∑ k, v k * w k ∧
      ∑ k, (∑ a, v a * M a k) * ∑ a, w a * M.adjugate k a = ∑ k, v k * w k := by
  have h : M * M.adjugate = 1 := by rw [mul_adjugate, hM, one_smul]
  have key : ∀ v w : Fin 3 → A, (M.adjugate *ᵥ v) ⬝ᵥ (w ᵥ* M) = v ⬝ᵥ w := fun v w ↦ by
    rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec, dotProduct_comm]
  refine ⟨(Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_).trans (key v w),
    (Finset.sum_congr rfl fun k _ ↦ ?_).trans ((key w v).trans (dotProduct_comm w v))⟩
  · exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  · rw [mul_comm]
    exact congrArg (· * _) (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)

/-- The generators are invariant. -/
theorem pairAct_fourGenerator (g : (specialLinear 3).Point) (x : FourIndex) :
    (pairAct pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) () g (fourGenerator x) :
      GluedFunctions) = fourGenerator x := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : GluedFunctions →ₐ[ℂ] GluedFunctions, ∀ z,
      ψ z = pairAct pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) () g z :=
    ⟨pairAct pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) () g, fun _ ↦ rfl⟩
  refine (hψ _).symm.trans ?_
  have hl : ∀ y, ψ (leftCoord y) = _ := fun y ↦ (hψ _).trans (pairAct_coord g y).1
  have hr : ∀ y, ψ (rightCoord y) = _ := fun y ↦ (hψ _).trans (pairAct_coord g y).2
  set N := (pointMatrix g).1.map (algebraMap ℂ GluedFunctions) with hNdef
  have hN : N.det = 1 :=
    ((algebraMap ℂ GluedFunctions).map_det _).symm.trans (by rw [(pointMatrix g).2, map_one])
  have hN' : (pointMatrix g).1.adjugateᵀ.map (algebraMap ℂ GluedFunctions) = N.adjugateᵀ := by
    rw [transpose_map, hNdef]
    exact congrArg transpose ((algebraMap ℂ GluedFunctions).map_adjugate _)
  have hadj : N.adjugateᵀ.adjugate = Nᵀ := by
    rw [← adjugate_transpose, adjugate_adjugate _ (by simp), hN, one_pow, one_smul]
  rcases x with ⟨b, i, j⟩ | ⟨_ | _, u⟩
  · fin_cases b <;> simp [fourGenerator, hl, hr, legVar]
  all_goals
    have e : ∀ k a, Function.update ![u 0, u 1, k] 2 a = ![u 0, u 1, a] ∧
        Function.update ![k, u 2, u 3] 0 a = ![a, u 2, u 3] := fun k a ↦
      ⟨(update_legs _ _ _ _).2.2, (update_legs _ _ _ _).1⟩
    simp only [fourGenerator, map_sum, map_mul, hl, hr, hN', legVar, hadj, transpose_apply, e,
      cons_val_zero, Matrix.cons_val]
  · exact (sum_mul_moved N hN (fun a ↦ leftCoord (.tensor ![u 0, u 1, a]))
      fun a ↦ rightCoord (.tensor ![a, u 2, u 3])).1
  · exact (sum_mul_moved N hN (fun a ↦ leftCoord (.cotensor ![u 0, u 1, a]))
      fun a ↦ rightCoord (.cotensor ![a, u 2, u 3])).2

/-- An entry of a traceless matrix is its value at a tangent vector. -/
theorem exists_sum_mat_smul_eq {R : Type*} [AddCommGroup R] [Module ℂ R] (i j : Fin 3) :
    ∃ ξ : (specialLinear 3).LieAlg, ∀ D : Fin 3 → Fin 3 → R, ∑ k, D k k = 0 →
      ∑ a, ∑ b, _root_.SlThree.mat ξ b a • D a b = D i j := by
  set M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.single j i 1 - (if i = j then (3⁻¹ : ℂ) else 0) • 1 with hMdef
  obtain ⟨ξ, hξ⟩ := SpecialLinearFunctions.exists_tangent (M := M) (by
    rw [hMdef]
    rcases eq_or_ne i j with rfl | h
    · simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h), h])
  refine ⟨ξ, fun D hD ↦ ?_⟩
  rw [show _root_.SlThree.mat ξ = M from hξ]
  rcases eq_or_ne i j with rfl | h <;>
    simp [sub_smul, Finset.sum_sub_distrib, Matrix.single_apply, Matrix.one_apply, ite_smul,
      ite_and, ← Finset.smul_sum, *]

/-- The moments of the trinion have trace zero. -/
theorem sum_coord_moment (r : Fin 3) : ∑ k, coord (.moment r k k) = 0 :=
  (relations_ofCoord (AlgHom.id ℂ PantsFunctions)).1.trace_moment r

/-- The comoment map of a leg left. -/
theorem pantsPair_comoment (b : Fin 4) (ξ : (specialLinear 3).LieAlg) :
    ((pantsPair.action (fourLeg b)).comoment ξ : GluedFunctions) =
      ∑ i, ∑ j, _root_.SlThree.mat ξ j i • fourGenerator (.inl (b, i, j)) := by
  have hb : mark (fun _ : Unit ↦ (inr 0 : Fin 3 ⊕ Fin 3)) (fourLeg b) = false := by
    fin_cases b
    exacts [mark_glued.1 0, mark_glued.1 1, mark_glued.2 1 (by decide), mark_glued.2 2 (by decide)]
  refine (twistIf_comoment ..).trans ?_
  rw [hb]
  have hl : ∀ r, (((prod pants pants).action (inl r)).comoment ξ : GluedFunctions) =
      ∑ i, ∑ j, _root_.SlThree.mat ξ j i • leftCoord (.moment r i j) := fun r ↦ by
    refine ((prod_comoment_inl (X := pants) (Y := pants) r ξ).trans
      (congrArg (fun a : PantsFunctions ↦ (a ⊗ₜ[ℂ] (1 : PantsFunctions) : GluedFunctions))
        (pants_comoment r ξ))).trans ?_
    show (∑ i, ∑ j, _root_.SlThree.mat ξ j i • coord (.moment r i j)) ⊗ₜ[ℂ] (1 : PantsFunctions) = _
    simp only [TensorProduct.sum_tmul, leftCoord, TensorProduct.smul_tmul']
  have hr : ∀ r, (((prod pants pants).action (inr r)).comoment ξ : GluedFunctions) =
      ∑ i, ∑ j, _root_.SlThree.mat ξ j i • rightCoord (.moment r i j) := fun r ↦ by
    refine ((prod_comoment_inr (X := pants) (Y := pants) r ξ).trans
      (congrArg (fun a : PantsFunctions ↦ ((1 : PantsFunctions) ⊗ₜ[ℂ] a : GluedFunctions))
        (pants_comoment r ξ))).trans ?_
    show (1 : PantsFunctions) ⊗ₜ[ℂ] (∑ i, ∑ j, _root_.SlThree.mat ξ j i • coord (.moment r i j)) = _
    simp only [TensorProduct.tmul_sum, rightCoord, TensorProduct.tmul_smul]
  fin_cases b
  exacts [hl 0, hl 1, hr 1, hr 2]

/-- The difference of the glued moments. -/
theorem pantsPair_pairIdeal :
    (pairIdeal pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) : Ideal GluedFunctions) =
      Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦
        leftCoord (.moment 2 p.1 p.2) - rightCoord (.moment 0 p.2 p.1)) := by
  let D : Fin 3 → Fin 3 → GluedFunctions := fun i j ↦
    leftCoord (.moment 2 i j) - rightCoord (.moment 0 j i)
  have hD : ∑ k, D k k = 0 := by
    simp only [D, leftCoord, rightCoord, Finset.sum_sub_distrib, ← TensorProduct.sum_tmul,
      ← TensorProduct.tmul_sum, sum_coord_moment, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, sub_self]
  have key : ∀ ξ, ((pantsPair.action (inl 2)).comoment ξ + (pantsPair.action (inr 0)).comoment ξ :
      GluedFunctions) = ∑ i, ∑ j, _root_.SlThree.mat ξ j i • D i j := fun ξ ↦ by
    have h₁ : ((pantsPair.action (inl 2)).comoment ξ : GluedFunctions) =
        ∑ i, ∑ j, _root_.SlThree.mat ξ j i • leftCoord (.moment 2 i j) := by
      refine (twistIf_comoment ..).trans ?_
      rw [mark_glued.1 2]
      refine ((prod_comoment_inl (X := pants) (Y := pants) 2 ξ).trans
        (congrArg (fun a : PantsFunctions ↦ (a ⊗ₜ[ℂ] (1 : PantsFunctions) : GluedFunctions))
          (pants_comoment 2 ξ))).trans ?_
      show (∑ i, ∑ j, _root_.SlThree.mat ξ j i • coord (.moment 2 i j)) ⊗ₜ[ℂ]
        (1 : PantsFunctions) = _
      simp only [TensorProduct.sum_tmul, leftCoord, TensorProduct.smul_tmul']
    have h₂ : ((pantsPair.action (inr 0)).comoment ξ : GluedFunctions) =
        -∑ i, ∑ j, _root_.SlThree.mat ξ j i • rightCoord (.moment 0 j i) := by
      refine (twistIf_comoment ..).trans ?_
      rw [mark_apply (fun _ : Unit ↦ (inr 0 : Fin 3 ⊕ Fin 3)) ()]
      refine ((prod_comoment_inr (X := pants) (Y := pants) 0 _).trans
        (congrArg (fun a : PantsFunctions ↦ ((1 : PantsFunctions) ⊗ₜ[ℂ] a : GluedFunctions))
          (pants_comoment 0 _))).trans ?_
      show (1 : PantsFunctions) ⊗ₜ[ℂ] (∑ i, ∑ j,
        _root_.SlThree.mat ((GroupInvolution.inverseTranspose 3).lie ξ) j i •
          coord (.moment 0 i j)) = _
      rw [show _root_.SlThree.mat ((GroupInvolution.inverseTranspose 3).lie ξ) =
        -(_root_.SlThree.mat ξ)ᵀ from GroupInvolution.tangentMatrix_inverseTranspose ξ]
      simp only [Matrix.neg_apply, transpose_apply, neg_smul, Finset.sum_neg_distrib,
        TensorProduct.tmul_neg, TensorProduct.tmul_sum, rightCoord, TensorProduct.tmul_smul]
      rw [Finset.sum_comm]
    refine (congrArg₂ (fun a b : GluedFunctions ↦ a + b) h₁ h₂).trans ?_
    simp only [D, smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨u, ξ⟩, rfl⟩
    refine (congrArg (· ∈ (Ideal.span (Set.range fun p : Fin 3 × Fin 3 ↦ D p.1 p.2) :
      Ideal GluedFunctions)) (key ξ)).mpr ?_
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨(i, j), rfl⟩)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨ξ, hξ⟩ := exists_sum_mat_smul_eq (R := GluedFunctions) i j
    exact (congrArg (· ∈ (pairIdeal pantsPair (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0) :
      Ideal GluedFunctions)) ((key ξ).trans (hξ D hD))).mp (Ideal.subset_span ⟨((), ξ), rfl⟩)

/-- The legs left act on the contractions through their own index. -/
theorem act_fourGenerator (b : Fin 4) (g : (specialLinear 3).Point) (c : Bool)
    (u : Fin 4 → Fin 3) :
    ((pantsPair.action (fourLeg b)).act g (fourGenerator (.inr (c, u))) : GluedFunctions) =
      ∑ k, cond c ((pointMatrix g).1 k (u b)) ((pointMatrix g).1.adjugate (u b) k) •
        fourGenerator (.inr (c, Function.update u b k)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : GluedFunctions →ₐ[ℂ] GluedFunctions, ∀ z,
      ψ z = ((prod pants pants).action (fourLeg b)).act g z :=
    ⟨((prod pants pants).action (fourLeg b)).act g, fun _ ↦ rfl⟩
  refine ((DFunLike.congr_fun (pantsPair_act_fourLeg b g) _).trans (hψ _).symm).trans ?_
  have hadj : ((pointMatrix g).1.map (algebraMap ℂ GluedFunctions)).adjugate =
      (pointMatrix g).1.adjugate.map (algebraMap ℂ GluedFunctions) :=
    ((algebraMap ℂ GluedFunctions).map_adjugate _).symm
  fin_cases b <;>
    [have hl : ∀ y, ψ (leftCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inl_coord 0 g y).1;
     have hl : ∀ y, ψ (leftCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inl_coord 1 g y).1;
     have hl : ∀ y, ψ (leftCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inr_coord 1 g y).2;
     have hl : ∀ y, ψ (leftCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inr_coord 2 g y).2] <;>
    [have hr : ∀ y, ψ (rightCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inl_coord 0 g y).2;
     have hr : ∀ y, ψ (rightCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inl_coord 1 g y).2;
     have hr : ∀ y, ψ (rightCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inr_coord 1 g y).1;
     have hr : ∀ y, ψ (rightCoord y) = _ := fun y ↦ (hψ _).trans (prod_act_inr_coord 2 g y).1] <;>
    cases c <;>
    simp only [fourGenerator, map_sum, map_mul, hl, hr, legVar, hadj, Matrix.map_apply,
      ← Algebra.smul_def, Algebra.mul_smul_comm, mul_comm _ (algebraMap ℂ GluedFunctions _),
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, Finset.smul_sum, cond_false,
      cond_true] <;>
    rw [Finset.sum_comm] <;>
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  all_goals
    simp [update_legs]
    rfl

end GarsideBaxter.MooreTachikawa.SlThree
