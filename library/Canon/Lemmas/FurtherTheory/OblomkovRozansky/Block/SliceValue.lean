/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.SliceEntries
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.UpperSlice
import Canon.Lemmas.FurtherTheory.OblomkovSlice.Restriction
import Canon.Lemmas.FurtherNotions.KnorrerPush.Family
import Canon.Lemmas.FurtherNotions.KnorrerPush.Lifts

/-!
# The Knörrer functor on the slice

The values of the Knörrer functor are factorizations on `𝒳_2`.  On the slice `𝒳_2°` they are a
product with an exterior algebra, where the differential is the Koszul differential of the entries
of `X` below the diagonal, up to terms that anticommute with the generators.

## Main definitions

* `FurtherTheory.sliceKnorrer`: the Knörrer functor with values on the slice.

## Main results

* `FurtherTheory.exists_isKoszulFamily`: its values have Koszul form, and its maps are lifts.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open FurtherTheory.GSlice (SlicePoint sliceSpace slicePotential slicePullbackHomotopy
  slicePotential_toSlice)
open FurtherNotions.KnorrerPush FurtherNotions.OblomkovRozansky
open scoped TensorProduct

namespace FurtherTheory

variable {n : ℕ}

/-- On the slice the matrix `Ad_{g₁}⁻¹ X` is `X`. -/
theorem slicedMatrix_toConfig (z : SlicePoint n 1) : slicedMatrix z.toConfig = z.X := by
  change ((Fin.partialProd z.g 0)⁻¹).val * z.X * (Fin.partialProd z.g 0).val = z.X
  simp

/-- The projection of `𝒳_2` to the reduced space, on the points of the slice with `X` upper
triangular. -/
theorem reducedPart_toConfig (z : (upperSliceSpace n).Point) :
    reducedPart (SlicePoint.toConfig z.1) = (sliceProjection n).toFun z := by
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) (Fin.partialProd_right_inv _ 0) rfl
  refine (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => if j < i then 0 else A i j)
    (slicedMatrix_toConfig z.1)).trans (ite_eq_right_iff.2 fun h => (z.2 h).symm)

/-- The part without generators of the differential of the pullback. -/
theorem scalarPart_baseOf {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
    {P : MixedFactorization (configurationSpace n 2) (potential n)}
    {gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier}
    (r : (reducedSpace n).Point) (v : P.carrier) :
    scalarPart _ _ (gens.symm (baseOf gens r v)) = E.diff ∅ r (scalarPart _ _ (gens.symm v)) := by
  have e : scalarPart _ _ ∘ₗ gens.symm.toLinearMap ∘ₗ baseOf gens r ∘ₗ gens.toLinearMap =
      E.diff ∅ r ∘ₗ scalarPart _ _ := TensorProduct.ext' fun ω w => by
    simp [baseOf_gens, scalarPart_tmul, algebraMapInv_involute]
  simpa using LinearMap.congr_fun e (gens.symm v)

section

variable {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {P : MixedFactorization (configurationSpace n 2) (potential n)}
  {gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier}

/-- The restriction to the slice of an extension of `E` has Koszul form. -/
theorem hasKoszulPart_restrictObj (h : IsKoszulProduct gens)
    (hc : ∀ T ≠ ∅, ∀ z v, scalarPart _ _ (gens.symm (P.diff T z v)) =
      E.diff T (reducedPart z) (scalarPart _ _ (gens.symm v))) :
    HasKoszulPart ((sliceSpace n 1).inclusion (upperSliceLocus n)) (sliceProjection n)
      (GSlice.restrictObj P slicePotential_toSlice) E (fun a z => SlicePoint.X z a.col a.row)
        (fun a s => sliceCharacter a (strongIncl Unit n 2 s))
          (scalarPart _ _ ∘ₗ gens.symm.toLinearMap) := by
  have K := isKoszulExtension_pairOf (isKoszulProduct_upperPullbackObj h) fun T hT z v =>
    (hc T hT z.1 v).trans (congrArg (fun r => E.diff T r _) (reducedPart_eq_reducedPoint z))
  let q : P.carrier →ₗ[ℂ] E.carrier := scalarPart _ _ ∘ₗ gens.symm.toLinearMap
  have hrep (s : StrongGroup Unit n 2) (a : Root n 1) :
      entryWeight a (GSlice.stabilizeStrong s) =
        sliceCharacter a (strongIncl Unit n 2 s) :=
    congrArg₂ (fun x y => x * y⁻¹ * s.2.2.1⁻¹ ^ 2) (copyEntry_strongIncl 0 a.col s).symm
      (copyEntry_strongIncl 0 a.row s).symm
  refine ⟨⟨fun a => pairOf gens (Pi.single a 1, 0), fun a => pairOf gens (0, Pi.single a 1),
    gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1,
    { toIsKoszulAction := K.toIsKoszulAction
      ext_diff := fun z a v => ?_
      sign_ext := K.sign_ext
      sign_int := K.sign_int
      rep_ext := fun a s v => ?_
      int_ext_rep := fun a s v => K.int_ext_rep a (GSlice.stabilizeStrong s) v
      project_ext := K.project_ext
      eq_zero := K.eq_zero
      project_incl := K.project_incl
      sign_incl := K.sign_incl
      rep_incl := fun s w => K.rep_incl (GSlice.stabilizeStrong s) w }⟩, fun g v => ?_,
    K.isConstant.map_sign, fun T z v => ?_⟩
  · have e := pairOf_diff_sub (isKoszulProduct_upperPullbackObj h) (SlicePoint.toConfig z) a v
    have e' (b : Root n 1) : slicedEntry b (SlicePoint.toConfig z) = SlicePoint.X z b.col b.row :=
      congrFun (congrFun (slicedMatrix_toConfig z) _) _
    simp only [e'] at e
    exact e
  · exact hrep s a ▸ K.ext_rep a (GSlice.stabilizeStrong s) v
  · exact K.isConstant.map_rep (GSlice.stabilize n 1 g) v
  · rcases eq_or_ne T ∅ with rfl | hT
    · have e₁ : (knorrerColumns (SlicePoint.toConfig z.1)).2 = 0 := funext fun a =>
        (congrFun (congrFun (slicedMatrix_toConfig z.1) _) _).trans (z.2 a.row_lt_col)
      have e₂ := LinearMap.congr_fun (h.diff_eq (SlicePoint.toConfig z.1)) v
      have e₃ : q (pairOf gens (knorrerColumns (SlicePoint.toConfig z.1)) v) = 0 := by
        rw [← Prod.mk.eta (p := knorrerColumns (SlicePoint.toConfig z.1)), e₁]
        exact scalarPart_pairOf (M := upperPullbackObj E) _ v
      refine (congrArg q e₂).trans ((map_add q _ _).trans ?_)
      rw [e₃, zero_add]
      exact (scalarPart_baseOf _ v).trans
        (congrArg (fun r => E.diff ∅ r (q v)) (reducedPart_toConfig z))
    · exact (hc T hT _ v).trans (congrArg (fun r => E.diff T r _) (reducedPart_toConfig z))

end

/-- The Knörrer functor with values on `𝒳_2°`. -/
def sliceKnorrer (n : ℕ) :
    LargeHomotopyCategory (split := false) (reducedSpace n) (fun z => -reducedPotential n z) ⥤
      LargeHomotopyCategory (split := false) (sliceSpace n 1) (slicePotential n) :=
  knorrerFunctor n ⋙ (slicePullbackHomotopy slicePotential_toSlice).inv

/-- A functor followed by the inverse of an equivalence may have all values that the equivalence
carries to those of the functor. -/
theorem exists_copyObj {A C D : Type*} [Category* A] [Category* C] [Category* D] (p : C ≌ D)
    (K : A ⥤ D) {X : A → C} (k : ∀ E, p.functor.obj (X E) ≅ K.obj E) :
    ∃ e : ∀ E, (K ⋙ p.inverse).obj E ≅ X E, ∀ {E E'} (f : E ⟶ E') {g : X E ⟶ X E'},
      p.functor.map g ≫ (k E').hom = (k E).hom ≫ K.map f →
        g = ((K ⋙ p.inverse).copyObj X e).map f := by
  refine ⟨fun E => p.inverse.mapIso (k E).symm ≪≫ (p.unitIso.app _).symm, fun {E E'} f {g} h => ?_⟩
  have h' : K.map f = (k E).inv ≫ p.functor.map g ≫ (k E').hom := by simp [h]
  simp [Functor.copyObj, h']

/-- **The Knörrer functor on the slice** has values of Koszul form for the entries of `X` below the
diagonal, and takes a map to a lift. -/
theorem exists_isKoszulFamily (n : ℕ) : ∃ Ψ q,
    IsKoszulFamily ((sliceSpace n 1).inclusion (upperSliceLocus n)) (sliceProjection n)
      (F := slicePotential n) (F' := fun z => -reducedPotential n z) Ψ (𝟭 _)
        (fun a : Root n 1 => fun z => SlicePoint.X z a.col a.row)
          (fun a s => sliceCharacter a (strongIncl Unit n 2 s)) q ∧
      Nonempty (sliceKnorrer n ≅ Ψ) := by
  choose P hP gens hd hs hr hc using fun E : MixedFactorization (reducedSpace n)
    fun z => -reducedPotential n z => exists_rightAdjoint_corrections E (upperAdjunction n)
  have h E : IsKoszulProduct (gens E) := ⟨hd E, hs E, hr E⟩
  have hc' E (T) (hT : T ≠ ∅) (z : (upperSpace n).Point) (v) :
      scalarPart _ _ ((gens E).symm ((P E).diff T z.1 v)) =
        (upperPullbackObj E).diff T z (scalarPart _ _ ((gens E).symm v)) :=
    ((hc E T hT z.1).1 v).trans (congrArg (fun r => E.diff T r _) (reducedPart_eq_reducedPoint z))
  have H E := isUniversalProjection_scalarPart (isKoszulProduct_upperPullbackObj (h E)) (hc' E)
  let Q : MixedFactorization (configurationSpace n 2) (potential n) ⥤
    LargeHomotopyCategory (split := false) (configurationSpace n 2) (potential n) :=
      CategoryTheory.Quotient.functor _
  obtain ⟨e, he⟩ := exists_copyObj (slicePullbackHomotopy slicePotential_toSlice).asEquivalence
    (knorrerFunctor n) (X := fun E => (CategoryTheory.Quotient.functor _).obj
      (GSlice.restrictObj (P E.as) slicePotential_toSlice)) fun E =>
        Q.mapIso (GSlice.slicePullbackRestrictIso slicePotential_toSlice (P E.as)) ≪≫
          knorrerIso (H E.as)
  refine ⟨(sliceKnorrer n).copyObj _ e, fun E => scalarPart _ _ ∘ₗ (gens E.as).symm.toLinearMap,
    ⟨fun E => hasKoszulPart_restrictObj (h E.as) fun T hT z => (hc E.as T hT z).1,
      fun {E E'} f => ?_⟩, ⟨Functor.isoCopyObj _ _ e⟩⟩
  obtain ⟨φ, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective
    (X := E.as) (Y := E'.as) f
  obtain ⟨f, hf⟩ := exists_pullbackMap_comp_eq (isKoszulProduct_upperPullbackObj (h E'.as))
    (hc' E'.as) ((isConstantMap_scalarPart (isKoszulProduct_upperPullbackObj (h E.as))
      (hc' E.as)).hom ≫ upperPullbackMap φ)
  refine ⟨GSlice.restrictMap slicePotential_toSlice f, φ, he _ ?_, rfl, fun T z v => ?_⟩
  · have e₁ : Q.map ((GSlice.slicePullback slicePotential_toSlice).map _) ≫ _ = _ ≫ Q.map f :=
      (Q.map_comp _ _).symm.trans ((congrArg Q.map
        (GSlice.slicePullback_map_restrictMap slicePotential_toSlice f)).trans (Q.map_comp _ _))
    have e₂ := knorrerIso_naturality (h := H E.as) (h' := H E'.as)
      (φ := (CategoryTheory.Quotient.functor _).map φ) (f := Q.map f)
        (congrArg (CategoryTheory.Quotient.functor _).map hf)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (knorrerIso (H E'.as)).hom) e₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂.symm).trans (Category.assoc _ _ _).symm)))
  · have hz : SlicePoint.toConfig z.1 ∈ upperLocus n := fun i j hij =>
      (congrFun (congrFun (slicedMatrix_toConfig z.1) i) j).trans (z.2 hij)
    exact ((pullbackMap_comp_eq_iff (V := upperLocus n) _ _ _ _).1 hf T ⟨_, hz⟩ v).trans
      (congrArg (fun r => φ.field T r _)
        ((reducedPart_eq_reducedPoint ⟨_, hz⟩).symm.trans (reducedPart_toConfig z)))

end FurtherTheory

end
