import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FloerLinks.Webster.PivotalPairing
import Canon.Lemmas.FloerLinks.Webster.SliceMap
import Mathlib.LinearAlgebra.Contraction

/-!
# The maps of cups and caps

The map of a cup inserts a fixed invariant vector at the places of its two ends and that of a cap
contracts these places with a fixed form. For the arc whose left end runs downward the vector is
the canonical element and the form is that of the pivotal operator; for the other arc the form is
the contraction and the vector is the element of the inverse of the pivotal operator.

## Main definitions

* `FloerLinks.Webster.cupVector`, `FloerLinks.Webster.capForm`

## Main results

* `FloerLinks.Webster.rtHom_cup`, `FloerLinks.Webster.rtHom_cap`
* `FloerLinks.Webster.dualTensorHom_comm_cupVector_false`,
  `FloerLinks.Webster.dualTensorHom_cupVector_true_apply`
-/

universe u

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster QuantumGroup RibbonDiagramB KLR.CupCap

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum G ℤ[T;T⁻¹] q)

/-- The vector that a cup inserts at the ends `(X, !b)` and `(X, b)`, the right end first. -/
def cupVector (X : FreeLusztigRep G ℤ[T;T⁻¹] q) :
    (b : Bool) → (RibbonDiagramB.obj (listRow [(X, !b), (X, b)])).obj.V
  | false =>
    haveI := X.property.1
    haveI := X.property.2
    Module.projectiveCoevaluationElement ℤ[T;T⁻¹] X.obj.V
  | true =>
    haveI := X.property.1
    haveI := X.property.2
    (dualTensorHomEquiv ℤ[T;T⁻¹] X.obj.V X.obj.V).symm (X.obj.pivotEquiv D.parity).symm.toLinearMap

/-- The form with which a cap contracts the ends `(X, !b)` and `(X, b)`, the right end first. -/
def capForm (X : FreeLusztigRep G ℤ[T;T⁻¹] q) :
    (b : Bool) → (RibbonDiagramB.obj (listRow [(X, !b), (X, b)])).obj.V →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]
  | true => contractLeft ℤ[T;T⁻¹] X.obj.V
  | false => contractLeft ℤ[T;T⁻¹] X.obj.V ∘ₗ
      (TensorProduct.comm ℤ[T;T⁻¹] X.obj.V (Module.Dual ℤ[T;T⁻¹] X.obj.V)).toLinearMap ∘ₗ
        LinearMap.rTensor (Module.Dual ℤ[T;T⁻¹] X.obj.V) (X.obj.pivot D.parity)

/-- With the left end downward the cup inserts the canonical element. -/
theorem dualTensorHom_comm_cupVector_false (X : FreeLusztigRep G ℤ[T;T⁻¹] q) :
    dualTensorHom ℤ[T;T⁻¹] X.obj.V X.obj.V
      (TensorProduct.comm ℤ[T;T⁻¹] X.obj.V (Module.Dual ℤ[T;T⁻¹] X.obj.V)
        (cupVector D X false)) = LinearMap.id :=
  haveI := X.property.1
  haveI := X.property.2
  Module.dualTensorHom_comm_projectiveCoevaluationElement ℤ[T;T⁻¹] X.obj.V

/-- With the left end upward the cup inserts the element that multiplies a vector of weight `x`
by the inverse of the pivotal scalar of `x`. -/
theorem dualTensorHom_cupVector_true_apply (X : FreeLusztigRep G ℤ[T;T⁻¹] q) {x : Λ}
    {v : X.obj.V} (hv : v ∈ X.obj.weight x) :
    dualTensorHom ℤ[T;T⁻¹] X.obj.V X.obj.V (cupVector D X true) v =
      (((G.pivotUnit q D.parity x)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • v := by
  haveI := X.property.1
  haveI := X.property.2
  have h : dualTensorHom ℤ[T;T⁻¹] X.obj.V X.obj.V (cupVector D X true) =
      (X.obj.pivotEquiv D.parity).symm.toLinearMap :=
    (dualTensorHomEquiv ℤ[T;T⁻¹] X.obj.V X.obj.V).apply_symm_apply _
  rw [h, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  show v = X.obj.pivot D.parity _
  rw [map_smul, X.obj.pivot_apply_of_mem D.parity hv, smul_smul, Units.inv_mul, one_smul]

/-- The rows with the same ends have the same object. -/
abbrev rowCast {K K' : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)} (h : K = K') :
    (RibbonDiagramB.obj (listRow K)).obj.V →ₗ[ℤ[T;T⁻¹]]
      (RibbonDiagramB.obj (listRow K')).obj.V :=
  (eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) h)).hom.1

/-- The rebracketing of the tensor product of two rows as their juxtaposition, as a linear map. -/
abbrev rowTensor (L M : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)) :
    (RibbonDiagramB.obj (listRow L)).obj.V ⊗[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (listRow M)).obj.V
      →ₗ[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (listRow (L ++ M))).obj.V :=
  (rowJoin L M).hom.1

variable (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)

/-- The map that the graphical calculus of the representations gives to a class of graphs. -/
abbrev calculusMap {A B : GraphCat (FreeLusztigRep G ℤ[T;T⁻¹] q)} (f : A ⟶ B) :
    (RibbonDiagramB.obj A).obj.V →ₗ[ℤ[T;T⁻¹]] (RibbonDiagramB.obj B).obj.V :=
  letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  ((TensorCat.RibbonStructure.mk (D.laurentRibbon hD).twist
    (D.laurentRibbon hD).isRibbon).tangleCalculus.map f).hom.1

/-- The value of an elementary cup on `1`. -/
theorem calculusMap_cupClass (X : FreeLusztigRep G ℤ[T;T⁻¹] q) (b : Bool) :
    calculusMap D hD (cupClass X b) (1 : ℤ[T;T⁻¹]) = cupVector D X b := by
  let _ : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  haveI := X.property.1
  haveI := X.property.2
  cases b with
  | false => exact Module.projectiveCoevaluation_apply_one ℤ[T;T⁻¹] X.obj.V
  | true =>
    let z := ((Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q) ◁ (D.laurentRibbon hD).twist.inv.app X).hom.1
      ((β_ (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q) X).inv.hom.1
        ((η_ X (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q)).hom.1 (1 : ℤ[T;T⁻¹])))
    have hz : calculusMap D hD (cupClass X true) (1 : ℤ[T;T⁻¹]) = z := by
      show ((η_ X (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q)) ≫
        (β_ (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q) X).inv ≫
          (𝟙 (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q) ⊗ₘ (D.laurentRibbon hD).twist.inv.app X)).hom.1
            (1 : ℤ[T;T⁻¹]) = z
      exact congrArg (fun g => (η_ X (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q) ≫
        (β_ (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q) X).inv ≫ g).hom.1 (1 : ℤ[T;T⁻¹]))
        (id_tensorHom (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q) _)
    have hd : dualTensorHom ℤ[T;T⁻¹] X.obj.V X.obj.V z =
        (X.obj.pivotEquiv D.parity).symm.toLinearMap := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := (X.obj.pivotEquiv D.parity).surjective v
      rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      show dualTensorHom _ _ _ z (X.obj.pivot D.parity u) = u
      have h := dualTensorHom_coevaluation_pivot D X u
      rw [← laurentRibbon_twist_eq D hD] at h
      exact h
    rw [hz]
    exact (dualTensorHomEquiv ℤ[T;T⁻¹] X.obj.V X.obj.V).eq_symm_apply.2 hd

/-- The value of an elementary cap. -/
theorem calculusMap_capClass (X : FreeLusztigRep G ℤ[T;T⁻¹] q) (b : Bool)
    (t : (RibbonDiagramB.obj (listRow [(X, !b), (X, b)])).obj.V) :
    calculusMap D hD (capClass X b) t = capForm D X b t := by
  let _ : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  cases b with
  | true => rfl
  | false =>
    refine LinearMap.congr_fun (f := calculusMap D hD (capClass X false))
      (TensorProduct.ext' fun (v : X.obj.V) (f : Module.Dual ℤ[T;T⁻¹] X.obj.V) => ?_) t
    show (((D.laurentRibbon hD).twist.hom.app X ⊗ₘ 𝟙 (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q)) ≫
      (β_ X (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q)).hom ≫
        ε_ X (Xᘁ : FreeLusztigRep G ℤ[T;T⁻¹] q)).hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] f) =
          f (X.obj.pivot D.parity v)
    have h := evaluation_braiding_twist D X v f
    rw [← laurentRibbon_twist_eq D hD] at h
    exact h

/-- **A cup slice inserts its vector** between the strands on its two sides. -/
theorem calculusMap_slice_cupClass (X : FreeLusztigRep G ℤ[T;T⁻¹] q) (b : Bool)
    {K K' L R : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)} (hK : K = L ++ ([] ++ R))
    (hK' : K' = L ++ ([(X, !b), (X, b)] ++ R))
    (x : (RibbonDiagramB.obj (listRow L)).obj.V) (y : (RibbonDiagramB.obj (listRow R)).obj.V) :
    calculusMap D hD (slice (cupClass X b) hK hK')
        (rowCast hK.symm (rowTensor L R (x ⊗ₜ[ℤ[T;T⁻¹]] y))) =
      rowCast hK'.symm (rowTensor L ([(X, !b), (X, b)] ++ R)
        (x ⊗ₜ[ℤ[T;T⁻¹]] rowTensor [(X, !b), (X, b)] R (cupVector D X b ⊗ₜ[ℤ[T;T⁻¹]] y))) := by
  let _ : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  obtain ⟨T', hT⟩ := Quot.exists_rep (cupClass X b)
  have h := calculusMap_cupClass D hD X b
  rw [← hT] at h ⊢
  have h1 := congrArg (fun φ => φ.hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] ((1 : ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] y)))
    (map_slice (TensorCat.RibbonStructure.mk (D.laurentRibbon hD).twist
      (D.laurentRibbon hD).isRibbon) (L := L) (R := R) T' hK hK')
  have h2 : (rowJoin ([] : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)) R).hom.1
      ((1 : ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] y) = y := one_smul ℤ[T;T⁻¹] y
  rw [← h]
  refine Eq.trans ?_ h1
  exact congrArg (fun y' => calculusMap D hD (slice (Quot.mk _ T') hK hK')
    (rowCast hK.symm (rowTensor L R (x ⊗ₜ[ℤ[T;T⁻¹]] y')))) h2.symm

/-- **A cap slice contracts its two ends** with its form. -/
theorem calculusMap_slice_capClass (X : FreeLusztigRep G ℤ[T;T⁻¹] q) (b : Bool)
    {K K' L R : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)}
    (hK : K = L ++ ([(X, !b), (X, b)] ++ R)) (hK' : K' = L ++ ([] ++ R))
    (x : (RibbonDiagramB.obj (listRow L)).obj.V) (y : (RibbonDiagramB.obj (listRow R)).obj.V)
    (t : (RibbonDiagramB.obj (listRow [(X, !b), (X, b)])).obj.V) :
    calculusMap D hD (slice (capClass X b) hK hK')
        (rowCast hK.symm (rowTensor L ([(X, !b), (X, b)] ++ R)
          (x ⊗ₜ[ℤ[T;T⁻¹]] rowTensor [(X, !b), (X, b)] R (t ⊗ₜ[ℤ[T;T⁻¹]] y)))) =
      capForm D X b t • rowCast hK'.symm (rowTensor L R (x ⊗ₜ[ℤ[T;T⁻¹]] y)) := by
  let _ : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  obtain ⟨T', hT⟩ := Quot.exists_rep (capClass X b)
  have h := calculusMap_capClass D hD X b t
  rw [← hT] at h ⊢
  have h1 := congrArg (fun φ => φ.hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] (t ⊗ₜ[ℤ[T;T⁻¹]] y)))
    (map_slice (TensorCat.RibbonStructure.mk (D.laurentRibbon hD).twist
      (D.laurentRibbon hD).isRibbon) (L := L) (R := R) T' hK hK')
  refine h1.trans ?_
  have h2 : (rowJoin ([] : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)) R).hom.1
      (calculusMap D hD (Quot.mk _ T') t ⊗ₜ[ℤ[T;T⁻¹]] y) = capForm D X b t • y :=
    congrArg (fun c : ℤ[T;T⁻¹] => c • y) h
  refine (congrArg (fun y' => rowCast hK'.symm (rowTensor L R (x ⊗ₜ[ℤ[T;T⁻¹]] y')))
    h2).trans ?_
  refine (congrArg (fun y' => rowCast hK'.symm (rowTensor L R y'))
    (TensorProduct.tmul_smul _ _ _)).trans ?_
  exact ((rowCast hK'.symm).comp (rowTensor L R)).map_smul _ _

include hD in
/-- The vector of a cup has weight zero and is invariant. -/
theorem rho_cupVector (X : FreeLusztigRep G ℤ[T;T⁻¹] q) (b : Bool) :
    cupVector D X b ∈ (RibbonDiagramB.obj (listRow [(X, !b), (X, b)])).obj.weight 0 ∧
      ∀ (i : I) (m : ℕ), m ≠ 0 →
        (RibbonDiagramB.obj (listRow [(X, !b), (X, b)])).obj.ρ
            (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i m) (cupVector D X b) = 0 ∧
          (RibbonDiagramB.obj (listRow [(X, !b), (X, b)])).obj.ρ
            (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q i m) (cupVector D X b) = 0 := by
  let _ : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  let f := ((TensorCat.RibbonStructure.mk (D.laurentRibbon hD).twist
    (D.laurentRibbon hD).isRibbon).tangleCalculus.map (cupClass X b)).hom
  rw [← calculusMap_cupClass D hD X b]
  refine ⟨f.2.2 0 _ ((singleDegree_self ℤ[T;T⁻¹] ℤ[T;T⁻¹] (0 : Λ)).ge Submodule.mem_top),
    fun i m hm => ⟨?_, ?_⟩⟩
  · refine (LinearMap.congr_fun (f.2.1 (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i m))
      (1 : ℤ[T;T⁻¹])).symm.trans ((congrArg f.1 ?_).trans (map_zero f.1))
    show RestrictedUq.trivialRep G.latticeDatum ℤ[T;T⁻¹] q _ (1 : ℤ[T;T⁻¹]) = 0
    rw [RestrictedUq.trivialRep_E, if_neg hm, LinearMap.zero_apply]
  · refine (LinearMap.congr_fun (f.2.1 (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q i m))
      (1 : ℤ[T;T⁻¹])).symm.trans ((congrArg f.1 ?_).trans (map_zero f.1))
    show RestrictedUq.trivialRep G.latticeDatum ℤ[T;T⁻¹] q _ (1 : ℤ[T;T⁻¹]) = 0
    rw [RestrictedUq.trivialRep_F, if_neg hm, LinearMap.zero_apply]

section Diagrams

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
  (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))

include h in
/-- A row around the two ends of a cup or cap, with the colour of the arc on both. -/
theorem rowList_eq_arc :
    rowList col.obj r = (rowList col.obj r).take (n - j) ++
      ([(col.obj (r j.castSucc).1, !(r j.castSucc).2),
        (col.obj (r j.castSucc).1, (r j.castSucc).2)] ++ (rowList col.obj r).drop (n - j + 2)) :=
  (rowList_eq_append col.obj r (n - j) j.succ j.castSucc (by have := j.isLt; simp; omega)
    (by have := j.isLt; simp; omega)).trans (by rw [h])

/-- **The map of a cup** inserts the vector of its arc at the places of its ends. -/
theorem rtHom_cup (x : (RibbonDiagramB.obj (listRow ((rowList col.obj r).take (n - j)))).obj.V)
    (y : (RibbonDiagramB.obj (listRow ((rowList col.obj r).drop (n - j + 2)))).obj.V) :
    rtHom col (.cup r j h (.nil r))
        (rowCast (rowList_gapSkip col.obj r j).symm
          (rowTensor ((rowList col.obj r).take (n - j)) ((rowList col.obj r).drop (n - j + 2)) (x ⊗ₜ[ℤ[T;T⁻¹]] y))) =
      rowCast (rowList_eq_arc col r j h).symm (rowTensor ((rowList col.obj r).take (n - j)) ([(col.obj (r j.castSucc).1, !(r j.castSucc).2), (col.obj (r j.castSucc).1, (r j.castSucc).2)] ++ ((rowList col.obj r).drop (n - j + 2))) (x ⊗ₜ[ℤ[T;T⁻¹]]
        rowTensor [(col.obj (r j.castSucc).1, !(r j.castSucc).2), (col.obj (r j.castSucc).1, (r j.castSucc).2)] ((rowList col.obj r).drop (n - j + 2))
          (cupVector S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2 ⊗ₜ[ℤ[T;T⁻¹]] y))) :=
  (congrArg (fun f => calculusMap S.datum S.qRoot_eq f _) (Category.comp_id _)).trans
    (calculusMap_slice_cupClass S.datum S.qRoot_eq _ _ _ (rowList_eq_arc col r j h) x y)

/-- **The map of a cap** contracts the places of its ends with the form of its arc. -/
theorem rtHom_cap (x : (RibbonDiagramB.obj (listRow ((rowList col.obj r).take (n - j)))).obj.V)
    (y : (RibbonDiagramB.obj (listRow ((rowList col.obj r).drop (n - j + 2)))).obj.V)
    (t : (RibbonDiagramB.obj (listRow [(col.obj (r j.castSucc).1, !(r j.castSucc).2),
      (col.obj (r j.castSucc).1, (r j.castSucc).2)])).obj.V) :
    rtHom col (.cap r j h (.nil (r ∘ gapSkip j)))
        (rowCast (rowList_eq_arc col r j h).symm
          (rowTensor ((rowList col.obj r).take (n - j)) ([(col.obj (r j.castSucc).1, !(r j.castSucc).2), (col.obj (r j.castSucc).1, (r j.castSucc).2)] ++ ((rowList col.obj r).drop (n - j + 2)))
            (x ⊗ₜ[ℤ[T;T⁻¹]] rowTensor [(col.obj (r j.castSucc).1, !(r j.castSucc).2), (col.obj (r j.castSucc).1, (r j.castSucc).2)] ((rowList col.obj r).drop (n - j + 2)) (t ⊗ₜ[ℤ[T;T⁻¹]] y)))) =
      capForm S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2 t •
        rowCast (rowList_gapSkip col.obj r j).symm
          (rowTensor ((rowList col.obj r).take (n - j)) ((rowList col.obj r).drop (n - j + 2)) (x ⊗ₜ[ℤ[T;T⁻¹]] y)) :=
  (congrArg (fun f => calculusMap S.datum S.qRoot_eq f _) (Category.comp_id _)).trans
    (calculusMap_slice_capClass S.datum S.qRoot_eq _ _ (rowList_eq_arc col r j h) _ x y t)

end Diagrams

end FloerLinks.Webster

end
