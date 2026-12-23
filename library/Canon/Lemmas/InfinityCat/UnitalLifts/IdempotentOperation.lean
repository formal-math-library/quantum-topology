import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalModules
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Idempotent operations without inputs

An operation `η` without inputs of a symmetric monoidal infinity-category is a map from the unit
object to its target.  If this map is idempotent, the commutative algebras with unit `η` form a
contractible space, and for such an algebra forgetting the action is fully faithful with
essential image the objects that `η` makes local.

See more: Lurie, *Higher algebra*, Propositions 4.8.2.9 and 4.8.2.10.

## Main definitions

* `InfinityCat.Operators.nullaryColour`, `InfinityCat.Operators.nullaryUnitHom`: the map from
  the unit object of an operation without inputs.

## Main results

* `InfinityCat.Operators.exists_iso_algebraColour`: an algebra with that unit has that map.
* `InfinityCat.Operators.isContractible_algebrasWithUnit_of_idempotent`.
* `InfinityCat.Operators.isFullyFaithful_moduleForget_of_vertexIso`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

/-- An object isomorphic to an idempotent object, under the unit, is idempotent. -/
theorem isIdempotentObject_of_iso {A : Type*} [Category A] [MonoidalCategory A] {E E' : A}
    {e : 𝟙_ A ⟶ E} {e' : 𝟙_ A ⟶ E'} (i : E ≅ E') (h : e ≫ i.hom = e')
    (he : IsIdempotentObject e) : IsIdempotentObject e' := by
  subst h
  have := he.1
  have := he.2
  constructor
  · rw [show (e ≫ i.hom) ▷ E' = 𝟙_ A ◁ i.inv ≫ e ▷ E ≫ (i.hom ⊗ₘ i.hom) by
      simp [MonoidalCategory.tensorHom_def', ← whisker_exchange_assoc]]
    infer_instance
  · rw [show E' ◁ (e ≫ i.hom) = i.inv ▷ 𝟙_ A ≫ E ◁ e ≫ (i.hom ⊗ₘ i.hom) by
      simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc]]
    infer_instance

/-- Objects isomorphic under the unit make the same objects local. -/
theorem isIso_whiskerRight_iff_of_iso {A : Type*} [Category A] [MonoidalCategory A] {E E' : A}
    {e : 𝟙_ A ⟶ E} {e' : 𝟙_ A ⟶ E'} (i : E ≅ E') (h : e ≫ i.hom = e') (X : A) :
    IsIso (e ▷ X) ↔ IsIso (e' ▷ X) := by
  subst h
  rw [comp_whiskerRight]
  exact ⟨fun _ => inferInstance, fun _ => IsIso.of_isIso_comp_right _ (i.hom ▷ X)⟩

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- An object over `{*, 1}`, as an object of the monoidal homotopy category. -/
abbrev totalColour (y : C.total _⦋0⦌)
    (hy : (homotopyIndex C.proj).obj (HomotopyCategory.mk y) = FinPtd.of 1) :
    Colours (isOperatorCategory_homotopyIndex C) :=
  ⟨HomotopyCategory.mk y, hy⟩

/-- The map from the unit object given by an edge out of an object over `{*}`. -/
noncomputable def edgeUnitHom {z y : C.total _⦋0⦌} (c : Edge z y)
    (hz : (homotopyIndex C.proj).obj (HomotopyCategory.mk z) = FinPtd.of 0)
    (hy : (homotopyIndex C.proj).obj (HomotopyCategory.mk y) = FinPtd.of 1) :
    𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ totalColour C y hy :=
  unitHom (a := totalColour C y hy) (isOperatorCategory_homotopyIndex C) hz (edgeClass C c)

section Square

variable {C} {z z' y y' : C.total _⦋0⦌}

/-- A square of edges on two operations without inputs, with invertible side between the targets,
gives an isomorphism between the targets under the unit. -/
theorem exists_iso_of_square (c : Edge z y) (c' : Edge z' y') (a : Edge z z') (b : Edge y y')
    (hz : (homotopyIndex C.proj).obj (HomotopyCategory.mk z) = FinPtd.of 0)
    (hy : (homotopyIndex C.proj).obj (HomotopyCategory.mk y) = FinPtd.of 1)
    (hz' : (homotopyIndex C.proj).obj (HomotopyCategory.mk z') = FinPtd.of 0)
    (hy' : (homotopyIndex C.proj).obj (HomotopyCategory.mk y') = FinPtd.of 1)
    (hb : IsIso (edgeClass C b))
    (h : edgeClass C c ≫ edgeClass C b = edgeClass C a ≫ edgeClass C c') :
    ∃ i : totalColour C y hy ≅ totalColour C y' hy',
      edgeUnitHom C c hz hy ≫ i.hom = edgeUnitHom C c' hz' hy' := by
  let hPC := isOperatorCategory_homotopyIndex C
  let x := totalColour C y hy
  let x' := totalColour C y' hy'
  have hsel : selection (x := x) (𝟙 x.1) = selection (x := x') (edgeClass C b) := by
    simp [selection, map_eq_eqToHom_of_isInert (x := x) (y := x') (f := edgeClass C b)
      (FinPtd.IsInert.of_isIso _), x]
  let i : x ≅ x' :=
    descIso (f := 𝟙 x.1) (g := edgeClass C b) (isUniversalArrow_of_isIso _)
      (isUniversalArrow_of_isIso _) hsel
  have hi : i.hom.1 = edgeClass C b := (Category.id_comp _).symm.trans fac_descIso
  refine ⟨i, colourHom_ext (isUniversalArrow_unitOp hPC (HomotopyCategory.mk z)) ?_⟩
  change unitOp hPC _ ≫ (unitHom (a := x) hPC hz (edgeClass C c)).1 ≫ i.hom.1 =
    unitOp hPC _ ≫ (unitHom (a := x') hPC hz' (edgeClass C c')).1
  rw [← Category.assoc, unitOp_unitHom (a := x) hPC hz (edgeClass C c) (𝟙 _),
    Category.id_comp, hi, h]
  exact (unitOp_unitHom (a := x') hPC hz' (edgeClass C c') (edgeClass C a)).symm

/-- Two operations without inputs with the same simplex give the same map from the unit. -/
theorem exists_iso_of_edge_eq (c : Edge z y) (c' : Edge z' y') (he : c.edge = c'.edge)
    (hz : (homotopyIndex C.proj).obj (HomotopyCategory.mk z) = FinPtd.of 0)
    (hy : (homotopyIndex C.proj).obj (HomotopyCategory.mk y) = FinPtd.of 1)
    (hz' : (homotopyIndex C.proj).obj (HomotopyCategory.mk z') = FinPtd.of 0)
    (hy' : (homotopyIndex C.proj).obj (HomotopyCategory.mk y') = FinPtd.of 1) :
    ∃ i : totalColour C y hy ≅ totalColour C y' hy',
      edgeUnitHom C c hz hy ≫ i.hom = edgeUnitHom C c' hz' hy' := by
  obtain rfl : z = z' := c.src_eq.symm.trans ((congrArg _ he).trans c'.src_eq)
  obtain rfl : y = y' := c.tgt_eq.symm.trans ((congrArg _ he).trans c'.tgt_eq)
  obtain rfl : c = c' := Edge.ext he
  exact ⟨CategoryTheory.Iso.refl _, Category.comp_id _⟩

end Square

variable (η : (nullaryOperations C.proj : SSet.{u}) _⦋0⦌)

/-- The edge of an operation without inputs. -/
noncomputable def nullaryEdge : C.total _⦋1⦌ :=
  SSet.yonedaEquiv ((homVertexEquiv (Δ[1] : SSet.{u}) C.total).symm η.1)

/-- An operation without inputs lies over the arrow from `{*}` to `{*, 1}`. -/
theorem proj_nullaryEdge : C.proj.app _ (nullaryEdge C η) = (NFin.fold.{u} 0).edge := by
  rw [nullaryEdge, ← SSet.yonedaEquiv_comp, ← homVertexEquiv_symm_map_app,
    (vertex_mem_fibre_iff _ _ _).1 η.2, Equiv.symm_apply_apply, unitArrow, Equiv.apply_symm_apply]

/-- The source of an operation without inputs lies over `{*}`. -/
theorem obj_nullarySource :
    (homotopyIndex C.proj).obj (HomotopyCategory.mk (C.total.δ 1 (nullaryEdge C η))) =
      FinPtd.of 0 := by
  refine (congrArg nerveEquiv ((δ_naturality_apply C.proj 1 _).trans
    ((congrArg _ (proj_nullaryEdge C η)).trans (NFin.fold.{u} 0).src_eq))).trans ?_
  exact nerveEquiv.apply_symm_apply _

/-- The target of an operation without inputs, in the homotopy category. -/
noncomputable def nullaryColour : Colours (isOperatorCategory_homotopyIndex C) :=
  ⟨HomotopyCategory.mk (C.total.δ 0 (nullaryEdge C η)),
    (congrArg nerveEquiv ((δ_naturality_apply C.proj 0 _).trans
      ((congrArg _ (proj_nullaryEdge C η)).trans (NFin.fold.{u} 0).tgt_eq))).trans
      (nerveEquiv.apply_symm_apply _)⟩

/-- The map from the unit object given by an operation without inputs. -/
noncomputable def nullaryUnitHom :
    𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ nullaryColour C η :=
  edgeUnitHom C (Edge.mk' (nullaryEdge C η)) (obj_nullarySource C η) (nullaryColour C η).2

variable {C η}

/-- An equivalence of operations without inputs gives an isomorphism of their targets under the
unit object. -/
theorem exists_iso_of_isInvertibleEdge {η' : (nullaryOperations C.proj : SSet.{u}) _⦋0⦌}
    (ε : Edge η η') (hε : IsInvertibleEdge ε) :
    ∃ i : nullaryColour C η ≅ nullaryColour C η',
      nullaryUnitHom C η ≫ i.hom = nullaryUnitHom C η' := by
  let g : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C.total :=
    SSet.yonedaEquiv.symm ε.edge.1
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C.total := uncurry g
  have hg₀ : g.app _ (stdSimplex.obj₀Equiv.symm 0) = η.1 :=
    (yonedaEquiv_symm_app_zero ε.edge.1).trans (congrArg Subtype.val ε.src_eq)
  have hg₁ : g.app _ (stdSimplex.obj₀Equiv.symm 1) = η'.1 :=
    (yonedaEquiv_symm_app_one ε.edge.1).trans (congrArg Subtype.val ε.tgt_eq)
  have h₀ : ι₀ ≫ H = (homVertexEquiv (Δ[1] : SSet.{u}) C.total).symm η.1 := by
    rw [← hg₀, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    rfl
  have h₁ : ι₁ ≫ H = (homVertexEquiv (Δ[1] : SSet.{u}) C.total).symm η'.1 := by
    rw [← hg₁, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    rfl
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun k => stdSimplex.obj₀Equiv.symm k
  let p : Edge (v 0) (v 1) := Edge.mk (stdSimplex.edge 1 0 1 zero_le_one)
    (asOrderHom_injective fun l => by fin_cases l; rfl)
    (asOrderHom_injective fun l => by fin_cases l; rfl)
  let c₀ := (pairEdge p (Edge.id (v 0))).map H
  let b₀ := (pairEdge (Edge.id (v 1)) p).map H
  let a₀ := (pairEdge (Edge.id (v 0)) p).map H
  let c₁ := (pairEdge p (Edge.id (v 1))).map H
  have hc₀ : c₀.edge = nullaryEdge C η := by
    rw [nullaryEdge, ← h₀, SSet.yonedaEquiv_comp]
    exact congrArg (H.app _) (Prod.ext (asOrderHom_injective fun l => by fin_cases l <;> rfl)
      (asOrderHom_injective fun l => by fin_cases l <;> rfl))
  have hc₁ : c₁.edge = nullaryEdge C η' := by
    rw [nullaryEdge, ← h₁, SSet.yonedaEquiv_comp]
    exact congrArg (H.app _) (Prod.ext (asOrderHom_injective fun l => by fin_cases l <;> rfl)
      (asOrderHom_injective fun l => by fin_cases l <;> rfl))
  let a : Edge (C.total.δ 1 (nullaryEdge C η)) (C.total.δ 1 (nullaryEdge C η')) :=
    Edge.mk a₀.edge (by rw [← hc₀, c₀.src_eq, a₀.src_eq]) (by rw [← hc₁, c₁.src_eq, a₀.tgt_eq])
  let b : Edge (C.total.δ 0 (nullaryEdge C η)) (C.total.δ 0 (nullaryEdge C η')) :=
    Edge.mk b₀.edge (by rw [← hc₀, c₀.tgt_eq, b₀.src_eq]) (by rw [← hc₁, c₁.tgt_eq, b₀.tgt_eq])
  have hb : IsIso (edgeClass C b) := by
    refine (isInvertibleEdge_iff_isIso_homMk b).1 ?_
    have he : b.edge = SSet.yonedaEquiv (lift (SSet.const (v 1)) (𝟙 Δ[1]) ≫ H) := by
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (H.app _) (Prod.ext (asOrderHom_injective fun l => by fin_cases l <;> rfl)
        (asOrderHom_injective fun l => by fin_cases l <;> rfl))
    rw [he, ← curry_comp_evalAt, MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact (isInvertibleEdge_iff_edge _).1 (hε.map ((nullaryOperations C.proj).ι ≫ evalAt C.total (v 1)))
  exact exists_iso_of_square (Edge.mk' (nullaryEdge C η)) (Edge.mk' (nullaryEdge C η')) a b
    (obj_nullarySource C η) (nullaryColour C η).2 (obj_nullarySource C η')
    (nullaryColour C η').2 hb
    (homMk_square_congr hc₀ (rfl : b₀.edge = b.edge) (rfl : a₀.edge = a.edge) hc₁
      (LocalizationExistence.homMk_square H p p))

variable {A : (operadAlgebras (𝟙 NFin.{u}) C.proj : SSet.{u}) _⦋0⦌}

/-- An algebra with unit equivalent to `η` has the map from the unit object of `η`. -/
theorem exists_iso_algebraColour (h : SSet.VertexIso _ η ((algebraUnit C.proj).app (op ⦋0⦌) A)) :
    ∃ i : nullaryColour C η ≅ algebraColour C A,
      nullaryUnitHom C η ≫ i.hom = algebraUnitHom C A := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (nullaryOperations C.proj : SSet.{u}) :=
    quasicategory_fibre ((ihom (Δ[1] : SSet.{u})).map C.proj) _
  obtain ⟨m⟩ := h
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hinv : IsInvertibleEdge ε := by
    refine (isInvertibleEdge_iff_edge ε).2 ?_
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
  obtain ⟨i, hi⟩ := exists_iso_of_isInvertibleEdge ε hinv
  have hedge : nullaryEdge C ((algebraUnit C.proj).app (op ⦋0⦌) A) =
      ((nerve.edgeMk (FinPtd.fold.{u} 0)).map (algebraSection C.proj A)).edge := by
    have he : ((algebraUnit C.proj).app (op ⦋0⦌) A).1 = homVertexEquiv (Δ[1] : SSet.{u}) C.total
        (unitArrow ≫ algebraSection C.proj A) := by
      rw [← pre_app_vertex, algebraSection, Equiv.apply_symm_apply]
      rfl
    rw [nullaryEdge, he, Equiv.symm_apply_apply, SSet.yonedaEquiv_comp, unitArrow,
      Equiv.apply_symm_apply]
    rfl
  obtain ⟨j, hj⟩ := exists_iso_of_edge_eq (Edge.mk' _)
    ((nerve.edgeMk (FinPtd.fold.{u} 0)).map (algebraSection C.proj A)) hedge
    (obj_nullarySource C ((algebraUnit C.proj).app (op ⦋0⦌) A))
    (nullaryColour C ((algebraUnit C.proj).app (op ⦋0⦌) A)).2
    ((congrArg nerveEquiv
      (ConcreteCategory.congr_hom (congr_app (isOperadMap_algebraSection C.proj A).1 (op ⦋0⦌))
        (nerveEquiv.symm (FinPtd.of 0)))).trans (nerveEquiv.apply_symm_apply _))
    (algebraColour C A).2
  refine ⟨i ≪≫ j, ?_⟩
  change nullaryUnitHom C η ≫ i.hom ≫ j.hom = _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j.hom) hi).trans hj)

/-- The commutative algebras with idempotent unit `η` form a contractible space. -/
theorem isContractible_algebrasWithUnit_of_idempotent
    (he : IsIdempotentObject (nullaryUnitHom C η)) :
    (algebrasWithUnit C.proj η).IsContractible := by
  let P := localTuples C (nullaryUnitHom C η)
  have hsrc : C.total.δ 1 (nullaryEdge C η) ∈ P :=
    mem_localTuples_of_projections (n := 0)
      ((nerveEquiv (C := FinPtd.{u})).injective
        ((obj_nullarySource C η).trans (nerveEquiv.apply_symm_apply _).symm)) fun i => i.elim0
  have htgt : C.total.δ 0 (nullaryEdge C η) ∈ P :=
    (mem_localTuples_iff (nullaryColour C η).2).2 he.1
  let ηP : (fullSubcomplex C.total P : SSet.{u}) _⦋1⦌ :=
    ⟨nullaryEdge C η, mem_fullSubcomplex_of_edge (Edge.mk' _) hsrc htgt⟩
  refine (hasUnitalLifts_localTuples he).isContractible_algebrasWithUnit η ηP ?_
    (isCoCartesianEdge_of_unit he ηP rfl ?_)
  · change η.1 = homVertexEquiv _ _ (SSet.yonedaEquiv.symm (nullaryEdge C η))
    rw [nullaryEdge, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · refine (Category.comp_id _).trans ?_
    exact (Category.id_comp _).symm.trans (unitOp_unitHom (a := nullaryColour C η)
      (isOperatorCategory_homotopyIndex C) (obj_nullarySource C η)
      (edgeClass C (Edge.mk' (nullaryEdge C η))) (𝟙 _)).symm

/-- For an algebra with idempotent unit `η` forgetting the action is fully faithful, with
essential image the objects that `η` makes local. -/
theorem isFullyFaithful_moduleForget_of_vertexIso (he : IsIdempotentObject (nullaryUnitHom C η))
    (h : SSet.VertexIso _ η ((algebraUnit C.proj).app (op ⦋0⦌) A)) :
    IsFullyFaithful (moduleForget C.proj A) ∧
      ∀ x, x ∈ (essentialImage (moduleForget C.proj A)).obj (op ⦋0⦌) ↔
        IsIso (nullaryUnitHom C η ▷ colourOf x) := by
  obtain ⟨i, hi⟩ := exists_iso_algebraColour h
  obtain ⟨h₁, h₂⟩ :=
    isFullyFaithful_moduleForget_of_idempotent (isIdempotentObject_of_iso i hi he)
  exact ⟨h₁, fun x => (h₂ x).trans (isIso_whiskerRight_iff_of_iso i hi _).symm⟩

end Operators

end InfinityCat
