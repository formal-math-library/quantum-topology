import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# Maps from the cells of a composite algebra to its whole

In a symmetric monoidal infinity-category with a map from the unit to every object, every member of
a tuple maps to the tensor product of the tuple.  So the value of an algebra over `Δⁿ_{/I}` at a
cell of a shape maps to its value at the whole shape.

## Main definitions and results

* `InfinityCat.Operators.exists_hom_tuple`: the members of a tuple map to the tuple.
* `InfinityCat.algValue t A z`: the value of an algebra at an object.
* `InfinityCat.exists_edge_of_isActive`: the maps from the cells.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P) {o : E}
  (ho : P.obj o = FinPtd.of 0) (hw : ∀ w, P.obj w = FinPtd.of 1 → Nonempty (o ⟶ w))

include hP ho

/-- Every object has a morphism to an empty tuple. -/
theorem nonempty_hom_of_obj_eq_zero (b : E) : Nonempty (b ⟶ o) := by
  have h := hP.existsUnique_components (n := 0) (a := o) (x := fun i => i.elim0)
    (fun i => i.elim0) ho (fun i => i.elim0) b (fun _ => none) (fun i => i.elim0)
    fun i => i.elim0
  exact ⟨h.choose⟩

include hw

/-- If every object has a morphism from the empty tuple, the members of a tuple have morphisms to
it. -/
theorem exists_hom_tuple {n : ℕ} {a : E} {x : Fin n → E} {π : ∀ i, a ⟶ x i}
    (ha : P.obj a = FinPtd.of n) (hπ : IsOperatorTuple P π) (i : Fin n) :
    ∃ f : x i ⟶ a, P.IsHomLift (fun _ => some i : FinPtd.of.{w} 1 ⟶ FinPtd.of n) f := by
  have hx := hπ.obj_member
  obtain ⟨r⟩ := nonempty_hom_of_obj_eq_zero hP ho (x i)
  let ψ : FinPtd.of.{w} 1 ⟶ FinPtd.of n := fun _ => some i
  have hz {A B : FinPtd.{w}} (f : A ⟶ FinPtd.of 0) (g : FinPtd.of 0 ⟶ B) :
      f ≫ g = fun _ => none := funext fun k => by
    change (f k).bind g = none
    cases f k with
    | none => rfl
    | some l => exact l.elim0
  have hf (j : Fin n) : ∃ f : x i ⟶ x j,
      P.IsHomLift ((eqToHom (hx i) ≫ ψ) ≫ FinPtd.rho.{w} n j) f := by
    by_cases hij : j = i
    · subst hij
      refine ⟨𝟙 _, IsHomLift.of_fac' P _ _ rfl (hx j) ?_⟩
      have h : ψ ≫ FinPtd.rho.{w} n j = 𝟙 _ := funext fun k => by
        obtain rfl := Subsingleton.elim (α := Fin 1) k 0
        exact if_pos rfl
      simp [h]
    · obtain ⟨s⟩ := hw (x j) (hx j)
      refine ⟨r ≫ s, IsHomLift.of_fac' P _ _ rfl (hx j) ?_⟩
      have h : ψ ≫ FinPtd.rho.{w} n j =
          (fun _ => none : FinPtd.of.{w} 1 ⟶ FinPtd.of 0) ≫ fun k => k.elim0 :=
        funext fun k => if_neg (Ne.symm hij)
      have e₁ : P.map (r ≫ s) = (P.map r ≫ eqToHom ho) ≫ eqToHom ho.symm ≫ P.map s := by simp
      rw [e₁, hz, ← hz (eqToHom (hx i) ≫ fun _ => none) ((fun k => k.elim0) ≫ eqToHom (hx j).symm)]
      simp only [Category.assoc, reassoc_of% h, eqToHom_refl, Category.id_comp]
  choose f hf using hf
  obtain ⟨h, ⟨hh, -⟩, -⟩ := hP.existsUnique_components π ha hπ (x i) (eqToHom (hx i) ≫ ψ) f hf
  exact ⟨h, IsHomLift.of_fac' P _ _ (hx i) ha (by
    rw [IsHomLift.fac' P (eqToHom (hx i) ≫ ψ) h]
    simp [ψ])⟩

end InfinityCat.Operators

namespace InfinityCat

variable {n : ℕ} {C V : SSet.{u}} {q : V ⟶ NFin.{u}} {t : C ⟶ V} {p : C ⟶ NDelta.{u} n}
  {I : Fin n → SimplexCategory} {A : NDelta.over.{u} I ⟶ C}

/-- The value of an algebra over `Δⁿ_{/I}` at an object. -/
abbrev algValue (t : C ⟶ V) (A : NDelta.over.{u} I ⟶ C) (z : Over (DeltaN.of.{u} I)) : V _⦋0⦌ :=
  (A ≫ t).app _ (nerveEquiv.symm (op z))

/-- The map between the values of an algebra. -/
def algEdge (t : C ⟶ V) (A : NDelta.over.{u} I ⟶ C) {z w : Over (DeltaN.of.{u} I)} (f : w ⟶ z) :
    Edge (algValue t A z) (algValue t A w) :=
  (nerve.edgeMk f.op).map (A ≫ t)

/-- The map between values lies over the value of the cut functor. -/
theorem app_algEdge (sq : IsPullback t p q (NDelta.cut.{u} n)) (hA : A ≫ p = NDelta.overProj I)
    {z w : Over (DeltaN.of.{u} I)} (f : w ⟶ z) :
    q.app _ (algEdge t A f).edge = ComposableArrows.mk₁ ((DeltaN.cut.{u} n).map f.left.op) := by
  have h : (A ≫ t) ≫ q = NDelta.overProj I ≫ NDelta.cut.{u} n := by
    rw [Category.assoc, sq.w, ← Category.assoc, hA]
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f.op)) h).trans ?_
  refine (congrArg ((NDelta.cut.{u} n).app _)
    (nerveMap_app_mk₁ (Over.forget (DeltaN.of.{u} I)).op f.op)).trans ?_
  exact nerveMap_app_mk₁ (DeltaN.cut.{u} n) f.left.op

/-- An inert map gives a coCartesian edge between values of an algebra. -/
theorem isCoCartesianEdge_algEdge (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q (NDelta.cut.{u} n)) (hA : IsDeltaAlg (NDelta.overProj I) p A)
    {z w : Over (DeltaN.of.{u} I)} (f : w ⟶ z) (hf : DeltaN.IsInert f.left) :
    IsCoCartesianEdge q (algEdge t A f).edge := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have he : IsCoCartesianEdge (NDelta.overProj.{u} I) (ComposableArrows.mk₁ f.op) :=
    isCoCartesianEdge_nerveMap_over_forget_op _ f.op
  exact hq.isCoCartesianEdge_app_of_isPullback sq (hA.2 _ he hf)

open Operators

/-- In a symmetric monoidal infinity-category with a map from the unit to every object, the values
of an algebra at the cells of a shape have maps to its value at the whole shape. -/
theorem exists_edge_of_isActive (hq : IsSymmetricMonoidal q) {o : V _⦋0⦌}
    (ho : q.app _ o = NFin.pt 0)
    (hw : ∀ w : V _⦋0⦌, q.app _ w = NFin.pt 1 → Nonempty (Edge o w))
    (sq : IsPullback t p q (NDelta.cut.{u} n)) (hA : IsDeltaAlg (NDelta.overProj I) p A)
    (z : Over (DeltaN.of.{u} I)) (c : DeltaN.Cell z.left.shape)
    (h : DeltaN.corolla.{u} n ⟶ z.left) (hh : DeltaN.IsActive h) :
    ∃ e : Edge (algValue t A (Over.mk (DeltaN.cellHom.{u} _ c ≫ z.hom)))
      (algValue t A (Over.mk (h ≫ z.hom))), q.app _ e.edge = NFin.{u}.σ 0 (NFin.pt 1) := by
  let D : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hq⟩
  let P := homotopyIndex D.proj
  have hP : IsOperatorCategory P := isOperatorCategory_homotopyIndex D
  let J := z.left.shape
  let w (i : Fin (DeltaN.numCells J)) : Over (DeltaN.of.{u} I) :=
    Over.mk (DeltaN.cellHom.{u} J ((DeltaN.cellEquiv J).symm i) ≫ z.hom)
  let f (i : Fin (DeltaN.numCells J)) : w i ⟶ z := Over.homMk (DeltaN.cellHom.{u} J _) rfl
  have hπ : IsOperatorTuple P fun i => edgeClass D (algEdge t A (f i)) := fun i => by
    have hr : q.app _ (algEdge t A (f i)).edge =
        ComposableArrows.mk₁ (FinPtd.rho.{u} (DeltaN.numCells J) i) := by
      refine (app_algEdge sq hA.1 (f i)).trans
        ((nerveMap_app_mk₁ (DeltaN.cut.{u} n) _).symm.trans ?_)
      refine (NDelta.cut_cellEdge_edge J ((DeltaN.cellEquiv J).symm i)).trans ?_
      rw [Equiv.apply_symm_apply]
      rfl
    refine (isUniversalArrow_edgeClass D ?_).isStronglyCocartesian
      (isHomLift_homMk (projNerve D) (algEdge t A (f i)) _ hr)
    exact isCoCartesianEdge_algEdge hq.isCoCartesianFibration sq hA (f i)
      (DeltaN.isInert_cellHom J _)
  let k : Over.mk (h ≫ z.hom) ⟶ z := Over.homMk h rfl
  have hl : P.IsHomLift ((DeltaN.cut.{u} n).map h.op) (edgeClass D (algEdge t A k)) :=
    isHomLift_homMk (projNerve D) _ _ (app_algEdge sq hA.1 _)
  have ha := IsHomLift.domain_eq P ((DeltaN.cut.{u} n).map h.op) (edgeClass D (algEdge t A k))
  obtain ⟨i, rfl⟩ := (DeltaN.cellEquiv J).symm.surjective c
  obtain ⟨g, hg⟩ := exists_hom_tuple hP (o := Truncated.HomotopyCategory.mk o)
    (congrArg nerveEquiv ho) (fun w hw' => by
      obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective w
      obtain ⟨e⟩ := hw v ((Equiv.eq_symm_apply nerveEquiv).2 hw')
      exact ⟨edgeClass D e⟩) ha hπ i
  have : Quasicategory V := quasicategory_total D
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (g ≫ edgeClass D (algEdge t A k))
  have hφ : P.IsHomLift ((fun _ => some i : FinPtd.of.{u} 1 ⟶ FinPtd.of _) ≫
      (DeltaN.cut.{u} n).map h.op) (edgeClass D e) :=
    (congrArg (fun m => P.IsHomLift _ m) he).mpr
      (@IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ hg hl)
  have hq' := app_edge_eq_of_isHomLift (C := D) e
    ((fun _ => some i : FinPtd.of.{u} 1 ⟶ FinPtd.of _) ≫ (DeltaN.cut.{u} n).map h.op)
  refine ⟨e, hq'.trans ?_⟩
  have key (m : ℕ) (hm : m = 1) (φ : FinPtd.of.{u} 1 ⟶ FinPtd.of m) (hφ : ∀ j, φ j ≠ none) :
      (ComposableArrows.mk₁ φ : NFin.{u} _⦋1⦌) = NFin.{u}.σ 0 (NFin.pt 1) := by
    subst hm
    have h : φ = 𝟙 _ := funext fun j => by
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (hφ j)
      exact hl.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    rw [h]
    exact mk₁_id_eq (NFin.pt.{u} 1)
  exact key _ (DeltaN.numCells_corolla n) _ fun j =>
    DeltaN.cut_map_ne_none_of_isActive hh i

end InfinityCat
