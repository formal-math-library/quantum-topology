import Canon.Lemmas.InfinityCat.FamilyTensor.SectionPostcomposition
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Values of the coCartesian sections of a family

The coCartesian sections over `h : K ⟶ P` have a value at each vertex of `K`, and a morphism of
them is invertible if all its values are.  Over a point every map over the parameters acts on
them, and over an interval a section is an edge that is coCartesian.

## Main definitions and results

* `InfinityCat.familyOver.evalSection`: the values.
* `InfinityCat.familyOver.isIso_of_forall_evalSection`: invertibility is pointwise.
* `InfinityCat.familyOver.exists_vertex`, `InfinityCat.familyOver.exists_map_point`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- An edge of the interval is degenerate or the identity. -/
theorem interval_edge_cases (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (∃ z, t = (Δ[1] : SSet.{u}).σ 0 z) ∨ t = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
  have h01 : stdSimplex.objEquiv t 0 ≤ stdSimplex.objEquiv t 1 :=
    (stdSimplex.objEquiv t).toOrderHom.monotone (by decide)
  have key : ∀ a b : Fin 2, a ≤ b → a = b ∨ (a = 0 ∧ b = 1) := by decide
  rcases key _ _ h01 with h | ⟨h0, h1⟩
  · refine Or.inl ⟨(Δ[1] : SSet.{u}).δ 1 t, stdSimplex.objEquiv.injective ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact congrArg Fin.val h.symm
  · refine Or.inr (stdSimplex.objEquiv.injective ?_)
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1

namespace familyOver

variable {X S P K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} {f : P ⟶ S} {v w : NFin.{u} _⦋0⦌}

variable (q f v) in
/-- The value of the sections at a vertex. -/
def evalSection (h : K ⟶ P) (k : K _⦋0⦌) :
    (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶ familyOver q f v :=
  CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ sectionFamily q f v h

/-- A map acting on the sections acts on their values. -/
theorem comp_evalSection {h : K ⟶ P} {Ψ : familyOver q f v ⟶ familyOver q f w}
    {φ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u})}
    (hφ : K ◁ φ ≫ sectionFamily q f w h = sectionFamily q f v h ≫ Ψ) (k : K _⦋0⦌) :
    φ ≫ evalSection q f w h k = evalSection q f v h k ≫ Ψ := by
  rw [evalSection, evalSection, comp_lift_const_assoc, hφ, Category.assoc]

/-- A transformation acting on the sections acts on their values. -/
theorem transformation_comp_evalSection {h : K ⟶ P}
    {H : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⊗ Δ[1] ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u})}
    {Ξ : familyOver q f v ⊗ Δ[1] ⟶ familyOver q f w}
    (hH : K ◁ H ≫ sectionFamily q f w h =
      (α_ K _ Δ[1]).inv ≫ sectionFamily q f v h ▷ Δ[1] ≫ Ξ) (k : K _⦋0⦌) :
    H ≫ evalSection q f w h k = evalSection q f v h k ▷ Δ[1] ≫ Ξ := by
  rw [evalSection, evalSection, comp_lift_const_assoc, hH, comp_whiskerRight_assoc]
  simp only [← Category.assoc]
  refine congrArg (· ≫ Ξ) (congrArg (· ≫ sectionFamily q f v h ▷ Δ[1]) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
    simp [comp_const]

/-- A value lies over the parameter. -/
theorem evalSection_proj (h : K ⟶ P) (k : K _⦋0⦌) :
    evalSection q f v h k ≫ proj q f v = SSet.const (h.app _ k) := by
  rw [evalSection, Category.assoc, sectionFamily_proj, lift_fst_assoc, const_comp]

/-- The value of a section at a vertex. -/
theorem evalSection_app (h : K ⟶ P) (k : K _⦋0⦌)
    (a : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) _⦋0⦌) :
    (evalSection q f v h k).app _ a = (sectionMap q f v h a).app _ k := by
  refine congrArg ((sectionFamily q f v h).app _) (Prod.ext ?_ ?_)
  · exact const_app_vertex k a
  · exact (const_app_vertex a k).symm

section Fibration

variable [Quasicategory S] [Quasicategory P] (hq : IsCoCartesianFibration q)

include hq

/-- **A morphism of sections is invertible if all its values are.** -/
theorem isIso_of_forall_evalSection (h : K ⟶ P)
    [Quasicategory (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u})]
    {a b : ((truncation 2).obj
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u})).HomotopyCategory}
    (m : a ⟶ b)
    (hm : ∀ k, IsIso ((Truncated.mapHomotopyCategory
      ((truncation 2).map (evalSection q f v h k))).map m)) : IsIso m := by
  have : Quasicategory (familyOver q f v) :=
    have := (isCoCartesianFibration_proj (v := v) (f := f) hq).1
    quasicategory_of_innerFibration (proj q f v)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  refine (SSet.isInvertibleEdge_iff_isIso_homMk e).1 ((isInvertibleEdge_iff_edge e).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) (f' := e) rfl
      (isInvertibleEdge_of_forall hq h e.edge fun k => ?_)))
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk (e.map (evalSection q f v h k)) (hm k)
  refine ⟨(I.map (toTotal q f v)).ofEq ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (sectionFamily_toTotal h))) (op ⦋1⦌))
      e.edge).trans ?_
  exact congrArg ((sectionsAt.family q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v).app _)
    (Prod.ext (const_app_one k e.edge) rfl)

/-- A map over `h` with coCartesian edges is a section. -/
theorem exists_vertex (h : K ⟶ P) (w : K ⟶ familyOver q f v) (hw : w ≫ proj q f v = h)
    (hwe : ∀ e, IsCoCartesianEdge (proj q f v) (w.app _ e)) :
    ∃ a, sectionMap q f v h a = w := by
  obtain ⟨φ, hφ⟩ := exists_lift hq h (fst K Δ[0] ≫ w) (by rw [Category.assoc, hw]) fun y e => by
    rw [lift_fst_assoc, Category.id_comp]
    exact hwe e
  refine ⟨φ.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  rw [sectionMap, ← const_comp, ← lift_whiskerLeft_assoc, hφ, lift_fst_assoc, Category.id_comp]

/-- Over a point every map over the parameters acts on the sections. -/
theorem exists_map_point (Ψ : familyOver q f v ⟶ familyOver q f w)
    (hΨ : Ψ ≫ proj q f w = proj q f v) (h : (Δ[0] : SSet.{u}) ⟶ P) :
    ∃ φ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶
        (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u}),
      (Δ[0] : SSet.{u}) ◁ φ ≫ sectionFamily q f w h = sectionFamily q f v h ≫ Ψ := by
  have := (isCoCartesianFibration_proj (v := w) (f := f) hq).1
  refine exists_lift hq h _ (by rw [Category.assoc, hΨ, sectionFamily_proj]) fun y e => ?_
  let s := (Δ[0] : SSet.{u}).δ 1 e
  have he : e = (Δ[0] : SSet.{u}).σ 0 s :=
    stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [he, σ_naturality_apply]
  exact isCoCartesianEdge_σ inferInstance _

omit [Quasicategory S] in
/-- An edge is a section over the interval if it is coCartesian. -/
theorem isCoCartesianEdge_app_interval {g : (Δ[1] : SSet.{u}) ⟶ familyOver q f v}
    (hg : IsCoCartesianEdge (proj q f v) (SSet.yonedaEquiv g)) (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (proj q f v) (g.app _ t) := by
  have := (isCoCartesianFibration_proj (v := v) (f := f) hq).1
  obtain ⟨z, rfl⟩ | rfl := interval_edge_cases t
  · rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ inferInstance _
  · rwa [← SSet.yonedaEquiv_comp, Category.id_comp]

end Fibration

end familyOver

end InfinityCat
