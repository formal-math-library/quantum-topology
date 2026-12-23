import Canon.Lemmas.InfinityCat.PresentableTensor.ArrowFamily
import Canon.Lemmas.InfinityCat.PresentableTensor.TwistedClass
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Homotopies of families of twisted arrows

At each point a homotopy of maps to the twisted arrows of `X` is an edge there.  So the class of
its end is the class of its start between the images of the homotopy in `Xᵒᵖ` and in `X`.

## Main definitions and results

* `SSet.TwistedArrow.map_comp_toOp`, `SSet.TwistedArrow.map_comp_toSelf`: naturality of the ends.
* `SSet.TwistedArrow.homMk_eq_of_homotopy`: the classes along a homotopy.
* `SSet.TwistedArrow.HaveSameClass`: twisted arrows with the same ends and class.
* `SSet.TwistedArrow.exists_edge_to`: an arrow into `x` receives an edge from the identity of `x`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.edgewiseSubdivision (toOp toSelf)

noncomputable section

namespace SSet.TwistedArrow

variable {X W : SSet.{u}}

/-- The left end is natural. -/
theorem map_comp_toOp {Y : SSet.{u}} (r : Y ⟶ X) :
    edgewiseSubdivision.map r ≫ toOp X = toOp Y ≫ opFunctor.map r := by
  ext d x
  exact (NatTrans.naturality_apply r
    (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).op x).symm

/-- The right end is natural. -/
theorem map_comp_toSelf {Y : SSet.{u}} (r : Y ⟶ X) :
    edgewiseSubdivision.map r ≫ toSelf X = toSelf Y ≫ r := by
  ext d x
  exact (NatTrans.naturality_apply r (AugmentedSimplexCategory.inr' d.unop d.unop).op x).symm

open Truncated.HomotopyCategory in
/-- **The classes along a homotopy of families.** -/
theorem homMk_eq_of_homotopy (l : W ⊗ Δ[1] ⟶ edgewiseSubdivision.obj X) (w : W _⦋0⦌)
    {a a' b b' : X _⦋0⦌} (z : Edge a b) (z' : Edge a' b') (p : Edge a' a) (r : Edge b b')
    (hz : z.edge = (ι₀ ≫ l).app _ w) (hz' : z'.edge = (ι₁ ≫ l).app _ w)
    (hp : p.edge = yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ l ≫ toOp X))
    (hr : r.edge = yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ l ≫ toSelf X)) :
    homMk z'.toTruncated = homMk p.toTruncated ≫ homMk z.toTruncated ≫ homMk r.toTruncated := by
  let H : Δ[1] ⟶ edgewiseSubdivision.obj X := lift (SSet.const w) (𝟙 Δ[1]) ≫ l
  have h₁ : (edgewiseSubdivision.obj X).δ 1 (yonedaEquiv H) = (ι₀ ≫ l).app _ w :=
    InfinityCat.δ_one_component l w
  have h₀ : (edgewiseSubdivision.obj X).δ 0 (yonedaEquiv H) = (ι₁ ≫ l).app _ w :=
    InfinityCat.δ_zero_component l w
  refine homMk_eq_of_edge (yonedaEquiv H) z z' p r (h₁.trans hz.symm) (h₀.trans hz'.symm) ?_ ?_
  · rw [hp, ← Category.assoc, yonedaEquiv_comp]
    rfl
  · rw [hr, ← Category.assoc, yonedaEquiv_comp]
    rfl

/-- Two twisted arrows with the same ends and the same class. -/
def HaveSameClass (z z' : (edgewiseSubdivision.obj X) _⦋0⦌) : Prop :=
  (toOp X).app _ z = (toOp X).app _ z' ∧ (toSelf X).app _ z = (toSelf X).app _ z' ∧
    ∀ (a b : X _⦋0⦌) (e e' : Edge a b), e.edge = z → e'.edge = z' →
      Truncated.HomotopyCategory.homMk e.toTruncated =
        Truncated.HomotopyCategory.homMk e'.toTruncated

theorem HaveSameClass.symm {z z' : (edgewiseSubdivision.obj X) _⦋0⦌} (h : HaveSameClass z z') :
    HaveSameClass z' z :=
  ⟨h.1.symm, h.2.1.symm, fun a b e e' he he' => (h.2.2 a b e' e he' he).symm⟩

theorem HaveSameClass.trans {z z' z'' : (edgewiseSubdivision.obj X) _⦋0⦌}
    (h : HaveSameClass z z') (h' : HaveSameClass z' z'') : HaveSameClass z z'' := by
  refine ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun a b e e'' he he'' => ?_⟩
  obtain ⟨e', he'⟩ : ∃ e' : Edge a b, e'.edge = z' := by
    have ha : opObjEquiv ((toOp X).app _ z') = a := by
      rw [← h.1, ← (edge z).src_eq, ← e.src_eq]
      exact congrArg (X.δ 1) he.symm
    have hb : (toSelf X).app _ z' = b := by
      rw [← h.2.1, ← (edge z).tgt_eq, ← e.tgt_eq]
      exact congrArg (X.δ 0) he.symm
    exact ⟨Edge.mk _ ((edge z').src_eq.trans ha) ((edge z').tgt_eq.trans hb), rfl⟩
  exact (h.2.2 a b e e' he he').trans (h'.2.2 a b e' e'' he' he'')

/-- A homotopy of families with constant ends does not change the classes. -/
theorem haveSameClass_of_homotopy (l : W ⊗ Δ[1] ⟶ edgewiseSubdivision.obj X)
    (hop : l ≫ toOp X = fst W Δ[1] ≫ ι₀ ≫ l ≫ toOp X)
    (hself : l ≫ toSelf X = fst W Δ[1] ≫ ι₀ ≫ l ≫ toSelf X) (w : W _⦋0⦌) :
    HaveSameClass ((ι₀ ≫ l).app _ w) ((ι₁ ≫ l).app _ w) := by
  have h₁ : ι₁ ≫ l ≫ toOp X = ι₀ ≫ l ≫ toOp X := by rw [hop, ι₁_fst_assoc, ι₀_fst_assoc]
  have h₂ : ι₁ ≫ l ≫ toSelf X = ι₀ ≫ l ≫ toSelf X := by rw [hself, ι₁_fst_assoc, ι₀_fst_assoc]
  refine ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) w).symm,
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) w).symm, fun a b e e' he he' => ?_⟩
  have key := homMk_eq_of_homotopy l w e e' (Edge.id a) (Edge.id b) he he' ?_ ?_
  · refine key.trans ?_ |>.symm
    exact ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj X) b)).trans (Category.comp_id _)))).trans
      ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) a)).trans
        (Category.id_comp _))
  · rw [hop, InfinityCat.component_fst_comp, Edge.id_edge]
    have ha : a = opObjEquiv ((ι₀ ≫ l ≫ toOp X).app _ w) :=
      e.src_eq.symm.trans ((congrArg (X.δ 1) he).trans (edge _).src_eq)
    conv_lhs => rw [ha]
    exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op _)
      (Subsingleton.elim _ _)
  · rw [hself, InfinityCat.component_fst_comp, Edge.id_edge]
    exact congrArg (X.σ 0) (e.tgt_eq.symm.trans ((congrArg (X.δ 0) he).trans (edge _).tgt_eq))

open SimplexCategory in
/-- An arrow `e : d ⟶ x` receives an edge of twisted arrows from the identity of `x`, over `e` in
the opposite and constant at `x`. -/
theorem exists_edge_to {d x : X _⦋0⦌} (e : Edge d x) :
    ∃ σ : (edgewiseSubdivision.obj X) _⦋1⦌,
      (edgewiseSubdivision.obj X).δ 1 σ = idArrow x ∧
        (edgewiseSubdivision.obj X).δ 0 σ = e.edge ∧ (toOp X).app _ σ = e.edge ∧
          (toSelf X).app _ σ = (Edge.id x).edge := by
  let ψ : edgewise.obj ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
    { toFun := fun q => if q.val = 0 then 0 else 1
      monotone' := fun a b hab => by
        have hab' : a.val ≤ b.val := hab
        dsimp only
        split_ifs <;> first | (exact le_rfl) | (exact Fin.zero_le _) | omega }
  let σ : (edgewiseSubdivision.obj X) _⦋1⦌ := X.map ψ.op e.edge
  have hx : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = x := by
    refine (congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map t.op e.edge) ?_).trans e.tgt_eq
    ext j : 3
    fin_cases j; rfl
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · conv_rhs => rw [← hx]
    change _ = X.map _ (X.map _ e.edge)
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ e.edge)
    refine (Functor.map_comp_apply X _ _ e.edge).symm.trans ?_
    refine congrArg (fun t => X.map t e.edge) (Quiver.Hom.unop_inj ?_)
    ext q : 3
    fin_cases q <;> rfl
  · refine ((Functor.map_comp_apply X _ _ e.edge).symm.trans (congrArg (fun t => X.map t e.edge)
      (Quiver.Hom.unop_inj (?_ : _ = 𝟙 _)))).trans (Functor.map_id_apply X _ e.edge)
    ext q : 3
    fin_cases q <;> rfl
  · refine ((Functor.map_comp_apply X _ _ e.edge).symm.trans (congrArg (fun t => X.map t e.edge)
      (Quiver.Hom.unop_inj (?_ : _ = 𝟙 _)))).trans (Functor.map_id_apply X _ e.edge)
    ext q : 3
    fin_cases q <;> rfl
  · conv_rhs => rw [← hx, Edge.id_edge]
    change _ = X.map _ (X.map _ e.edge)
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ e.edge)
    refine (Functor.map_comp_apply X _ _ e.edge).symm.trans ?_
    refine congrArg (fun t => X.map t e.edge) (Quiver.Hom.unop_inj ?_)
    ext q : 3
    fin_cases q <;> rfl

end SSet.TwistedArrow
