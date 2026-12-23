import Canon.Lemmas.InfinityCat.TypeFamiliesAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesChains

/-!
# A map of constant algebras in the types that is not an identity

In the types with the disjoint union as tensor product, every map of types is a map of the
constant algebras at these types.  For the constant map of the two-point type to the point
`true` this gives, over every functor to the base, an edge from the constant map at `Bool` to
itself that is not degenerate.  It separates a fibre of restriction from the full simplicial
subset of the maps with given restrictions.

## Main definitions and results

* `InfinityCat.TypeFam.movingFam`: the natural map of constant families.
* `InfinityCat.TypeFam.movingMap`: the edge of maps to a pullback that it gives.
* `InfinityCat.TypeFam.movingMap_ne`: the edge is not degenerate.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The map of two variables that does not depend on the variable of the interval is the
constant edge at its map. -/
theorem curry_fst_comp_eq_const {O C : SSet.{1}} (A : O ⟶ C) :
    MonoidalClosed.curry (fst O (Δ[1] : SSet.{1}) ≫ A) = SSet.const (homVertexEquiv _ _ A) := by
  apply SSet.hom_ext
  intro ⟨⟨k⟩⟩
  rfl

namespace TypeFam

/-- The identity of `Bool` along an identity of `[1]`, the constant map to `true` along the
arrow `0 → 1`. -/
def moveVal (r r' : Fin 2) (x : Bool) : Bool :=
  if r = r' then x else true

/-- The values along composable arrows of `[1]` compose. -/
theorem moveVal_comp : ∀ r r' r'' : Fin 2, r ≤ r' → r' ≤ r'' → ∀ x,
    moveVal r' r'' (moveVal r r' x) = moveVal r r'' x := by
  decide

variable {B : Type 1} [Category.{0} B] (Φ : B ⥤ FinPtd.{1})

/-- The constant family at `Bool`, moved along the arrow of `[1]` by the constant map to
`true`. -/
def movingFam : Fin 2 × B ⥤ TypeFam where
  obj rb := ⟨(Φ.obj rb.2).card, fun _ => Bool⟩
  map {rb rb'} f := ⟨(Φ.map f.2, fun x => (Φ.map f.2 x.1).map fun i =>
    ⟨i, moveVal rb.1 rb'.1 x.2⟩), fun x => by
      rw [Option.map_map]
      exact Option.map_id'⟩
  map_id rb := hom_ext (Φ.map_id rb.2) (funext fun x => by
    change ((Φ.map (𝟙 rb.2)) x.1).map _ = some x
    rw [Φ.map_id]
    exact congrArg some (Sigma.ext rfl (heq_of_eq (if_pos rfl))))
  map_comp {a b c} f g := hom_ext (Φ.map_comp f.2 g.2) (funext fun x => by
    change ((Φ.map (f.2 ≫ g.2)) x.1).map _ =
      ((Φ.map f.2 x.1).map fun i =>
        (⟨i, moveVal a.1 b.1 x.2⟩ : Σ _ : Fin (Φ.obj b.2).card, Bool)).bind
        fun y => (Φ.map g.2 y.1).map fun i =>
          (⟨i, moveVal b.1 c.1 y.2⟩ : Σ _ : Fin (Φ.obj c.2).card, Bool)
    rw [Φ.map_comp]
    change ((Φ.map f.2 x.1).bind (Φ.map g.2)).map _ = _
    cases Φ.map f.2 x.1 with
    | none => rfl
    | some i =>
      change (Φ.map g.2 i).map _ = (Φ.map g.2 i).map _
      rw [moveVal_comp _ _ _ (leOfHom f.1) (leOfHom g.1)])

variable {Φ} {C : SSet.{1}} {t : C ⟶ nerve TypeFam} {p : C ⟶ nerve B}
  (sq : IsPullback t p proj (nerveMap Φ)) {J : Type 1} [Category.{0} J] (U : J ⥤ B)

/-- The edge from the constant map at `Bool` over `U` to itself given by the constant map of
`Bool` to `true`. -/
noncomputable def movingMap : nerve J ⊗ (Δ[1] : SSet.{1}) ⟶ C :=
  sq.lift (nerveChain ((𝟭 (Fin 2)).prod U ⋙ movingFam Φ)) (fst _ _ ≫ nerveMap U) rfl

/-- The edge goes to the chain of the moved families. -/
theorem movingMap_fst :
    movingMap sq U ≫ t = nerveChain ((𝟭 (Fin 2)).prod U ⋙ movingFam Φ) :=
  sq.lift_fst _ _ _

/-- The edge lies over the projection. -/
theorem movingMap_snd : movingMap sq U ≫ p = fst _ _ ≫ nerveMap U :=
  sq.lift_snd _ _ _

/-- Its two ends are the constant map at `Bool`. -/
theorem lift_const_comp_movingMap (r : Fin 2) :
    CartesianMonoidalCategory.lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫
      movingMap sq U = constMap sq Bool U := by
  apply sq.hom_ext
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (movingMap_fst sq U)).trans ?_)).trans
      (constMap_fst sq Bool U).symm
    refine (lift_const_comp_nerveChain _ r).trans (congrArg nerveMap ?_)
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun j j' f =>
      heq_of_eq (hom_ext rfl (funext fun x => ?_))
    exact congrArg (fun v => (Φ.map (U.map f) x.1).map fun i =>
      (⟨i, v⟩ : Σ _ : Fin (Φ.obj (U.obj j')).card, Bool)) (if_pos rfl)
  · rw [Category.assoc, movingMap_snd, ← Category.assoc, lift_fst, Category.id_comp, constMap_snd]

/-- Restricted along the nerve of a functor, the edge is the edge over the composite. -/
theorem whiskerRight_comp_movingMap {J' : Type 1} [Category.{0} J'] (V : J' ⥤ J) :
    nerveMap V ▷ (Δ[1] : SSet.{1}) ≫ movingMap sq U = movingMap sq (V ⋙ U) := by
  apply sq.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (movingMap_fst sq U)).trans
      (Eq.trans rfl (movingMap_fst sq (V ⋙ U)).symm))
  · rw [Category.assoc, movingMap_snd, movingMap_snd, whiskerRight_fst_assoc]
    rfl

/-- The edge is not degenerate as soon as some object has a point. -/
theorem movingMap_ne {j : J} (i : Fin (Φ.obj (U.obj j)).card) :
    movingMap sq U ≠ fst _ _ ≫ constMap sq Bool U := by
  intro h
  let e : (nerve J ⊗ (Δ[1] : SSet.{1})) _⦋1⦌ :=
    ((ComposableArrows.mk₁ (𝟙 j) : ComposableArrows J 1), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have h1 := congrArg (fun φ => (φ ≫ t).app (op ⦋1⦌) e) h
  rw [movingMap_fst, Category.assoc, constMap_fst] at h1
  have h2 := congr_arg_heq (fun s : ComposableArrows TypeFam 1 => s.hom.1.2) h1
  have h3 : ((Φ.map (U.map (𝟙 j)) i).map fun k =>
      (⟨k, moveVal 0 1 false⟩ : Σ _ : Fin (Φ.obj (U.obj j)).card, Bool)) =
      (Φ.map (U.map (𝟙 j)) i).map fun k => ⟨k, false⟩ := congrFun (eq_of_heq h2) (⟨i, false⟩ : Σ _ : Fin (Φ.obj (U.obj j)).card, Bool)
  rw [U.map_id, Φ.map_id] at h3
  exact absurd (eq_of_heq (Sigma.mk.inj (Option.some.inj h3)).2) (by decide)

end TypeFam

end InfinityCat
