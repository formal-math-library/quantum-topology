import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.TorsorFrame

/-!
# Classes of a representation at the frames of dg points

For a map from the classifying prestack of a power `Gⁿ` to a prestack, a sheaf has the classes of
a representation `V` when each frame at a dg point takes the vectors of `V` to homology classes in
degree zero of the module there: a basis goes to free generators, changes of frames act through
the group, and maps of points respect the frames.

## Main definitions

* `LanglandsTheory.HasFrameClasses η V E`.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry CommDGAlgCat LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  [Algebra ℚ k] {Y : Prestack k}

/-- A sheaf has the classes of `V` at the frames of dg points: at a dg point each frame `e` gives
`Φ e : V → H₀`, a basis going to free generators of the module; a change of frame by `f : R ⟶ R'`
and `g ∈ Gⁿ(R')` acts by `g`, and maps of points respect the frames. -/
def HasFrameClasses (η : powerClassifying k H n ⟶ Y.obj) (V : PowerRepresentation k H n)
    (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ Φ : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
      (_ : tupleOf ((Prestack.sectionMap Y E).app _ y) = M) (j : Fin M.index.card)
      (_ : TorsorFrame η y), V.carrier →+ (levelModule M j).homology 0,
    ∃ hΦ : ∀ y M hM j e (a : k) v, Φ y M hM j e (a • v) =
        algebraMap k ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology a • Φ y M hM j e v,
    (∀ y M hM j e (b : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier)
      (w : Fin (Module.finrank k V.carrier) → (levelModule M j).cycles 0),
      (∀ i, QuotientAddGroup.mk (w i) = Φ y M hM j e (b i)) →
        IsFreelyGenerated (levelModule M j) w) ∧
    (∀ y M hM j (e e' : TorsorFrame η y) (m : e.torsor ⟶ e'.torsor),
      Nonempty (SSet.Edge.CompStruct
        (((nerve.edgeMk m).map η.left)) e'.edge e.edge) →
      ∀ c, e'.IsScalars hM c → ∀ v, Φ y M hM j e v =
        scalarExtension c (Φ y M hM j e') (hΦ y M hM j e') (V.frameChange m v)) ∧
    ∀ (ε : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌),
      let S : (moduleFamily k) _⦋1⦌ := (Prestack.sectionMap Y E).app _ ε
      let M : SemifreeTuple k := tupleOf ((moduleFamily k).δ 1 S)
      let M' : SemifreeTuple k := tupleOf ((moduleFamily k).δ 0 S)
      let f : M.level (op ⦋0⦌) ⟶ M'.level (op ⦋0⦌) := moduleEdgeMap S
      ∀ (hM : tupleOf ((Prestack.sectionMap Y E).app _
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε)) = M)
        (hM' : tupleOf ((Prestack.sectionMap Y E).app _
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε)) = M')
        (i : Fin M.index.card) (j : Fin M'.index.card), f.indexHom i = some j →
        ∀ (o : PowerTorsor k H n)
          (e : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o))
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε).1.1)
          (e' : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o))
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε).1.1),
          Nonempty (SSet.Edge.CompStruct e (SSet.Edge.mk ε.1.1 rfl rfl) e') →
          ∀ v (x : (levelModule M i).cycles 0) (x' : (levelModule M' j).cycles 0),
            QuotientAddGroup.mk x = Φ _ M hM i ⟨o, e⟩ v →
            QuotientAddGroup.mk x' = Φ _ M' hM' j ⟨o, e'⟩ v →
            (f.maps j).single i 0 x.1 x.2.1 - x'.1 ∈ (levelModule M' j).boundaries 0

end LanglandsTheory

end
