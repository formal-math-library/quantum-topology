import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainAdjoints
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSegal
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# The grid delooping of a rigid category has adjoints

The stacking and morphism directions of the grid delooping are the bisimplicial space of chains
in the chains of one step, a monoidal category equivalent to `E`, and all 1-morphisms are
equivalent to identities.

## Main results

* `HigherFusion.hasAdjoints_gridDelooping`: the delooping of a rigid braided category has
  adjoints.
* `HigherFusion.exists_isKMonoidal_gridDelooping`: so it presents a 2-monoidal category with
  adjoints.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- The chains of one step inherit duals. -/
theorem nonempty_rigidRow [RigidCategory E] :
    Nonempty (@RigidCategory (Chain E ⦋1⦌) _ (rowMonoidal E ⦋1⦌)) :=
  letI := rowMonoidal E ⦋1⦌
  letI v := Chain.eval E chainCells.zero_le_one
  letI : v.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Y => (Category.comp_id _).trans
        ((tensorHom_id (f.app chainCells.zero_le_one) _).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X f => (Category.comp_id _).trans
        ((id_tensorHom _ (f.app chainCells.zero_le_one)).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ (X.obj chainCells.zero_le_one) (Y.obj chainCells.zero_le_one)
          (Z.obj chainCells.zero_le_one)).hom = (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ (X.obj chainCells.zero_le_one)).hom =
          𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ (X.obj chainCells.zero_le_one)).hom
        simp
      right_unitality := fun X => by
        change (ρ_ (X.obj chainCells.zero_le_one)).hom =
          _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ (X.obj chainCells.zero_le_one)).hom
        simp }
  haveI := isEquivalence_eval_step E
  letI : v.asEquivalence.functor.Monoidal := ‹v.Monoidal›
  ⟨rigidCategoryOfEquivalence v.asEquivalence.toAdjunction⟩

/-- The bisimplicial space of chains in the chains of one step. -/
abbrev stackCells : SimplicialObject (SimplicialObject SSet.{0}) :=
  @chainCells (Chain E ⦋1⦌) _ (rowMonoidal E ⦋1⦌)

/-- The restrictions in the direction of morphisms agree. -/
theorem cells_two_map (a : SimplexCategoryᵒᵖ) {b b' : SimplexCategoryᵒᵖ} (f : b ⟶ b') :
    (((gridDelooping E).cells 2).obj a).map f = ((stackCells E).obj a).map f :=
  rfl

/-- The restrictions in the stacking direction agree. -/
theorem cells_two_map_app {a a' : SimplexCategoryᵒᵖ} (f : a ⟶ a') (b : SimplexCategoryᵒᵖ) :
    (((gridDelooping E).cells 2).map f).app b = ((stackCells E).map f).app b :=
  rfl

/-- The 2-morphisms and 3-morphisms of the delooping are those of the chains. -/
def cellsIso : stackCells E ≅ (gridDelooping E).cells 2 :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun b => Iso.refl (((stackCells E).obj a).obj b))
      fun f => (Category.comp_id _).trans
        ((cells_two_map E a f).symm.trans (Category.id_comp _).symm))
    fun f => NatTrans.ext (funext fun b => (Category.comp_id _).trans
      ((cells_two_map_app E f b).symm.trans (Category.id_comp _).symm))

/-- Adjoint pairs of chains are adjoint pairs of the delooping. -/
theorem isAdjointPair_cells_two {l r : ((stackCells E _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair (stackCells E) l r) :
    AdmitsAdjoints.IsAdjointPair ((gridDelooping E).cells 2)
      ((((cellsIso E).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      ((((cellsIso E).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r) :=
  exists_simplex_edges_map (cellsIso E).hom (fun _ h => UnitCounitCell.map (cellsIso E).hom h)
    1 2 2 3 l r h

/-- A path of objects gives an invertible arrow. -/
theorem exists_isIso_of_edge {Z : SimplicialObject SSet.{0}} {x y : (Z _⦋0⦌) _⦋0⦌}
    (e : SSet.Edge x y) : ∃ u : HoArrow Z, u.IsIso ∧ u.src = x ∧ u.tgt = y := by
  obtain ⟨f, g, t, t', h₁, h₂, h₃, h₁', h₂', ⟨h₃'⟩⟩ := exists_inverse_arrows_of_edge Z e
  refine ⟨⟨x, y, SSet.π₀.mk f⟩, ⟨⟨⟨y, x, SSet.π₀.mk g⟩, ?_⟩, ⟨⟨y, x, SSet.π₀.mk g⟩, ?_⟩⟩,
    rfl, rfl⟩
  · exact ⟨x, y, x, _, _, _, ⟨t, congrArg _ h₁, congrArg _ h₂, congrArg _ h₃⟩, rfl, rfl, rfl⟩
  · exact ⟨y, x, y, _, _, _, ⟨t', congrArg _ h₁', congrArg _ h₂', SSet.π₀.sound h₃'⟩, rfl, rfl,
      rfl⟩

/-- Two 1-morphisms are joined by a path. -/
theorem nonempty_edge_cells_one (f g : ((((gridDelooping E).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    Nonempty (SSet.Edge f g) := by
  let f' : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋0⦌)) 0 := f
  let g' : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋0⦌)) 0 := g
  have h := isPoint_grid E (a := ⦋1⦌) (b := ⦋0⦌) (.inr rfl)
  have hu : ∀ a b : Grid E ⦋1⦌ ⦋0⦌, Subsingleton (a ⟶ b) := fun a b =>
    (h.2 a b).some.instSubsingleton
  let φ : f'.obj 0 ⟶ g'.obj 0 := ⟨NatIso.ofComponents
    (fun j => ⟨(h.2 _ _).some.default, (h.2 _ _).some.default, (hu _ _).elim _ _,
      (hu _ _).elim _ _⟩) fun _ => (hu _ _).elim _ _⟩
  exact ⟨SSet.Edge.mk (X := nerve (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋0⦌))) (ComposableArrows.mk₁ φ)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)⟩

/-- **The delooping of a rigid braided category has adjoints.** -/
theorem hasAdjoints_gridDelooping [RigidCategory E] : HasAdjoints (gridDelooping E) := by
  intro j hj hj'
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · intro f
    let Y := (gridDelooping E).cells 1
    let x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌ := ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) f
    obtain ⟨e⟩ := nonempty_edge_cells_one E f (degenerateSimplex Y 1 x)
    obtain ⟨u, hu, hs, ht⟩ := exists_isIso_of_edge (Z := Y _⦋1⦌) e
    have hf : AdmitsAdjoints.IsAdjointPair Y f f :=
      ⟨degenerateSimplex Y 4 x, unitCounitCell_degenerateSimplex x,
        ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex Y x 1 2).symm⟩,
        ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex Y x 2 3).symm⟩⟩
    exact ⟨⟨f, hf⟩, ⟨f, hf⟩⟩
  · intro f
    let f' : ((stackCells E _⦋1⦌) _⦋0⦌) _⦋0⦌ := f
    obtain ⟨hM⟩ := nonempty_rigidRow E
    obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ :=
      @exists_isAdjointPair_chainCells _ _ (rowMonoidal E ⦋1⦌) hM f'
    exact ⟨⟨_, isAdjointPair_cells_two E hl⟩, ⟨_, isAdjointPair_cells_two E hr⟩⟩

/-- The delooping of a rigid braided category is equivalent to a 2-monoidal Segal space with
adjoints. -/
theorem exists_isKMonoidal_gridDelooping [RigidCategory E] :
    ∃ (T : NUpleSimplicialSpace.{0} 3) (c : gridDelooping E ⟶ T),
      IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T ∧ HasAdjoints T := by
  have h := isKMonoidal_gridDelooping E
  obtain ⟨T, c, hc, hT⟩ := exists_isKMonoidal_of_isHybrid h.1 h.2
  have k : ∀ K, SSet.KanComplex ((gridDelooping E).obj K) := fun K => h.1.2.1 K.unop
  have k' : ∀ K, SSet.KanComplex (T.obj K) := fun K => hT.1.2.1 K.unop
  exact ⟨T, c, FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence
    c k k' hc, hT, (hasAdjoints_iff_of_levelwise c k k' hc).1 (hasAdjoints_gridDelooping E)⟩

end HigherFusion

end
