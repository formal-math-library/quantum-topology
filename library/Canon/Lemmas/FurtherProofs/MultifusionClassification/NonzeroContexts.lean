import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Labels
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Pull
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreOfContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CornerMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Pairs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.CentralLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.FurtherProofs.MultifusionClassification.SuperContexts
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.HomotopyGluing

/-!
# The nonzero morphisms of a context

Tensor products of nonzero morphisms of a context of invertible bimodules are not zero.  So these
morphisms make up a string of Witt equivalences, which is weakly equivalent to the context.

## Main definitions

* `FurtherProofs.MultifusionClassification.SuperContext.nonzero`: the nonzero morphisms of
  contexts, as a functor to strings of Witt equivalences.
* `FurtherProofs.MultifusionClassification.SuperContext.nonzeroAlong`: the same for morphisms that
  renumber the objects.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion Limits TensorCat FurtherNotions
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

/-- Morphisms with the same strict functor are equal if they are after a morphism that is faithful
on 2-morphisms. -/
theorem hom_ext_of_comp_faithful {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    {X Y Z : CentralCat.{w, u} k ι E} {Θ Θ' : X ⟶ Y} (h : Θ.functor = Θ'.functor) (Ψ : Y ⟶ Z)
    (hΨ : ∀ i j x y, ((Ψ.functor.fn i j).map x y).Faithful) (h' : Θ ≫ Ψ = Θ' ≫ Ψ) : Θ = Θ' := by
  refine Cells.centralHom_ext h fun i e => ?_
  have h₁ := congrArg (fun f => Cells.cell (Cells.compatIso f i e).hom) h'
  simp only [Cells.cell_compatIso_comp] at h₁
  exact Cells.cell_of_mapFun (Ψ.functor.fn i i) (hΨ i i) rfl rfl
    (heq_of_eq (congrArg (fun Φ : X.toGrayCat ⟶ Y.toGrayCat => (Φ.endMap i).obj _) h)) HEq.rfl
    (Cells.mul_cell_cancel (Cells.compatIso Ψ i e) h₁)

section

variable {k : Type w} [Field k] {n : ℕ} {X : CentralCat.{w, u} k (Fin (n + 1)) (SuperVec k).1}
  (hX : InvertibleContext k X) {i j l : Fin (n + 1)}

include hX

/-- Tensor products of nonzero morphisms are not zero. -/
theorem not_isZero_id_tensor {x : X.toGrayCat.hom i j} (hx : ¬ IsZero (𝟙 x))
    {y : X.toGrayCat.hom j l} (hy : ¬ IsZero (𝟙 y)) : ¬ IsZero (𝟙 (X.toGrayCat.tensor x y)) :=
  not_isZero_tensor ((hX.isConnectedAt i).exists_isCondensate hx).choose_spec hy

/-- Units are not zero. -/
theorem not_isZero_id_unit (i : Fin (n + 1)) : ¬ IsZero (𝟙 (X.toGrayCat.unit i)) :=
  have := hX.isFusion i
  have := IsFusion.simple_unit k (X.toGrayCat.EndUnit i)
  Simple.not_isZero (MonoidalCategoryStruct.tensorUnit (X.toGrayCat.EndUnit i))

end

section

variable {k : Type w} [Field k] {m n : ℕ}

/-- The proofs that an object is not zero. -/
abbrev Nonzero {B : LinearTwoCat.{w, u} k} (x : B) : Type u := ULift (PLift (¬ IsZero (𝟙 x)))

theorem Nonzero.heq {B : LinearTwoCat.{w, u} k} {x y : B} (h : x = y) (a : Nonzero x)
    (b : Nonzero y) : a ≍ b := by
  subst h
  exact heq_of_eq (Subsingleton.elim a b)

variable {X : CentralCat.{w, u} k (Fin (m + 1)) (SuperVec k).1}
  {Y : CentralCat.{w, u} k (Fin (n + 1)) (SuperVec k).1} (hX : InvertibleContext k X)
  (hY : InvertibleContext k Y) {f : Fin (m + 1) → Fin (n + 1)}

/-- The nonzero morphisms of a context. -/
def nonzeroLabels : PathGray.Labels X.toGrayCat where
  label := Nonzero
  unit i := ⟨⟨not_isZero_id_unit hX i⟩⟩
  tensor a b := ⟨⟨not_isZero_id_tensor hX a.down.down b.down.down⟩⟩
  tensor_assoc _ _ _ := Nonzero.heq (X.toGrayCat.tensor_assoc _ _ _) _ _
  unit_tensor _ := Nonzero.heq (X.toGrayCat.unit_tensor _) _ _
  tensor_unit _ := Nonzero.heq (X.toGrayCat.tensor_unit _) _ _

/-- The linear Gray category of the nonzero morphisms of a context. -/
abbrev nonzeroGray : LinearGrayCat.{w, u} k (Fin (m + 1)) :=
  PathGray.labelled X.toGrayCat (nonzeroLabels hX)

/-- Its inclusion is a weak equivalence. -/
theorem isWeakEquivalence_nonzeroGray :
    LinearGrayCat.Functor.IsWeakEquivalence (PathGray.forget X.toGrayCat (nonzeroLabels hX)) where
  isEquivalence _ _ x y := inferInstanceAs (𝟭 (x.1 ⟶ y.1)).IsEquivalence
  generates i j y := by
    obtain ⟨x, hx⟩ := hX.exists_not_isZero i j
    obtain ⟨m, _, f⟩ := ShortProofs.HigherFusion.WittInvertible.generates_single hX x hx y
    exact ⟨m, fun _ => ⟨x, ⟨⟨hx⟩⟩⟩, f⟩

/-- Nonzero morphisms have nonzero duals. -/
theorem hasDuals_nonzeroGray : (nonzeroGray hX).HasDuals := fun x => by
  obtain ⟨⟨y, hy⟩, z, hz⟩ := hX.hasDuals x.1
  have h := (isWeakEquivalence_nonzeroGray hX).isEquivalence
  exact ⟨⟨⟨y, ⟨⟨ShortProofs.HigherFusion.WittInvertible.not_isZero_id_dual hy x.2.down.down⟩⟩⟩,
      isDualPair_of_map _ h hy⟩,
    ⟨z, ⟨⟨WittBimodule.not_isZero_id_leftDual hz x.2.down.down⟩⟩⟩, isDualPair_of_map _ h hz⟩

/-- A strict functor that is an equivalence on 1-morphisms keeps nonzero objects. -/
theorem not_isZero_id_obj {D D' : LinearGrayCat.{w, u} k (Fin (m + 1))} {Φ : D ⟶ D'}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) {i j : Fin (m + 1)} {x : D.hom i j}
    (hx : ¬ IsZero (𝟙 x)) : ¬ IsZero (𝟙 (Φ.obj i j x)) := fun h => hx <| by
  have := hΦ.isEquivalence i j x x
  refine isZero_of_isZero_map (Φ.fn i j) ?_
  rwa [(Φ.fn i j).map_id]

/-- A weak equivalence on the nonzero morphisms. -/
def nonzeroMap {Φ : X.toGrayCat ⟶ (Y.reindex f).toGrayCat}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) :
    nonzeroGray hX ⟶ (nonzeroGray hY).reindex f where
  obj i j x := ⟨Φ.obj i j x.1, ⟨⟨not_isZero_id_obj hΦ x.2.down.down⟩⟩⟩
  fn i j :=
    { map := fun x y => (Φ.fn i j).map x.1 y.1
      linear := fun x y => (Φ.fn i j).linear x.1 y.1
      map_id := fun x => (Φ.fn i j).map_id x.1
      map_comp := fun p q => (Φ.fn i j).map_comp p q
      map_whiskerLeft := fun p _ _ θ => (Φ.fn i j).map_whiskerLeft p θ
      map_whiskerRight := fun η q => (Φ.fn i j).map_whiskerRight η q }
  obj_unit i := Sigma.ext (Φ.obj_unit i) (Nonzero.heq (Φ.obj_unit i) _ _)
  obj_tensor a b := Sigma.ext (Φ.obj_tensor a.1 b.1) (Nonzero.heq (Φ.obj_tensor a.1 b.1) _ _)
  fn_left a x y := Φ.fn_left a.1 x.1 y.1
  fn_right b x y := Φ.fn_right b.1 x.1 y.1
  fn_interchange p q := Φ.fn_interchange p q

end

namespace SuperContext

variable {k : Type u} [Field k] {l m n : ℕ}

/-- The string of Witt equivalences of the nonzero morphisms of a context. -/
noncomputable def nonzeroObj (X : SuperContext k n) : WittContext.{u, u} k n :=
  (InvertibleContext.of_isWeakEquivalence X.isInvertible
    (pulledHom (isWeakEquivalence_nonzeroGray X.isInvertible))
    (isWeakEquivalence_nonzeroGray X.isInvertible) (hasDuals_nonzeroGray _)).toWittContext
      fun x => x.2.down.down

/-- Its inclusion. -/
noncomputable def nonzeroHom (X : SuperContext k n) : ofWitt.obj X.nonzeroObj ⟶ X :=
  ⟨pulledHom _, isWeakEquivalence_nonzeroGray X.isInvertible⟩

variable {f : Fin (m + 1) → Fin (n + 1)} {X : SuperContext k m} {Y : SuperContext k n}

theorem exists_nonzeroAlong (Φ : X ⟶ (reindex f).obj Y) :
    ∃ Θ : X.nonzeroObj ⟶ (WittContext.reindex f).obj Y.nonzeroObj,
      Θ.1.functor = nonzeroMap X.isInvertible Y.isInvertible Φ.2 ∧
        ofWitt.map Θ ≫ (reindex f).map Y.nonzeroHom = X.nonzeroHom ≫ Φ := by
  have hY := ((reindex f).map Y.nonzeroHom).2
  obtain ⟨Θ, h, h'⟩ := Cells.exists_lift ((reindex f).map Y.nonzeroHom).1 hY.isEquivalence
    (X.nonzeroHom ≫ Φ).1 (nonzeroMap X.isInvertible Y.isInvertible Φ.2) rfl
  have e : Θ.functor ≫ ((reindex f).map Y.nonzeroHom).1.functor = (X.nonzeroHom ≫ Φ).1.functor :=
    congrArg CentralCat.Hom.functor h'
  exact ⟨⟨Θ, isEquivalence_endMap
    (isWeakEquivalence_of_comp_right hY (e.symm ▸ (X.nonzeroHom ≫ Φ).2))⟩, h, Subtype.ext h'⟩

/-- The nonzero morphisms of contexts along a morphism that renumbers the objects. -/
noncomputable def nonzeroAlong (Φ : X ⟶ (reindex f).obj Y) :
    X.nonzeroObj ⟶ (WittContext.reindex f).obj Y.nonzeroObj :=
  (exists_nonzeroAlong Φ).choose

theorem nonzeroAlong_functor (Φ : X ⟶ (reindex f).obj Y) :
    (nonzeroAlong Φ).1.functor = nonzeroMap X.isInvertible Y.isInvertible Φ.2 :=
  (exists_nonzeroAlong Φ).choose_spec.1

theorem nonzeroAlong_comp_nonzeroHom (Φ : X ⟶ (reindex f).obj Y) :
    ofWitt.map (nonzeroAlong Φ) ≫ (reindex f).map Y.nonzeroHom = X.nonzeroHom ≫ Φ :=
  (exists_nonzeroAlong Φ).choose_spec.2

/-- It is the only one with the given functor that extends to the contexts. -/
theorem eq_nonzeroAlong {Φ : X ⟶ (reindex f).obj Y}
    {Θ : X.nonzeroObj ⟶ (WittContext.reindex f).obj Y.nonzeroObj}
    (h : Θ.1.functor = nonzeroMap X.isInvertible Y.isInvertible Φ.2)
    (h' : ofWitt.map Θ ≫ (reindex f).map Y.nonzeroHom = X.nonzeroHom ≫ Φ) : Θ = nonzeroAlong Φ :=
  InducedWideCategory.Hom.ext (hom_ext_of_comp_faithful (h.trans (nonzeroAlong_functor Φ).symm)
    ((reindex f).map Y.nonzeroHom).1
    (fun i j x y => (((reindex f).map Y.nonzeroHom).2.isEquivalence i j x y).faithful)
    (congrArg Subtype.val (h'.trans (nonzeroAlong_comp_nonzeroHom Φ).symm)))

theorem nonzeroAlong_id (X : SuperContext k n) : nonzeroAlong (f := id) (𝟙 X) = 𝟙 X.nonzeroObj :=
  (eq_nonzeroAlong (f := id) (Y := X) rfl
    ((Category.id_comp X.nonzeroHom).trans (Category.comp_id X.nonzeroHom).symm)).symm

theorem nonzeroAlong_comp {g : Fin (n + 1) → Fin (l + 1)} {Z : SuperContext k l}
    (Φ : X ⟶ (reindex f).obj Y) (Ψ : Y ⟶ (reindex g).obj Z) :
    nonzeroAlong (f := g ∘ f) (Y := Z) (Φ ≫ (reindex f).map Ψ) =
      nonzeroAlong Φ ≫ (WittContext.reindex f).map (nonzeroAlong Ψ) := by
  refine (eq_nonzeroAlong (f := g ∘ f) (Y := Z) ?_ ?_).symm
  · exact congrArg₂ (fun S T => S ≫ (LinearGrayCat.reindexFunctor f).map T)
      (nonzeroAlong_functor Φ) (nonzeroAlong_functor Ψ)
  · have h₁ := congrArg (· ≫ (reindex f).map Ψ) (nonzeroAlong_comp_nonzeroHom Φ)
    have h₂ := congrArg (fun Θ => ofWitt.map (nonzeroAlong Φ) ≫ (reindex f).map Θ)
      (nonzeroAlong_comp_nonzeroHom Ψ)
    refine Subtype.ext ((Category.assoc (nonzeroAlong Φ).1
      (CentralCat.reindexHom f (nonzeroAlong Ψ).1)
      (CentralCat.reindexHom (g ∘ f) Z.nonzeroHom.1)).trans ((congrArg Subtype.val h₂).trans ?_))
    refine (Category.assoc (nonzeroAlong Φ).1 (CentralCat.reindexHom f Y.nonzeroHom.1)
      (CentralCat.reindexHom f Ψ.1)).symm.trans ((congrArg Subtype.val h₁).trans ?_)
    exact Category.assoc X.nonzeroHom.1 Φ.1 (CentralCat.reindexHom f Ψ.1)

/-- The nonzero morphisms respect the parity. -/
theorem nonzeroAlong_parity (X : SuperContext k n) {h} :
    nonzeroAlong (f := id) (⟨(CentralCat.twist (parity k)).app X.toCentralCat, h⟩ : X ⟶ X) =
      (WittContext.parityAction n).app X.nonzeroObj :=
  (eq_nonzeroAlong (f := id) (Y := X) (Φ := ⟨(CentralCat.twist (parity k)).app X.toCentralCat, h⟩)
    (Θ := (WittContext.parityAction n).app X.nonzeroObj) rfl
    (Subtype.ext ((CentralCat.twist (parity k)).naturality X.nonzeroHom.1).symm)).symm

/-- The nonzero morphisms of contexts, as a functor. -/
noncomputable def nonzero : SuperContext k n ⥤ WittContext.{u, u} k n where
  obj := nonzeroObj
  map {X Y} Φ := nonzeroAlong (f := id) (X := X) (Y := Y) Φ
  map_id := nonzeroAlong_id
  map_comp {X Y Z} Φ Ψ := nonzeroAlong_comp (f := id) (g := id) (X := X) (Y := Y) (Z := Z) Φ Ψ

/-- The inclusions of the nonzero morphisms are natural. -/
noncomputable def nonzeroTrans : nonzero ⋙ ofWitt ⟶ 𝟭 (SuperContext k n) where
  app := nonzeroHom
  naturality _ _ Φ := nonzeroAlong_comp_nonzeroHom (f := id) Φ

/-- In a string of Witt equivalences no morphism is zero. -/
noncomputable def ofWittTrans : ofWitt ⋙ nonzero ⟶ 𝟭 (WittContext.{u, u} k n) where
  app X := ⟨(ofWitt.obj X).nonzeroHom.1, isEquivalence_endMap (ofWitt.obj X).nonzeroHom.2⟩
  naturality X Y Φ := InducedWideCategory.Hom.ext (congrArg Subtype.val
    (nonzeroAlong_comp_nonzeroHom (f := id) (X := ofWitt.obj X) (Y := ofWitt.obj Y)
      (ofWitt.map Φ)))

/-- **Contexts are weakly equivalent to strings of Witt equivalences.** -/
theorem isWeakEquivalence_nonzero :
    HigherCat.IsWeakEquivalence (nerveMap (nonzero (k := k) (n := n))) :=
  isWeakEquivalence_nerveMap_of_zigzag _ ofWitt (.of_hom nonzeroTrans) (.of_hom ofWittTrans)

theorem isWeakEquivalence_ofWitt :
    HigherCat.IsWeakEquivalence (nerveMap (ofWitt (k := k) (n := n))) :=
  isWeakEquivalence_nerveMap_of_zigzag _ nonzero (.of_hom ofWittTrans) (.of_hom nonzeroTrans)

end SuperContext

/-- Simplices on finite sets glue up to homotopy if weakly equivalent ones do. -/
theorem _root_.FurtherProofs.FiniteSets.GluesUpToHomotopy.of_isWeakEquivalence
    {A B : FiniteSetsᵒᵖ ⥤ SSet.{u}} (η : A ⟶ B) (hη : ∀ S, HigherCat.IsWeakEquivalence (η.app S))
    (h : FiniteSets.GluesUpToHomotopy B) : FiniteSets.GluesUpToHomotopy A := fun n i => by
  have hw (A : FiniteSetsᵒᵖ ⥤ SSet.{u}) :
      A.map (show (⟨n⟩ : FiniteSets) ⟶ ⟨n + 1⟩ from Fin.castSucc).op ≫
          A.map (FiniteSets.point (S := ⟨n⟩) i).op =
        A.map (show (⟨1⟩ : FiniteSets) ⟶ ⟨n + 1⟩ from ![i.castSucc, Fin.last (n + 1)]).op ≫
          A.map (FiniteSets.point (S := ⟨1⟩) 0).op := by
    rw [← A.map_comp, ← A.map_comp]
    rfl
  exact (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence (hη _) (hη _) (hη _) (hη _)
    (η.naturality _) (η.naturality _) (η.naturality _) (η.naturality _) (hw A) (hw B)).2 (h n i)

/-- Strings of Witt equivalences glue up to homotopy if contexts do. -/
theorem gluesUpToHomotopy_contextNerve {k : Type u} [Field k]
    (h : FiniteSets.GluesUpToHomotopy (superNerve k)) :
    FiniteSets.GluesUpToHomotopy (contextNerve k) :=
  h.of_isWeakEquivalence (ofWittNerve k) fun _ => SuperContext.isWeakEquivalence_ofWitt

end FurtherProofs.MultifusionClassification
