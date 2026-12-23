import Canon.HigherFusion.Ribbon.Proofs.GridHomSpaces
import Canon.HigherFusion.Ribbon.Proofs.ReadingMap
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.KMonoidalLevel
import Canon.Lemmas.HigherCat.OneFoldSlice
import Canon.Lemmas.HigherCat.Proofs.DiscreteHomNerve
import Canon.Lemmas.HigherFusion.Ribbon.AlongPull
import Canon.Lemmas.HigherFusion.Ribbon.ColourLevels

/-!
# Reading the double delooping of an ordinary category

A double delooping with homotopically discrete spaces of morphisms is no more than its truncation:
its reading in the grid delooping of a braided category equivalent to the truncation is a weak
equivalence.

## Main results

* `HigherFusion.isWeakEquivalence_readingMap_app`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

namespace Ribbon

/-- Of two levelwise weakly equivalent spaces the one is the classification diagram of its homotopy
category when the other is. -/
theorem isWeakEquivalence_toIsoNerve_iff {Z Z' : NUpleSimplicialSpace.{0} (0 + 1)}
    [SSet.KanComplex (Z.zeroSlice _⦋0⦌)] [SSet.KanComplex (Z'.zeroSlice _⦋0⦌)] (f : Z ⟶ Z')
    (hf : ∀ K, IsWeakEquivalence (f.app K)) (kZ : ∀ K, SSet.KanComplex (Z.obj K))
    (kZ' : ∀ K, SSet.KanComplex (Z'.obj K)) (hZ : IsSegalSpace Z.zeroSlice)
    (n : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((homotopyData Z).toIsoNerve.app n) ↔
      IsWeakEquivalence ((homotopyData Z').toIsoNerve.app n) := by
  have h : (zeroSliceMapOf f).app n ≫ (homotopyData Z').toIsoNerve.app n =
      (homotopyData Z).toIsoNerve.app n ≫ (isoNerveMap (hoCat.map f)).app n :=
    congrArg (fun t => t.app n) (homotopyData_natural f)
  have h₁ : IsWeakEquivalence ((zeroSliceMapOf f).app n) := hf _
  have := BraidedDualizability.FFT.isEquivalence_hoCatMap f hf kZ kZ' hZ
  have h₂ := isWeakEquivalence_isoNerveMap_app (hoCat.map f) n
  exact ⟨fun H => .of_comp_left h₁ (h ▸ H.comp h₂), fun H => h₂.of_comp_right (h ▸ h₁.comp H)⟩

section OfSimplicial

variable (X : SimplicialObject SSet.{0})

/-- The object at a vertex is the vertex. -/
theorem objAt_ofSimplicial (v : (X _⦋0⦌) _⦋0⦌) : objAt (Y := ofSimplicial.obj X) v = v :=
  (objZero_bijective (ofSimplicial.obj X)).1
    ((objZero_objAt (Y := ofSimplicial.obj X) v).trans (ofSimplicial_objZero X v).symm)

/-- The two maps from a simplicial space to the classification diagram of its homotopy category. -/
theorem toIsoNerve_ofSimplicial [SSet.KanComplex ((ofSimplicial.obj X).zeroSlice _⦋0⦌)] :
    (homotopyData (ofSimplicial.obj X)).toIsoNerve =
      (hoLevelData X).toIsoNerve ≫ isoNerveMap (𝟭 _) := by
  refine (Category.id_comp _).symm.trans (LevelData.toIsoNerve_natural (hoLevelData X)
    (homotopyData (ofSimplicial.obj X)) (𝟙 X) (𝟭 _)
      (fun v => congrArg hoCat.mk (objAt_ofSimplicial X v))
      (fun {x y} e {x' y'} hx hy e' he => ?_) fun {x y} a hs ht {x' y'} hx hy a' hs' ht' ha => ?_)
  · subst hx hy
    exact homOfPath_heq (objAt_ofSimplicial X _) (objAt_ofSimplicial X _)
      (congrArg SSet.yonedaEquiv.symm he) (edgePath_zero_objAt e') (edgePath_one_objAt e')
        (edgePath_src e) (edgePath_tgt e)
  · subst hx hy
    exact homOfEdge_heq (objAt_ofSimplicial X _) (objAt_ofSimplicial X _) ha _ _ _ _

end OfSimplicial

end Ribbon

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)} {E : Type} [SmallCategory E] [MonoidalCategory E]
  [BraidedCategory E]

/-- A complete Segal space with homotopically discrete spaces of morphisms is the classification
diagram of its homotopy category. -/
theorem isWeakEquivalence_toIsoNerve_app {Z : NUpleSimplicialSpace.{0} (0 + 1)}
    [SSet.KanComplex (Z.zeroSlice _⦋0⦌)] (hZ : IsCompleteNFoldSegal Z)
    (hd : ∀ x y : Z.Obj, IsHomotopicallyDiscrete (Z.homSpace x y).core) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Ribbon.homotopyData Z).toIsoNerve.app n) := by
  let X := Z.slice 0 (zeroIndex 1)
  let e : ofSimplicial.obj X ≅ Z := ofSimplicialSliceIso Z (zeroIndex 1)
  have kZ : ∀ K, SSet.KanComplex (Z.obj K) := fun K => hZ.2.1 K.unop
  have kX : ∀ K, SSet.KanComplex ((ofSimplicial.obj X).obj K) := fun _ => hZ.2.1 _
  have : SSet.KanComplex ((ofSimplicial.obj X).zeroSlice _⦋0⦌) := kX _
  have hX := (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_iff_of_levelwise e.hom kX kZ
    fun _ => isWeakEquivalence_of_isIso _).2 hZ
  refine (Ribbon.isWeakEquivalence_toIsoNerve_iff e.hom (fun _ => isWeakEquivalence_of_isIso _)
    kX kZ (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal hX.1) n).1 ?_
  rw [Ribbon.toIsoNerve_ofSimplicial]
  exact (isWeakEquivalence_toHoNerve_app X hX
    (isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence e.inv kZ kX
      (fun _ => isWeakEquivalence_of_isIso _) hd) (op fun _ => n.unop)).comp
      (isWeakEquivalence_isoNerveMap_app (𝟭 _) n)

/-- **The reading of an ordinary category is an equivalence**: the map from a double delooping with
homotopically discrete spaces of morphisms to the grid delooping of a category that is equivalent to
its truncation is a levelwise weak equivalence. -/
theorem isWeakEquivalence_readingMap_app {G : BraidedTruncation Y ⥤ E} [G.IsEquivalence]
    (A : AlongComparisons G) (hK : IsKMonoidal 2 0 Y)
    (hd : ∀ x y : ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).Obj,
      IsHomotopicallyDiscrete (((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).homSpace x y).core)
    (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y) (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((readingMap A hY hc).app k) := by
  have hZ : IsHybrid 0 ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)) :=
    IsHybrid.curry_obj (IsHybrid.curry_obj (m := 1) hK.1 ⦋1⦌) ⦋1⦌
  have colour : ∀ c, IsWeakEquivalence ((readingMap A hY hc).app (op (colourIndex c))) := by
    intro c
    have := kanComplex_levelObjects hY hc ⦋1⦌ ⦋1⦌
    let L := levelReading ⦋1⦌ ⦋1⦌ A (A.isAssociator_stackIso hY hc)
    let V : Grid E ⦋1⦌ ⦋1⦌ ⥤ E := Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))
    have : V.IsEquivalence :=
      letI := rowMonoidal E ⦋1⦌
      have := isEquivalence_eval_step (Chain E ⦋1⦌)
      have := isEquivalence_eval_step E
      inferInstanceAs (Functor.IsEquivalence (Chain.eval (Chain E ⦋1⦌) (Fin.zero_le (1 : Fin 2)) ⋙
        Chain.eval E (Fin.zero_le (1 : Fin 2))))
    have : (L ⋙ V).IsEquivalence := by
      rw [levelReading_value]
      infer_instance
    have : L.IsEquivalence := Functor.isEquivalence_of_comp_right L V
    have : IsIso (levelOperator (colourIndex c) (𝟙 c)) := (isIso_pi_iff _).2 fun j => by
      fin_cases j
      exacts [inferInstanceAs (IsIso (𝟙 ⦋1⦌)), inferInstanceAs (IsIso (𝟙 ⦋1⦌)),
        inferInstanceAs (IsIso (𝟙 c))]
    exact (isWeakEquivalence_of_isIso (Y.map (levelOperator (colourIndex c) (𝟙 c)).op)).comp
      ((isWeakEquivalence_toIsoNerve_app ⟨hZ.1, hZ.2.1, fun i => hZ.2.2.1 i i.1.zero_le⟩ hd
        (op c)).comp
        (isWeakEquivalence_isoNerveMap_app L (op c)))
  have sq : (readingMap A hY hc).app k ≫ toColourLevels (gridDelooping E) k.unop =
      toColourLevels Y k.unop ≫ Limits.Pi.map fun _ =>
        (readingMap A hY hc).app (op (colourIndex (k.unop 2))) := by
    refine Limits.Pi.hom_ext _ _ fun s => ?_
    simp only [toColourLevels, Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π,
      Limits.Pi.lift_π_assoc]
    exact ((readingMap A hY hc).naturality (colourEdge k.unop s).op).symm
  have hE := isKMonoidal_gridDelooping E
  have kY : ∀ L, SSet.KanComplex (Y.obj L) := fun L => hY.1.kanComplex_obj 0 L.unop
  have kE := kanComplex_gridDelooping E
  exact (isWeakEquivalence_toColourLevels hE.1.1 (hE.2 1 rfl) k.unop).of_comp_right
    ((congrArg IsWeakEquivalence sq).mpr ((isWeakEquivalence_toColourLevels hY hc k.unop).comp
      (isWeakEquivalence_pi_map fun _ => colour _)))

end HigherFusion

end
