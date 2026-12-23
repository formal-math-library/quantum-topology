import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.FullyFaithfulSection
import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Full faithfulness at a pair of points and vertical paths

For a left fibration `f : W ⟶ M` of quasicategories the action on mapping spaces is a left
fibration, so a trivial fibration where it is a homotopy equivalence.  When `f` lies over a base,
its fibres over vertical paths of `M` between images of `a` and `b` are then contractible: these
are the paths from `a` to `b` over a path between their images.

## Main results

* `SSet.leftFibrations.leftFibrations_mapSpaceMap`: the action is a left fibration.
* `SSet.leftFibrations.rlp_monomorphisms_pullback_pathsToFibreProduct`: contractible fibres.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace SSet.leftFibrations

open InfinityCat VerticalPath

/-- The action of a left fibration on mapping spaces is a left fibration. -/
theorem leftFibrations_mapSpaceMap {X Y : SSet.{u}} {q : X ⟶ Y} (hq : leftFibrations q)
    (a b : X _⦋0⦌) : leftFibrations (mapSpaceMap q a b) := by
  intro Z V j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let i : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := ∂Δ[1].ι
  let u : V ⊗ (∂Δ[1] : SSet.{u}) ⟶ X :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Eventual.endsDesc (Z := Δ[0]) (fst V _ ≫ SSet.const a) (fst V _ ≫ SSet.const b)
  have hu₀ : Eventual.endIncl V 0 ≫ u = SSet.const a := by
    rw [← Category.assoc, show Eventual.endIncl V 0 ≫
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        lift (𝟙 V) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
          Eventual.endIncl V 0 ▷ Δ[0] from rfl,
      Category.assoc, Eventual.endIncl_zero_endsDesc, lift_fst_assoc, Category.id_comp]
  have hu₁ : Eventual.endIncl V 1 ≫ u = SSet.const b := by
    rw [← Category.assoc, show Eventual.endIncl V 1 ≫
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        lift (𝟙 V) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
          Eventual.endIncl V 1 ▷ Δ[0] from rfl,
      Category.assoc, Eventual.endIncl_one_endsDesc, lift_fst_assoc, Category.id_comp]
  have hι₀ : ∀ A : SSet.{u}, (ι₀ : A ⟶ A ⊗ Δ[1]) ≫ (β_ A Δ[1]).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) := fun A =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hι₁ : ∀ A : SSet.{u}, (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (β_ A Δ[1]).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) := fun A =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have htop : mapSpace.arrows top ≫ q = (Δ[1] ◁ j) ≫ mapSpace.arrows bot := by
    rw [← arrows_comp_mapSpaceMap, sq.w, mapSpace.arrows_comp]
  have hu : u ≫ q = (V ◁ i) ≫ (β_ V Δ[1]).hom ≫ mapSpace.arrows bot := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl V 0 ≫ _ = Eventual.endIncl V 0 ≫ _
      rw [reassoc_of% hu₀, ← Category.assoc, (Eventual.endIncl_whiskerLeft V).1,
        reassoc_of% (hι₀ V), mapSpace.lift_const_zero_comp_arrows, SSet.const_comp]
    · change Eventual.endIncl V 1 ≫ _ = Eventual.endIncl V 1 ≫ _
      rw [reassoc_of% hu₁, ← Category.assoc, (Eventual.endIncl_whiskerLeft V).2,
        reassoc_of% (hι₁ V), mapSpace.lift_const_one_comp_arrows, SSet.const_comp]
  have hzu : (Z ◁ i) ≫ (β_ Z Δ[1]).hom ≫ mapSpace.arrows top = (j ▷ _) ≫ u := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl Z 0 ≫ _ = Eventual.endIncl Z 0 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).1, reassoc_of% (hι₀ Z),
        mapSpace.lift_const_zero_comp_arrows, reassoc_of% (show Eventual.endIncl Z 0 ≫
          j ▷ (∂Δ[1] : SSet.{u}) = j ≫ Eventual.endIncl V 0 from rfl), hu₀, SSet.comp_const]
    · change Eventual.endIncl Z 1 ≫ _ = Eventual.endIncl Z 1 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).2, reassoc_of% (hι₁ Z),
        mapSpace.lift_const_one_comp_arrows, reassoc_of% (show Eventual.endIncl Z 1 ≫
          j ▷ (∂Δ[1] : SSet.{u}) = j ≫ Eventual.endIncl V 1 from rfl), hu₁, SSet.comp_const]
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    (mapSpace.arrows bot) ((β_ _ _).hom ≫ u) (mapSpace.arrows top)
    (by rw [Category.assoc, hu, BraidedCategory.braiding_naturality_right_assoc,
      SymmetricCategory.symmetry_assoc])
    htop
    (by
      rw [BraidedCategory.braiding_naturality_right_assoc, ← hzu,
        ← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc])
  have hLu' : (V ◁ i) ≫ (β_ V Δ[1]).hom ≫ L = u := by
    rw [BraidedCategory.braiding_naturality_right_assoc, hLu, SymmetricCategory.symmetry_assoc]
  have h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 V) ≫ L = SSet.const a := by
    rw [← hι₀, ← (Eventual.endIncl_whiskerLeft V).1, Category.assoc, Category.assoc, hLu', hu₀]
  have h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 V) ≫ L = SSet.const b := by
    rw [← hι₁, ← (Eventual.endIncl_whiskerLeft V).2, Category.assoc, Category.assoc, hLu', hu₁]
  refine ⟨⟨⟨mapSpace.ofArrows L h₀ h₁, mapSpace.hom_ext ?_, mapSpace.hom_ext ?_⟩⟩⟩
  · rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows, hLv]
  · rw [arrows_comp_mapSpaceMap, mapSpace.arrows_ofArrows, hL]

/-- **A left fibration that is a homotopy equivalence on the maps between two points is a trivial
fibration on them.** -/
theorem rlp_monomorphisms_mapSpaceMap {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {q : X ⟶ Y} (hq : leftFibrations q) (a b : X _⦋0⦌)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap q a b)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpaceMap q a b) := by
  have := underObjects.kanComplex_mapSpace (C := Y) (q.app _ a) (q.app _ b)
  have := (leftFibrations_mapSpaceMap hq a b).fibration_of_kanComplex
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_of_homotopyInverse _ g
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H₁)
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H₂))

variable {B : SSet.{u}} {W M : Over B}

/-- **The fibre of the vertical paths over a pair with a path between the images is contractible**
where the map is a homotopy equivalence on the maps between the points of the pair. -/
theorem rlp_monomorphisms_pullback_pathsToFibreProduct [Quasicategory W.left]
    [Quasicategory M.left] (f : W ⟶ M) (hf : leftFibrations f.left)
    (v : (pullback (imagesOfPair f f) (VerticalPath.ends M.hom)) _⦋0⦌) {a b : W.left _⦋0⦌}
    (ha : (pullback.fst (imagesOfPair f f) (VerticalPath.ends M.hom) ≫
      pullback.fst W.hom W.hom).app _ v = a)
    (hb : (pullback.fst (imagesOfPair f f) (VerticalPath.ends M.hom) ≫
      pullback.snd W.hom W.hom).app _ v = b)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap f.left a b)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (pathsToFibreProduct f) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)) := by
  have hm := rlp_monomorphisms_mapSpaceMap hf a b h
  rintro A K j (hj : Mono j)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let P₁ := pullback.fst (imagesOfPair f f) (ends M.hom)
  let P₂ := pullback.snd (imagesOfPair f f) (ends M.hom)
  let π := top ≫ pullback.fst (pathsToFibreProduct f) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)
  have hπ : π ≫ pathsToFibreProduct f = SSet.const v := by
    rw [Category.assoc, pullback.condition, comp_const, comp_const]
  have hπ₁ : π ≫ ends W.hom = (SSet.const v : A ⟶ _) ≫ P₁ := by
    rw [← hπ]
    refine (congrArg (π ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact (pullback.lift_fst _ _ _).symm
  have hπ₂ : π ≫ VerticalPath.map f.left (Over.w f) = (SSet.const v : A ⟶ _) ≫ P₂ := by
    rw [← hπ]
    refine (congrArg (π ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact (pullback.lift_snd _ _ _).symm
  let γ : K ⊗ Δ[1] ⟶ M.left := ((SSet.const v : K ⟶ _) ≫ P₂) ▷ Δ[1] ≫ ev M.hom
  have hv : ∀ {T : SSet.{u}}, ((SSet.const v : T ⟶ _) ≫ P₁) ≫ pullback.fst W.hom W.hom =
      SSet.const a ∧ ((SSet.const v : T ⟶ _) ≫ P₁) ≫ pullback.snd W.hom W.hom = SSet.const b :=
    fun {T} => ⟨by rw [Category.assoc, SSet.const_comp, ha],
      by rw [Category.assoc, SSet.const_comp, hb]⟩
  have hγ₀ : ι₀ ≫ γ = SSet.const (f.left.app _ a) := by
    rw [← comp_source, Category.assoc, ← ends_fst, ← pullback.condition_assoc,
      show imagesOfPair f f ≫ pullback.fst M.hom M.hom = _ from pullback.lift_fst _ _ _,
      ← Category.assoc, ← Category.assoc, hv.1, SSet.const_comp]
  have hγ₁ : ι₁ ≫ γ = SSet.const (f.left.app _ b) := by
    rw [← comp_target, Category.assoc, ← ends_snd, ← pullback.condition_assoc,
      show imagesOfPair f f ≫ pullback.snd M.hom M.hom = _ from pullback.lift_snd _ _ _,
      ← Category.assoc, ← Category.assoc, hv.2, SSet.const_comp]
  have hι₀ : ∀ T : SSet.{u}, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
      (β_ Δ[1] T).hom = ι₀ := fun T =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hι₁ : ∀ T : SSet.{u}, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ≫
      (β_ Δ[1] T).hom = ι₁ := fun T =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  let bot' : K ⟶ M.left.mapSpace (f.left.app _ a) (f.left.app _ b) :=
    mapSpace.ofArrows ((β_ _ _).hom ≫ γ) (by rw [reassoc_of% (hι₀ K), hγ₀])
      (by rw [reassoc_of% (hι₁ K), hγ₁])
  have hU₀ : ι₀ ≫ π ▷ Δ[1] ≫ ev W.hom = SSet.const a := by
    rw [← comp_source, ← ends_fst, reassoc_of% hπ₁, ← Category.assoc, hv.1]
  have hU₁ : ι₁ ≫ π ▷ Δ[1] ≫ ev W.hom = SSet.const b := by
    rw [← comp_target, ← ends_snd, reassoc_of% hπ₁, ← Category.assoc, hv.2]
  let top' : A ⟶ W.left.mapSpace a b :=
    mapSpace.ofArrows ((β_ _ _).hom ≫ π ▷ Δ[1] ≫ ev W.hom)
      (by rw [reassoc_of% (hι₀ A), hU₀]) (by rw [reassoc_of% (hι₁ A), hU₁])
  have sq' : CommSq top' j (mapSpaceMap f.left a b) bot' := ⟨by
    refine mapSpace.hom_ext ?_
    rw [arrows_comp_mapSpaceMap, mapSpace.arrows_ofArrows, mapSpace.arrows_comp,
      mapSpace.arrows_ofArrows, BraidedCategory.braiding_naturality_right_assoc, Category.assoc,
      Category.assoc, ← map_ev f.left (Over.w f), ← comp_whiskerRight_assoc, hπ₂]
    simp only [γ, ← comp_whiskerRight_assoc, ← Category.assoc j, comp_const]⟩
  have := hm j hj
  let L : K ⊗ Δ[1] ⟶ W.left := (β_ _ _).hom ≫ mapSpace.arrows sq'.lift
  have hLf : L ≫ f.left = γ := by
    rw [Category.assoc, ← arrows_comp_mapSpaceMap, sq'.fac_right, mapSpace.arrows_ofArrows,
      SymmetricCategory.symmetry_assoc]
  have hLj : j ▷ Δ[1] ≫ L = π ▷ Δ[1] ≫ ev W.hom := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← mapSpace.arrows_comp, sq'.fac_left,
      mapSpace.arrows_ofArrows, SymmetricCategory.symmetry_assoc]
  have hLh : L ≫ W.hom = fst _ _ ≫ ((SSet.const v : K ⟶ _) ≫ P₂) ≫ proj M.hom := by
    refine ((congrArg (L ≫ ·) (Over.w f)).symm).trans ?_
    rw [reassoc_of% hLf, Category.assoc, ev_comp, whiskerRight_fst_assoc, Category.assoc]
  let l := curry W.hom L hLh
  have hl₀ : ι₀ ≫ L = SSet.const a := by
    rw [← hι₀, Category.assoc, SymmetricCategory.symmetry_assoc,
      mapSpace.lift_const_zero_comp_arrows]
  have hl₁ : ι₁ ≫ L = SSet.const b := by
    rw [← hι₁, Category.assoc, SymmetricCategory.symmetry_assoc,
      mapSpace.lift_const_one_comp_arrows]
  have hl : l ≫ pathsToFibreProduct f = SSet.const v := by
    rw [pathsToFibreProduct]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, ends_fst, comp_source, whiskerRight_curry_ev, hl₀]
        exact hv.1.symm
      · rw [Category.assoc, ends_snd, comp_target, whiskerRight_curry_ev, hl₁]
        exact hv.2.symm
    · rw [Category.assoc, pullback.lift_snd]
      refine VerticalPath.hom_ext M.hom ?_
      rw [comp_whiskerRight_assoc, map_ev, ← Category.assoc, whiskerRight_curry_ev, hLf]
  refine ⟨⟨⟨pullback.lift l (stdSimplex.isTerminalObj₀.from K) (hl.trans (comp_const _ _).symm),
    ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, pullback.lift_fst]
  refine VerticalPath.hom_ext W.hom ?_
  rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hLj]

end SSet.leftFibrations

end
