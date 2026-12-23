import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.PathValue
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Ribbon
import Canon.Lemmas.HigherFusion.Ribbon.TruncationExists

/-!
# The truncation of the ribbon category of double loops

The truncation is the fundamental groupoid of the double loop space: the constant simplicial
space on its nerve maps by the constant chains to the classification diagram, by weak
equivalences.

## Main definitions

* `HigherFusion.MapsExample.loopReading X o`: the truncation read as that groupoid.

## Main results

* `HigherFusion.MapsExample.exists_truncationComparisons`: the truncation is braided, with the
  full turn as its twist.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open scoped FundamentalGroupoid MonoidalCategory

noncomputable section

namespace HigherFusion.MapsExample

variable (X : Type) [TopologicalSpace X] (o : X)

/-- The fundamental groupoid of the double loop space. -/
abbrev Loops : Type := FundamentalGroupoid (GridMaps X o ⦋1⦌ ⦋1⦌)

/-- The constant chains of a length. -/
abbrev constChains (n : ℕ) : Loops X o ⥤ Core (Fin (n + 1) ⥤ Loops X o) :=
  Core.functorToCore (Functor.const (Fin (n + 1)))

/-- The constant chains as a map to the classification diagram. -/
def toChains : (ribbon X o).truncationSpace ⟶ ofSimplicial.obj (isoNerve (Loops X o)) where
  app M := nerveMap (constChains X o (M.unop 0).len)
  naturality M M' θ := by
    have e : FundamentalGroupoid.map (restrictGrid (X := X) o (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) = 𝟭 (Loops X o) := by
      rw [restrictGrid_id]
      exact FundamentalGroupoid.map_id
    change nerveMap (FundamentalGroupoid.map (restrictGrid (X := X) o (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))) ≫
      nerveMap (constChains X o _) = nerveMap (constChains X o _) ≫ _
    rw [e]
    rfl

/-- The constant chains are levelwise weak equivalences. -/
theorem isWeakEquivalence_toChains (M : (Fin (0 + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toChains X o).app M) := by
  have h := isEquivalence_const_fin (Loops X o) (M.unop 0).len
  have : (constChains X o (M.unop 0).len).IsEquivalence :=
    { faithful := ⟨fun {_ _} _ _ e => h.faithful.map_injective (congrArg (fun z => z.iso.hom) e)⟩
      full := ⟨fun {x y} z =>
        ⟨((Functor.const _).map_surjective z.iso.hom).choose,
          Core.hom_ext ((Functor.const _).map_surjective z.iso.hom).choose_spec⟩⟩
      essSurj := ⟨fun z => ⟨z.of.obj 0, ⟨Groupoid.isoEquivHom _ _ |>.symm
        ⟨chainIsoConst (Loops X o) z.of⟩⟩⟩⟩ }
  exact @isWeakEquivalence_nerveMap_of_isEquivalence _ _ _ _ (constChains X o (M.unop 0).len) this

/-- The space of objects and morphisms of the truncation is a Segal space. -/
theorem isNFoldSegal_truncationSpace : IsNFoldSegal (ribbon X o).truncationSpace :=
  ((isKMonoidal_delooping X o).1.1.curry_obj ⦋1⦌).curry_obj ⦋1⦌

/-- The truncation as the fundamental groupoid of the double loop space. -/
def loopReading : BraidedTruncation (ribbon X o).Y ⥤ Loops X o :=
  hoCat.map (toChains X o) ⋙ isoNerveHoInv (Loops X o)

/-- The reading is fully faithful and essentially surjective. -/
instance isEquivalence_loopReading : (loopReading X o).IsEquivalence := by
  have := BraidedDualizability.FFT.isEquivalence_hoCatMap (toChains X o)
    (isWeakEquivalence_toChains X o)
    (CellSeparation.kanComplex_obj (isNFoldSegal_truncationSpace X o))
    (fun M => kanComplex_isoNerve_obj _ _)
    (CellSeparation.isSegalSpace_zeroSlice (isNFoldSegal_truncationSpace X o))
  exact inferInstanceAs (hoCat.map (toChains X o) ⋙ isoNerveHoInv (Loops X o)).IsEquivalence

variable {X}

/-- Reading the maps of the cell of one point on its grid, at the middle choice. -/
abbrev readSquare : C(CellMaps X o (squareBox 0).cell, GridMaps X o ⦋1⦌ ⦋1⦌) :=
  (evaluate o (𝟙 (squareBox 0))).comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (middle (𝟙 (squareBox 0)))))

/-- The maps turned over the interval of parameters. -/
abbrev turned : C(CellMaps X o (squareBox 0).cell, CellMaps X o (squareBox 1).cell) :=
  pullback o (Picture.tube fullTurnPicture)

/-- At a vertex of the interval the turned maps are read as the maps. -/
theorem evaluate_turned_vertex (v u : Fin 2) (g : CellMaps X o (squareBox 0).cell) :
    evaluate o (squareVertexOperator v) (turned o g, middleAt _ (ExtSimplex.vertex u)) =
      readSquare o g := by
  have h₀ : evaluate o (squareVertexOperator v) (turned o g, middleAt _ (ExtSimplex.vertex u)) =
      evaluate o (squareVertexOperator u) (turned o g, middleAt _ (ExtSimplex.vertex u)) := rfl
  have h₁ : push (squareVertexOperator u) (Category.id_comp _) (middle (𝟙 (squareBox 0))) =
      middleAt (squareVertexOperator u) (ExtSimplex.vertex u) :=
    Subtype.ext (Prod.ext ((ExtSimplex.map_vertex _ _).trans rfl) rfl)
  have h₂ : pullback o (Picture.tube (BoxCell.toPicture.map (squareVertexOperator u)))
      (turned o g) = g := by
    have hc : (Picture.tube (BoxCell.toPicture.map (squareVertexOperator u))).comp
        (Picture.tube fullTurnPicture) = TubeMap.id _ :=
      congrArg Picture.tube (squareVertex_comp_fullTurnPicture u)
    refine (congrArg (fun k => k g) ((pullback_comp (X := X) (o := o) _ _).symm.trans
      ((congrArg (pullback (X := X) o) hc).trans pullback_id))).trans rfl
  rw [h₀, ← h₁]
  exact (evaluate_push (squareVertexOperator u) (Category.id_comp _) _ _).trans
    (congrArg (fun w => evaluate o (𝟙 (squareBox 0)) (w, middle (𝟙 (squareBox 0)))) h₂)

/-- The line of parameters to a vertex. -/
def parameterLine (v : Fin 2) : C(unitInterval, ExtSimplex 1) :=
  ⟨fun t => paramLine t (ExtSimplex.vertex 0) (ExtSimplex.vertex v),
    Continuous.subtype_mk (((continuous_const.sub continuous_subtype_val).smul
      continuous_const).add (continuous_subtype_val.smul continuous_const)) _⟩

/-- The turned maps read along the line of parameters to a vertex. -/
def turnHomotopy (v : Fin 2) : (readSquare (X := X) o).Homotopy (readSquare o) where
  toFun p := evaluate o (squareVertexOperator v) (turned o p.2, middleAt _ (parameterLine v p.1))
  continuous_toFun := (evaluate o (squareVertexOperator v)).continuous.comp'
    (((turned o).continuous.comp' continuous_snd).prodMk
      ((middleAt _).continuous.comp' ((parameterLine v).continuous.comp' continuous_fst)))
  map_zero_left g := by
    have h : parameterLine v 0 = ExtSimplex.vertex 0 := Subtype.ext (by
      simp [parameterLine, paramLine])
    exact (congrArg (fun s => evaluate o _ (turned o g, middleAt (squareVertexOperator v) s))
      h).trans
      (evaluate_turned_vertex o v 0 g)
  map_one_left g := by
    have h : parameterLine v 1 = ExtSimplex.vertex v := Subtype.ext (by
      simp [parameterLine, paramLine])
    exact (congrArg (fun s => evaluate o _ (turned o g, middleAt (squareVertexOperator v) s))
      h).trans
      (evaluate_turned_vertex o v v g)

/-- The loop of the turn at a map of the cell. -/
def turnLoop (v : Fin 2) (g : CellMaps X o (squareBox 0).cell) :
    (⟨readSquare o g⟩ : Loops X o) ⟶ ⟨readSquare o g⟩ :=
  ⟦(turnHomotopy o v).evalAt g⟧

/-- Without a turn the loop is the identity. -/
theorem turnLoop_zero (g : CellMaps X o (squareBox 0).cell) : turnLoop o 0 g = 𝟙 _ := by
  refine congrArg Quotient.mk'' (Path.ext (funext fun t => ?_))
  change evaluate o (squareVertexOperator 0) (turned o g, middleAt _ (parameterLine 0 t)) =
    readSquare o g
  have h : parameterLine 0 t = ExtSimplex.vertex 0 := Subtype.ext (by
    simp [parameterLine, paramLine, ← add_smul])
  exact (congrArg (fun s => evaluate o _ (turned o g, middleAt (squareVertexOperator 0) s)) h).trans
    (evaluate_turned_vertex o 0 0 g)

/-- **The morphism of a path of objects is read as the class of the path.** -/
theorem exists_loopReading_map_homOfPath
    (q : Δ[1] ⟶ (ribbon X o).truncationSpace.zeroSlice _⦋0⦌)
    {x y : (ribbon X o).truncationSpace.Obj}
    (h₀ : intervalVertex 0 ≫ q = SSet.const ((ribbon X o).truncationSpace.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const ((ribbon X o).truncationSpace.objZero y))
    {a b : Loops X o} (u : a ⟶ b) (hq : SSet.yonedaEquiv q = ComposableArrows.mk₁ u) :
    ∃ (p : (loopReading X o).obj (hoCat.mk x) = a) (r : (loopReading X o).obj (hoCat.mk y) = b),
      (loopReading X o).map (hoCat.homOfPath q h₀ h₁) = eqToHom p ≫ u ≫ eqToHom r.symm := by
  obtain ⟨g₀, g₁, hg⟩ := exists_map_homOfPath (toChains X o) q h₀ h₁
  let q' := q ≫ ((curryMap (toChains X o)).app (op ⦋0⦌)).app (op (zeroIndex 0))
  have hq' : SSet.yonedaEquiv q' = ComposableArrows.mk₁ ((constChains X o 0).map u) := by
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ hq).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨e₀, e₁⟩ := yonedaEquiv_ends (K := Core (Fin 1 ⥤ Loops X o)) g₀ g₁
  have p : (loopReading X o).obj (hoCat.mk x) = a :=
    congrArg (fun c : Core (Fin 1 ⥤ Loops X o) => c.of.obj 0)
      (((congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Loops X o)) 0 => F.obj 0)
        (ofSimplicial_objZero (isoNerve (Loops X o)) (objMap (toChains X o) x)).symm).trans
          e₀).trans
          (congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Loops X o)) 1 => F.obj 0) hq'))
  have r : (loopReading X o).obj (hoCat.mk y) = b :=
    congrArg (fun c : Core (Fin 1 ⥤ Loops X o) => c.of.obj 0)
      (((congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Loops X o)) 0 => F.obj 0)
        (ofSimplicial_objZero (isoNerve (Loops X o)) (objMap (toChains X o) y)).symm).trans
          e₁).trans
          (congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Loops X o)) 1 => F.obj 1) hq'))
  refine ⟨p, r, (conj_eqToHom_iff_heq _ _ p r).2 ?_⟩
  refine (heq_of_eq (congrArg (isoNerveHoInv _).map hg)).trans ?_
  refine (isoNerveHoInv_map_homOfPath q' g₀ g₁ _ rfl).trans ?_
  have key : ∀ Q : ComposableArrows (Core (Fin 1 ⥤ Loops X o)) 1,
      Q = ComposableArrows.mk₁ ((constChains X o 0).map u) → HEq (Q.hom.iso.hom.app 0) u := by
    rintro Q rfl
    rfl
  exact key _ hq'

/-- Restriction along identities keeps the morphisms. -/
theorem map_restrictGrid_eq_id {f g : ⦋1⦌ ⟶ ⦋1⦌} (hf : f = 𝟙 _) (hg : g = 𝟙 _) :
    FundamentalGroupoid.map (restrictGrid (X := X) o f g) = 𝟭 (Loops X o) := by
  subst hf hg
  rw [restrictGrid_id]
  exact FundamentalGroupoid.map_id

/-- The map under a value on the cell of one point. -/
abbrev squareMap (a : ((ribbon X o).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    CellMaps X o (squareBox 0).cell :=
  ((a : ComposableArrows (FundamentalGroupoid (CellMaps X o (squareCell 0))) 0).obj 0).as

/-- **The paths at the ends are read as the loops of the turn.** -/
theorem exists_loopReading_map_endHom
    (a : ((ribbon X o).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    ∃ (p : (loopReading X o).obj (hoCat.mk ((ribbon X o).turnedPoint a)) =
        ⟨readSquare o (squareMap o a)⟩)
      (r : (loopReading X o).obj ((ribbon X o).objectClass a) = ⟨readSquare o (squareMap o a)⟩),
      (loopReading X o).map ((ribbon X o).endHom a v) =
        eqToHom p ≫ turnLoop o v (squareMap o a) ≫ eqToHom r.symm := by
  let g := squareMap o a
  let σ := ComposableArrows.mk₁ (squareVertexOperator v).op
  let P : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) ⟶
      BoxCell.toIndex.obj (squareBox 0) := eqToHom RotatedPictureExtension.toIndex_squareBox.symm
  let K := FundamentalGroupoid.map (restrictGrid (X := X) o (P 0) (P 1))
  let L := FundamentalGroupoid.map (restrictGrid (X := X) o (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))
  let w := (chainValue (X := X) o σ).map
    ((𝟙 (⟨turned o g⟩ : FundamentalGroupoid (CellMaps X o (squareBox 1).cell)),
      homOfLE (Fin.zero_le 1)) : (_, (0 : Fin 2)) ⟶ (_, 1))
  obtain ⟨p, r, h⟩ := exists_loopReading_map_homOfPath o ((ribbon X o).endPath a v)
    ((ribbon X o).intervalVertex_zero_endPath a v) ((ribbon X o).intervalVertex_one_endPath a v)
    (L.map (K.map w)) (by
      refine ComposableArrows.ext₁ rfl rfl
        (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm)
      let a' : ComposableArrows (FundamentalGroupoid (CellMaps X o (squareCell 0))) 0 := a
      change L.map (K.map ((chainValue (X := X) o σ).map (((FundamentalGroupoid.map (turned o)).map
        (a'.map (𝟙 0)), homOfLE (Fin.zero_le 1)) :
          ((⟨turned o g⟩ : FundamentalGroupoid (CellMaps X o (squareBox 1).cell)), (0 : Fin 2)) ⟶
            ((⟨turned o g⟩ : FundamentalGroupoid (CellMaps X o (squareBox 1).cell)), 1)))) =
        L.map (K.map w)
      refine congrArg (fun u => L.map (K.map ((chainValue (X := X) o σ).map u)))
        (Prod.ext ?_ rfl)
      exact (congrArg (FundamentalGroupoid.map (turned o)).map
        ((a : ComposableArrows (FundamentalGroupoid (CellMaps X o (squareCell 0))) 0).map_id
          0)).trans
        ((FundamentalGroupoid.map (turned o)).map_id _))
  have h₀ : P 0 = 𝟙 ⦋1⦌ := eq_of_heq (eqToHom_place_heq _ 0)
  have h₁ : P 1 = 𝟙 ⦋1⦌ := eq_of_heq (eqToHom_place_heq _ 1)
  have hK : K = 𝟭 _ := map_restrictGrid_eq_id o h₀ h₁
  have hL : L = 𝟭 _ := map_restrictGrid_eq_id o rfl rfl
  let s₀ := middleAt (squareVertexOperator v) (ExtSimplex.vertex 0)
  let s₁ := middleAt (squareVertexOperator v) (ExtSimplex.vertex v)
  have c₀ : chainChoice σ 0 = s₀ :=
    Subtype.ext (Prod.ext ((ExtSimplex.map_vertex _ _).trans rfl) rfl)
  have c₁ : chainChoice σ 1 = s₁ :=
    Subtype.ext (Prod.ext ((ExtSimplex.map_vertex _ _).trans rfl) rfl)
  let line : Path s₀ s₁ :=
    { toContinuousMap := (middleAt (squareVertexOperator v)).comp (parameterLine v)
      source' := congrArg (middleAt (squareVertexOperator v)) (Subtype.ext (by
        change (1 - (0 : ℝ)) • (ExtSimplex.vertex (0 : Fin 2)).1 + (0 : ℝ) • _ = _
        simp
        rfl))
      target' := congrArg (middleAt (squareVertexOperator v)) (Subtype.ext (by
        change (1 - (1 : ℝ)) • (ExtSimplex.vertex (0 : Fin 2)).1 + (1 : ℝ) • _ = _
        simp
        rfl)) }
  let line' : Path (chainChoice σ 0) (chainChoice σ 1) := line.cast c₀ c₁
  have hchoice : (choices σ).map (homOfLE (Fin.zero_le 1)) = ⟦line'⟧ :=
    (subsingleton_hom _ _).elim _ _
  have hw : HEq (L.map (K.map w)) (turnLoop o v g) := by
    refine HEq.trans (b := w) ?_ ?_
    · rw [hK, hL]
      rfl
    · change HEq ((FundamentalGroupoid.map (evaluate o σ.hom.unop)).map ((toProduct _ _).map
        ((𝟙 _, (choices σ).map (homOfLE (Fin.zero_le 1))) :
          ((⟨turned o g⟩ : FundamentalGroupoid (CellMaps X o (squareBox 1).cell)),
            (choices σ).obj 0) ⟶
          ((⟨turned o g⟩ : FundamentalGroupoid (CellMaps X o (squareBox 1).cell)),
            (choices σ).obj 1)))) _
      rw [hchoice]
      refine Path.Homotopic.hpath_hext fun t => ?_
      rfl
  have e₀ : L.obj (K.obj ((chainValue (X := X) o σ).obj (⟨turned o g⟩, (0 : Fin 2)))) =
      ⟨readSquare o g⟩ := by
    rw [hK, hL]
    exact FundamentalGroupoid.ext ((congrArg (fun c => evaluate o _ (turned o g, c)) c₀).trans
      (evaluate_turned_vertex o v 0 g))
  have e₁ : L.obj (K.obj ((chainValue (X := X) o σ).obj (⟨turned o g⟩, (1 : Fin 2)))) =
      ⟨readSquare o g⟩ := by
    rw [hK, hL]
    exact FundamentalGroupoid.ext ((congrArg (fun c => evaluate o _ (turned o g, c)) c₁).trans
      (evaluate_turned_vertex o v v g))
  exact ⟨p.trans e₀, r.trans e₁, (conj_eqToHom_iff_heq _ _ (p.trans e₀) (r.trans e₁)).2
    (((conj_eqToHom_iff_heq _ _ p r).1 h).trans hw)⟩

/-- An automorphism of the identity lifts along a fully faithful functor. -/
theorem exists_natIso_map_eq {A B : Type} [SmallCategory A] [SmallCategory B] (R : A ⥤ B) [R.Full]
    [R.Faithful] (τ : 𝟭 B ≅ 𝟭 B) :
    ∃ θ : 𝟭 A ≅ 𝟭 A, ∀ x, R.map (θ.hom.app x) = τ.hom.app (R.obj x) :=
  ⟨NatIso.ofComponents (fun x => R.preimageIso (τ.app (R.obj x))) fun {x y} f =>
    R.map_injective (by simpa using τ.hom.naturality (R.map f)), fun x => R.map_preimage _⟩

/-- **The full turn induces a natural twist of the truncation**, and its value at a value on the
cell of one point is read as the loop of the turn. -/
theorem exists_twist :
    ∃ θ : 𝟭 (BraidedTruncation (ribbon X o).Y) ≅ 𝟭 (BraidedTruncation (ribbon X o).Y),
      ∀ a, (ribbon X o).endHom a 0 ≫ θ.hom.app ((ribbon X o).objectClass a) =
        (ribbon X o).endHom a 1 := by
  let E := FundamentalGroupoid.map (readSquare (X := X) o)
  have : E.IsEquivalence := isEquivalence_evaluate (X := X) o (squareBox 0)
  let W := (Functor.whiskeringLeft _ _ (Loops X o)).obj E
  let η : E ≅ E := asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso (turnHomotopy o 1))
  let τ : 𝟭 (Loops X o) ≅ 𝟭 (Loops X o) := W.preimageIso η
  have hτ : ∀ g, τ.hom.app ⟨readSquare o g⟩ = turnLoop o 1 g := fun g =>
    congrArg (fun z : E ⟶ E => z.app (⟨g⟩ : FundamentalGroupoid (CellMaps X o (squareBox 0).cell)))
      (W.map_preimage (X := 𝟭 _) (Y := 𝟭 _) η.hom)
  let R := loopReading X o
  obtain ⟨θ, hθ⟩ := exists_natIso_map_eq R τ
  refine ⟨θ, fun a => R.map_injective ?_⟩
  obtain ⟨p, r, h₀⟩ := exists_loopReading_map_endHom o a 0
  obtain ⟨p', r', h₁⟩ := exists_loopReading_map_endHom o a 1
  rw [R.map_comp, h₀, h₁, turnLoop_zero]
  refine Eq.trans (congrArg (_ ≫ ·) (hθ _)) ?_
  have key : ∀ {z : Loops X o} (e : z = ⟨readSquare o (squareMap o a)⟩),
      τ.hom.app z = eqToHom e ≫ turnLoop o 1 (squareMap o a) ≫ eqToHom e.symm := by
    rintro z rfl
    simp [hτ]
  refine Eq.trans (congrArg (_ ≫ ·) (key r)) ?_
  simp

/-- **The truncation is braided, with the full turn as its twist.** -/
theorem exists_truncationComparisons :
    ∃ (_ : MonoidalCategory (BraidedTruncation (ribbon X o).Y))
      (_ : BraidedCategory (BraidedTruncation (ribbon X o).Y))
      (θ : 𝟭 (BraidedTruncation (ribbon X o).Y) ≅ 𝟭 (BraidedTruncation (ribbon X o).Y)),
      Nonempty ((ribbon X o).FullTurnTwistComparisons θ) := by
  obtain ⟨m, b, ⟨B⟩⟩ := exists_braidedTruncationComparisons
    (isKMonoidal_delooping X o).1.1 ((isKMonoidal_delooping X o).2 1 rfl)
  let : MonoidalCategory (BraidedTruncation (ribbon X o).Y) := m
  let : BraidedCategory (BraidedTruncation (ribbon X o).Y) := b
  obtain ⟨θ, hθ⟩ := exists_twist o
  exact ⟨m, b, θ, ⟨⟨B, hθ⟩⟩⟩

/-- **A morphism that takes the path at the end `0` to that at the end `1` is read as the loop
of the turn**, so every twist with comparisons is. -/
theorem exists_loopReading_map_of_endHom_comp
    (a : ((ribbon X o).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌)
    {φ : (ribbon X o).objectClass a ⟶ (ribbon X o).objectClass a}
    (e : (ribbon X o).endHom a 0 ≫ φ = (ribbon X o).endHom a 1) :
    ∃ r : (loopReading X o).obj ((ribbon X o).objectClass a) = ⟨readSquare o (squareMap o a)⟩,
      (loopReading X o).map φ = eqToHom r ≫ turnLoop o 1 (squareMap o a) ≫ eqToHom r.symm := by
  obtain ⟨p, r, h₀⟩ := exists_loopReading_map_endHom o a 0
  obtain ⟨p', r', h₁⟩ := exists_loopReading_map_endHom o a 1
  let R := loopReading X o
  have e' := congrArg R.map e
  rw [R.map_comp, h₀, h₁, turnLoop_zero] at e'
  simp only [Category.id_comp, eqToHom_trans] at e'
  refine ⟨r, ?_⟩
  rw [← cancel_epi (eqToHom (p.trans r.symm)), e']
  simp

/-- If a loop of the turn, run twice, is not trivial, the inverse twist is not induced. -/
theorem isEmpty_truncationComparisons_symm [MonoidalCategory (BraidedTruncation (ribbon X o).Y)]
    [BraidedCategory (BraidedTruncation (ribbon X o).Y)]
    {θ : 𝟭 (BraidedTruncation (ribbon X o).Y) ≅ 𝟭 (BraidedTruncation (ribbon X o).Y)}
    (C : (ribbon X o).FullTurnTwistComparisons θ)
    (a : ((ribbon X o).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌)
    (h : turnLoop o 1 (squareMap o a) ≫ turnLoop o 1 (squareMap o a) ≠ 𝟙 _) :
    IsEmpty ((ribbon X o).FullTurnTwistComparisons θ.symm) := by
  refine ⟨fun C' => h ?_⟩
  obtain ⟨r, h₁⟩ := exists_loopReading_map_of_endHom_comp o a (C.twist_eq a)
  obtain ⟨r', h₂⟩ := exists_loopReading_map_of_endHom_comp o a (C'.twist_eq a)
  let R := loopReading X o
  have e : R.map (θ.hom.app ((ribbon X o).objectClass a)) ≫
      R.map (θ.inv.app ((ribbon X o).objectClass a)) = 𝟙 _ := by
    rw [← R.map_comp, Iso.hom_inv_id_app, R.map_id]
  have e' := (congrArg₂ (fun u w => u ≫ w) h₁ h₂).symm.trans e
  clear e
  rename' e' => e
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at e
  rw [← cancel_epi (eqToHom r), ← cancel_mono (eqToHom r.symm)]
  simpa using e

end HigherFusion.MapsExample

end
