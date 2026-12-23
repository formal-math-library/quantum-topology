import Canon.Lemmas.DerivedGeometry.Postnikov.SplitShape
import Canon.Lemmas.InfinityCat.LocalOver
import Canon.Lemmas.InfinityCat.ObjectPieces
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Families

/-!
# Families of maps of algebras

A functor from `L` to arrows of dg algebras gives a family over the cylinder of `L`. Its points
over the whole restrict to those over the ends; we study when restriction to the end is injective
on components or has connected fibres.

## Main definitions and results

* `LanglandsSpectral.EdgeInjective`, `LanglandsSpectral.EdgeConnected`: the two properties.
* `LanglandsSpectral.isWeakEquivalence_precomp_shapeVertex_of_hom`: restriction to the end of a
  map bijective on homology.
* `LanglandsSpectral.edgeConnected_of_chain`: connected fibres from a section up to equivalence.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat DerivedGeometry HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {J J' : Type} [SmallCategory J]
  [SmallCategory J'] {L : Type (u + 1)} [Category.{u + 1} L]
  {W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The vertex of an object of a shape. -/
abbrev shapeVertex (j : J) : (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} J) :=
  SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj j))

instance mono_shapeVertex (j : J) : Mono (shapeVertex.{u} j) :=
  SSet.stdSimplex.isTerminalObj₀.mono_from _

instance mono_shapeVertex_whiskerRight (j : J) (X : SSet.{u + 1}) :
    Mono (shapeVertex.{u} j ▷ X) :=
  mono_whiskerRight' _

/-- A map of shapes carries vertices to vertices. -/
theorem shapeVertex_smallMap (G : J' ⥤ J) (j : J') :
    shapeVertex.{u} j ≫ smallMap.{u + 1} G = shapeVertex (G.obj j) := by
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (smallMap_mk₀ G j))

/-- Restriction of points along the end of a family of maps is injective on components. -/
def EdgeInjective (W : Over (animatedAlgebras k : SSet.{u + 1}))
    (F : L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1) : Prop :=
  InjectiveAlong W (shapeVertex (1 : Fin 2) ▷ nerve L) (resolvedFamily F)

/-- Restriction of points along the end of a family of maps has connected fibres. -/
def EdgeConnected (W : Over (animatedAlgebras k : SSet.{u + 1}))
    (F : L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1) : Prop :=
  ConnectedAlong W (shapeVertex (1 : Fin 2) ▷ nerve L) (resolvedFamily F)

/-- The family of an edge of a family of diagrams. -/
abbrev edgeOf (F : L ⥤ (J ⥤ CommDGAlgCat.{u} k)) {i j : J} (e : i ⟶ j) :
    L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1 :=
  F ⋙ (Functor.whiskeringLeft _ _ _).obj (ComposableArrows.mk₁ e)

variable (hW : leftFibrations W.hom)

include hW

omit [Algebra ℚ k] in
/-- Restriction to a least object is a weak equivalence. -/
theorem isWeakEquivalence_precomp_shapeVertex [Quiver.IsThin J] {z : J}
    (hz : ∀ j, Nonempty (z ⟶ j)) {Φ : nerve (AsSmall.{u + 1} J) ⊗ nerve L ⟶ animatedAlgebras k}
    {Ψ : (Δ[0] : SSet.{u + 1}) ⊗ nerve L ⟶ animatedAlgebras k}
    (h : (shapeVertex z ▷ nerve L) ≫ Φ = Ψ) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (shapeVertex z ▷ nerve L) h W.hom) :=
  isWeakEquivalence_precomp_whiskerRight hW (shapeVertex z) Φ h fun _ =>
    SSet.isLocalAlong_of_leftAnodyne _ (leftAnodyne_const_mk₀ hz) hW

omit [Algebra ℚ k] in
/-- Restriction along a map of shapes that matches least objects is a weak equivalence. -/
theorem isWeakEquivalence_precomp_smallMap [Quiver.IsThin J] [Quiver.IsThin J'] (G : J' ⥤ J)
    {z : J'} (hz : ∀ j, Nonempty (z ⟶ j)) (hGz : ∀ j, Nonempty (G.obj z ⟶ j))
    (Φ : nerve (AsSmall.{u + 1} J) ⊗ nerve L ⟶ animatedAlgebras k)
    {Ψ : nerve (AsSmall.{u + 1} J') ⊗ nerve L ⟶ animatedAlgebras k}
    (h : (smallMap.{u + 1} G ▷ nerve L) ≫ Φ = Ψ) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (smallMap.{u + 1} G ▷ nerve L) h W.hom) :=
  isWeakEquivalence_precomp_whiskerRight_of_vertex hW _ Φ h (smallMap_mk₀ G z)
    (leftAnodyne_const_mk₀ hGz) (leftAnodyne_const_mk₀ hz)

/-- Restriction to the end of a map bijective on homology out of a least object is a weak
equivalence. -/
theorem isWeakEquivalence_precomp_shapeVertex_of_hom [Quiver.IsThin J]
    (F : L ⥤ (J ⥤ CommDGAlgCat.{u} k)) {z j : J} (hz : ∀ j, Nonempty (z ⟶ j)) (e : z ⟶ j)
    (hdeg : ∀ l i, ∀ n < 0, ((F.obj l).obj i).obj.deg n = ⊥)
    (he : ∀ l, IsHomologyBijective ((F.obj l).map e))
    {Ψ : (Δ[0] : SSet.{u + 1}) ⊗ nerve L ⟶ animatedAlgebras k}
    (h : (shapeVertex j ▷ nerve L) ≫ resolvedFamily F = Ψ) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (shapeVertex j ▷ nerve L) h W.hom) := by
  have := animatedAlgebras.quasicategory k
  refine isWeakEquivalence_precomp_whiskerRight hW (shapeVertex j) _ h fun x => ?_
  obtain ⟨l, rfl⟩ := ComposableArrows.mk₀_surjective x
  refine (LeftLocalization.isLocalAlong_homMk_iff_of_eq _ (resolvedFamily_at F l) W).2 ?_
  let v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌ := ComposableArrows.mk₀ (AsSmall.up.obj j)
  have := hW.kanComplex_mapOver (shapeVertex j ≫ resolvedDiagram (F.obj l))
  have := hW.kanComplex_mapOver (resolvedDiagram (F.obj l))
  have := kanComplex_fibre_of_leftFibration hW ((resolvedDiagram (F.obj l)).app _ v)
  have h₁ := mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hW
    (hv := (rfl : (resolvedDiagram (F.obj l)).app _ v = _))
    (nerve.edgeMk ((AsSmall.up : J ⥤ AsSmall.{u + 1} J).map e)) (leftAnodyne_const_mk₀ hz)
    (isInvertibleEdge_map_resolvedDiagram (F.obj l) e (hdeg l z) (hdeg l j) (he l))
  refine (SSet.isLocalAlong_iff_isEquivalence_precomp _ _).2
    (@SSet.isEquivalence_iff_isWeakEquivalence _ _ (hW.kanComplex_mapOver _)
      (hW.kanComplex_mapOver _) _ |>.2 ?_)
  have h₂ : HigherCat.IsWeakEquivalence (mapOver.precomp (shapeVertex j) (mapOver.const_comp_eq
      (rfl : (resolvedDiagram (F.obj l)).app _ v = _)) W.hom) :=
    (HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso _) h₁ : _)
  have key : ∀ {X : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k} [SSet.KanComplex (mapOver X W.hom)]
      (hX : shapeVertex j ≫ resolvedDiagram (F.obj l) = X),
      HigherCat.IsWeakEquivalence (mapOver.precomp (shapeVertex j) hX W.hom) →
      HigherCat.IsWeakEquivalence (mapOver.precomp (shapeVertex j)
        (rfl : shapeVertex j ≫ resolvedDiagram (F.obj l) = _) W.hom) := by
    intro X _ hX hw
    subst hX
    exact hw
  exact @key _ (hW.kanComplex_mapOver _) _ h₂

/-- Connected fibres give injectivity on components. -/
theorem EdgeConnected.injective {F : L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1}
    (h : EdgeConnected W F) : EdgeInjective W F :=
  ConnectedAlong.injective hW h

/-- **Connected fibres from a section up to equivalence**: when the composite of a family of two
maps is bijective on homology and the second edge is injective on components, the second edge has
connected fibres. -/
theorem edgeConnected_of_chain (F : L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 2)
    (hdeg : ∀ l i, ∀ n < 0, ((F.obj l).obj i).obj.deg n = ⊥)
    (hbij : ∀ l, IsHomologyBijective ((F.obj l).map (homOfLE (Fin.zero_le (2 : Fin 3)))))
    (h : EdgeInjective W (edgeOf F (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))) :
    EdgeConnected W (edgeOf F (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := by
  let G : Fin 2 ⥤ Fin 3 := ComposableArrows.mk₁ (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  let Φ := resolvedFamily F
  let Φ' := resolvedFamily (edgeOf F (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
  have hΦ : (smallMap.{u + 1} G ▷ nerve L) ≫ Φ = Φ' := whiskerRight_resolvedFamily G F
  have hv : (shapeVertex (1 : Fin 2) ▷ nerve L) ≫ (smallMap.{u + 1} G ▷ nerve L) =
      shapeVertex (2 : Fin 3) ▷ nerve L := by
    rw [← comp_whiskerRight, shapeVertex_smallMap]
    rfl
  have h2 : (shapeVertex (2 : Fin 3) ▷ nerve L) ≫ Φ = (shapeVertex (1 : Fin 2) ▷ nerve L) ≫ Φ' := by
    rw [← hΦ, ← Category.assoc, hv]
  have := hW.kanComplex_mapOver Φ
  have := hW.kanComplex_mapOver Φ'
  have := hW.kanComplex_mapOver ((shapeVertex (1 : Fin 2) ▷ nerve L) ≫ Φ')
  have := hW.fibration_precomp (shapeVertex (1 : Fin 2) ▷ nerve L)
    (rfl : (shapeVertex (1 : Fin 2) ▷ nerve L) ≫ Φ' = _)
  let f := mapOver.precomp (smallMap.{u + 1} G ▷ nerve L) hΦ W.hom
  let p := mapOver.precomp (shapeVertex (1 : Fin 2) ▷ nerve L)
    (rfl : (shapeVertex (1 : Fin 2) ▷ nerve L) ≫ Φ' = _) W.hom
  have hfp : f ≫ p = mapOver.precomp (shapeVertex (2 : Fin 3) ▷ nerve L) h2 W.hom := by
    rw [SSet.ArrowRetraction.precomp_comp]
    simp only [hv]
  have : Fibration (f ≫ p) := hfp ▸ hW.fibration_precomp _ h2
  have hw : HigherCat.IsWeakEquivalence (f ≫ p) := hfp ▸
    isWeakEquivalence_precomp_shapeVertex_of_hom hW F (z := (0 : Fin 3))
      (fun j => ⟨homOfLE (Fin.zero_le j)⟩) (homOfLE (Fin.zero_le (2 : Fin 3))) hdeg hbij h2
  exact fun b => subsingleton_π₀_fibre_of_section f hw h b

/-- **Injectivity composes**: in a family of two maps, injectivity at both gives injectivity at
their composite. -/
theorem edgeInjective_trans (F : L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 2)
    (h₀₁ : EdgeInjective W (edgeOf F (homOfLE (show (0 : Fin 3) ≤ 1 by decide))))
    (h₁₂ : EdgeInjective W (edgeOf F (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))) :
    EdgeInjective W (edgeOf F (homOfLE (Fin.zero_le (2 : Fin 3)))) := by
  let e₀ := homOfLE (show (0 : Fin 3) ≤ 1 by decide)
  let e₂ := homOfLE (show (1 : Fin 3) ≤ 2 by decide)
  let e := homOfLE (Fin.zero_le (2 : Fin 3))
  let G₀ : Fin 2 ⥤ Fin 3 := ComposableArrows.mk₁ e₀
  let G₂ : Fin 2 ⥤ Fin 3 := ComposableArrows.mk₁ e₂
  let G : Fin 2 ⥤ Fin 3 := ComposableArrows.mk₁ e
  let Φ := resolvedFamily F
  let c : (Δ[0] : SSet.{u + 1}) ⊗ nerve L ⟶ nerve (AsSmall.{u + 1} (Fin 2)) ⊗ nerve L :=
    shapeVertex (1 : Fin 2) ▷ nerve L
  have hΦ : ∀ H : Fin 2 ⥤ Fin 3, (smallMap.{u + 1} H ▷ nerve L) ≫ Φ =
      resolvedFamily (F ⋙ (Functor.whiskeringLeft _ _ _).obj H) := fun H =>
    whiskerRight_resolvedFamily H F
  have hc : ∀ H : Fin 2 ⥤ Fin 3, c ≫ (smallMap.{u + 1} H ▷ nerve L) =
      shapeVertex (H.obj 1) ▷ nerve L := fun H => by
    rw [← comp_whiskerRight, shapeVertex_smallMap]
  have hw : ∀ (H : Fin 2 ⥤ Fin 3), H.obj 0 = 0 → HigherCat.IsWeakEquivalence (mapOver.precomp
      (smallMap.{u + 1} H ▷ nerve L) (rfl : (smallMap.{u + 1} H ▷ nerve L) ≫ Φ = _) W.hom) :=
    fun H h => isWeakEquivalence_precomp_smallMap hW H (z := 0)
      (fun j => ⟨homOfLE (Fin.zero_le j)⟩) (fun j => ⟨homOfLE (h ▸ Fin.zero_le j)⟩) Φ rfl
  have h₀ : InjectiveAlong W (c ≫ (smallMap.{u + 1} G₀ ▷ nerve L)) Φ :=
    (injectiveAlong_of_isWeakEquivalence (hw G₀ rfl)).comp (by rw [hΦ]; exact h₀₁)
  have hmid : InjectiveAlong W (smallMap.{u + 1} G₂ ▷ nerve L) Φ := by
    refine InjectiveAlong.of_comp (j := shapeVertex (0 : Fin 2) ▷ nerve L) ?_
    have e₁ : (shapeVertex (0 : Fin 2) ▷ nerve L) ≫ (smallMap.{u + 1} G₂ ▷ nerve L) =
        c ≫ (smallMap.{u + 1} G₀ ▷ nerve L) := by
      rw [hc, ← comp_whiskerRight, shapeVertex_smallMap]
      rfl
    rw [e₁]
    exact h₀
  have hend : InjectiveAlong W (c ≫ (smallMap.{u + 1} G₂ ▷ nerve L)) Φ :=
    hmid.comp (by rw [hΦ]; exact h₁₂)
  have e₂' : c ≫ (smallMap.{u + 1} G₂ ▷ nerve L) = c ≫ (smallMap.{u + 1} G ▷ nerve L) := by
    rw [hc, hc]
    rfl
  rw [e₂'] at hend
  have := hend.of_comp_surjective (hw G rfl).bijective_mapπ₀.2
  rw [hΦ] at this
  exact this

/-- **Reindexing along a functor for which `W` is local** preserves and reflects injectivity at
the end. -/
theorem edgeInjective_iff_of_isLocalOver {L' : Type (u + 1)} [Category.{u + 1} L'] (H : L' ⥤ L)
    (hH : ∀ {Y : SSet.{u + 1}} (G : nerve L ⊗ Y ⟶ animatedAlgebras k),
      SSet.IsLocalOver W (nerveMap H ▷ Y) G)
    (F : L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1) :
    EdgeInjective W F ↔ EdgeInjective W (H ⋙ F) := by
  have key : ∀ (Y : SSet.{u + 1}) (Φ : Y ⊗ nerve L ⟶ animatedAlgebras k)
      {Ψ : Y ⊗ nerve L' ⟶ animatedAlgebras k} (h : (Y ◁ nerveMap H) ≫ Φ = Ψ),
      HigherCat.IsWeakEquivalence (mapOver.precomp (Y ◁ nerveMap H) h W.hom) := by
    intro Y Φ Ψ h
    subst h
    let b : nerve L ⊗ Y ≅ Y ⊗ nerve L := β_ _ _
    let b' : nerve L' ⊗ Y ≅ Y ⊗ nerve L' := β_ _ _
    have hb : b'.hom ≫ (Y ◁ nerveMap H) = (nerveMap H ▷ Y) ≫ b.hom :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [b, b']) (by simp [b, b'])
    have := hW.kanComplex_mapOver Φ
    have := hW.kanComplex_mapOver ((Y ◁ nerveMap H) ≫ Φ)
    have := hW.kanComplex_mapOver (b.hom ≫ Φ)
    have := hW.kanComplex_mapOver ((nerveMap H ▷ Y) ≫ b.hom ≫ Φ)
    have hg : HigherCat.IsWeakEquivalence (mapOver.precomp (nerveMap H ▷ Y)
        (rfl : (nerveMap H ▷ Y) ≫ b.hom ≫ Φ = _) W.hom) :=
      (SSet.isEquivalence_iff_isWeakEquivalence _).1
        ((SSet.isLocalAlong_iff_isEquivalence_precomp _ _).1 (hH (b.hom ≫ Φ)))
    refine HigherCat.IsWeakEquivalence.of_comp_right (mapOver.isWeakEquivalence_precomp_iso b'
      (show b'.hom ≫ (Y ◁ nerveMap H) ≫ Φ = (nerveMap H ▷ Y) ≫ b.hom ≫ Φ by
        rw [← Category.assoc, hb, Category.assoc]) W.hom) ?_
    rw [SSet.ArrowRetraction.precomp_comp]
    simp only [hb]
    have hcomp := (mapOver.isWeakEquivalence_precomp_iso b
      (rfl : b.hom ≫ Φ = _) W.hom).comp hg
    rw [SSet.ArrowRetraction.precomp_comp] at hcomp
    exact hcomp
  exact injectiveAlong_iff_of_commSq (g := nerve (AsSmall.{u + 1} (Fin 2)) ◁ nerveMap H)
    (g' := (Δ[0] : SSet.{u + 1}) ◁ nerveMap H) (whisker_exchange _ _).symm
    (whiskerLeft_resolvedFamily H F) (key _ _ _) (key _ _ rfl)

end LanglandsSpectral

end
