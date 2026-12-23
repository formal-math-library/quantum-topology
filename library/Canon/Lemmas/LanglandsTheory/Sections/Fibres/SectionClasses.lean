import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# The class of an edge of the fibre over a tuple

An edge of the fibre of a family on correspondences over a tuple is a section over the parts of a
constant chain of one step.  Its class is the image of the zigzag of the values of the section
from the lower middle level, through the step, to the upper one.

See more: Lurie, *Higher topos theory*, Section 4.3.2.

## Main results

* `LanglandsTheory.Sections.δ_one_sectionSimplex`, `δ_zero_sectionSimplex`: the ends of the edge.
* `LanglandsTheory.Sections.toFibre_map_valueFunctor_comp`: the class.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk mapHomotopyCategory)
open InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ₀ : ComposableArrows O 0} {s : partPoints ω (constantChain σ₀ 1) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 1) s)

/-- The source of the edge of a section is the value at the lower middle level. -/
theorem δ_one_sectionSimplex :
    (tupleFibre ω β p σ₀).δ 1 (sectionSimplex hs) =
      (toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 0 0 0)) :=
  (map_sectionSimplex hs (SimplexCategory.δ (1 : Fin 2))
    (isCorrespondenceSection_partsMap ω β p σ₀ hs _
      fun _ _ h => congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom h)).trans
    ((sectionSimplex_congr _ _ (congrArg (fun g => partsMap ω σ₀ g ≫ s)
      (OrderHom.ext _ _ (funext (by decide))))).trans (toFibre_valueSimplex hs _).symm)

/-- The target of the edge of a section is the value at the upper middle level. -/
theorem δ_zero_sectionSimplex :
    (tupleFibre ω β p σ₀).δ 0 (sectionSimplex hs) =
      (toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 1 1 1)) :=
  (map_sectionSimplex hs (SimplexCategory.δ (0 : Fin 2))
    (isCorrespondenceSection_partsMap ω β p σ₀ hs _
      fun _ _ h => congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom h)).trans
    ((sectionSimplex_congr _ _ (congrArg (fun g => partsMap ω σ₀ g ≫ s)
      (OrderHom.ext _ _ (funext (by decide))))).trans (toFibre_valueSimplex hs _).symm)

/-- The edge of a section between the values at the middle levels. -/
abbrev sectionEdge :
    Edge ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 0 0 0)))
      ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 1 1 1))) :=
  Edge.mk (sectionSimplex hs) (δ_one_sectionSimplex hs) (δ_zero_sectionSimplex hs)

/-- **The class of the edge of a section is the zigzag of its values.** -/
theorem toFibre_map_valueFunctor_comp [Quasicategory (tupleFibre ω β p σ₀)] :
    (mapHomotopyCategory ((truncation 2).map (toFibre ω β p σ₀))).map
        ((valueFunctor hs).map (homOfLE (show mkTriple (n := 1) 0 0 1 ≤ mkTriple 0 0 0 by decide))) ≫
      HomotopyCategory.homMk (sectionEdge hs).toTruncated =
    (mapHomotopyCategory ((truncation 2).map (toFibre ω β p σ₀))).map
        ((valueFunctor hs).map (homOfLE (show mkTriple (n := 1) 0 0 1 ≤ mkTriple 0 1 1 by decide))) ≫
      (mapHomotopyCategory ((truncation 2).map (toFibre ω β p σ₀))).map
        ((valueFunctor hs).map
          (homOfLE (show mkTriple (n := 1) 0 1 1 ≤ mkTriple 1 1 1 by decide))) := by
  let L := tupleFibre ω β p σ₀
  let v := fun (t t' : LevelTriple 1) (h : t ≤ t') => (valueEdge hs h).map (toFibre ω β p σ₀)
  have hl : ∀ g : LevelTriple 2 →o LevelTriple 1,
      (∀ t t' : LevelTriple 2, t.1.2.1 = t'.1.2.1 → (g t).1.2.1 = (g t').1.2.1) →
        IsCorrespondenceSection ω β p (constantChain σ₀ 2) (partsMap ω σ₀ g ≫ s) :=
    fun g => isCorrespondenceSection_partsMap ω β p σ₀ hs g
  have hface : ∀ (g : LevelTriple 2 →o LevelTriple 1) (θ : ⦋1⦌ ⟶ ⦋2⦌) (hg :
      ∀ t t' : LevelTriple 2, t.1.2.1 = t'.1.2.1 → (g t).1.2.1 = (g t').1.2.1),
      L.map θ.op (sectionSimplex (hl g hg)) =
        sectionSimplex (isCorrespondenceSection_partsMap ω β p σ₀ hs
          (g.comp (tripleMap θ.toOrderHom)) fun t t' h => hg _ _ (congrArg θ.toOrderHom h)) :=
    fun g θ hg => (map_sectionSimplex (hl g hg) θ (isCorrespondenceSection_partsMap ω β p σ₀
      (hl g hg) _ fun _ _ h => congrArg θ.toOrderHom h)).trans
      (sectionSimplex_congr _ _ (by rw [← Category.assoc, partsMap_comp]))
  have hvalue : ∀ (g : LevelTriple 2 →o LevelTriple 1) (θ : ⦋1⦌ ⟶ ⦋2⦌) hg
      (t t' : LevelTriple 1) (h : t ≤ t'), g.comp (tripleMap θ.toOrderHom) = levelTriples (pairHom h) →
      L.map θ.op (sectionSimplex (hl g hg)) = (v t t' h).edge := fun g θ hg t t' h e =>
    (hface g θ hg).trans ((sectionSimplex_congr _ _ (congrArg (fun g => partsMap ω σ₀ g ≫ s) e)).trans
      (toFibre_valueSimplex hs _).symm)
  let T₁ := sectionSimplex (hl shiftLow (by decide))
  let T₂ := sectionSimplex (hl shiftHigh (by decide))
  have h₀ : L.δ 0 T₁ = sectionSimplex hs := by
    refine (hface shiftLow (SimplexCategory.δ 0) (by decide)).trans
      (sectionSimplex_congr _ hs ?_)
    rw [show shiftLow.comp (tripleMap (SimplexCategory.δ (0 : Fin 3)).toOrderHom) =
      OrderHom.id from OrderHom.ext _ _ (funext (by decide)), partsMap_id]
    exact Category.id_comp s
  have h₂ : L.δ 2 T₁ =
      (v (mkTriple 0 0 1) (mkTriple 0 0 0) (by decide)).edge :=
    hvalue shiftLow (SimplexCategory.δ 2) (by decide) _ _ _ (OrderHom.ext _ _ (funext (by decide)))
  let h : Edge ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 0 0 1)))
      ((toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 1 1 1))) :=
    Edge.mk (L.δ 1 T₁)
      ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T₁).symm.trans
        ((congrArg (L.δ 1) h₂).trans (v _ _ _).src_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl T₁).trans
        ((congrArg (L.δ 0) h₀).trans (δ_zero_sectionSimplex hs)))
  have c₁ : Edge.CompStruct (v (mkTriple 0 0 1) (mkTriple 0 0 0) (by decide)) (sectionEdge hs) h :=
    Edge.CompStruct.mk T₁ h₂ h₀ rfl
  have c₂ : Edge.CompStruct (v (mkTriple 0 0 1) (mkTriple 0 1 1) (by decide))
      (v (mkTriple 0 1 1) (mkTriple 1 1 1) (by decide)) h :=
    Edge.CompStruct.mk T₂
      (hvalue shiftHigh (SimplexCategory.δ 2) (by decide) _ _ _
        (OrderHom.ext _ _ (funext (by decide))))
      (hvalue shiftHigh (SimplexCategory.δ 0) (by decide) _ _ _
        (OrderHom.ext _ _ (funext (by decide))))
      ((hface shiftHigh (SimplexCategory.δ 1) (by decide)).trans (Eq.trans
        (sectionSimplex_congr _ _ (congrArg (fun g => partsMap ω σ₀ g ≫ s)
          (OrderHom.ext _ _ (funext (by decide)))))
        (hface shiftLow (SimplexCategory.δ 1) (by decide)).symm))
  exact (HomotopyCategory.homMk_comp_homMk c₁.toTruncated).trans
    (HomotopyCategory.homMk_comp_homMk c₂.toTruncated).symm

end LanglandsTheory.Sections

end
