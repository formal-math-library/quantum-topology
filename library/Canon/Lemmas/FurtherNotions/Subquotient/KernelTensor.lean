/-
The sheaves of caps, cups and crossings as tensor products.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.LocusPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingBases
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientPullback
import Canon.Lemmas.FurtherNotions.Subquotient.LocusTensor

/-!
# The sheaves of caps, cups and crossings as tensor products

The sheaf of a cap is the derived tensor product of the pullback of the line bundle with the
structure sheaf of the correspondence of the cap, and the same holds for the sheaves of cups and the
twisted sheaves of crossings.

## Main results

* `FurtherNotions.SplitSubquotient.nonempty_capSheaf_iso`, `nonempty_cupSheaf_iso`
* `FurtherNotions.SplitSubquotient.nonempty_twistedCrossingSheaf_iso`
-/

open CategoryTheory

noncomputable section

namespace FurtherNotions.SplitSubquotient

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram Subquotient CautisKamnitzer

open CautisKamnitzer.Chain (InCapCorrespondence InCrossingLocus CapRel CrossRel)

section Pullback

variable {P Q R ι κ : Type} [Preorder P] [Preorder Q] [Preorder R] [Fintype ι] [Fintype κ]
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R}
  (f : Map X Y) [f.HasFreeFunctions] (g : Map X Z) [g.HasFreeFunctions]
  {S : Y.Subquotient ι} (hS : ∀ U, ∃ v φ η, S.IsTrivialisedBy U v φ η)
  {T : Z.Subquotient κ} (hT : ∀ U, ∃ v φ η, T.IsTrivialisedBy U v φ η)
  {I : ∀ U, Ideal (X.ring U)} (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)
  (hc : ∀ U, HasComponents (I U)) {E : Y.Modules} {E' : Z.Modules} {O M : X.Modules}
  (hE : E = S.toModule) (hE' : E' = T.toModule)
  (hO : O = ((Subquotient.unit X).restrictTo I hI).toModule)

include hS

omit [f.HasFreeFunctions] in
theorem exists_isTrivialisedBy_pullbackSpan (U : P) :
    ∃ v φ η, (S.pullbackSpan f).IsTrivialisedBy U v φ η :=
  let ⟨_, _, η, h⟩ := hS (f.base U)
  ⟨_, _, η, h.pullback f⟩

/-- The derived pullback of a line bundle along a morphism with free functions. -/
theorem nonempty_pullbackSpan_iso :
    Nonempty ((derivedPullback f).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj S.toModule) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (S.pullbackSpan f).toModule) :=
  nonempty_derivedPullback_iso f S fun U =>
    let ⟨v, φ, η, h⟩ := hS (f.base U)
    ⟨v, φ, η, ⊥, h.isCyclicBy⟩

include hc hE hO

/-- **The pullback of a line bundle**, tensored with the structure sheaf of a closed subscheme. -/
theorem nonempty_pullback_restrictTo_iso
    (hM : M = ((S.pullbackSpan f).restrictTo I hI).toModule) :
    Nonempty (((derivedTensor X).obj
        ((derivedPullback f).obj ((DerivedCategory.singleFunctor Y.Modules 0).obj E))).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj O) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj M) := by
  subst hE
  obtain ⟨e⟩ := nonempty_pullbackSpan_iso f hS
  obtain ⟨e'⟩ := nonempty_derivedTensor_restrictTo_iso _
    (exists_isTrivialisedBy_pullbackSpan f hS) hI hc hO hM
  exact ⟨((derivedTensor X).mapIso e).app _ ≪≫ e'⟩

include hT hE'

/-- **The pullbacks of two line bundles**, tensored with the structure sheaf of a closed
subscheme. -/
theorem nonempty_pullback_tensor_restrictTo_iso
    (hM : M = (((S.pullbackSpan f).tensorSpan (T.pullbackSpan g)).restrictTo I hI).toModule) :
    Nonempty (((derivedTensor X).obj (((derivedTensor X).obj
        ((derivedPullback f).obj ((DerivedCategory.singleFunctor Y.Modules 0).obj E))).obj
          ((derivedPullback g).obj ((DerivedCategory.singleFunctor Z.Modules 0).obj E')))).obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj O) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj M) := by
  subst hE hE'
  have hS' := exists_isTrivialisedBy_pullbackSpan f hS
  have hT' := exists_isTrivialisedBy_pullbackSpan g hT
  obtain ⟨e⟩ := nonempty_pullbackSpan_iso f hS
  obtain ⟨e'⟩ := nonempty_pullbackSpan_iso g hT
  obtain ⟨t⟩ := nonempty_derivedTensor_tensorSpan_iso _ _ hS' fun U =>
    let ⟨v, φ, η, h⟩ := hT' U
    ⟨v, φ, η, ⊥, h.isCyclicBy⟩
  obtain ⟨r⟩ := nonempty_derivedTensor_restrictTo_iso _ (fun U =>
    let ⟨_, _, _, h⟩ := hS' U
    let ⟨_, _, _, h'⟩ := hT' U
    ⟨_, _, _, h.tensor h'⟩) hI hc hO hM
  exact ⟨((derivedTensor X).mapIso (((derivedTensor X).mapIso e).app _ ≪≫
    ((derivedTensor X).obj _).mapIso e' ≪≫ t)).app _ ≪≫ r⟩

end Pullback

variable {N n a b : ℕ} (hn : n ≤ N) (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The structure sheaf of the pairs of related chains. -/
abbrev locusSheaf (ha : a ≤ N) (hb : b ≤ N) (Rel : ChainRelation N a N b) :
    ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules :=
  (restrictToLocus d w ha hb Rel (Subquotient.unit _)).toModule

theorem exists_isTrivialisedBy_lineData (U : ChartSet (n + 2)) :
    ∃ v φ η, (lineData hN d w i.castSucc).IsTrivialisedBy U v φ η := by
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hN d w i (U, U)
  exact ⟨_, _, _, h.isTrivialisedBy_line⟩

theorem exists_isTrivialisedBy_dualLineData (U : ChartSet (n + 2)) :
    ∃ v φ η, (dualLineData hN d w i.succ).IsTrivialisedBy U v φ η := by
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hN d w i (U, U)
  exact ⟨_, _, _, h.isTrivialisedBy_dual⟩

/-- **The sheaf of a cap is `E'_i ⊗ 𝒪_X`.** -/
theorem nonempty_capSheaf_iso :
    Nonempty (((derivedTensor _).obj
        ((derivedPullback (Map.snd (chartDiagram hn d w) (chartDiagram hN d w))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (lineBundleSheaf hN d w i.castSucc)))).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (locusSheaf d w hn hN fun _ _ M L => InCapCorrespondence i M L)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN i)) :=
  nonempty_pullback_restrictTo_iso _ (exists_isTrivialisedBy_lineData hN d w i)
    (fun h x hx => res_mem_locusIdeal hn hN (fun _ _ M L => InCapCorrespondence i M L) h x hx)
    (fun _ _ hx => component_mem_locusIdeal d w
      (Rel := fun _ _ M L => InCapCorrespondence i M L) (fun _ _ _ _ f _ _ h => CapRel.map h hN f)
      (fun _ _ _ _ hu _ _ h => CapRel.scale hu h) hx) rfl rfl rfl

/-- **The sheaf of a cup is `E_{i+1}^∨ ⊗ 𝒪_X`.** -/
theorem nonempty_cupSheaf_iso :
    Nonempty (((derivedTensor _).obj
        ((derivedPullback (Map.fst (chartDiagram hN d w) (chartDiagram hn d w))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualLineBundleSheaf hN d w i.succ)))).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (locusSheaf d w hN hn fun _ _ L M => InCapCorrespondence i M L)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hN i)) :=
  nonempty_pullback_restrictTo_iso _ (exists_isTrivialisedBy_dualLineData hN d w i)
    (fun h x hx => res_mem_locusIdeal hN hn (fun _ _ L M => InCapCorrespondence i M L) h x hx)
    (fun _ _ hx => component_mem_locusIdeal d w
      (Rel := fun _ _ L M => InCapCorrespondence i M L) (fun _ _ _ _ f _ _ h => CapRel.map h hN f)
      (fun _ _ _ _ hu _ _ h => CapRel.scale hu h) hx) rfl rfl rfl

/-- **The twisted sheaf of a crossing is `E_{i+1}^∨ ⊗ E'_i ⊗ 𝒪_Z`.** -/
theorem nonempty_twistedCrossingSheaf_iso :
    Nonempty (((derivedTensor _).obj (((derivedTensor _).obj
        ((derivedPullback (Map.fst (chartDiagram hN d w) (chartDiagram hN d w))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualLineBundleSheaf hN d w i.succ)))).obj
        ((derivedPullback (Map.snd (chartDiagram hN d w) (chartDiagram hN d w))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (lineBundleSheaf hN d w i.castSucc))))).obj
        ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf d w hN i)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (twistedCrossingSheaf d w hN i)) :=
  nonempty_pullback_tensor_restrictTo_iso _ _ (exists_isTrivialisedBy_dualLineData hN d w i)
    (exists_isTrivialisedBy_lineData hN d w i)
    (fun h x hx => res_mem_locusIdeal hN hN (fun _ _ L L' => InCrossingLocus i L L') h x hx)
    (fun _ _ hx => component_mem_locusIdeal d w
      (Rel := fun _ _ L L' => InCrossingLocus i L L') (fun _ _ _ _ f _ _ h => CrossRel.map h f)
      (fun _ _ _ _ hu _ _ h => CrossRel.scale hu h) hx) rfl rfl rfl rfl

end FurtherNotions.SplitSubquotient

end
