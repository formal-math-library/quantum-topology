import Canon.InfinityCat.TensorPairing.Proofs.Coherence
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.RelativeAdjoint.MateOverBase

/-!
# Restriction of functors recognised by adjunctions

Let `F ⊣ U` and `J ⊣ J'` be adjunctions and `act`, `P` functors such that `act` followed by `F` is
naturally equivalent to `J` followed by `P`, with invertible mate.  If restriction along `act` is an
equivalence between the functors with a property, then so is restriction along `P`, under the
hypotheses on colimits of the comparison of conservative functors.

See more: Lurie, *Higher algebra*, Corollary 4.7.3.16.

## Main definitions and results

* `FurtherNotions.functorsWith`: the functors with a property.
* `FurtherNotions.isEquivalence_restriction_of_mate`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

namespace FurtherNotions

/-- The functors from `X` to `E` with a property, as a full subcategory. -/
noncomputable abbrev functorsWith {X E : SSet.{u}} (P : (X ⟶ E) → Prop) :
    ((ihom X).obj E).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | P ((homVertexEquiv X E).symm x)}

/-- The functor of a restricted vertex. -/
theorem homVertexEquiv_symm_pre {X Y E : SSet.{u}} (F : X ⟶ Y) (x : ((ihom Y).obj E) _⦋0⦌) :
    (homVertexEquiv X E).symm (((MonoidalClosed.pre F).app E).app _ x) =
      F ≫ (homVertexEquiv Y E).symm x := by
  rw [Equiv.symm_apply_eq, ← HigherCat.pre_app_homVertexEquiv, Equiv.apply_symm_apply]

/-- Restriction of functors with a property. -/
theorem exists_restriction {X Y E : SSet.{u}} {P : (X ⟶ E) → Prop} {P' : (Y ⟶ E) → Prop}
    {C : ((ihom X).obj E).Subcomplex} {C' : ((ihom Y).obj E).Subcomplex} (hC : functorsWith P = C)
    (hC' : functorsWith P' = C') {F : X ⟶ Y} (hF : ∀ H, P' H → P (F ≫ H)) :
    ∃ R : (C' : SSet.{u}) ⟶ C, R ≫ C.ι = C'.ι ≫ (MonoidalClosed.pre F).app E := by
  subst hC hC'
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun x => ?_), Subcomplex.lift_ι _ _⟩
  have h := hF _ ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  rwa [← homVertexEquiv_symm_pre] at h

/-- Over the point every functor is a section. -/
theorem sectionsWith_point {X E : SSet.{u}} (P : (X ⟶ E) → Prop) :
    sectionsWith (stdSimplex.isTerminalObj₀.from E) (stdSimplex.isTerminalObj₀.from X) P =
      functorsWith P := by
  refine le_antisymm inf_le_right (le_inf (fun d x _ => ?_) le_rfl)
  exact range_le_fibre _ _ (𝟙 _) (MonoidalClosed.uncurry_injective
    (stdSimplex.isTerminalObj₀.hom_ext _ _)) d ⟨x, rfl⟩

/-- Two maps of subcomplexes that are restrictions of one map have the same properties. -/
theorem property_of_restriction {X Y : SSet.{u}} {A A' : X.Subcomplex} {B B' : Y.Subcomplex}
    {φ : X ⟶ Y} {R : (A : SSet.{u}) ⟶ B} {R' : (A' : SSet.{u}) ⟶ B'}
    (C : ∀ ⦃K L : SSet.{u}⦄, (K ⟶ L) → Prop) (hA : A = A') (hB : B = B') (hR : R ≫ B.ι = A.ι ≫ φ)
    (hR' : R' ≫ B'.ι = A'.ι ≫ φ) (h : C R) : C R' := by
  subst hA hB
  exact (cancel_mono B.ι).1 (hR.trans hR'.symm) ▸ h

/-- An adjunction is one over the point. -/
theorem isOver_point {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) :
    adj.IsOver (stdSimplex.isTerminalObj₀.from C.obj) (stdSimplex.isTerminalObj₀.from D.obj) := by
  obtain ⟨σ, hσ⟩ := adj.left_triangle
  obtain ⟨τ, hτ⟩ := adj.right_triangle
  exact ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _,
    ⟨σ, stdSimplex.isTerminalObj₀.hom_ext _ _, hσ⟩, τ, stdSimplex.isTerminalObj₀.hom_ext _ _, hτ⟩

variable {M₀ T₀ Z₀ L₀ : SSet.QCat.{u}} {F : M₀ ⟶ T₀} {U : T₀ ⟶ M₀}
  {adj : InfinityCat.Adjunction F U} {J : Z₀ ⟶ L₀} {J' : L₀ ⟶ Z₀}
  {adjJ : InfinityCat.Adjunction J J'} {act : Z₀.obj ⟶ M₀.obj} {P : L₀.obj ⟶ T₀.obj}
  {E : SSet.{u}} [Quasicategory E]
  {PM : (M₀.obj ⟶ E) → Prop} {PT : (T₀.obj ⟶ E) → Prop} {PZ : (Z₀.obj ⟶ E) → Prop}
  {PL : (L₀.obj ⟶ E) → Prop}
  {CM : ((ihom M₀.obj).obj E).Subcomplex} {CT : ((ihom T₀.obj).obj E).Subcomplex}
  {CZ : ((ihom Z₀.obj).obj E).Subcomplex} {CL : ((ihom L₀.obj).obj E).Subcomplex}

/-- **Restriction along a functor recognised by adjunctions.** -/
theorem isEquivalence_restriction_of_mate (hCM : functorsWith PM = CM) (hCT : functorsWith PT = CT)
    (hCZ : functorsWith PZ = CZ) (hCL : functorsWith PL = CL)
    (hF : ∀ H, PT H → PM (F.hom ≫ H)) (hU : ∀ H, PM H → PT (U.hom ≫ H))
    (hJ : ∀ H, PL H → PZ (J.hom ≫ H)) (hJ' : ∀ H, PZ H → PL (J'.hom ≫ H))
    (hA : ∀ H, PM H → PZ (act ≫ H)) (hP : ∀ H, PT H → PL (P ≫ H))
    {ν : Z₀.obj ⊗ Δ[1] ⟶ T₀.obj} (hν₀ : ι₀ ≫ ν = act ≫ F.hom) (hν₁ : ι₁ ≫ ν = J.hom ≫ P)
    (hν : IsInvertibleTransformation ν)
    (hmate : ∀ l : L₀.obj _⦋0⦌,
      IsIso (HomotopyCategory.homMk (component adj.unit adj.ι₀_unit adj.ι₁_unit
          (act.app _ (J'.hom.app _ l))).toTruncated ≫
        HomotopyCategory.homMk ((component ν hν₀ hν₁ (J'.hom.app _ l)).map U.hom).toTruncated ≫
        HomotopyCategory.homMk ((component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l).map
          (P ≫ U.hom)).toTruncated))
    {RA : (CM : SSet.{u}) ⟶ CZ} (hRA : RA ≫ CZ.ι = CM.ι ≫ (MonoidalClosed.pre act).app E)
    (ha : IsEquivalence RA)
    {RF : (CT : SSet.{u}) ⟶ CM} (hRF : RF ≫ CM.ι = CT.ι ≫ (MonoidalClosed.pre F.hom).app E)
    (hcons : IsConservative RF)
    {RJ : (CL : SSet.{u}) ⟶ CZ} (hRJ : RJ ≫ CZ.ι = CL.ι ≫ (MonoidalClosed.pre J.hom).app E)
    (hcons' : IsConservative RJ)
    {RP : (CT : SSet.{u}) ⟶ CL} (hRP : RP ≫ CL.ι = CT.ι ≫ (MonoidalClosed.pre P).app E)
    (hT : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) CT) (hTseq : HasColimitsOfShape natNerve.{u} CT)
    (hL : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) CL) (hLseq : HasColimitsOfShape natNerve.{u} CL)
    (hZseq : HasColimitsOfShape natNerve.{u} CZ)
    (hR : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) RP)
    (hRseq : PreservesColimitsOfShape natNerve.{u} RP)
    (hJseq : PreservesColimitsOfShape natNerve.{u} RJ) : IsEquivalence RP := by
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have := M₀.property
  have := T₀.property
  have := CatTransfer.innerFibration_from E
  have := CatTransfer.innerFibration_from M₀.obj
  have := CatTransfer.innerFibration_from T₀.obj
  have eM := (sectionsWith_point PM).trans hCM
  have eT := (sectionsWith_point PT).trans hCT
  have eZ := (sectionsWith_point PZ).trans hCZ
  have eL := (sectionsWith_point PL).trans hCL
  have hact : act ≫ stdSimplex.isTerminalObj₀.from M₀.obj = stdSimplex.isTerminalObj₀.from Z₀.obj :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPb : P ≫ stdSimplex.isTerminalObj₀.from T₀.obj = stdSimplex.isTerminalObj₀.from L₀.obj :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨θ, hθ, hθ₀, hθ₁, hθc, hfree⟩ := (isOver_point adj).exists_mate (isOver_point adjJ) hact
    hPb (stdSimplex.isTerminalObj₀.hom_ext _ _) hν₀ hν₁ hν
  have hθi : IsInvertibleTransformation θ :=
    (isInvertibleTransformation_iff θ hθ₀ hθ₁).2 fun l => by rw [hθc]; exact hmate l
  refine property_of_restriction (fun _ _ f => IsEquivalence f) eT eL
    (sectionsPrecomposition_ι hPb fun H _ => hP H) hRP ?_
  refine isEquivalence_sectionsPrecomposition_of_adjunctions (isOver_point adj) (isOver_point adjJ)
    hact hPb (fun H _ => hF H) (fun H _ => hU H) (fun H _ => hJ H) (fun H _ => hJ' H)
    (fun H _ => hA H) (fun H _ => hP H) hθ hθ₀ hθ₁ hθi hfree ?_ ?_ ?_ (eT ▸ hT) (eT ▸ hTseq)
    (eL ▸ hL) (eL ▸ hLseq) (eZ ▸ hZseq) ?_ ?_ ?_
  · exact property_of_restriction (fun _ _ f => IsEquivalence f) eM.symm eZ.symm hRA
      (sectionsPrecomposition_ι _ _) ha
  · exact property_of_restriction (fun _ _ f => IsConservative f) eT.symm eM.symm hRF
      (sectionsPrecomposition_ι _ _) hcons
  · exact property_of_restriction (fun _ _ f => IsConservative f) eL.symm eZ.symm hRJ
      (sectionsPrecomposition_ι _ _) hcons'
  · exact property_of_restriction (fun _ _ f => PreservesColimitsOfShape _ f) eT.symm eL.symm hRP
      (sectionsPrecomposition_ι _ _) hR
  · exact property_of_restriction (fun _ _ f => PreservesColimitsOfShape _ f) eT.symm eL.symm hRP
      (sectionsPrecomposition_ι _ _) hRseq
  · exact property_of_restriction (fun _ _ f => PreservesColimitsOfShape _ f) eL.symm eZ.symm hRJ
      (sectionsPrecomposition_ι _ _) hJseq

end FurtherNotions
