import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Creation
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutArrows
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutCommas
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.LanglandsSpectral.SL.GraphTriples
import Canon.Lemmas.LanglandsSpectral.SL.PushforwardValues

/-!
# The values of the pushforward along a graph

Let `n : N ⟶ Q` lie over a base with pushouts, by left fibrations, and let `a` be a vertex of
`N`.  The map from the arrows out of `a` to `Q` has a left adjoint, whose unit gives initial
triples out of every `(a, q)` over the graph of `n`.  So the pushforward along the graph is read
at `a` through a left adjoint, which keeps colimits: it takes a colimit cocone of `Q` to a colimit
as soon as its left fibration does so on the cocones of `N` lying over colimit cocones of the
base (Lurie, *Higher topos theory*, Proposition 4.4.4.5 and Lemma 4.3.2.13).

## Main results

* `LanglandsSpectral.leftAnodyne_valueTriple_of_unit`: units give initial triples.
* `LanglandsSpectral.isWeakEquivalence_start_graphPush`: the pushforward along a graph at a
  vertex keeps colimits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.ArrowRetraction SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {Q N Z A F : SSet.{u}}

/-- The arrows of a unit start at the points. -/
theorem toArrows_unit_source {z : Z ⟶ Q} {s : Q ⟶ Z} {u : Q ⊗ Δ[1] ⟶ Q}
    (hu : IsUnitTransformation s z u) : toArrows u ≫ source Q = 𝟙 Q := by
  rw [comp_source, toHomotopy_toArrows, hu.1]

/-- The arrows of a unit end at the values of the adjoint. -/
theorem toArrows_unit_target {z : Z ⟶ Q} {s : Q ⟶ Z} {u : Q ⊗ Δ[1] ⟶ Q}
    (hu : IsUnitTransformation s z u) : toArrows u ≫ target Q = s ≫ z := by
  rw [comp_target, toHomotopy_toArrows, hu.2.1]

/-- **A unit transformation gives initial triples.** -/
theorem leftAnodyne_valueTriple_of_unit [Quasicategory Q] [Quasicategory Z] {z : Z ⟶ Q}
    {s : Q ⟶ Z} {u : Q ⊗ Δ[1] ⟶ Q} (hu : IsUnitTransformation s z u) (b : Q _⦋0⦌) :
    leftAnodyne (valueTriple (toArrows_unit_source hu) (toArrows_unit_target hu)
      (SSet.const (X := (Δ[0] : SSet.{u})) b) (SSet.const b) (Category.comp_id _)) := by
  obtain ⟨e, he, hue⟩ := hu.2.2 b
  have := isIso_underPairs z b
  have hi := ((isStronglyInitial_app_iff_of_isIso (underPairs z b) _).2
    (underObjects.isStronglyInitial_of_isUniversalArrow hue)).leftAnodyne
  suffices h : valueTriple (toArrows_unit_source hu) (toArrows_unit_target hu)
      (SSet.const (X := (Δ[0] : SSet.{u})) b) (SSet.const b) (Category.comp_id _) =
        SSet.yonedaEquiv.symm ((underPairs z b).app _ (underObjects.ofEdge e)) by
    rw [h]
    exact hi
  rw [← SSet.yonedaEquiv_symm_comp, underObjects.ofEdge, Equiv.symm_apply_apply]
  refine triples_ext ?_ ?_ ?_
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · have hA : underPairs z b ≫ tripleArrow (SSet.const b : Δ[0] ⟶ Q) z = pullback.fst _ _ :=
      (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
    rw [valueTriple, triplesLift_arrow]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hA).trans
      (pullback.lift_fst _ _ _))).symm
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp, toHomotopy_toArrows]
    change _ = toHomotopy (toArrows (snd (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge))
    rw [toHomotopy_toArrows, he, Equiv.symm_apply_apply, ← Category.assoc]
    refine congrArg (· ≫ u) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, Category.assoc, lift_fst, comp_const, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  · rw [valueTriple, triplesLift_end]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (underObjects.mk_base _ _ _ _))).symm
    exact const_comp _ _

section Vertex

variable (n : N ⟶ Q) (a : N _⦋0⦌) (b : Q _⦋0⦌)

/-- The end of an arrow out of `a`. -/
abbrev outEnd : (SSet.ArrowRetraction.outArrows (SSet.const a : Δ[0] ⟶ N)).left ⟶ N :=
  (SSet.ArrowRetraction.outArrows (SSet.const a : Δ[0] ⟶ N)).hom

/-- A triple over the ends of the arrows out of `a`, as a triple over the graph. -/
def outTriples : arrowTriples (SSet.const b : Δ[0] ⟶ Q) (outEnd a ≫ n) ⟶
    arrowTriples (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ N ⊗ Q) (graphMap n) :=
  triplesLift _ _ (triplePoint _ _)
    (pairArrows (tripleEnd _ _ ≫ pullback.snd (SSet.const a : Δ[0] ⟶ N) (source N))
      (tripleArrow _ _))
    (tripleEnd _ _ ≫ outEnd a)
    (by
      rw [pairArrows_source, comp_lift, ← triplePoint_comp]
      refine congrArg₂ lift ?_ rfl
      exact (comp_const _ _).trans ((Category.assoc _ _ _).trans ((congrArg (tripleEnd _ _ ≫ ·)
        pullback.condition.symm).trans (by rw [comp_const, comp_const]))).symm)
    (by
      rw [pairArrows_target, tripleArrow_comp, Category.assoc (tripleEnd _ _), comp_lift,
        Category.comp_id, Category.assoc]
      rfl)

/-- Triples over the ends of the arrows out of `a` are triples over the graph. -/
theorem isIso_outTriples : IsIso (outTriples n a b) := by
  let r : (Δ[0] : SSet.{u}) ⟶ N ⊗ Q := lift (SSet.const a) (SSet.const b)
  let G := tripleArrow r (graphMap n)
  have h₁ : (G ≫ (ihom Δ[1]).map (fst N Q)) ≫ source N = SSet.const a := by
    rw [comp_map_source, ← Category.assoc, ← triplePoint_comp, Category.assoc, lift_fst,
      comp_const]
  have h₂ : (G ≫ (ihom Δ[1]).map (fst N Q)) ≫ target N = tripleEnd r (graphMap n) := by
    rw [comp_map_target, ← Category.assoc, tripleArrow_comp, Category.assoc, lift_fst,
      Category.comp_id]
  let w : arrowTriples r (graphMap n) ⟶ (SSet.ArrowRetraction.outArrows
    (SSet.const a : Δ[0] ⟶ N)).left :=
    pullback.lift (stdSimplex.isTerminalObj₀.from _) (G ≫ (ihom Δ[1]).map (fst N Q))
      (by rw [comp_const, h₁])
  have hw : w ≫ outEnd a = tripleEnd r (graphMap n) :=
    (pullback.lift_snd_assoc _ _ _ _).trans h₂
  let j : arrowTriples r (graphMap n) ⟶ arrowTriples (SSet.const b : Δ[0] ⟶ Q) (outEnd a ≫ n) :=
    triplesLift _ _ (triplePoint _ _) (G ≫ (ihom Δ[1]).map (snd N Q)) w
      (((Category.assoc _ _ _).trans ((congrArg (triplePoint _ _ ≫ ·) (lift_snd _ _)))).symm.trans
        ((congrArg (· ≫ snd N Q) (triplePoint_comp r (graphMap n))).trans
          ((Category.assoc _ _ _).trans (comp_map_source _ _).symm)))
      (by
        rw [comp_map_target, ← Category.assoc G, tripleArrow_comp, Category.assoc, lift_snd,
          ← Category.assoc w, hw])
  refine ⟨j, triples_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_,
    triples_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_⟩
  · simp only [j, G, outTriples, Category.assoc, triplesLift_arrow, triplesLift_arrow_assoc,
      pairArrows_snd, Category.id_comp, r]
  · simp only [j, w, G, Category.assoc, triplesLift_end, Category.id_comp]
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [Category.assoc, pullback.lift_snd]
    exact (congrArg (· ≫ (ihom Δ[1]).map (fst N Q)) (triplesLift_arrow _ _ _ _ _ _ _)).trans
      (pairArrows_fst _ _) |> (Category.assoc _ _ _).symm.trans
  · simp only [j, outTriples, Category.assoc, triplesLift_arrow, comp_pairArrows,
      triplesLift_end_assoc, Category.id_comp]
    exact (congrArg₂ pairArrows (pullback.lift_snd _ _ _) rfl).trans (pairArrows_eta _)
  · simp only [j, outTriples, Category.assoc, triplesLift_end, triplesLift_end_assoc, hw,
      Category.id_comp]
    rfl

end Vertex

/-- **The pushforward along a graph keeps colimits at a vertex.**  It takes a colimit cocone of
`Q` to a colimit at `a` when `W` takes to colimits the cocones of `N` over colimit cocones of the
base. -/
theorem isWeakEquivalence_start_graphPush [Quasicategory Q] [Quasicategory A] {N₀ W : Over Q}
    [Quasicategory N₀.left] (hA : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) A)
    {π : Q ⟶ A} (hπ : leftFibrations π) {q₀ : Q _⦋0⦌} (hq₀ : IsStronglyInitial q₀)
    (hn : leftFibrations (N₀.hom ≫ π)) (hW : leftFibrations W.hom) {f₀ : F _⦋0⦌}
    (hf₀ : IsStronglyInitial f₀) (hF : HasColimitsOfShape F A)
    (hgood : ∀ (h : F ⊗ Δ[1] ⟶ N₀.left) (x : N₀.left _⦋0⦌),
      IsColimitCocone (h ≫ N₀.hom ≫ π) ((N₀.hom ≫ π).app _ x) →
        HigherCat.IsWeakEquivalence (pullback.fst
          (pullback.snd W.hom (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h ≫ N₀.hom)) ι₀))
    {h : F ⊗ Δ[1] ⟶ Q} {x : Q _⦋0⦌} (hh : IsColimitCocone h x) (a : N₀.left _⦋0⦌) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (graphPush N₀ W).hom
        (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h ≫ lift (SSet.const a) (𝟙 Q))) ι₀) := by
  let O := SSet.ArrowRetraction.outArrows (SSet.const a : (Δ[0] : SSet.{u}) ⟶ N₀.left)
  have hO : leftFibrations O.hom := MarkedPair.leftFibrations_outArrows a
  have := hO.innerFibration
  have : Quasicategory O.left := quasicategory_of_innerFibration O.hom
  have hOA : leftFibrations (O.hom ≫ N₀.hom ≫ π) :=
    MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _ hO hn
  have : Quasicategory (arrowPairs (SSet.const a : (Δ[0] : SSet.{u}) ⟶ N₀.left)) := this
  have := quasicategory_tensorObj N₀.left Q
  have hinit : IsStronglyInitial ((SSet.ArrowRetraction.constPair
    (SSet.const a : Δ[0] ⟶ N₀.left)).app _
      (stdSimplex.obj₀Equiv.symm 0)) := by
    refine isStronglyInitial_of_leftAnodyne ?_
    convert SSet.ArrowRetraction.leftAnodyne_constPair (SSet.const a : Δ[0] ⟶ N₀.left) using 1
    exact SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  have haff := DerivedGeometry.isAffineMorphism_of_hasPushouts hA hπ
    (f := O.hom ≫ N₀.hom) (by rwa [Category.assoc]) hq₀ hinit
  obtain ⟨s, hs⟩ := exists_isLeftAdjoint_of_underObjects
    (C := (⟨Q, inferInstance⟩ : SSet.QCat.{u})) (D := ⟨O.left, inferInstance⟩)
    (ObjectProperty.homMk (O.hom ≫ N₀.hom))
    (DerivedGeometry.isAffineMorphism_iff_forall_underObjects.1 haff)
  obtain ⟨adj⟩ := hs.nonempty_adjunction
  obtain ⟨u, hu⟩ := hs
  let g₁ : Q ⟶ (ihom Δ[1]).obj N₀.left :=
    s.hom ≫ pullback.snd (SSet.const a : Δ[0] ⟶ N₀.left) (source N₀.left)
  have hg₁ : g₁ ≫ source N₀.left = SSet.const a := by
    rw [Category.assoc, ← pullback.condition, comp_const, comp_const]
  have hg₀ : pairArrows g₁ (toArrows u) ≫ source (N₀.left ⊗ Q) = lift (SSet.const a) (𝟙 Q) := by
    rw [pairArrows_source, hg₁, toArrows_unit_source hu]
  have hg : pairArrows g₁ (toArrows u) ≫ target (N₀.left ⊗ Q) =
      (s.hom ≫ O.hom) ≫ graphMap N₀.hom := by
    rw [pairArrows_target, toArrows_unit_target hu, comp_lift, Category.comp_id]
    simp only [g₁, O, Category.assoc]
    rfl
  refine isWeakEquivalence_start_endsPushforward hg₀ hg
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom N₀.hom) hW) (fun b => ?_) h ?_
  · have hbr : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Q) ≫ lift (SSet.const a) (𝟙 Q) =
        lift (SSet.const a) (SSet.const b) := by
      rw [comp_lift, comp_const, Category.comp_id]
    have := isIso_outTriples N₀.hom a b
    have hl := (leftAnodyne.cancel_right_of_respectsIso _ (outTriples N₀.hom a b)).2
      (leftAnodyne_valueTriple_of_unit hu b)
    have key : ∀ {r : (Δ[0] : SSet.{u}) ⟶ N₀.left ⊗ Q} (hr : r = lift (SSet.const a) (SSet.const b))
        (e : SSet.const b ≫ lift (SSet.const a) (𝟙 Q) = r),
        leftAnodyne (valueTriple hg₀ hg (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Q) r e) := by
      rintro r rfl e
      convert hl using 1
      refine triples_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
      · refine (triplesLift_arrow _ _ _ _ _ _ _).trans (Eq.symm ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (triplesLift_arrow _ _ _ _ _ _ _)).trans ?_)
        rw [comp_pairArrows, comp_pairArrows]
        exact congrArg₂ pairArrows ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.snd _ _) (triplesLift_end _ _ _ _ _ _ _)).trans
            (Category.assoc _ _ _))) (triplesLift_arrow _ _ _ _ _ _ _)
      · refine (triplesLift_end _ _ _ _ _ _ _).trans (Eq.symm ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (triplesLift_end _ _ _ _ _ _ _)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ outEnd a) (triplesLift_end _ _ _ _ _ _ _)).trans (Category.assoc _ _ _))
    exact key hbr rfl
  · have hs' := preservesColimitsOfShape_of_leftFibration
      (isCoCartesianFibration_of_leftFibrations hOA)
      (fun e => CatTransfer.isCoCartesianEdge_of_leftFibrations hOA e) hf₀ hF _ _
      (adj.isColimitCocone_comp hh)
    refine (isWeakEquivalence_start_comp_iff (IsPullback.of_hasPullback W.hom N₀.hom) _).2 ?_
    simpa only [Category.assoc] using hgood (h ≫ s.hom ≫ O.hom) (O.hom.app _ (s.hom.app _ x))
      (by simpa only [Category.assoc, NatTrans.comp_app_apply] using hs')

end LanglandsSpectral

end
