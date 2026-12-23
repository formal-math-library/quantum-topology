import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.LanglandsSpectral.SL.ExtendablePushforward
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TensorHomology
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanKernel

/-!
# The kernel over the Ran space extends along enlargements

Pushforward of the unit along an affine left fibration over `P` extends along enlargements when
its base change along the larger end maps back to it over the smaller end, trivially on trivial
enlargements.  For the isomorphisms near finite subsets of two points of `Maps(X_dR, W)` that
map is restriction, so their algebra of functions extends (Gaitsgory, *Outline of the proof of
the geometric Langlands conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.isExtendableSheaf_pushforward`: the formal statement.
* `LanglandsSpectral.isExtendableSheaf_ranPaths`: the kernel.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
open Functor.OplaxMonoidal
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

open LanglandsSpectral.RankOne (exists_baseChangeSquare)

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushforward of the unit along an affine map with restrictions to smaller ends extends.** -/
theorem isExtendableSheaf_pushforward {P S : Prestack k} {p : P ⟶ S} (E : DiagonalEnlargements p)
    {Z ZM : Prestack k} (r : Z ⟶ P) (hr : leftFibrations (Hom.points r))
    (ha : IsAffineMorphism (Hom.points r)) {t χ : ZM ⟶ Z} {rM : ZM ⟶ E.enlarged}
    (sq : IsPullback (Hom.points t) (Hom.points rM) (Hom.points r) (Hom.points E.tgt))
    (hχ : χ ≫ r = rM ≫ E.src) {s : Z ⟶ ZM} (hs : s ≫ rM = r ≫ E.trivial) (hst : s ≫ t = 𝟙 Z)
    (hsχ : s ≫ χ = 𝟙 Z) {R : sheafColours Z ⥤ sheafColours P} (adj : colourPullback r ⊣ R) :
    IsExtendableSheaf E (R.obj (𝟙_ _)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base P
  have w : t ≫ r = rM ≫ E.tgt := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have hrM : leftFibrations (Hom.points rM) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hr
  have haM : IsAffineMorphism (Hom.points rM) :=
    ha.of_isPullback_over hr P.property
      (by rw [Hom.points_proj E.tgt]; exact E.enlarged.property) sq
  obtain ⟨RM, adjM, -⟩ := exists_affineProjection hm rM hrM haM
  obtain ⟨eT, -, hT, hbc⟩ := exists_baseChangeSquare hm r hr ha E.tgt w sq
  obtain ⟨a, _, ha'⟩ := exists_colourPullback_id E.trivial_src
  obtain ⟨b, _, hb⟩ := exists_colourPullback_id E.trivial_tgt
  obtain ⟨eS, _, hS⟩ := exists_colourPullback_square hχ.symm
  obtain ⟨eτ, _, hτ⟩ := exists_colourPullback_square hs.symm
  obtain ⟨aχ, _, hχ'⟩ := exists_colourPullback_id hsχ
  obtain ⟨at', _, ht⟩ := exists_colourPullback_id hst
  refine (isExtendable_iff E ha' hb _).1 (isExtendable_rightAdjoint (a := a) (b := b) adj
    (rM := colourPullback rM) (t := colourPullback t) adjM eS eT eτ aχ at' (fun A => ⟨_, ha' A⟩)
    (fun A => ⟨_, hb A⟩) (fun A => ⟨_, hS A⟩) hT (fun A => ⟨_, hτ A⟩) (fun A => ⟨_, hχ' A⟩)
    (fun A => ⟨_, ht A⟩) (hbc adj adjM _) (η (colourPullback χ) ≫ ε (colourPullback t)) ?_)
  have h₁ := NatTrans.IsMonoidal.unit (τ := aχ.hom)
  have h₂ := NatTrans.IsMonoidal.unit (τ := at'.hom)
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Category.assoc] at h₁ h₂
  rw [← cancel_epi (ε (colourPullback s) ≫ (colourPullback s).map (ε (colourPullback χ)))]
  simp only [Category.assoc]
  rw [h₁, ← (colourPullback s).map_comp_assoc]
  simpa only [Functor.Monoidal.ε_η_assoc] using h₂

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The kernel over the Ran space extends along enlargements**: the functions on the paths of
restrictions of two points of `Maps(X_dR, W)` to finite subsets. -/
theorem isExtendableSheaf_ranPaths (hr : leftFibrations (Hom.points (ranPathsEnds X W)))
    (ha : IsAffineMorphism (Hom.points (ranPathsEnds X W)))
    {R : sheafColours (ranPaths X W) ⥤ sheafColours (Prestack.prod
      (Prestack.prod (LanglandsStatement.localSystems X W) (LanglandsStatement.localSystems X W))
      (ranSpace X))}
    (adj : colourPullback (ranPathsEnds X W) ⊣ R) :
    IsExtendableSheaf
      (ranEnlargements (Prestack.prod (LanglandsStatement.localSystems X W)
        (LanglandsStatement.localSystems X W)) X)
      (R.obj (𝟙_ _)) :=
  let P := algebraPoints X
  isExtendableSheaf_pushforward _ _ hr ha
    (isPullback_ranPathsAlong X W (subsetTgt P))
    (ranPathsRestrict_ends X W (subsetSrc P) (subsetTgt P) fun _ n => n.2)
    (ranPathsSection_ends X W (subsetTgt P) (subsetTrivial P) rfl)
    (ranPathsSection_base X W (subsetTgt P) (subsetTrivial P) rfl)
    (ranPathsSection_restrict X W (subsetSrc P) (subsetTgt P) (fun _ n => n.2) (subsetTrivial P)
      rfl rfl) adj

end LanglandsSpectral

end
