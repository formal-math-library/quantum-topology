import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine

/-!
# Initial commas from pushouts in the base

Let `C` be a quasicategory with pushouts and let `X ⟶ T` be a map over `C` between left fibrations
with strongly initial vertices.  The fibre product of `X` with the slice under any vertex of `T`
is then corepresented by a pushout, so the map is affine and all its commas have initial vertices,
read as an arrow out of the vertex with a point over its end.

## Main results

* `DerivedGeometry.isAffineMorphism_of_hasPushouts`: the map is affine.
* `DerivedGeometry.IsAffineMorphism.exists_arrow_leftAnodyne`: the initial arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {X T C : SSet.{u}}

/-- **Maps of corepresented left fibrations over a base with pushouts are affine.** -/
theorem isAffineMorphism_of_hasPushouts [Quasicategory C]
    (hC : InfinityCat.HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) C)
    {π : T ⟶ C} (hπ : leftFibrations π) {f : X ⟶ T} (hf : leftFibrations (f ≫ π))
    {t : T _⦋0⦌} (ht : IsStronglyInitial t) {x : X _⦋0⦌} (hx : IsStronglyInitial x) :
    IsAffineMorphism f := by
  have := hπ.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration π
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  have hl : leftFibrations (altSlice.forget (SSet.const y : Δ[0] ⟶ T)) :=
    altSlice.leftFibrations_forget _
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff hl hs]
  exact exists_isStronglyInitial_of_isPullback (hasColimitsOfShape_iff_altSlice.1 hC) hf hπ
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hl hπ) rfl rfl hl hx ht hs
    (IsPullback.of_hasPullback _ f).flip

/-- At every vertex of the target, an affine morphism has an arrow out of that vertex with a
point over its end that is initial in the comma. -/
theorem IsAffineMorphism.exists_arrow_leftAnodyne {f : X ⟶ T} (hf : IsAffineMorphism f)
    (y : T _⦋0⦌) :
    ∃ (g : Δ[0] ⟶ (ihom Δ[1]).obj T) (w : Δ[0] ⟶ X)
      (hg : SSet.const y = g ≫ source T) (hw : g ≫ target T = w ≫ f),
      SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) w
        ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
          Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ T)).hom f) := by
  obtain ⟨c, hc⟩ := hf.exists_leftAnodyne y
  have hfst : c ≫ pullback.fst _ f ≫ pullback.fst _ _ = 𝟙 Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨c ≫ pullback.fst _ f ≫ pullback.snd _ _, c ≫ pullback.snd _ f, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hfst]
  · rw [Category.assoc, Category.assoc, Category.assoc, ← pullback.condition]
    rfl
  · convert hc using 1
    refine pullback.hom_ext ?_ (pullback.lift_snd _ _ _)
    rw [pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, hfst]
    · rw [pullback.lift_snd, Category.assoc]

end DerivedGeometry
