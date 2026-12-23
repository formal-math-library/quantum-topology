import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Sections of a left fibration relative to a family of spaces

Let `z : Γ ⟶ K` be a family of spaces over a quasicategory, `g : Γ ⟶ Y` a map and `p : P ⟶ Y` a
left fibration.  The relative sections are the pushforward along `z` of the pullback of `p` along
`g`: a left fibration over `K` into which the lifts of a left fibration `T` are the maps
`T ×_K Γ ⟶ P` over `Y`.  With `Γ` the formal neighbourhoods of the finite subsets of a curve, `Y`
the de Rham curve over a base and `P` the isomorphisms of two local systems, they are the
isomorphisms near the finite subsets (Gaitsgory, *Outline of the proof of the geometric Langlands
conjecture for GL₂*, 4.3).

## Main definitions and results

* `LanglandsSpectral.relativeSections z g p`, with `value`, `lift` and `hom_ext`.
* `LanglandsSpectral.relativeSections.leftFibrations_hom`: it is a left fibration.
* `LanglandsSpectral.relativeSections.isHomotopyEquivalence_lifts`: the mapping property.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {K Γ Y P : SSet.{u}}

/-- The sections over the family `z` of the pullback of `p` along `g`. -/
abbrev relativeSections (z : Γ ⟶ K) (g : Γ ⟶ Y) (p : P ⟶ Y) : Over K :=
  endsPushforward z (pullback.snd p g)

namespace relativeSections

variable {z : Γ ⟶ K} {g : Γ ⟶ Y} {p : P ⟶ Y} {T T' : Over K}

/-- The value of a map to the sections at a point, an arrow out of it and a point of the family
over the end. -/
def value (f : T ⟶ relativeSections z g p) : arrowTriples T.hom z ⟶ P :=
  endsPushforward.adjunctMap f ≫ pullback.fst p g

/-- The value lies over the point of the family. -/
@[reassoc]
theorem value_comp (f : T ⟶ relativeSections z g p) :
    value f ≫ p = tripleEnd T.hom z ≫ g := by
  rw [value, Category.assoc, pullback.condition, ← Category.assoc,
    endsPushforward.adjunctMap_comp]

/-- The map to the sections with given values. -/
def lift (T : Over K) (v : arrowTriples T.hom z ⟶ P) (hv : v ≫ p = tripleEnd T.hom z ≫ g) :
    T ⟶ relativeSections z g p :=
  endsPushforward.lift T (pullback.lift v (tripleEnd T.hom z) hv) (pullback.lift_snd _ _ _)

@[simp]
theorem value_lift (T : Over K) (v : arrowTriples T.hom z ⟶ P)
    (hv : v ≫ p = tripleEnd T.hom z ≫ g) : value (lift T v hv) = v := by
  rw [value, lift, endsPushforward.adjunctMap_lift, pullback.lift_fst]

/-- Maps to the sections are determined by their values. -/
theorem hom_ext {f f' : T ⟶ relativeSections z g p} (h : value f = value f') : f = f' :=
  endsPushforward.hom_ext (pullback.hom_ext h
    ((endsPushforward.adjunctMap_comp f).trans (endsPushforward.adjunctMap_comp f').symm))

/-- The values are natural in the source. -/
theorem value_naturality (k : T' ⟶ T) (f : T ⟶ relativeSections z g p) :
    value (k ≫ f) = arrowTriplesMap k.left (Over.w k) z ≫ value f := by
  rw [value, value, endsPushforward.adjunctMap_naturality, Category.assoc]

/-- The sections of a left fibration form a left fibration. -/
theorem leftFibrations_hom [SSet.Quasicategory K] (hp : SSet.leftFibrations p) :
    SSet.leftFibrations (relativeSections z g p).hom :=
  endsPushforward.leftFibrations_hom
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hp)

variable (z g p) in
/-- The space of lifts of `T` mapped to the maps out of `T ×_K Γ` over `Y`. -/
def lifts (T : Over K) :
    mapOver T.hom (relativeSections z g p).hom ⟶ mapOver (pullback.snd T.hom z ≫ g) p :=
  endsPushforward.curriedMap z (pullback.snd p g) T ≫
    (mapOverIsoOfIsPullback (IsPullback.of_hasPullback p g) (tripleEnd T.hom z)).hom ≫
      mapOver.precomp (constTriple T.hom z)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (pullback.lift_snd _ _ _))) p

variable (z g) in
/-- **The mapping property.**  Lifts of a left fibration to the sections are maps from its
product with the family to `P` over `Y`. -/
theorem isHomotopyEquivalence_lifts (hT : SSet.leftFibrations T.hom)
    (hp : SSet.leftFibrations p) : IsHomotopyEquivalence (lifts z g p T) := by
  have := SSet.leftFibrations.kanComplex_mapOver hp (tripleEnd T.hom z ≫ g)
  obtain ⟨r, H, hr, her, h₀, h₁, hH⟩ := exists_deformation_over_ends T.hom z hT
  have hc : constTriple T.hom z ≫ tripleEnd T.hom z ≫ g = pullback.snd T.hom z ≫ g :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (pullback.lift_snd _ _ _))
  have hr' : r ≫ pullback.snd T.hom z ≫ g = tripleEnd T.hom z ≫ g :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hr)
  have hP : IsHomotopyEquivalence (mapOver.precomp (constTriple T.hom z) hc p) := by
    refine ⟨mapOver.precomp r hr' p, ?_, ?_⟩
    · obtain ⟨L⟩ := exists_homotopy_precomp p (g := r ≫ constTriple T.hom z)
        (Category.id_comp _) (by rw [Category.assoc, hc, hr']) H h₀ h₁
        (by rw [← Category.assoc, hH, Category.assoc])
      rw [precomp_id p (𝟙 _) _ rfl] at L
      rw [precomp_comp]
      exact SSet.KanHomotopy.homotopy_symm ⟨L⟩
    · rw [precomp_comp, precomp_id p _ _ her]
      exact ⟨homotopyMk (fst _ _) (SSet.ι₀_fst _) (SSet.ι₁_fst _)⟩
  have h := hP.iso_comp (asIso (endsPushforward.curriedMap z (pullback.snd p g) T) ≪≫
    mapOverIsoOfIsPullback (IsPullback.of_hasPullback p g) (tripleEnd T.hom z))
  rw [lifts]
  simpa only [Iso.trans_hom, asIso_hom, Category.assoc] using h

end relativeSections

end LanglandsSpectral

end
