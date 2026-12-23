import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# CoCartesian sections along a model of a universal map

Let `g : D ⟶ A` be an equivalence of quasicategories.  Left fibrations over `D` are local along a
map over `D` as soon as left fibrations over `A` are local along its image.  So restriction of
coCartesian sections along a map `a : K ⟶ L` over `D` is an equivalence when, over `A`, the map
agrees up to natural equivalence with a map universal among those to left fibrations.

## Main results

* `SSet.isLocalAlong_of_isEquivalence_base`: locality moves along an equivalence of bases.
* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_isUniversalMapTo_model`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.mapOver

variable {K L M B W : SSet.{u}} {p : K ⟶ B} {q : L ⟶ B} {r : M ⟶ B}

/-- Restriction along a composite of maps over the base is the composite of the restrictions. -/
theorem precomp_precomp (g : K ⟶ L) (hg : g ≫ q = p) (g' : L ⟶ M) (hg' : g' ≫ r = q)
    (w : W ⟶ B) :
    precomp g' hg' w ≫ precomp g hg w = precomp (g ≫ g') (by rw [Category.assoc, hg', hg]) w := by
  ext n h
  exact Subtype.ext (by
    change (g ▷ _) ≫ (g' ▷ _) ≫ h.1 = ((g ≫ g') ▷ _) ≫ h.1
    rw [comp_whiskerRight, Category.assoc])

end InfinityCat.mapOver

namespace SSet

open InfinityCat

variable {D A K L : SSet.{u}}

/-- Left fibrations over `D` are local along a map over `D` if, for an equivalence `g : D ⟶ A`,
all left fibrations over `A` are local along its image. -/
theorem isLocalAlong_of_isEquivalence_base {g : D ⟶ A} (hg : InfinityCat.IsEquivalence g)
    (c : L ⟶ D) (a : K ⟶ L)
    (h : ∀ G : Over A, leftFibrations G.hom → IsLocalAlong
      (Over.homMk a (by simp) : Over.mk (a ≫ c ≫ g) ⟶ Over.mk (c ≫ g)) G)
    {W : Over D} (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk a : Over.mk (a ≫ c) ⟶ Over.mk c) W := by
  obtain ⟨hD, hA, s, ⟨H, h₀, h₁, hH⟩, -⟩ := hg
  -- the base change of `W` along the inverse
  let G : Over A := Over.mk (pullback.snd W.hom s)
  have sq : IsPullback (pullback.fst W.hom s) G.hom W.hom s := IsPullback.of_hasPullback _ _
  have hG : leftFibrations G.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hW
  have e : InfinityCat.IsEquivalence
      (mapOver.precomp a (rfl : a ≫ c ≫ g = a ≫ c ≫ g) G.hom) :=
    (isLocalAlong_iff_isEquivalence_precomp _ _).1 (h G hG)
  have e' : InfinityCat.IsEquivalence
      (mapOver.precomp a (by simp : a ≫ ((c ≫ g) ≫ s) = (a ≫ c ≫ g) ≫ s) W.hom) := by
    have := e.iso_comp_iso (mapOverIsoOfIsPullback sq (c ≫ g)).symm
      (mapOverIsoOfIsPullback sq (a ≫ c ≫ g))
    rwa [Iso.symm_hom, mapOverIsoOfIsPullback_precomp sq a (rfl : a ≫ c ≫ g = _),
      Iso.inv_hom_id_assoc] at this
  -- along the cylinders on `K` and `L`
  let CL : L ⊗ Δ[1] ⟶ D := (c ▷ Δ[1]) ≫ H
  let CK : K ⊗ Δ[1] ⟶ D := ((a ≫ c) ▷ Δ[1]) ≫ H
  have hCK : (a ▷ Δ[1]) ≫ CL = CK := by simp [CL, CK]
  have hinv : ∀ {Y : SSet.{u}} (f : Y ⟶ D), IsInvertibleTransformation ((f ▷ Δ[1]) ≫ H) :=
    fun f y => isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, SSet.const_comp]))
      (hH (f.app _ y))
  have L₀ : ι₀ ≫ CL = c := by rw [ι₀_comp_assoc, h₀, Category.comp_id]
  have L₁ : ι₁ ≫ CL = (c ≫ g) ≫ s := by rw [ι₁_comp_assoc, h₁, Category.assoc]
  have K₀ : ι₀ ≫ CK = a ≫ c := by rw [ι₀_comp_assoc, h₀, Category.comp_id]
  have K₁ : ι₁ ≫ CK = (a ≫ c ≫ g) ≫ s := by
    rw [ι₁_comp_assoc, h₁]; simp only [Category.assoc]
  have mid : InfinityCat.IsEquivalence (mapOver.precomp (a ▷ Δ[1]) hCK W.hom) := by
    refine InfinityCat.IsEquivalence.of_comp_right
      (isEquivalence_precomp_cylinder_one hW CK (hinv (a ≫ c)) K₁) ?_
    have := (isEquivalence_precomp_cylinder_one hW CL (hinv c) L₁).comp e'
    rw [mapOver.precomp_precomp] at this ⊢
    simpa only [ι₁_comp] using this
  rw [isLocalAlong_iff_isEquivalence_precomp]
  refine InfinityCat.IsEquivalence.of_comp_left
    (isEquivalence_precomp_cylinder_zero hW CL L₀) ?_
  have := mid.comp (isEquivalence_precomp_cylinder_zero hW CK K₀)
  simp only [Over.homMk_left]
  rw [mapOver.precomp_precomp] at this ⊢
  simpa only [ι₀_comp] using this

end SSet

namespace InfinityCat

variable {X S A D K L P T Z : SSet.{u}} [Quasicategory S] [Quasicategory Z] {q : X ⟶ S}
  {χ : D ⊗ Z ⟶ S}

/-- **Restriction of coCartesian sections along a model of a universal map is an equivalence.**
Here `D ⟶ A` and `L ⟶ P` are compatible equivalences, and `a ≫ t` is naturally equivalent to an
equivalence followed by a map universal among maps to left fibrations over `A`. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_isUniversalMapTo_model [Quasicategory A]
    (hq : IsCoCartesianFibration q) {g : D ⟶ A} (hg : IsEquivalence g) (c : L ⟶ D)
    {π : P ⟶ A} {t : L ⟶ P} (ht : IsEquivalence t) (htπ : t ≫ π = c ≫ g) {p : T ⟶ A}
    {η : Over.mk p ⟶ Over.mk π} (hη : IsUniversalMapTo ⊤ η) {θ : K ⟶ T} (hθ : IsEquivalence θ)
    {a : K ⟶ L} (h : AreNaturallyEquivalent (θ ≫ η.left) (a ≫ t)) :
    IsEquivalence (coCartesianSectionsRestrict q (c ▷ Z ≫ χ) a) := by
  refine isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong hq c a fun z Q =>
    SSet.isLocalAlong_of_isEquivalence_base hg c a (fun G hG => ?_)
      (leftFibrations_markedFamiliesProj hq (lift (𝟙 D) (SSet.const z) ≫ χ) Q)
  rw [isLocalAlong_iff_isEquivalence_precomp]
  refine IsEquivalence.of_comp_left (ht.precomp htπ hG) ?_
  change IsEquivalence (mapOver.precomp t htπ G.hom ≫
    mapOver.precomp a (rfl : a ≫ c ≫ g = a ≫ c ≫ g) G.hom)
  rw [mapOver.precomp_precomp]
  refine (isEquivalence_precomp_iff_of_transformation h hG rfl
    (by rw [Category.assoc, htπ])).1 ?_
  have hηG := (isLocalAlong_iff_isEquivalence_precomp _ _).1 (hη.2.2 G hG trivial)
  have := hηG.comp (hθ.precomp (p := (θ ≫ η.left) ≫ π) (g := p)
    (by rw [Category.assoc]; exact congrArg (θ ≫ ·) (Over.w η).symm) hG)
  rw [mapOver.precomp_precomp] at this
  exact this

end InfinityCat
