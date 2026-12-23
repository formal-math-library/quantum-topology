import Canon.InfinityCat.ModuleTensorProduct

/-!
# Functoriality of the bilinear domain in the first module

An object of the bilinear domain of two modules is determined by its set with two marked points
and its two variables, which have to agree in the algebra.  So a map of the first modules over
the marked sets and the algebra gives a map of bilinear domains that keeps the set and the second
variable, and this is functorial.  Over the empty set it is the given map on the first variable.

## Main definitions

* `InfinityCat.bilinearDomain.pair`: a map into the bilinear domain from its three components.
* `InfinityCat.bilinearDomain.mapFst F`: the map given by a map `F` of the first modules.

## Main results

* `InfinityCat.bilinearDomain.hom_ext`, `InfinityCat.bilinearDomain.mapFst_id`,
  `InfinityCat.bilinearDomain.mapFst_comp`.
* `InfinityCat.bilinearDomain.fibreMap_mapFst_ends`: the compatibility with the pairs over the
  empty set.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.bilinearDomain

variable {V M N N' N'' Z : SSet.{u}} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
  {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V}
  {sN'' : N'' ⟶ NMarked.{u} Unit} {rN'' : N'' ⟶ V}

/-- The map into the bilinear domain with given variables and given set. -/
noncomputable def pair (a : Z ⟶ N) (b : Z ⟶ M) (c : Z ⟶ NMarked.{u} (Fin 2))
    (ha : a ≫ sN = c ≫ NMarked.relabel NMarked.keepFst)
    (hb : b ≫ sM = c ≫ NMarked.relabel NMarked.keepSnd) (hr : a ≫ rN = b ≫ rM) :
    Z ⟶ modulePairs sN rN sM rM :=
  pullback.lift (pullback.lift a c ha) (pullback.lift b c hb) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, overIndex_fst, pullback.lift_fst_assoc, hr]
    · simp only [Category.assoc, overIndex_snd, pullback.lift_snd])

variable {a : Z ⟶ N} {b : Z ⟶ M} {c : Z ⟶ NMarked.{u} (Fin 2)}
  {ha : a ≫ sN = c ≫ NMarked.relabel NMarked.keepFst}
  {hb : b ≫ sM = c ≫ NMarked.relabel NMarked.keepSnd} {hr : a ≫ rN = b ≫ rM}

/-- The first variable of a map given by its components. -/
@[reassoc (attr := simp)]
theorem pair_fstVar : pair a b c ha hb hr ≫ fstVar sN rN sM rM = a := by
  simp only [pair, fstVar, pullback.lift_fst_assoc, pullback.lift_fst]

/-- The second variable of a map given by its components. -/
@[reassoc (attr := simp)]
theorem pair_sndVar : pair a b c ha hb hr ≫ sndVar sN rN sM rM = b := by
  simp only [pair, sndVar, pullback.lift_snd_assoc, pullback.lift_fst]

/-- The set of a map given by its components. -/
@[reassoc (attr := simp)]
theorem pair_toBase : pair a b c ha hb hr ≫ toBase sN rN sM rM = c := by
  simp only [pair, toBase, pullback.lift_fst_assoc, pullback.lift_snd]

/-- The image in the algebra of a map given by its components. -/
@[reassoc (attr := simp)]
theorem pair_toAlgebra : pair a b c ha hb hr ≫ toAlgebra sN rN sM rM = a ≫ rN := by
  rw [toAlgebra, pair_fstVar_assoc]

/-- A map into the bilinear domain is determined by its two variables and its set. -/
theorem hom_ext {φ ψ : Z ⟶ modulePairs sN rN sM rM}
    (h₁ : φ ≫ fstVar sN rN sM rM = ψ ≫ fstVar sN rN sM rM)
    (h₂ : φ ≫ sndVar sN rN sM rM = ψ ≫ sndVar sN rN sM rM)
    (h₃ : φ ≫ toBase sN rN sM rM = ψ ≫ toBase sN rN sM rM) : φ = ψ := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · simpa only [fstVar, Category.assoc] using h₁
  · simpa only [toBase, Category.assoc] using h₃
  · simpa only [sndVar, Category.assoc] using h₂
  · simpa only [toBase_eq, Category.assoc] using h₃

/-- The first component of the pair of variables over the empty set is the first variable. -/
theorem ends_fst_ι (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
    (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V) :
    (ends sN rN sM rM ≫ fst _ _) ≫ (fibre sN (NMarked.pt 0)).ι =
      (fibre (toBase sN rN sM rM) (NMarked.pt 0)).ι ≫ fstVar sN rN sM rM :=
  (congrArg (· ≫ (fibre sN (NMarked.pt 0)).ι) (lift_fst _ _)).trans (Subcomplex.lift_ι _ _)

/-- The second component of the pair of variables over the empty set is the second variable. -/
theorem ends_snd_ι (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
    (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V) :
    (ends sN rN sM rM ≫ snd _ _) ≫ (fibre sM (NMarked.pt 0)).ι =
      (fibre (toBase sN rN sM rM) (NMarked.pt 0)).ι ≫ sndVar sN rN sM rM :=
  (congrArg (· ≫ (fibre sM (NMarked.pt 0)).ι) (lift_snd _ _)).trans (Subcomplex.lift_ι _ _)

section mapFst

variable (sM rM) (F : N ⟶ N') (hs : F ≫ sN' = sN) (hr' : F ≫ rN' = rN)

/-- The map of bilinear domains given by a map of the first modules. -/
noncomputable def mapFst : modulePairs sN rN sM rM ⟶ modulePairs sN' rN' sM rM :=
  pair (fstVar sN rN sM rM ≫ F) (sndVar sN rN sM rM) (toBase sN rN sM rM)
    (by rw [Category.assoc, hs, fstVar_comp]) (sndVar_comp sN rN sM rM)
    (by rw [Category.assoc, hr', sndVar_comp_algebra, toAlgebra])

/-- The first variable of the image is the image of the first variable. -/
@[reassoc (attr := simp)]
theorem mapFst_fstVar :
    mapFst sM rM F hs hr' ≫ fstVar sN' rN' sM rM = fstVar sN rN sM rM ≫ F :=
  pair_fstVar

/-- The second variable is kept. -/
@[reassoc (attr := simp)]
theorem mapFst_sndVar :
    mapFst sM rM F hs hr' ≫ sndVar sN' rN' sM rM = sndVar sN rN sM rM :=
  pair_sndVar

/-- The set is kept. -/
@[reassoc (attr := simp)]
theorem mapFst_toBase :
    mapFst sM rM F hs hr' ≫ toBase sN' rN' sM rM = toBase sN rN sM rM :=
  pair_toBase

/-- The image in the algebra is kept. -/
@[reassoc (attr := simp)]
theorem mapFst_toAlgebra :
    mapFst sM rM F hs hr' ≫ toAlgebra sN' rN' sM rM = toAlgebra sN rN sM rM := by
  rw [toAlgebra, mapFst_fstVar_assoc, hr', toAlgebra]

/-- The map lies over the sets with two marked points and the algebra. -/
theorem mapFst_lift :
    mapFst sM rM F hs hr' ≫ lift (toAlgebra sN' rN' sM rM) (toBase sN' rN' sM rM) =
      lift (toAlgebra sN rN sM rM) (toBase sN rN sM rM) := by
  rw [comp_lift, mapFst_toAlgebra, mapFst_toBase]

/-- The identity of the first module gives the identity. -/
@[simp]
theorem mapFst_id :
    mapFst sM rM (𝟙 N) (Category.id_comp sN) (Category.id_comp rN) = 𝟙 _ :=
  hom_ext (by simp) (by simp) (by simp)

/-- Composite maps of the first modules give composite maps. -/
theorem mapFst_comp (G : N' ⟶ N'') (hs' : G ≫ sN'' = sN') (hr'' : G ≫ rN'' = rN') :
    mapFst sM rM (F ≫ G) (by rw [Category.assoc, hs', hs]) (by rw [Category.assoc, hr'', hr']) =
      mapFst sM rM F hs hr' ≫ mapFst sM rM G hs' hr'' :=
  hom_ext (by simp) (by simp) (by simp)

/-- Over the empty set the map is the given one on the first variable. -/
theorem fibreMap_mapFst_ends :
    fibreMap (mapFst sM rM F hs hr') (mapFst_toBase sM rM F hs hr') (NMarked.pt 0) ≫
        ends sN' rN' sM rM =
      ends sN rN sM rM ≫ (fibreMap F hs (NMarked.pt 0) ▷ _) := by
  have e₁ := ends_fst_ι sN' rN' sM rM
  have e₁' := ends_fst_ι sN rN sM rM
  have e₂ := ends_snd_ι sN' rN' sM rM
  have e₂' := ends_snd_ι sN rN sM rM
  simp only [Category.assoc] at e₁ e₁' e₂ e₂'
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [← cancel_mono (fibre sN' (NMarked.pt 0)).ι]
    simp only [Category.assoc, whiskerRight_fst_assoc, e₁]
    rw [fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, mapFst_fstVar, fibreMap,
      Subcomplex.lift_ι, reassoc_of% e₁']
  · rw [← cancel_mono (fibre sM (NMarked.pt 0)).ι]
    simp only [Category.assoc, whiskerRight_snd_assoc, e₂]
    rw [fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, mapFst_sndVar, e₂']

end mapFst

end InfinityCat.bilinearDomain
