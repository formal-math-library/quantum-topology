/-
Quantum and homological shifts in gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.CrossingLayer
import Canon.Lemmas.FoamCategories.Invariance.KilledWords

/-!
# Shifts are central

In `gl_m` without unbounded weights the quantum shift by `t` is composition with the shifted
identity, and shifted identities pass through all complexes; so the shifts `[t]{t}` of crossings
pass through composites.

## Main results

* `FoamCat.killedShiftFunctorIso`, `FoamCat.killedUnitCentral`: the shift as a composite,
  centrality.
* `FoamCat.nonempty_hcompComplex_killedShifted_left`, `..._right`, `..._add`: shifts pass through
  composites.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits
  Idempotents HomologicalComplex

noncomputable section

namespace FoamCat

section Translate

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  {a b : B} (T : (a ⟶ b) ⥤ (a ⟶ b)) [T.Additive] (u : b ⟶ b)
  (ε : ∀ f : a ⟶ b, T.obj f ≅ f ≫ u)
  (hε : ∀ {f g : a ⟶ b} (η : f ⟶ g), T.map η ≫ (ε g).hom = (ε f).hom ≫ η ▷ u)

/-- A matrix of 2-morphisms followed by the comparison of a translation with composition. -/
def matTranslateMap {M M' : Mat_ (a ⟶ b)} (f : M ⟶ M') :
    T.mapMat_.obj M ⟶ matComp M' (matOf u) :=
  fun x y => (ε (M.X x)).hom ≫ f x y.1 ▷ u

/-- A matrix of 2-morphisms preceded by the inverse comparison. -/
def matTranslateInvMap {M M' : Mat_ (a ⟶ b)} (f : M ⟶ M') :
    matComp M (matOf u) ⟶ T.mapMat_.obj M' :=
  fun x y => (ε (M.X x.1)).inv ≫ T.map (f x.1 y)

variable [LocallyPreadditive B] {M M' M'' : Mat_ (a ⟶ b)}

include hε in
omit [∀ a b : B, Preadditive (a ⟶ b)] [T.Additive] [LocallyPreadditive B] in
/-- The inverse comparison is natural. -/
theorem translate_inv_naturality {f g : a ⟶ b} (η : f ⟶ g) :
    η ▷ u ≫ (ε g).inv = (ε f).inv ≫ T.map η := by
  rw [Iso.comp_inv_eq, Category.assoc, hε, Iso.inv_hom_id_assoc]

include hε in
/-- The comparison absorbs a translated matrix on the left. -/
theorem mapMat_matTranslateMap (f : M ⟶ M') (g : M' ⟶ M'') :
    T.mapMat_.map f ≫ matTranslateMap T u ε g = matTranslateMap T u ε (f ≫ g) := by
  refine funext fun (x : M.ι) => funext fun (y : M''.ι × (matOf u).ι) => ?_
  show ∑ z : M'.ι, T.map (f x z) ≫ (ε (M'.X z)).hom ≫ g z y.1 ▷ u =
    (ε (M.X x)).hom ≫ (∑ z, f x z ≫ g z y.1) ▷ u
  rw [Bicategory.sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [reassoc_of% hε, comp_whiskerRight]

/-- The comparison absorbs a matrix on the right. -/
theorem matTranslateMap_matCompMap (f : M ⟶ M') (g : M' ⟶ M'') :
    matTranslateMap T u ε f ≫ matCompMap g (𝟙 (matOf u)) = matTranslateMap T u ε (f ≫ g) := by
  refine funext fun (x : M.ι) => funext fun (y : M''.ι × (matOf u).ι) => ?_
  show ∑ z : M'.ι × (matOf u).ι, ((ε (M.X x)).hom ≫ f x z.1 ▷ u) ≫
      hcomp₂B (g z.1 y.1) ((𝟙 (matOf u) : matOf u ⟶ matOf u) z.2 y.2) =
    (ε (M.X x)).hom ≫ (∑ z, f x z ≫ g z y.1) ▷ u
  rw [sum_prod_matOf, Bicategory.sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [matOf_id_apply, hcomp₂_whiskerRight_id, Category.assoc, comp_whiskerRight]

include hε in
omit [LocallyPreadditive B] in
/-- The comparison followed by its inverse. -/
theorem matTranslateMap_matTranslateInvMap (f : M ⟶ M') (g : M' ⟶ M'') :
    matTranslateMap T u ε f ≫ matTranslateInvMap T u ε g = T.mapMat_.map (f ≫ g) := by
  refine funext fun (x : M.ι) => funext fun (y : M''.ι) => ?_
  show ∑ z : M'.ι × (matOf u).ι, ((ε (M.X x)).hom ≫ f x z.1 ▷ u) ≫
      (ε (M'.X z.1)).inv ≫ T.map (g z.1 y) = T.map (∑ z, f x z ≫ g z y)
  rw [sum_prod_matOf, T.map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Category.assoc, reassoc_of% (translate_inv_naturality T u ε hε), Iso.hom_inv_id_assoc,
    T.map_comp]

include hε in
/-- The inverse comparison followed by the comparison. -/
theorem matTranslateInvMap_matTranslateMap (f : M ⟶ M') (g : M' ⟶ M'') :
    matTranslateInvMap T u ε f ≫ matTranslateMap T u ε g = matCompMap (f ≫ g) (𝟙 (matOf u)) := by
  refine funext fun (x : M.ι × (matOf u).ι) => funext fun (y : M''.ι × (matOf u).ι) => ?_
  show ∑ z : M'.ι, ((ε (M.X x.1)).inv ≫ T.map (f x.1 z)) ≫ (ε (M'.X z)).hom ≫ g z y.1 ▷ u =
    hcomp₂B (∑ z, f x.1 z ≫ g z y.1) ((𝟙 (matOf u) : matOf u ⟶ matOf u) x.2 y.2)
  rw [matOf_id_apply, hcomp₂_whiskerRight_id, Bicategory.sum_whiskerRight]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Category.assoc, reassoc_of% hε, Iso.inv_hom_id_assoc, comp_whiskerRight]

include hε in
omit [LocallyPreadditive B] in
/-- The inverse comparison absorbs a matrix on the left. -/
theorem matCompMap_matTranslateInvMap (f : M ⟶ M') (g : M' ⟶ M'') :
    matCompMap f (𝟙 (matOf u)) ≫ matTranslateInvMap T u ε g =
      matTranslateInvMap T u ε (f ≫ g) := by
  refine funext fun (x : M.ι × (matOf u).ι) => funext fun (y : M''.ι) => ?_
  show ∑ z : M'.ι × (matOf u).ι, hcomp₂B (f x.1 z.1)
      ((𝟙 (matOf u) : matOf u ⟶ matOf u) x.2 z.2) ≫ (ε (M'.X z.1)).inv ≫ T.map (g z.1 y) =
    (ε (M.X x.1)).inv ≫ T.map (∑ z, f x.1 z ≫ g z y)
  rw [sum_prod_matOf, T.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [matOf_id_apply, hcomp₂_whiskerRight_id, reassoc_of% (translate_inv_naturality T u ε hε),
    T.map_comp]

omit [LocallyPreadditive B] in
/-- The inverse comparison absorbs a translated matrix on the right. -/
theorem matTranslateInvMap_mapMat (f : M ⟶ M') (g : M' ⟶ M'') :
    matTranslateInvMap T u ε f ≫ T.mapMat_.map g = matTranslateInvMap T u ε (f ≫ g) := by
  refine funext fun (x : M.ι × (matOf u).ι) => funext fun (y : M''.ι) => ?_
  show ∑ z : M'.ι, ((ε (M.X x.1)).inv ≫ T.map (f x.1 z)) ≫ T.map (g z y) =
    (ε (M.X x.1)).inv ≫ T.map (∑ z, f x.1 z ≫ g z y)
  rw [T.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [T.map_comp, Category.assoc]

/-- A translation that is composition with `u` extends to the completed category as composition
with `u`. -/
def karTranslateIso :
    (functorExtension₂ _ _).obj T.mapMat_ ≅
      karCompRight a (karOfIdem u (𝟙 u) (Category.id_comp _)) :=
  NatIso.ofComponents (fun P =>
    { hom := ⟨matTranslateMap T u ε P.p, by
        show T.mapMat_.map P.p ≫ matTranslateMap T u ε P.p ≫
          matCompMap P.p (matOfMap (𝟙 u)) = matTranslateMap T u ε P.p
        rw [matOfMap_id, matTranslateMap_matCompMap, mapMat_matTranslateMap T u ε hε]
        simp only [Karoubi.idem]⟩
      inv := ⟨matTranslateInvMap T u ε P.p, by
        show matCompMap P.p (matOfMap (𝟙 u)) ≫ matTranslateInvMap T u ε P.p ≫
          T.mapMat_.map P.p = matTranslateInvMap T u ε P.p
        rw [matOfMap_id, matTranslateInvMap_mapMat, matCompMap_matTranslateInvMap T u ε hε]
        simp only [Karoubi.idem]⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        show matTranslateMap T u ε P.p ≫ matTranslateInvMap T u ε P.p = T.mapMat_.map P.p
        rw [matTranslateMap_matTranslateInvMap T u ε hε, P.idem])
      inv_hom_id := Karoubi.hom_ext _ _ (by
        show matTranslateInvMap T u ε P.p ≫ matTranslateMap T u ε P.p =
          matCompMap P.p (matOfMap (𝟙 u))
        rw [matOfMap_id, matTranslateInvMap_matTranslateMap T u ε hε, P.idem]) })
    (fun {P Q} g => Karoubi.hom_ext _ _ (by
        show T.mapMat_.map g.f ≫ matTranslateMap T u ε Q.p =
          matTranslateMap T u ε P.p ≫ matCompMap g.f (matOfMap (𝟙 u))
        rw [matOfMap_id, matTranslateMap_matCompMap, mapMat_matTranslateMap T u ε hε,
          Karoubi.p_comp, Karoubi.comp_p]))

end Translate

section Translation

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : Shifted B}

/-- A translation of shifted 1-morphisms is composition with a shifted identity. -/
def translationIso (t : ℤ) (f : a ⟶ b) :
    (Shifted.translation a b t).obj f ≅ f ≫ (Shifted.Hom.mk (𝟙 b.as) t : b ⟶ b) :=
  ⟨⟨(ρ_ f.hom).inv, Grading.mem_of_eq (sub_self _).symm (Grading.rightUnitor_inv_mem f.hom)⟩,
    ⟨(ρ_ f.hom).hom, Grading.mem_of_eq (sub_self _).symm (Grading.rightUnitor_hom_mem f.hom)⟩,
    Subtype.ext (Iso.inv_hom_id _), Subtype.ext (Iso.hom_inv_id _)⟩

/-- The comparison of a translation with a composition is natural. -/
theorem translationIso_naturality (t : ℤ) {f g : a ⟶ b} (η : f ⟶ g) :
    (Shifted.translation a b t).map η ≫ (translationIso t g).hom =
      (translationIso t f).hom ≫ η ▷ (Shifted.Hom.mk (𝟙 b.as) t : b ⟶ b) :=
  Subtype.ext (rightUnitor_inv_naturality η.1)

end Translation

section Gl

variable {k : Type u} [CommRing k] {m : ℕ}

/-- The identity of a weight with the quantum shift `t`. -/
abbrev glUnitShift (lam : Fin m → ℤ) (t : ℤ) : GlCompletedHom (k := k) lam lam :=
  Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
    (homMk [] rfl : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam) t

/-- The quantum shift is composition with the shifted identity. -/
def glShiftIsoKarComp (lam mu : Fin m → ℤ) (t : ℤ) :
    glShift (k := k) lam mu t ≅
      karCompRight (B := Shifted (CategorifiedGl.Diagrams k m)) (FormalSums.as (glWeight k lam))
        (glUnitShift mu t) :=
  haveI : (Shifted.translation (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot
      (glQ k m) (glBubble k m) lam)) (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot
          (glQ k m) (glBubble k m) mu)) t).Additive :=
    Shifted.translation_additive (B := CategorifiedGl.Diagrams k m) _ _ t
  karTranslateIso (B := Shifted (CategorifiedGl.Diagrams k m))
    (a := Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam))
    (b := Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu))
    (Shifted.translation _ _ t) (Shifted.Hom.mk (𝟙 _) t) (translationIso t)
    (translationIso_naturality t)

/-- A composite with a shifted identity is the same on either side. -/
def glUnitShiftCentral (lam mu : Fin m → ℤ) (t : ℤ) :
    karCompLeft (B := Shifted (CategorifiedGl.Diagrams k m)) (glUnitShift lam t)
        (FormalSums.as (glWeight k mu)) ≅
      karCompRight (B := Shifted (CategorifiedGl.Diagrams k m)) (FormalSums.as (glWeight k lam))
        (glUnitShift (k := k) mu t) :=
  let u : ∀ a : Shifted (CategorifiedGl.Diagrams k m), a ⟶ a := fun a => Shifted.Hom.mk (𝟙 a.as) t
  let β : ∀ {a b : Shifted (CategorifiedGl.Diagrams k m)} (g : a ⟶ b), u a ≫ g ≅ g ≫ u b :=
    fun {_ _} g =>
    ⟨⟨(λ_ g.hom).hom ≫ (ρ_ g.hom).inv, Grading.mem_of_eq
        (show (0 : ℤ) + 0 = t + g.2 - (g.2 + t) by ring)
        (Grading.comp_mem (Grading.leftUnitor_hom_mem g.hom) (Grading.rightUnitor_inv_mem g.hom))⟩,
      ⟨(ρ_ g.hom).hom ≫ (λ_ g.hom).inv, Grading.mem_of_eq
        (show (0 : ℤ) + 0 = g.2 + t - (t + g.2) by ring)
        (Grading.comp_mem (Grading.rightUnitor_hom_mem g.hom) (Grading.leftUnitor_inv_mem g.hom))⟩,
      Subtype.ext (show ((λ_ g.hom).hom ≫ (ρ_ g.hom).inv) ≫ (ρ_ g.hom).hom ≫ (λ_ g.hom).inv = 𝟙 _ by
        simp),
      Subtype.ext (show ((ρ_ g.hom).hom ≫ (λ_ g.hom).inv) ≫ (λ_ g.hom).hom ≫ (ρ_ g.hom).inv = 𝟙 _ by
        simp)⟩
  have hβ : ∀ {a b : Shifted (CategorifiedGl.Diagrams k m)} {g g' : a ⟶ b} (η : g ⟶ g'),
      u a ◁ η ≫ (β g').hom = (β g).hom ≫ η ▷ u b := fun η => Subtype.ext (by
    show 𝟙 _ ◁ η.1 ≫ (λ_ _).hom ≫ (ρ_ _).inv = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ η.1 ▷ 𝟙 _
    simp)
  NatIso.ofComponents (fun P => karCentral u β hβ P) (fun {P Q} g => Karoubi.hom_ext _ _ (by
    show matCompMap (matOfMap (𝟙 (u _))) g.f ≫ matCentralMap u β Q.p =
      matCentralMap u β P.p ≫ matCompMap g.f (matOfMap (𝟙 (u _)))
    rw [matOfMap_id, matOfMap_id, matCompMap_matCentralMap u β hβ, matCentralMap_matCompMap,
      Karoubi.p_comp, Karoubi.comp_p]))

/-- A composite in the completed categorified quantum group is the composite of completed formal
sums. -/
def glKarCompIso {lam mu nu : Fin m → ℤ} (P : GlCompletedHom (k := k) lam mu)
    (Q : GlCompletedHom (k := k) mu nu) :
    karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q ≅ karoubiHComp P Q where
  hom := ⟨matCompMap P.p Q.p, by
    show matCompMap P.p Q.p ≫ matCompMap P.p Q.p ≫ hcomp₂ P.p Q.p = matCompMap P.p Q.p
    rw [hcomp₂_eq_matCompMap, ← matCompMap_comp, ← matCompMap_comp]
    simp only [Karoubi.idem]⟩
  inv := ⟨matCompMap P.p Q.p, by
    show hcomp₂ P.p Q.p ≫ matCompMap P.p Q.p ≫ matCompMap P.p Q.p = matCompMap P.p Q.p
    rw [hcomp₂_eq_matCompMap, ← matCompMap_comp, ← matCompMap_comp]
    simp only [Karoubi.idem]⟩
  hom_inv_id := Karoubi.hom_ext _ _ (by
    show matCompMap P.p Q.p ≫ matCompMap P.p Q.p = matCompMap P.p Q.p
    rw [← matCompMap_comp, P.idem, Q.idem])
  inv_hom_id := Karoubi.hom_ext _ _ (by
    show matCompMap P.p Q.p ≫ matCompMap P.p Q.p = hcomp₂ P.p Q.p
    rw [hcomp₂_eq_matCompMap, ← matCompMap_comp, P.idem, Q.idem])

/-- Composition with a fixed 1-morphism on the right, as on completed formal sums. -/
def glKarCompRightIso {lam mu nu : Fin m → ℤ} (Q : GlCompletedHom (k := k) mu nu) :
    karCompRight (B := Shifted (CategorifiedGl.Diagrams k m)) (FormalSums.as (glWeight k lam)) Q ≅
      (postcomposing (LocalIdempotentCompletion.of (glWeight k lam))
        (LocalIdempotentCompletion.of (glWeight k mu))
        (LocalIdempotentCompletion.of (glWeight k nu))).obj Q :=
  NatIso.ofComponents (fun P => glKarCompIso P Q) (fun {P P'} g => Karoubi.hom_ext _ _ (by
    show matCompMap g.f Q.p ≫ matCompMap P'.p Q.p = matCompMap P.p Q.p ≫ hcomp₂ g.f Q.p
    erw [hcomp₂_eq_matCompMap]
    exact (matCompMap_comp g.f P'.p Q.p Q.p).symm.trans
      (((congrArg₂ matCompMap (Karoubi.comp_p g) Q.idem)).trans
        ((congrArg₂ matCompMap (Karoubi.p_comp g) Q.idem).symm.trans
          (matCompMap_comp P.p g.f Q.p Q.p)))))

/-- Composition with a fixed 1-morphism on the left, as on completed formal sums. -/
def glKarCompLeftIso {lam mu nu : Fin m → ℤ} (P : GlCompletedHom (k := k) lam mu) :
    karCompLeft (B := Shifted (CategorifiedGl.Diagrams k m)) P (FormalSums.as (glWeight k nu)) ≅
      (precomposing (LocalIdempotentCompletion.of (glWeight k lam))
        (LocalIdempotentCompletion.of (glWeight k mu))
        (LocalIdempotentCompletion.of (glWeight k nu))).obj P :=
  NatIso.ofComponents (fun Q => glKarCompIso P Q) (fun {Q Q'} g => Karoubi.hom_ext _ _ (by
    show matCompMap P.p g.f ≫ matCompMap P.p Q'.p = matCompMap P.p Q.p ≫ hcomp₂ P.p g.f
    erw [hcomp₂_eq_matCompMap]
    exact (matCompMap_comp P.p P.p g.f Q'.p).symm.trans
      (((congrArg₂ matCompMap P.idem (Karoubi.comp_p g))).trans
        ((congrArg₂ matCompMap P.idem (Karoubi.p_comp g)).symm.trans
          (matCompMap_comp P.p P.p Q.p g.f)))))

/-- The quantum shift is composition with the shifted identity, in the completed categorified
quantum group. -/
def glShiftIsoPostcomp (lam mu : Fin m → ℤ) (t : ℤ) :
    glShift (k := k) lam mu t ≅ (postcomposing (LocalIdempotentCompletion.of (glWeight k lam))
      (LocalIdempotentCompletion.of (glWeight k mu))
      (LocalIdempotentCompletion.of (glWeight k mu))).obj (glUnitShift mu t) :=
  glShiftIsoKarComp lam mu t ≪≫ glKarCompRightIso (glUnitShift mu t)

end Gl

section Killed

variable {k : Type u} [Field k] {n m : ℕ}

/-- Without unbounded weights, the quantum shift is composition with the shifted identity. -/
def killedShiftFunctorIso (lam mu : Fin m → ℤ) (t : ℤ) :
    killedShiftFunctor (k := k) n lam mu t ≅
      (postcomposing (killedWeight (k := k) n lam) (killedWeight n mu) (killedWeight n mu)).obj
        (killedWord n [] mu mu rfl t) :=
  NatIso.ofComponents
    (fun P => (toKilled n lam mu).mapIso ((glShiftIsoPostcomp (k := k) lam mu t).app P.as))
    (fun {P Q} g => by
      obtain ⟨g, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = g :=
        (objectQuotientFunctor _).map_surjective g
      exact (((toKilled n lam mu).map_comp _ _).symm.trans (congrArg (toKilled n lam mu).map
        ((glShiftIsoPostcomp (k := k) lam mu t).hom.naturality g))).trans
          ((toKilled n lam mu).map_comp _ _))

/-- Without unbounded weights, the shifted identities are central. -/
def killedUnitCentral (lam mu : Fin m → ℤ) (t : ℤ) :
    (precomposing (killedWeight (k := k) n lam) (killedWeight n lam) (killedWeight n mu)).obj
        (killedWord n [] lam lam rfl t) ≅
      (postcomposing (killedWeight (k := k) n lam) (killedWeight n mu) (killedWeight n mu)).obj
        (killedWord n [] mu mu rfl t) :=
  let e := (glKarCompLeftIso (glUnitShift (k := k) lam t)).symm ≪≫ glUnitShiftCentral lam mu t ≪≫
    glKarCompRightIso (glUnitShift mu t)
  NatIso.ofComponents (fun P => (toKilled n lam mu).mapIso (e.app P.as)) (fun {P Q} g => by
    obtain ⟨g, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = g :=
      (objectQuotientFunctor _).map_surjective g
    exact (((toKilled n lam mu).map_comp _ _).symm.trans
      (congrArg (toKilled n lam mu).map (e.hom.naturality g))).trans
        ((toKilled n lam mu).map_comp _ _))

/-- The shifted identity of a weight, in degree `0`. -/
abbrev killedUnitComplex (lam : Fin m → ℤ) (t : ℤ) :
    BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n lam) :=
  singleComplex (killedWord n [] lam lam rfl t)

/-- A shifted complex is the composite with the shifted identity, shifted in homological
degree. -/
theorem nonempty_killedShifted_iso {lam mu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) (t : ℤ) :
    Nonempty ((killedShifted K t).1 ≅
      (shiftHomComplex (hcompComplex K (killedUnitComplex mu t)) t).1) :=
  ⟨(shiftFunctor _ t).mapIso
    ((NatIso.mapHomologicalComplex (killedShiftFunctorIso lam mu t) (ComplexShape.up ℤ)).app K.1 ≪≫
      (hcompComplexSingleIso K (killedWord n [] mu mu rfl t)).symm)⟩

/-- Shifted identities pass through complexes. -/
theorem nonempty_hcompComplex_killedUnitComplex {lam mu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) (t : ℤ) :
    Nonempty ((hcompComplex (killedUnitComplex lam t) K).1 ≅
      (hcompComplex K (killedUnitComplex mu t)).1) := by
  have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n lam)
    (killedWeight n mu)
  have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n lam)
    (killedWeight n mu)).obj f).Additive := precomposing_obj_additive _ _ _
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n lam) :=
    hasZeroObject_of_hasFiniteBiproducts _
  have : HasMapBifunctor ((single _ (ComplexShape.up ℤ) 0).obj (killedWord (k := k) n [] lam lam
      rfl t)) K.1 (precomposing (killedWeight (k := k) n lam) (killedWeight n lam)
      (killedWeight n mu)) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded _ (killedUnitComplex lam t).2 K.2
  exact ⟨(mapBifunctorSingleIso (precomposing (killedWeight (k := k) n lam) (killedWeight n lam)
      (killedWeight n mu)) (killedWord n [] lam lam rfl t) K.1).symm ≪≫
    (NatIso.mapHomologicalComplex (killedUnitCentral lam mu t) (ComplexShape.up ℤ)).app K.1 ≪≫
    (hcompComplexSingleIso K (killedWord n [] mu mu rfl t)).symm⟩

end Killed

section Shifts

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- A homological shift of the first factor is a shift of the composite. -/
theorem nonempty_hcompComplex_shiftHomComplex_left {a b c : B} (K : BoundedHomComplex a b)
    (L : BoundedHomComplex b c) (s : ℤ) :
    Nonempty ((hcompComplex (shiftHomComplex K s) L).1 ≅
      (shiftHomComplex (hcompComplex K L) s).1) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  exact ⟨CochainComplex.mapBifunctorShift₁Iso K.1 L.1 (precomposing a b c) s⟩

/-- A homological shift of the second factor is a shift of the composite. -/
theorem nonempty_hcompComplex_shiftHomComplex_right {a b c : B} (K : BoundedHomComplex a b)
    (L : BoundedHomComplex b c) (t : ℤ) :
    Nonempty ((hcompComplex K (shiftHomComplex L t)).1 ≅
      (shiftHomComplex (hcompComplex K L) t).1) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  exact ⟨CochainComplex.mapBifunctorShift₂Iso K.1 L.1 (precomposing a b c) t⟩

/-- Shifts of homotopy equivalent complexes are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_shift {C : Type*} [Category C] [Preadditive C]
    {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L) (t : ℤ) :
    Nonempty (HomotopyEquiv ((shiftFunctor (CochainComplex C ℤ) t).obj K)
      ((shiftFunctor (CochainComplex C ℤ) t).obj L)) :=
  ⟨⟨(shiftFunctor _ t).map e.hom, (shiftFunctor _ t).map e.inv,
    (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans
      ((e.homotopyHomInvId.shift t).trans (Homotopy.ofEq ((shiftFunctor _ t).map_id _))),
    (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans
      ((e.homotopyInvHomId.shift t).trans (Homotopy.ofEq ((shiftFunctor _ t).map_id _)))⟩⟩

end Shifts

section Composites

variable {k : Type u} [Field k] {n m : ℕ} {lam mu nu : Fin m → ℤ}
  (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu))
  (L : BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n nu))

/-- A shift of the first factor is a shift of the composite. -/
theorem nonempty_hcompComplex_killedShifted_left (s : ℤ) :
    Nonempty (HomotopyEquiv (hcompComplex (killedShifted K s) L).1
      (killedShifted (hcompComplex K L) s).1) := by
  obtain ⟨a⟩ := nonempty_killedShifted_iso K s
  obtain ⟨a'⟩ := nonempty_killedShifted_iso (hcompComplex K L) s
  obtain ⟨b⟩ := nonempty_hcompComplex_shiftHomComplex_left
    (hcompComplex K (killedUnitComplex mu s)) L s
  obtain ⟨c⟩ := nonempty_hcompComplex_killedUnitComplex L s
  obtain ⟨f⟩ := nonempty_homotopyEquiv_shift
    (((HomotopyEquiv.ofIso (hcompComplexAssociator K (killedUnitComplex mu s) L)).trans
      (hcompComplexHomotopyEquiv (.refl _) (.ofIso c))).trans
        (HomotopyEquiv.ofIso (hcompComplexAssociator K L (killedUnitComplex nu s)).symm)) s
  exact ⟨((hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso a) (.refl _)).trans
    ((HomotopyEquiv.ofIso b).trans f)).trans (HomotopyEquiv.ofIso a'.symm)⟩

/-- A shift of the second factor is a shift of the composite. -/
theorem nonempty_hcompComplex_killedShifted_right (t : ℤ) :
    Nonempty (HomotopyEquiv (hcompComplex K (killedShifted L t)).1
      (killedShifted (hcompComplex K L) t).1) := by
  obtain ⟨a⟩ := nonempty_killedShifted_iso L t
  obtain ⟨a'⟩ := nonempty_killedShifted_iso (hcompComplex K L) t
  obtain ⟨b⟩ := nonempty_hcompComplex_shiftHomComplex_right K
    (hcompComplex L (killedUnitComplex nu t)) t
  obtain ⟨f⟩ := nonempty_homotopyEquiv_shift
    (HomotopyEquiv.ofIso (hcompComplexAssociator K L (killedUnitComplex nu t)).symm) t
  exact ⟨((hcompComplexHomotopyEquiv (.refl _) (HomotopyEquiv.ofIso a)).trans
    ((HomotopyEquiv.ofIso b).trans f)).trans (HomotopyEquiv.ofIso a'.symm)⟩

/-- Two shifts in succession add up. -/
theorem nonempty_killedShifted_killedShifted (s t : ℤ) :
    Nonempty (HomotopyEquiv (killedShifted (killedShifted K s) t).1
      (killedShifted K (s + t)).1) := by
  obtain ⟨a⟩ := nonempty_killedShifted_iso (killedShifted K s) t
  obtain ⟨a'⟩ := nonempty_killedShifted_iso K s
  obtain ⟨a''⟩ := nonempty_killedShifted_iso K (s + t)
  obtain ⟨b⟩ := nonempty_hcompComplex_shiftHomComplex_left
    (hcompComplex K (killedUnitComplex mu s)) (killedUnitComplex mu t) s
  obtain ⟨e⟩ := nonempty_hcompComplex_singleComplex (killedWord (k := k) n [] mu mu rfl s)
    (killedWord n [] mu mu rfl t)
  obtain ⟨e'⟩ := nonempty_killedWord_comp (k := k) (n := n) [] [] mu mu mu rfl rfl rfl s t
  obtain ⟨f⟩ := nonempty_homotopyEquiv_shift
    ((HomotopyEquiv.ofIso (hcompComplexAssociator K _ _)).trans
      (hcompComplexHomotopyEquiv (K := K) (.refl _) (e.trans (singleComplexEquiv e')))) s
  obtain ⟨g⟩ := nonempty_homotopyEquiv_shift
    (((hcompComplexHomotopyEquiv (L := killedUnitComplex mu t) (HomotopyEquiv.ofIso a')
      (.refl _)).trans (HomotopyEquiv.ofIso b)).trans f) t
  exact ⟨((HomotopyEquiv.ofIso a).trans g).trans ((HomotopyEquiv.ofIso
    ((shiftFunctorAdd' _ s t (s + t) rfl).symm.app _)).trans (HomotopyEquiv.ofIso a''.symm))⟩

/-- Shifts of homotopy equivalent complexes. -/
theorem nonempty_killedShifted_congr {K' : BoundedHomComplex (killedWeight (k := k) n lam)
    (killedWeight n mu)} (e : HomotopyEquiv K.1 K'.1) (t : ℤ) :
    Nonempty (HomotopyEquiv (killedShifted K t).1 (killedShifted K' t).1) :=
  nonempty_homotopyEquiv_shift
    ((killedShiftFunctor (k := k) n lam mu t).mapHomotopyEquiv e) t

/-- **The shifts of crossings pass through composites.** -/
theorem nonempty_hcompComplex_killedShifted_add (s t : ℤ) :
    Nonempty (HomotopyEquiv (hcompComplex (killedShifted K s) (killedShifted L t)).1
      (killedShifted (hcompComplex K L) (t + s)).1) := by
  obtain ⟨a⟩ := nonempty_hcompComplex_killedShifted_left K (killedShifted L t) s
  obtain ⟨b⟩ := nonempty_hcompComplex_killedShifted_right K L t
  obtain ⟨c⟩ := nonempty_killedShifted_congr _ b s
  obtain ⟨d⟩ := nonempty_killedShifted_killedShifted (hcompComplex K L) t s
  exact ⟨a.trans (c.trans d)⟩

end Composites

end FoamCat

end
