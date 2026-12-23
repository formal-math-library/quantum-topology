import Canon.Lemmas.LanglandsSatake.Fibre.PushCover
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections

/-!
# Constant objects and restriction to points

Over a base `S` on which the inverse image from the point is fully faithful, as over an affine
space, the constant objects form a triangulated class and inverse image to a rational point is
bijective on their morphisms. By adjunction and a mate the same holds for the morphisms into an
object with constant direct image, and a product with the base has constant direct image.

## Main results

* `LanglandsSatake.bijective_map_mate`: bijectivity along adjunctions with an invertible mate.
* `LanglandsSatake.isIso_mateApp`: the mate is invertible by Kashiwara's equivalence.
* `LanglandsSatake.bijective_pull_map_of_push`: restriction to the fibre over a point.
* `LanglandsSatake.bijective_pull_map_of_constant`: restriction to a point.
* `LanglandsSatake.constant_push_of_product`: products with the base.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace LanglandsSatake

section Mate

variable {B : Type*} [Category B] {B₀ : Type*} [Category B₀] {E : Type*} [Category E]
  {E₀ : Type*} [Category E₀] {L : B ⥤ E} {R : E ⥤ B} (adj : L ⊣ R) {L₀ : B₀ ⥤ E₀} {R₀ : E₀ ⥤ B₀}
  (adj₀ : L₀ ⊣ R₀) {T : B ⥤ B₀} {T' : E ⥤ E₀} (τ : T ⋙ L₀ ⟶ L ⋙ T')

/-- The mate `R ⋙ T ⟶ T' ⋙ R₀` at an object. -/
def mateApp (K : E) : T.obj (R.obj K) ⟶ R₀.obj (T'.obj K) :=
  adj₀.homEquiv _ _ (τ.app (R.obj K) ≫ T'.map (adj.counit.app K))

/-- Restriction followed by the mate is restriction after the adjunction. -/
theorem homEquiv_comp_map (A : B) (K : E) (f : L.obj A ⟶ K) :
    adj₀.homEquiv _ _ (τ.app A ≫ T'.map f) =
      T.map (adj.homEquiv _ _ f) ≫ mateApp adj adj₀ τ K := by
  rw [mateApp, ← adj₀.homEquiv_naturality_left]
  congr 1
  have h := τ.naturality (adj.homEquiv _ _ f)
  simp only [Functor.comp_obj, Functor.comp_map] at h
  rw [← Category.assoc, h, Category.assoc, ← T'.map_comp]
  congr 2
  rw [adj.homEquiv_unit, L.map_comp, Category.assoc, adj.counit_naturality,
    ← Category.assoc, adj.left_triangle_components, Category.id_comp]

/-- **Bijectivity along adjunctions.** If `T` is bijective on the maps from `A` to `R K` and the
mate at `K` is invertible, `f ↦ τ ≫ T' f` is bijective on the maps from `L A` to `K`. -/
theorem bijective_map_mate (A : B) (K : E) [IsIso (mateApp adj adj₀ τ K)]
    (h : Function.Bijective (fun g : A ⟶ R.obj K => T.map g)) :
    Function.Bijective (fun f : L.obj A ⟶ K => τ.app A ≫ T'.map f) := by
  let e : (T.obj A ⟶ T.obj (R.obj K)) ≃ (T.obj A ⟶ R₀.obj (T'.obj K)) :=
    (Iso.refl _).homCongr (asIso (mateApp adj adj₀ τ K))
  refine (Equiv.comp_bijective _ (adj₀.homEquiv _ _)).1 ?_
  have he : (adj₀.homEquiv _ _) ∘ (fun f : L.obj A ⟶ K => τ.app A ≫ T'.map f) =
      e ∘ (fun g : A ⟶ R.obj K => T.map g) ∘ adj.homEquiv _ _ := funext fun f => by
    refine (homEquiv_comp_map adj adj₀ τ A K f).trans ?_
    simp [e, Iso.homCongr]
  rw [he]
  exact e.bijective.comp (h.comp (adj.homEquiv _ _).bijective)

/-- **Invertibility of the mate.** Let `T` and `T'` have fully faithful left adjoints `J` and
`J'`, as inverse images along closed immersions do, and let `L (J X)` be in the image of `J'`.
Then the mate of an invertible `τ` is invertible. -/
theorem isIso_mateApp {J : B₀ ⥤ B} (aJ : J ⊣ T) {J' : E₀ ⥤ E} (aJ' : J' ⊣ T') [IsIso aJ.unit]
    [IsIso aJ'.unit] [IsIso τ] (hes : ∀ A, J'.essImage (L.obj (J.obj A))) (K : E) :
    IsIso (mateApp adj adj₀ τ K) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun A => ?_
  obtain ⟨Y, ⟨i⟩⟩ := hes A
  let φ := L₀.map (aJ.unit.app A) ≫ τ.app (J.obj A)
  have : IsIso φ := inferInstance
  let Φ : (L.obj (J.obj A) ⟶ K) → (L₀.obj A ⟶ T'.obj K) := fun f => φ ≫ T'.map f
  have hΦ : Function.Bijective Φ := by
    let E₁ := ((i.homCongr (Iso.refl K)).symm.trans (aJ'.homEquiv Y K)).trans
      ((asIso (φ ≫ T'.map i.inv ≫ inv (aJ'.unit.app Y))).symm.homCongr (Iso.refl (T'.obj K)))
    refine (congrArg Function.Bijective (funext fun f => ?_)).mp E₁.bijective
    simp only [E₁, Φ, Equiv.trans_apply, Iso.homCongr, Iso.symm_inv, Iso.symm_hom, asIso_hom,
      Iso.refl_hom, Iso.refl_inv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Adjunction.homEquiv_unit,
      Category.comp_id, Category.assoc, IsIso.inv_hom_id_assoc, Functor.map_comp]
    rw [← T'.map_comp_assoc, i.inv_hom_id, T'.map_id, Category.id_comp]
  let e := (aJ.homEquiv A (R.obj K)).symm.trans (adj.homEquiv _ _).symm
  have he : (fun h : A ⟶ T.obj (R.obj K) => h ≫ mateApp adj adj₀ τ K) =
      adj₀.homEquiv _ _ ∘ Φ ∘ e := funext fun h => by
    dsimp [e, Φ, φ]
    rw [Category.assoc, adj₀.homEquiv_naturality_left, homEquiv_comp_map adj adj₀ τ,
      Equiv.apply_symm_apply, ← Category.assoc, ← Adjunction.homEquiv_unit,
      Equiv.apply_symm_apply]
  rw [he]
  exact (adj₀.homEquiv _ _).bijective.comp (hΦ.comp e.bijective)

end Mate

open ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {S : SmoothVariety k}

/-- The objects pulled back from the point. -/
def constantObjects (S : SmoothVariety k) : ObjectProperty (H S) :=
  (O.pull (toPoint S)).essImage

instance : (constantObjects O S).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((O.pull (toPoint S)).essImage.IsClosedUnderIsomorphisms)

/-- The constant objects form a triangulated class. -/
theorem isTriangulated_constantObjects [(O.pull (toPoint S)).Full] :
    (constantObjects O S).IsTriangulated :=
  inferInstanceAs ((O.pull (toPoint S)).essImage.IsTriangulated)

/-- **Restriction to a point** is bijective on the maps between constant objects. -/
theorem bijective_pull_map_of_constant [(O.pull (toPoint S)).Full]
    [(O.pull (toPoint S)).Faithful] (a : point ⟶ S) {A B : H S} (hA : constantObjects O S A)
    (hB : constantObjects O S B) : Function.Bijective (fun f : A ⟶ B => (O.pull a).map f) := by
  obtain ⟨V, ⟨eA⟩⟩ := hA
  obtain ⟨W, ⟨eB⟩⟩ := hB
  let F := O.pull (toPoint S)
  let G := O.pull a
  let i : F ⋙ G ≅ 𝟭 (H point) :=
    (O.pullComp a (toPoint S)).some ≪≫ eqToIso (congrArg O.pull (hom_ext_point _ _)) ≪≫
      (O.pull_id point).some
  have hF : (F ⋙ G).FullyFaithful := (Functor.FullyFaithful.id (H point)).ofIso i.symm
  have hb : Function.Bijective (fun g : F.obj V ⟶ F.obj W => G.map g) :=
    (Equiv.bijective_comp ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv) _).1
      hF.homEquiv.bijective
  have he : (fun f : A ⟶ B => G.map f) =
      ((G.mapIso eA).homCongr (G.mapIso eB)) ∘ (fun g => G.map g) ∘ (eA.homCongr eB).symm := by
    funext f
    simp [Iso.homCongr]
  rw [he]
  exact ((G.mapIso eA).homCongr (G.mapIso eB)).bijective.comp
    (hb.comp (eA.homCongr eB).symm.bijective)

/-- **Restriction to the fibre over a point.** In a cartesian square with `g` a closed immersion,
let the direct images along `f` and `f'` have the shifted inverse images as left adjoints. If
inverse image along `g` is bijective on the maps from `A` to `f_* K`, then inverse image along
`g'` is bijective on the maps from `f^! A` shifted to `K`. -/
theorem bijective_pull_map_of_push {X Y W V : SmoothVariety k} (g' : V ⟶ X) (f' : V ⟶ W)
    (f : X ⟶ Y) (g : W ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    [IsClosedImmersion (toSchemeHom g')]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) (n : ℤ)
    (adj : O.pull f ⋙ shiftFunctor (H X) n ⊣ O.push f)
    (adj₀ : O.pull f' ⋙ shiftFunctor (H V) n ⊣ O.push f') (A : H Y) (K : H X)
    (hA : Function.Bijective (fun x : A ⟶ (O.push f).obj K => (O.pull g).map x)) :
    Function.Bijective (fun x : ((O.pull f).obj A)⟦n⟧ ⟶ K => (O.pull g').map x) := by
  have hc : f' ≫ g = g' ≫ f := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w.symm)
  let τ : O.pull g ⋙ O.pull f' ⋙ shiftFunctor (H V) n ≅
      (O.pull f ⋙ shiftFunctor (H X) n) ⋙ O.pull g' :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((O.pullComp f' g).some ≪≫ eqToIso (congrArg O.pull hc) ≪≫
        (O.pullComp g' f).some.symm) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((O.pull g').commShiftIso n).symm ≪≫
      (Functor.associator _ _ _).symm
  let bJ := (O.bangIsoPush_of_isClosedImmersion g).some
  let bJ' := (O.bangIsoPush_of_isClosedImmersion g').some
  have := (O.pushFullyFaithful_of_isClosedImmersion g).full
  have := (O.pushFullyFaithful_of_isClosedImmersion g).faithful
  have := (O.pushFullyFaithful_of_isClosedImmersion g').full
  have := (O.pushFullyFaithful_of_isClosedImmersion g').faithful
  have : (O.bang g).Full := Functor.Full.of_iso bJ.symm
  have : (O.bang g).Faithful := Functor.Faithful.of_iso bJ.symm
  have : (O.bang g').Full := Functor.Full.of_iso bJ'.symm
  have : (O.bang g').Faithful := Functor.Faithful.of_iso bJ'.symm
  have := isIso_mateApp adj adj₀ τ.hom (O.bangAdj g) (O.bangAdj g') (fun B =>
    ⟨((O.pull f').obj B)⟦n⟧, ⟨bJ'.app _ ≪≫ ((O.push g').commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (((O.baseChange f' g' g f h.flip).some.app B).symm ≪≫
        (O.pull f).mapIso (bJ.app B).symm)⟩⟩) K
  have hb : Function.Bijective (fun x => τ.hom.app A ≫ (O.pull g').map x) :=
    bijective_map_mate adj adj₀ τ.hom A K hA
  refine (Equiv.comp_bijective _ (Iso.homCongr (τ.app A) (Iso.refl ((O.pull g').obj K))).symm).1 ?_
  exact (congrArg Function.Bijective (funext fun x => by
    simp [Iso.homCongr])).mp hb

/-- **A product with the base has constant direct image.** For a cartesian square over the point
with projections `p : V ⟶ S` and `q : V ⟶ Y` the direct image to `S` of the inverse image of an
object of `Y` is constant. -/
theorem constant_push_of_product {Y V : SmoothVariety k} (q : V ⟶ Y) (p : V ⟶ S)
    (h : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint Y))
      (toSchemeHom (toPoint S))) (M : H Y) :
    constantObjects O S ((O.push p).obj ((O.pull q).obj M)) :=
  ⟨(O.push (toPoint Y)).obj M, ⟨(O.baseChange q p (toPoint Y) (toPoint S) h).some.app M⟩⟩

/-- If an object over `Z` is the direct image of one from `V`, the direct image to `S` is that
from `V`. -/
theorem prop_push_of_comp (P : ObjectProperty (H S)) [P.IsClosedUnderIsomorphisms]
    {V Z : SmoothVariety k} (ι : V ⟶ Z) (π : Z ⟶ S) {p : V ⟶ S} (hp : ι ≫ π = p) (N : H V)
    {M : H Z} (e : M ≅ (O.push ι).obj N) (hN : P ((O.push p).obj N)) :
    P ((O.push π).obj M) := by
  subst hp
  exact P.prop_of_iso ((O.push π).mapIso e).symm
    (P.prop_of_iso ((O.pushComp ι π).some.app N).symm hN)

end LanglandsSatake
