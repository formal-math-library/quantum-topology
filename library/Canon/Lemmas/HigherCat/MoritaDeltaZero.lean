import Canon.HigherCat.MoritaDelta
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.AlgUpleUnique
import Canon.Lemmas.HigherCat.MoritaDeltaTrivial
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.TruthValuesPullback

/-!
# The Morita `Δ⁰`-object: no further tensor product

For `m = 0` the category `Δ⁰_{/J}` is a point, so a family indexed by it is one simplex of
`C'`, and the base map of the powers is the projection.  If every degenerate edge of `C'` is
coCartesian for `p'`, which holds for every inner fibration by a theorem of Joyal that is not
proved here, and holds for the map of nerves of any functor, the power of `p'` is `C'` itself,
over the base.  So the `Δ⁰`-object of composite algebras of `p'` is the uple space of composite
algebras of `p'`.

## Main results

* `InfinityCat.sliceBase_zero`: the base map of the powers is the second projection.
* `InfinityCat.slicePowerZeroIso`: the power of `p'` is isomorphic to `C'` over the base.
* `HigherCat.isAlgUple_of_isAlgDelta_zero`, `HigherCat.isAlgDelta_zero_const`: the
  `Δ⁰`-object of composite algebras and the uple space of composite algebras determine each
  other.
* `HigherCat.isHigherMoritaCategory_of_isMoritaDelta_zero`, `HigherCat.isMoritaDelta_zero_const_iff`:
  the values of a Morita `Δ⁰`-object of `p'` are the Morita categories of `p'`.
* `InfinityCat.isCoCartesianEdge_nerveMap_σ_zero`: degenerate edges of a nerve are coCartesian
  for the map of nerves of any functor.
* `InfinityCat.PropFam.isCoCartesianEdge_snd_σ_zero`: degenerate edges of a pullback of the
  truth values are coCartesian.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### The category `Δ⁰` and its slices are points -/

/-- The category `Δ⁰` has one object. -/
instance subsingleton_deltaN_zero : Subsingleton (DeltaN.{u} 0) :=
  ⟨fun _ _ => ULift.ext _ _ (funext fun k => k.elim0)⟩

/-- The category `Δ⁰` has one morphism. -/
instance subsingleton_hom_deltaN_zero (X Y : DeltaN.{u} 0) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => funext fun k => k.elim0⟩

/-- The category `Δ⁰_{/J}` has one object. -/
instance subsingleton_over_deltaN_zero (J : Fin 0 → SimplexCategory) :
    Subsingleton (Over (DeltaN.of.{u} J)) :=
  ⟨fun a b => by
    obtain ⟨l, ⟨⟨⟩⟩, f⟩ := a
    obtain ⟨l', ⟨⟨⟩⟩, f'⟩ := b
    obtain rfl : l = l' := Subsingleton.elim _ _
    obtain rfl : f = f' := Subsingleton.elim _ _
    rfl⟩

/-- The category `Δ⁰_{/J}` has one morphism. -/
instance subsingleton_hom_over_deltaN_zero (J : Fin 0 → SimplexCategory)
    (a b : Over (DeltaN.of.{u} J)) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

/-- The simplices of the nerve of a category with at most one object and at most one morphism
between two objects are equal. -/
instance subsingleton_nerve_obj (P : Type u) [Category.{0} P] [Subsingleton P]
    [∀ x y : P, Subsingleton (x ⟶ y)] (Δ : SimplexCategoryᵒᵖ) :
    Subsingleton ((nerve P).obj Δ) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- The nerve of the opposite of `Δ⁰_{/J}` has one simplex in each degree. -/
instance subsingleton_over_zero_obj (J : Fin 0 → SimplexCategory) (Δ : SimplexCategoryᵒᵖ) :
    Subsingleton ((NDelta.over.{u} J).obj Δ) :=
  subsingleton_nerve_obj _ Δ

/-! ### Degenerate edges of a nerve -/

/-- A degenerate edge of the nerve of a category is coCartesian for the map of nerves of any
functor: it is the edge of an identity morphism. -/
theorem isCoCartesianEdge_nerveMap_σ_zero {E B : Type u} [Category.{v} E] [Category.{v} B]
    (P : E ⥤ B) (c : (nerve E) _⦋0⦌) :
    IsCoCartesianEdge (nerveMap P) ((nerve E).σ 0 c) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective c
  rw [σ_zero_nerveEquiv_symm, isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w hw
  refine ⟨g, ⟨?_, Category.id_comp g⟩, fun h hh => ?_⟩
  · rw [← hw, P.map_id, Category.id_comp]
  · rw [← hh.2, Category.id_comp]

/-- A degenerate edge of a pullback of the truth values along the map of nerves of a functor to
pointed finite sets is coCartesian over the nerve of the source of the functor. -/
theorem PropFam.isCoCartesianEdge_snd_σ_zero {B : Type u} [Category.{0} B] {Φ : B ⥤ FinPtd.{u}}
    {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {r : C ⟶ nerve B}
    (sq : IsPullback t r PropFam.proj.{u} (PropFam.baseMap Φ)) (c : C _⦋0⦌) :
    IsCoCartesianEdge r (C.σ 0 c) := by
  rw [PropFam.isCoCartesianEdge_snd_iff sq, SSet.σ_naturality_apply]
  exact isCoCartesianEdge_nerveMap_σ_zero PropFam.index _

/-! ### Simplicial sets of maps out of a point -/

section PointLike

variable (X : SSet.{u}) (a : 𝟙_ SSet.{u} ⟶ X)

/-- The constant maps with a given value, evaluated at a vertex, give the value back. -/
theorem curry_snd_evAt (C : SSet.{u}) : MonoidalClosed.curry (snd X C) ≫ evAt a C = 𝟙 C := by
  rw [evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, whiskerRight_snd,
    ← leftUnitor_hom, Iso.inv_hom_id]

variable [∀ Δ, Subsingleton (X.obj Δ)]

/-- Two maps into a simplicial set with at most one simplex in each degree are equal. -/
theorem hom_ext_of_subsingleton {Y : SSet.{u}} (f g : Y ⟶ X) : f = g := by
  ext Δ y
  exact Subsingleton.elim _ _

/-- A map out of a simplicial set with at most one simplex in each degree is the constant map
at the value that it takes at a vertex. -/
theorem evAt_curry_snd (C : SSet.{u}) :
    evAt a C ≫ MonoidalClosed.curry (snd X C) = 𝟙 ((ihom X).obj C) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd, MonoidalClosed.uncurry_id_eq_ev, evAt]
  have key : snd X ((ihom X).obj C) ≫ (λ_ _).inv ≫ a ▷ (ihom X).obj C = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hom_ext_of_subsingleton X _ _
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, ← leftUnitor_hom, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (snd _ _), key, Category.id_comp]

/-- Evaluation at a vertex of a simplicial set with at most one simplex in each degree is
natural in the target. -/
theorem map_comp_evAt {C D : SSet.{u}} (φ : C ⟶ D) :
    (ihom X).map φ ≫ evAt a D = evAt a C ≫ φ :=
  calc (ihom X).map φ ≫ evAt a D
      = (evAt a C ≫ MonoidalClosed.curry (snd X C)) ≫ (ihom X).map φ ≫ evAt a D := by
        rw [evAt_curry_snd, Category.id_comp]
    _ = evAt a C ≫ (MonoidalClosed.curry (snd X C) ≫ (ihom X).map φ) ≫ evAt a D := by
        simp only [Category.assoc]
    _ = evAt a C ≫ φ := by
        rw [curry_snd_comp_map, Category.assoc, curry_snd_evAt, Category.comp_id]

end PointLike

/-! ### The base map for no further tensor product -/

/-- Concatenation with the empty family is the first projection. -/
theorem DeltaN.append_zero (n : ℕ) :
    DeltaN.append.{u} n 0 = CategoryTheory.Prod.fst (DeltaN.{u} n) (DeltaN.{u} 0) := by
  change DeltaN.ofFactors (DeltaN.appendFactor.{u} n 0) =
    DeltaN.ofFactors fun j => CategoryTheory.Prod.fst (DeltaN.{u} n) (DeltaN.{u} 0) ⋙
      DeltaN.coord j
  refine congrArg DeltaN.ofFactors (funext fun j => ?_)
  exact Fin.addCases (motive := fun j => DeltaN.appendFactor.{u} n 0 j =
      CategoryTheory.Prod.fst (DeltaN.{u} n) (DeltaN.{u} 0) ⋙ DeltaN.coord j)
    (fun i => by unfold DeltaN.appendFactor; rw [Fin.addCases_left]; rfl) (fun i => i.elim0) j

/-- For `m = 0` the base map of the powers is the second projection. -/
theorem sliceBase_zero (n : ℕ) (J : Fin 0 → SimplexCategory) :
    sliceBase.{u} n J = snd (NDelta.over.{u} J) (NDelta.{u} n) := by
  unfold sliceBase
  rw [DeltaN.append_zero]
  rfl

/-! ### The power for no further tensor product -/

section Zero

variable {n : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} n) (J : Fin 0 → SimplexCategory)

/-- The vertex of the nerve of the opposite of `Δ⁰_{/J}`, as a map from the unit. -/
noncomputable def overZeroPt : 𝟙_ SSet.{u} ⟶ NDelta.over.{u} J :=
  (unitHomEquiv _).symm (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} J)))))

/-- If every degenerate edge is coCartesian, every map from the nerve of the opposite of
`Δ⁰_{/J}` sends every edge to a coCartesian edge: that nerve has only degenerate edges. -/
theorem isCoCartesianEdge_app_over_zero
    (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c)) (M : NDelta.over.{u} J ⟶ C')
    (ed : (NDelta.over.{u} J) _⦋1⦌) : IsCoCartesianEdge p' (M.app _ ed) := by
  have hed : ed = (NDelta.over.{u} J).σ 0 ((NDelta.over.{u} J).δ 0 ed) := Subsingleton.elim _ _
  have hM : M.app _ ((NDelta.over.{u} J).σ 0 ((NDelta.over.{u} J).δ 0 ed)) =
      C'.σ 0 (M.app _ ((NDelta.over.{u} J).δ 0 ed)) :=
    NatTrans.naturality_apply M _ _
  rw [hed, hM]
  exact hdeg _

/-- For `m = 0` the families in the power of `p'` lie over the constant maps at their image in
the base. -/
theorem slicePower_zero_ι_fst_comp :
    (slicePower (m := 0) n p' J).ι ≫ fst _ _ ≫ (ihom (NDelta.over.{u} J)).map p' =
      (slicePower (m := 0) n p' J).ι ≫ snd _ _ ≫
        MonoidalClosed.curry (snd (NDelta.over.{u} J) (NDelta.{u} n)) := by
  have h := slicePower_ι_fst_comp (m := 0) p' J
  rw [sliceBase_zero] at h
  exact h

/-- For `m = 0`, the family of constant maps at a simplex of `C'`, with its image in the base,
lies in the power of `p'`, if every degenerate edge of `C'` is coCartesian. -/
theorem range_le_slicePower_zero (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c)) :
    Subcomplex.range (lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p') ≤
      slicePower (m := 0) n p' J := by
  have heq : lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p' ≫ fst _ _ ≫
      (ihom (NDelta.over.{u} J)).map p' =
      lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p' ≫ snd _ _ ≫
        MonoidalClosed.curry (sliceBase.{u} n J) := by
    rw [lift_fst_assoc, lift_snd_assoc, sliceBase_zero, curry_snd_comp_map]
  rintro Δ _ ⟨c, rfl⟩
  refine ⟨?_, fun v ed => isCoCartesianEdge_app_over_zero p' J hdeg _ ed⟩
  change ((lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p' ≫ fst _ _ ≫
      (ihom (NDelta.over.{u} J)).map p').app Δ c) =
    ((lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p' ≫ snd _ _ ≫
      MonoidalClosed.curry (sliceBase.{u} n J)).app Δ c)
  rw [heq]

/-- For `m = 0`, evaluation at the vertex of the nerve of the opposite of `Δ⁰_{/J}` carries
the projection of the power of `p'` to `p'`. -/
theorem slicePower_zero_ι_fst_evAt_comp :
    (slicePower (m := 0) n p' J).ι ≫ fst _ _ ≫ evAt (overZeroPt.{u} J) C' ≫ p' =
      slicePower.proj (m := 0) n p' J :=
  calc (slicePower (m := 0) n p' J).ι ≫ fst _ _ ≫ evAt (overZeroPt.{u} J) C' ≫ p'
      = ((slicePower (m := 0) n p' J).ι ≫ fst _ _ ≫ (ihom (NDelta.over.{u} J)).map p') ≫
          evAt (overZeroPt.{u} J) (NDelta.{u} n) := by
        rw [← map_comp_evAt]
        simp only [Category.assoc]
    _ = (slicePower (m := 0) n p' J).ι ≫ snd _ _ := by
        rw [slicePower_zero_ι_fst_comp, Category.assoc, Category.assoc, curry_snd_evAt,
          Category.comp_id]

/-- For `m = 0` the power of `p'` is `C'` itself, if every degenerate edge of `C'` is
coCartesian: the isomorphism evaluates a family at the vertex of the nerve of the opposite of
`Δ⁰_{/J}`, and its inverse sends a simplex to the constant family. -/
noncomputable def slicePowerZeroIso (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c)) :
    (slicePower (m := 0) n p' J : SSet.{u}) ≅ C' where
  hom := (slicePower (m := 0) n p' J).ι ≫ fst _ _ ≫ evAt (overZeroPt.{u} J) C'
  inv := Subcomplex.lift (lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p')
    (range_le_slicePower_zero p' J hdeg)
  hom_inv_id := by
    rw [← cancel_mono (slicePower (m := 0) n p' J).ι, Category.assoc, Category.assoc,
      Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, evAt_curry_snd,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd]
      exact slicePower_zero_ι_fst_evAt_comp p' J
  inv_hom_id := by
    rw [Subcomplex.lift_ι_assoc, lift_fst_assoc, curry_snd_evAt]

/-- The isomorphism from the power of `p'` for `m = 0` to `C'` lies over the base. -/
theorem slicePowerZeroIso_hom_comp
    (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c)) :
    (slicePowerZeroIso p' J hdeg).hom ≫ p' = slicePower.proj (m := 0) n p' J := by
  rw [← slicePower_zero_ι_fst_evAt_comp p' J]
  simp only [slicePowerZeroIso, Category.assoc]

/-- The inverse of the isomorphism from the power of `p'` for `m = 0` to `C'`, followed by the
inclusion of the power, is the constant family with its image in the base. -/
theorem slicePowerZeroIso_inv_ι (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c)) :
    (slicePowerZeroIso p' J hdeg).inv ≫ (slicePower (m := 0) n p' J).ι =
      lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p' :=
  Subcomplex.lift_ι _ (range_le_slicePower_zero p' J hdeg)

end Zero

end InfinityCat

namespace HigherCat

open InfinityCat

variable {n : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} n)

/-- Two families of objects of the simplex category indexed by the empty type have one
morphism between them. -/
instance subsingleton_hom_fin_zero (J J' : Fin 0 → SimplexCategory) : Subsingleton (J ⟶ J') :=
  ⟨fun _ _ => funext fun k => k.elim0⟩

/-- For `m = 0` the value of the `Δ⁰`-object of composite algebras of `p'` is the uple space of
composite algebras of `p'` itself, if every degenerate edge of `C'` is coCartesian. -/
theorem isAlgUple_of_isAlgDelta_zero
    (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c))
    {Y : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsAlgDelta n 0 p' Y) (J : Fin 0 → SimplexCategory) : IsAlgUple p' (Y.obj (op J)) := by
  obtain ⟨ι, hι⟩ := hY
  have h1 : IsAlgUple (slicePower.proj (m := 0) n p' J) (Y.obj (op J)) :=
    isAlgUple_of_range_eq_image (slicePower (m := 0) n p' J) _ (ι.app (op J)) (hι J)
  exact (isAlgUple_iff_of_iso_over (slicePowerZeroIso p' J hdeg)
    (slicePowerZeroIso_hom_comp p' J hdeg) _).1 h1

/-- For `m = 0` the constant functor at the uple space of composite algebras of `p'` is the
`Δ⁰`-object of composite algebras of `p'`, if every degenerate edge of `C'` is coCartesian. -/
theorem isAlgDelta_zero_const (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c))
    {Y₀ : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsAlgUple p' Y₀) :
    IsAlgDelta n 0 p' ((Functor.const _).obj Y₀) := by
  obtain ⟨ι₀, hι₀⟩ := hY
  refine ⟨{ app := fun J => ι₀ ≫ (algAmbient n).map
              (lift (MonoidalClosed.curry (snd (NDelta.over.{u} J.unop) C')) p')
            naturality := ?_ }, fun J K => ?_⟩
  · intro J J' f
    obtain rfl : J = J' := Subsingleton.elim _ _
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp
  · have hι₁ : IsAlgEmbedding (slicePower.proj (m := 0) n p' J)
        (ι₀ ≫ (algAmbient n).map (slicePowerZeroIso p' J hdeg).inv) :=
      hι₀.comp_iso_over (slicePowerZeroIso p' J hdeg).symm
        (iso_symm_over _ (slicePowerZeroIso_hom_comp p' J hdeg))
    have hfac : ι₀.app (op K) ≫ ((algAmbient n).map
        (lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p')).app (op K) =
        (ι₀ ≫ (algAmbient n).map (slicePowerZeroIso p' J hdeg).inv).app (op K) ≫
          ((algAmbient n).map (slicePower (m := 0) n p' J).ι).app (op K) := by
      rw [← slicePowerZeroIso_inv_ι p' J hdeg, Functor.map_comp]
      rfl
    have hm := (hι₁ K).1
    have hm' := mono_algAmbient_map_app (slicePower (m := 0) n p' J).ι (op K)
    refine ⟨?_, ?_⟩
    · change Mono (ι₀.app (op K) ≫ ((algAmbient n).map
          (lift (MonoidalClosed.curry (snd (NDelta.over.{u} J) C')) p')).app (op K))
      rw [hfac]
      exact mono_comp _ _
    · refine (congrArg Subcomplex.range hfac).trans ?_
      rw [Subcomplex.range_comp, (hι₁ K).2]
      rfl

/-- For `m = 0` every value of a Morita `Δ⁰`-object of `p'` is a Morita category of `p'`
itself, if every degenerate edge of `C'` is coCartesian. -/
theorem isHigherMoritaCategory_of_isMoritaDelta_zero
    (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c))
    {B : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaDelta n 0 p' B) (J : Fin 0 → SimplexCategory) :
    IsHigherMoritaCategory p' (B.obj (op J)) := by
  obtain ⟨hp, hg, Y, i, hY, hi⟩ := h
  exact ⟨hp, hg, Y.obj (op J), i.app (op J), isAlgUple_of_isAlgDelta_zero p' hdeg hY J,
    hi (op J)⟩

/-- For `m = 0` the constant functor at `X` is a Morita `Δ⁰`-object of `p'` exactly when `X`
is a Morita category of `p'`, if every degenerate edge of `C'` is coCartesian. -/
theorem isMoritaDelta_zero_const_iff (hdeg : ∀ c : C' _⦋0⦌, IsCoCartesianEdge p' (C'.σ 0 c))
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsMoritaDelta n 0 p' ((Functor.const _).obj X) ↔
      IsHigherMoritaCategory p' X := by
  refine ⟨fun h => isHigherMoritaCategory_of_isMoritaDelta_zero p' hdeg h fun k => k.elim0, ?_⟩
  rintro ⟨hp, hg, Y, i, hY, hi⟩
  exact ⟨hp, hg, (Functor.const _).obj Y, { app := fun _ => i }, isAlgDelta_zero_const p' hdeg hY,
    fun _ => hi⟩

end HigherCat
