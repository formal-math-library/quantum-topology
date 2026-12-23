import Canon.Export.Higher.RightAnodyne
import Canon.Lemmas.FoundationalLemmas.Cofinal.ContractibleCommas
import Canon.Lemmas.InfinityCat.CofinalStdSimplex
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses

/-!
# Cofinal inclusions and products of cofinal maps

An inclusion of simplicial sets is cofinal exactly when it is right anodyne, and a product of
cofinal maps is cofinal (Lurie, *Higher topos theory*, 4.1.1.3 and 4.1.1.13).

## Main results

* `FurtherTheory.isCofinal_iff_rightAnodyne`
* `FurtherTheory.isCofinal_tensorHom`
* `FurtherTheory.isCofinal_σ_and_not_isCofinal_δ`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat Limits

noncomputable section

namespace FurtherTheory

variable {K L S T X : SSet.{u}}

attribute [local instance] SSet.opFunctor_isEquivalence

/-- The opposite of a right anodyne map is left anodyne. -/
theorem leftAnodyne_op {i : K ⟶ L} (hi : Export.rightAnodyne i) :
    SSet.leftAnodyne (opFunctor.map i) := by
  intro E B q hq
  have := hi _ (isRightFibration_op hq)
  let e := opFunctorCompOpFunctorIso.{u}
  refine ⟨fun {a b} sq => ?_⟩
  have he : opFunctor.map (opFunctor.map i) ≫ e.hom.app L = e.hom.app K ≫ i :=
    e.hom.naturality i
  have sq' : CommSq (e.inv.app K ≫ opFunctor.map a) i (opFunctor.map q)
      (e.inv.app L ≫ opFunctor.map b) := ⟨by
    have he' : i ≫ e.inv.app L = e.inv.app K ≫ opFunctor.map (opFunctor.map i) :=
      e.inv.naturality i
    rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc,
      ← Category.assoc, he']⟩
  refine ⟨⟨⟨opFunctor.preimage (e.hom.app L ≫ sq'.lift), ?_, ?_⟩⟩⟩
  · apply opFunctor.map_injective
    rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, he, Category.assoc,
      sq'.fac_left]
    exact e.hom_inv_id_app_assoc K _
  · apply opFunctor.map_injective
    rw [Functor.map_comp, Functor.map_preimage, Category.assoc, sq'.fac_right]
    exact e.hom_inv_id_app_assoc L _

/-- A right anodyne map is cofinal. -/
theorem isCofinal_of_rightAnodyne {i : K ⟶ L} (hi : Export.rightAnodyne i) : IsCofinal i := by
  have h : IsCofinal (opFunctor.map (opFunctor.map i)) :=
    FoundationalLemmas.Cofinal.isRightCofinal_of_leftAnodyne (leftAnodyne_op hi)
  let e := opFunctorCompOpFunctorIso.{u}
  have he : opFunctor.map (opFunctor.map i) ≫ (e.app L).hom = (e.app K).hom ≫ i :=
    e.hom.naturality i
  rwa [← isCofinal_iso_comp_iff (e.app K), ← he, isCofinal_comp_iso_iff]

/-- A cofinal inclusion is right anodyne: a map on the subobject is homotopic over the base to one
that extends, and homotopies lift along right fibrations. -/
theorem rightAnodyne_of_isCofinal {i : K ⟶ L} [Mono i] (hi : IsCofinal i) :
    Export.rightAnodyne i := by
  intro X T q hq
  refine ⟨fun {a b} sq => ?_⟩
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hq (i ≫ b)
  obtain ⟨c, hc⟩ := (FoundationalLemmas.Cofinal.isHomotopyEquivalence_precomp hi b
    hq).bijective_mapπ₀.2 (SSet.π₀.mk (vertexOfMap a sq.w))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hc.symm
  obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge e
  obtain ⟨M, hM, hMi, -⟩ := exists_homotopy_lift hq i (fst L Δ[1] ≫ b) H (mapOverVertex y)
    (by rw [hH, whiskerRight_fst_assoc]) (by rw [mapOverVertex_comp, ι₁_fst_assoc])
    (h₁.trans (by
      change lift (𝟙 K) _ ≫ (i ▷ _) ≫ y.1 = i ≫ lift (𝟙 L) _ ≫ y.1
      rw [lift_whiskerRight_assoc, comp_lift_assoc, comp_const, Category.id_comp,
        Category.comp_id])).symm
  refine ⟨⟨⟨ι₀ ≫ M, ?_, ?_⟩⟩⟩
  · rw [← ι₀_comp_assoc, hMi, h₀]
    exact (lift_fst_assoc _ _ _).trans (Category.id_comp a)
  · rw [Category.assoc, hM, ι₀_fst_assoc]

/-- **An inclusion is cofinal exactly when it is right anodyne.** -/
theorem isCofinal_iff_rightAnodyne (i : K ⟶ L) [Mono i] : IsCofinal i ↔ Export.rightAnodyne i :=
  ⟨rightAnodyne_of_isCofinal, isCofinal_of_rightAnodyne⟩

theorem ι₀_associator (K B : SSet.{u}) :
    (ι₀ : K ⊗ B ⟶ _) ≫ (α_ K B Δ[1]).hom = K ◁ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  all_goals simp [SSet.ι₀]

theorem ι₁_associator (K B : SSet.{u}) :
    (ι₁ : K ⊗ B ⟶ _) ≫ (α_ K B Δ[1]).hom = K ◁ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  all_goals simp [SSet.ι₁]

/-- Composition with a right fibration is a right fibration on the maps out of `K`. -/
theorem isRightFibration_ihom_map (K : SSet.{u}) {q : X ⟶ T} (hq : InfinityCat.IsRightFibration q) :
    InfinityCat.IsRightFibration ((ihom K).map q) := by
  refine LiftsHomotopiesFromOne.isRightFibration fun B A H g f hg hf hgf => ?_
  have : Mono (K ◁ A.ι) := ⟨fun a b h => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using congrArg (· ≫ fst K B) h)
    ((cancel_mono A.ι).1 (by simpa using congrArg (· ≫ snd K B) h))⟩
  obtain ⟨M, hM, hMA, hM₁⟩ := exists_homotopy_lift hq (K ◁ A.ι)
    ((α_ K B Δ[1]).hom ≫ uncurry H) ((α_ K A Δ[1]).hom ≫ uncurry g) (uncurry f)
    (by rw [Category.assoc, ← uncurry_natural_right, hg, uncurry_natural_left,
      ← associator_naturality_middle_assoc])
    (by rw [← uncurry_natural_right, hf, uncurry_natural_left, ← ι₁_associator, Category.assoc])
    (by rw [← uncurry_natural_left, ← hgf, uncurry_natural_left, ← ι₁_associator, Category.assoc])
  refine ⟨curry ((α_ K B Δ[1]).inv ≫ M), ?_, ?_, ?_⟩
  · rw [← curry_natural_left, associator_inv_naturality_middle_assoc, hMA, Iso.inv_hom_id_assoc,
      curry_uncurry]
  · rw [← curry_natural_left, ← ι₁_associator, Category.assoc, Iso.hom_inv_id_assoc, hM₁,
      curry_uncurry]
  · rw [← curry_natural_right, Category.assoc, hM, Iso.inv_hom_id_assoc, curry_uncurry]

theorem associator_fst (K S M : SSet.{u}) :
    (α_ K S M).hom ≫ K ◁ fst S M = fst (K ⊗ S) M :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

section Product

variable {P : SSet.{u}} {q : X ⟶ K ⊗ T} {π : P ⟶ T} {g : P ⟶ (ihom K).obj X}

/-- The maps over `T` into the sections of `q` along `K` are the maps over `K ⊗ T` into `q`. -/
theorem exists_mapOver_sections_iso (sq : IsPullback g π ((ihom K).map q) ((ihom.coev K).app T))
    (b : S ⟶ T) {b' : K ⊗ S ⟶ K ⊗ T} (hb : K ◁ b = b') :
    ∃ φ : mapOver b π ≅ mapOver b' q,
      (K ⊗ S) ◁ φ.hom ≫ mapOver.ev b' q = (α_ K S _).hom ≫ uncurry (mapOver.ev b π ≫ g) := by
  have h₁ : ((α_ K S _).hom ≫ uncurry (mapOver.ev b π ≫ g)) ≫ q = fst _ _ ≫ b' := by
    rw [Category.assoc, ← uncurry_natural_right, Category.assoc, sq.w,
      reassoc_of% (mapOver.ev_comp b π), ← Category.assoc, uncurry_natural_left, ← hb,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (associator_fst K S _)]
    simp [uncurry_eq]
  have h₂ : curry ((α_ K S _).inv ≫ mapOver.ev b' q) ≫ (ihom K).map q =
      (fst _ _ ≫ b) ≫ (ihom.coev K).app T := by
    rw [← curry_natural_right, Category.assoc, mapOver.ev_comp, ← hb]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc,
      ← associator_fst, Category.assoc, Iso.inv_hom_id_assoc]
    simp [uncurry_eq]
  let Ψ := sq.lift _ _ h₂
  have hΨ : Ψ ≫ g = curry ((α_ K S _).inv ≫ mapOver.ev b' q) := sq.lift_fst _ _ _
  have hΨ' : Ψ ≫ π = fst _ _ ≫ b := sq.lift_snd _ _ _
  let φ := mapOver.curry b' q _ h₁
  let ψ := mapOver.curry b π Ψ hΨ'
  have hφ : (K ⊗ S) ◁ φ ≫ mapOver.ev b' q = (α_ K S _).hom ≫ uncurry (mapOver.ev b π ≫ g) :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  have hψ : S ◁ ψ ≫ mapOver.ev b π = Ψ := mapOver.whiskerLeft_curry_ev _ _ _ _
  refine ⟨⟨φ, ψ, mapOver.hom_ext _ _ (sq.hom_ext ?_ ?_), mapOver.hom_ext _ _ ?_⟩, hφ⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, reassoc_of% hψ, hΨ,
      ← curry_natural_left, associator_inv_naturality_right_assoc, hφ, Iso.inv_hom_id_assoc,
      curry_uncurry, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc,
      whiskerLeft_fst_assoc]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, associator_naturality_right_assoc,
      ← uncurry_natural_left, ← Category.assoc, hψ, hΨ, uncurry_curry, Iso.hom_inv_id_assoc,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Product

/-- The product of a simplicial set with a cofinal map is cofinal. -/
theorem isCofinal_whiskerLeft (K : SSet.{u}) {f : S ⟶ T} (hf : IsCofinal f) :
    IsCofinal (K ◁ f) := by
  intro X q hq
  have sq := IsPullback.of_hasPullback ((ihom K).map q) ((ihom.coev K).app T)
  have hπ := FoundationalLemmas.Cofinal.isRightFibration_of_isPullback sq
    (isRightFibration_ihom_map K hq)
  obtain ⟨φ, hφ⟩ := exists_mapOver_sections_iso sq (𝟙 T) (MonoidalCategory.whiskerLeft_id K T)
  obtain ⟨ψ, hψ⟩ := exists_mapOver_sections_iso sq f rfl
  refine (hf _ _ hπ).of_arrow_iso φ ψ (mapOver.hom_ext _ _ ?_)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, associator_naturality_right_assoc,
    ← uncurry_natural_left, ← Category.assoc, mapOver.whiskerLeft_restrict_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    mapOver.whiskerLeft_restrict_ev, whisker_exchange_assoc, hφ,
    associator_naturality_middle_assoc, ← uncurry_natural_left]

/-- **A product of cofinal maps is cofinal.** -/
theorem isCofinal_tensorHom {S' T' : SSet.{u}} {f : S ⟶ T} (hf : IsCofinal f) {g : S' ⟶ T'}
    (hg : IsCofinal g) : IsCofinal (f ⊗ₘ g) := by
  have h : (β_ S S').hom ≫ S' ◁ f ≫ (β_ S' T).hom ≫ T ◁ g = f ⊗ₘ g := by
    rw [BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc,
      MonoidalCategory.tensorHom_def]
  rw [← h, isCofinal_iso_comp_iff]
  refine FoundationalLemmas.Cofinal.isCofinal_comp (isCofinal_whiskerLeft S' hf) ?_
  rw [isCofinal_iso_comp_iff]
  exact isCofinal_whiskerLeft T hg

/-- Cofinal maps do not cancel on the left: the map from the edge to the point is cofinal, and so
is its composite with the inclusion of the vertex `0`, which is not. -/
theorem isCofinal_σ_and_not_isCofinal_δ :
    IsCofinal (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ∧
      IsCofinal ((stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.σ 0) ∧
        ¬ IsCofinal (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  refine ⟨(isCofinal_stdSimplex_map_iff _).2 rfl, ?_,
    fun h => absurd ((isCofinal_stdSimplex_map_iff _).1 h) (by decide)⟩
  have h : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.σ 0 =
      SSet.stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) :=
    (SSet.stdSimplex.map_comp _ _).symm
  exact h ▸ (isCofinal_stdSimplex_map_iff _).2 rfl

end FurtherTheory
