import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.LanglandsStatement.LocalSystems.PointSmoothPoint
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat

/-!
# Restriction of local systems to tuples on the point

On the curve `Spec k` the entries of every tuple coincide, so a non-empty tuple has the same
neighbourhood as a single point.  Hence restriction to tuples and forgetting of tuples are
isomorphisms, and the spread prestack of `W` is equivalent to `W`, however many labels there are.

## Main results

* `FurtherTheory.isIso_comap`: restriction of a mapping object along isomorphisms is one.
* `FurtherTheory.isIso_restrictToTuple_groundScheme`,
  `FurtherTheory.exists_isEquivalence_spreadPrestack_groundScheme`
* `FurtherTheory.isIso_evaluationPullback_groundScheme`
-/

noncomputable section

namespace FurtherTheory

open LanglandsStatement

section Comap


open InfinityCat.mappingFibration MonoidalCategory CartesianMonoidalCategory

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N : Over S} {N₁ : Over S'}

/-- The map of triples along an isomorphism of squares is an isomorphism. -/
theorem isIso_triplesAlong [IsIso s] (g : (Over.map s).obj N₁ ⟶ N) [IsIso g.left] {K : SSet.{u}}
    (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) : IsIso (triplesAlong s g σ τ h) := by
  have hi : IsIso (pullback.map σ (arrowSource S') τ (arrowSource S) (𝟙 K)
      ((ihom (Δ[1] : SSet.{u})).map s) s (by simp [h]) (map_arrowSource s).symm) := inferInstance
  have hg : N₁.hom ≫ s = g.left ≫ N.hom := (Over.w g).symm
  have e : triplesAlong s g σ τ h =
      pullback.map _ _ _ _ (pullback.map σ (arrowSource S') τ (arrowSource S) (𝟙 K)
        ((ihom (Δ[1] : SSet.{u})).map s) s (by simp [h]) (map_arrowSource s).symm) g.left s
        (by simp only [pullback.map, Category.assoc, pullback.lift_snd_assoc, map_arrowTarget])
        hg := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
      simp [triplesAlong, pullback.map]
  rw [e]
  exact inferInstance

/-- A simplex is determined by its restriction along an isomorphism of squares. -/
theorem comapSimplex_injective [IsIso s] (g : (Over.map s).obj N₁ ⟶ N) [IsIso g.left]
    {W : Over S} {n : SimplexCategoryᵒᵖ} {σ σ' : SSet.stdSimplex.obj n.unop ⟶ S'}
    {x y : MappingSimplex N W n} {hx : σ ≫ s = x.base} {hy : σ' ≫ s = y.base}
    (h : comapSimplex s g σ x hx = comapSimplex s g σ' y hy) : σ = σ' ∧ x = y := by
  obtain rfl : σ = σ' := congrArg Sigma.fst h
  refine ⟨rfl, ?_⟩
  obtain ⟨b, f⟩ := x
  obtain ⟨b', f'⟩ := y
  obtain rfl : σ ≫ s = b := hx
  obtain rfl : σ ≫ s = b' := hy
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)
  have := isIso_triplesAlong s g σ (σ ≫ s) rfl
  refine (cancel_epi (triplesAlong s g σ (σ ≫ s) rfl)).1 ?_
  have h' := congrArg (fun m : (arrowsOut N₁).obj (Over.mk σ) ⟶ (Over.pullback s).obj W =>
    m.left ≫ pullback.fst W.hom s) (eq_of_heq (Sigma.mk.inj h).2)
  exact (pullback.lift_fst _ _ _).symm.trans (h'.trans (pullback.lift_fst _ _ _))

/-- Along an isomorphism of squares each simplex is a restriction. -/
theorem exists_comapSimplex_eq [IsIso s] (g : (Over.map s).obj N₁ ⟶ N) [IsIso g.left]
    {W : Over S} {n : SimplexCategoryᵒᵖ}
    (y : MappingSimplex N₁ ((Over.pullback s).obj W) n) :
    ∃ (x : MappingSimplex N W n) (h : y.base ≫ s = x.base),
      comapSimplex s g y.base x h = y := by
  have := isIso_triplesAlong s g y.base (y.base ≫ s) rfl
  refine ⟨MappingSimplex.mk (y.base ≫ s) (Over.homMk
    (U := (arrowsOut N).obj (Over.mk (y.base ≫ s)))
    (inv (triplesAlong s g y.base (y.base ≫ s) rfl) ≫ y.map.left ≫ pullback.fst W.hom s) ?_),
    rfl, ?_⟩
  · refine (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq _).2 ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (Over.w y.map)).trans
      (triplesAlong_hom s g y.base _ rfl).symm)
  · obtain ⟨σ, f⟩ := y
    refine congrArg (MappingSimplex.mk σ) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
    · exact (pullback.lift_fst _ _ _).trans (IsIso.hom_inv_id_assoc _ _)
    · exact (pullback.lift_snd _ _ _).trans (Over.w f).symm

/-- Restriction of a mapping object along an isomorphism of squares is an isomorphism. -/
theorem isIso_comap [IsIso s] (g : (Over.map s).obj N₁ ⟶ N) [IsIso g.left] (W : Over S) :
    IsIso (comap s g W) := by
  suffices h : IsIso (comap s g W).left by
    have : IsIso ((Over.forget _).map (comap s g W)) := h
    exact isIso_of_reflects_iso _ (Over.forget _)
  have : ∀ n, IsIso ((comap s g W).left.app n) := by
    intro n
    rw [isIso_iff_bijective]
    constructor
    · intro p q hpq
      obtain ⟨h₁, h₂⟩ := comapSimplex_injective s g (W := W)
        (hx := pairBase_comp s p) (hy := pairBase_comp s q) hpq
      refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
      · refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact h₂
      · refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact SSet.yonedaEquiv.symm.injective h₁
    · intro y
      obtain ⟨x, h, e⟩ := exists_comapSimplex_eq s g (W := W) y
      let v := pullback.lift (f := (mappingFibration N W).hom) (g := s) (SSet.yonedaEquiv.symm x)
        (MappingSimplex.base (N := N₁) (W := (Over.pullback s).obj W) y)
        (SSet.yonedaEquiv.injective (by
          exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ x)).trans
            (congrArg SSet.yonedaEquiv h.symm))))
      refine ⟨SSet.yonedaEquiv v, Eq.trans ?_ e⟩
      refine comapSimplex_congr s g (SSet.yonedaEquiv.injective ?_) ?_
      · rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp]
        exact congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)
      · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
          (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))
  exact NatIso.isIso_of_isIso_app _

end Comap

variable {k : Type u} [CommRing k]

/-- The elements of a functor with one-element values form the base. -/
theorem isIso_nerveElements_hom {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}}
    (r : S ⟶ nerve B) (F : B ⥤ Type (u + 1)) [∀ b, Unique (F.obj b)] :
    IsIso (nerveElements r F).hom := by
  let I : B ⥤ F.Elements :=
    { obj := fun R => ⟨R, default⟩
      map := fun f => CategoryOfElements.homMk _ _ f (Subsingleton.elim _ _)
      map_id := fun _ => CategoryOfElements.ext F _ _ rfl
      map_comp := fun _ _ => CategoryOfElements.ext F _ _ rfl }
  have hv : ∀ (a b : F.Elements) (h : a = b),
      (eqToHom h : a ⟶ b).val = eqToHom (congrArg Sigma.fst h) := by
    rintro a _ rfl
    rfl
  have hI : CategoryOfElements.π F ⋙ I = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun ⟨R, x⟩ => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))
      fun a b f => CategoryOfElements.ext F _ _ (by
        rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, hv, hv]
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have : IsIso (nerveMap (CategoryOfElements.π F)) := by
    refine ⟨nerveMap I, ?_, ?_⟩
    · ext n (x : ComposableArrows F.Elements n.unop.len)
      exact (CategoryTheory.Functor.assoc x _ _).trans ((congrArg (x ⋙ ·) hI).trans x.comp_id)
    · rfl
  exact inferInstanceAs (IsIso (pullback.fst r (nerveMap (CategoryOfElements.π F))))

variable (k) in
/-- The scheme `Spec k` over itself. -/
abbrev groundScheme : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)

/-- On `Spec k` there is exactly one tuple over each algebra. -/
theorem isIso_tuplesDeRham_proj (ι : Type u) : IsIso (tuplesDeRham (groundScheme k) ι).proj := by
  have : ∀ R, Unique ((tupleFunctor (groundScheme k) ι).obj R) := fun R =>
    { default := ULift.up fun _ => Over.mkIdTerminal.from _
      uniq := fun a => ULift.ext _ _ (funext fun _ => Over.mkIdTerminal.hom_ext _ _) }
  exact isIso_nerveElements_hom _ _

/-- On `Spec k` a non-empty tuple has exactly one incidence. -/
theorem isIso_incidenceDeRham_hom_groundScheme (ι : Type u) [Nonempty ι] :
    IsIso (incidenceDeRham (groundScheme k) ι).hom := by
  have h : ∀ R, Unique ((incidenceFunctor (groundScheme k) ι).obj R) := fun R =>
    { default := ULift.up ⟨(fun _ => Over.mkIdTerminal.from _, Over.mkIdTerminal.from _),
        fun _ => ⟨Classical.arbitrary ι, rfl⟩⟩
      uniq := fun a => ULift.ext _ _ (Subtype.ext (Prod.ext
        (funext fun _ => Over.mkIdTerminal.hom_ext _ _) (Over.mkIdTerminal.hom_ext _ _))) }
  have hN := isIso_nerveElements_hom (animatedAlgebras.reducedPiZero k)
    (incidenceFunctor (groundScheme k) ι)
  have := isIso_tuplesDeRham_proj (k := k) ι
  have : IsIso ((incidenceDeRham (groundScheme k) ι).hom ≫
      (tuplesDeRham (groundScheme k) ι).proj) :=
    (Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k) _)).symm ▸ hN
  exact IsIso.of_isIso_comp_right _ (tuplesDeRham (groundScheme k) ι).proj

/-- A map of prestacks that is an isomorphism over animated algebras is one of prestacks. -/
theorem isIso_of_hom {Y Y' : Prestack k} (f : Y ⟶ Y') (hf : IsIso f.hom) : IsIso f :=
  ⟨ObjectProperty.homMk (inv f.hom), ObjectProperty.hom_ext _ (IsIso.hom_inv_id f.hom),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id f.hom)⟩

/-- On `Spec k` restriction of a local system to a non-empty tuple is an isomorphism. -/
theorem isIso_restrictToTuple_groundScheme (W : Prestack k) (ι : Type u) [Nonempty ι] :
    IsIso (restrictToTuple (groundScheme k) W ι) := by
  have := isIso_tuplesDeRham_proj (k := k) ι
  have := isIso_incidenceDeRham_hom_groundScheme (k := k) ι
  have := isIso_schemeDeRham_proj k
  have : IsIso ((incidencePoint (groundScheme k) ι).left ≫
      (schemeDeRham (groundScheme k)).obj.hom) :=
    (Over.w (incidencePoint (groundScheme k) ι)).symm ▸
      inferInstanceAs (IsIso ((incidenceDeRham (groundScheme k) ι).hom ≫ _))
  have : IsIso (incidencePoint (groundScheme k) ι).left :=
    IsIso.of_isIso_comp_right _ (schemeDeRham (groundScheme k)).obj.hom
  have := isIso_comap (tuplesDeRham (groundScheme k) ι).proj (incidencePoint (groundScheme k) ι)
    W.obj
  refine isIso_of_hom _ ?_
  exact inferInstanceAs (IsIso ((Over.map (tuplesDeRham (groundScheme k) ι).proj).map
    (mappingFibration.comap (tuplesDeRham (groundScheme k) ι).proj
      (incidencePoint (groundScheme k) ι) W.obj)))

/-- On `Spec k` forgetting the tuple is an isomorphism. -/
theorem isIso_forgetTuple_groundScheme (W : Prestack k) (ι : Type u) :
    IsIso (forgetTuple (groundScheme k) W ι) := by
  have := isIso_tuplesDeRham_proj (k := k) ι
  have : IsIso (Prestack.Hom.points (forgetTuple (groundScheme k) W ι)) :=
    inferInstanceAs (IsIso (pullback.fst (localSystems (groundScheme k) W).proj
      (tuplesDeRham (groundScheme k) ι).proj))
  have : IsIso ((Over.forget (animatedAlgebras k)).map (forgetTuple (groundScheme k) W ι).hom) :=
    this
  exact isIso_of_hom _ (isIso_of_reflects_iso _ (Over.forget (animatedAlgebras k)))

/-- Pullback of sheaves along an isomorphism is an isomorphism. -/
theorem isIso_underlyingPullback [Algebra ℚ k] {Y Y' : Prestack k} (f : Y ⟶ Y') [IsIso f] :
    IsIso (Prestack.underlyingPullback f) :=
  ⟨Prestack.underlyingPullback (inv f),
    by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
    by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩

/-- On `Spec k` the spread of `W` over a non-empty set of labels is equivalent to `W`:
the entries of a tuple are one point. -/
theorem exists_isEquivalence_spreadPrestack_groundScheme (W : Prestack k) (ι : Type u)
    [Nonempty ι] :
    ∃ e : W.points ⟶ (spreadPrestack (groundScheme k) W ι).points,
      InfinityCat.IsEquivalence e := by
  obtain ⟨τ, hτ⟩ := exists_isEquivalence_localSystems k W
  have := isIso_forgetTuple_groundScheme W ι
  have := isIso_restrictToTuple_groundScheme W ι
  refine ⟨τ.left ≫ Prestack.Hom.points (inv (forgetTuple (groundScheme k) W ι) ≫
    restrictToTuple (groundScheme k) W ι), hτ.comp ?_⟩
  have : IsIso (Prestack.Hom.points (inv (forgetTuple (groundScheme k) W ι) ≫
      restrictToTuple (groundScheme k) W ι)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget (animatedAlgebras k)).map
      (inv (forgetTuple (groundScheme k) W ι) ≫ restrictToTuple (groundScheme k) W ι)))
  exact InfinityCat.isEquivalence_of_isIso _

/-- On `Spec k` every pullback along restriction to tuples is an isomorphism, for every target. -/
theorem isIso_evaluationTransformation_groundScheme [Algebra ℚ k] (W : Prestack k) :
    IsIso (evaluationTransformation (groundScheme k) W) := by
  have : ∀ I, IsIso ((evaluationTransformation (groundScheme k) W).app I) := fun I =>
    have := (ULift.down I).nonempty
    have := isIso_restrictToTuple_groundScheme W (ULift.down I).carrier
    isIso_underlyingPullback _
  exact NatIso.isIso_of_isIso_app _

/-- An isomorphism of diagrams of restrictions gives an isomorphism of families. -/
theorem isIso_restrictionFamilyMap {I : Type (u + 1)} [SmallCategory I]
    {D D' : I ⥤ SSet.{u + 1}} (α : D ⟶ D') [IsIso α] : IsIso (restrictionFamilyMap α) := by
  refine ⟨restrictionFamilyMap (inv α), ?_, ?_⟩
  · change restrictionFamilyMap (α ≫ inv α) = _
    rw [IsIso.hom_inv_id]
    rfl
  · change restrictionFamilyMap (inv α ≫ α) = _
    rw [IsIso.inv_hom_id]
    rfl

/-- On `Spec k` the map of families `ev^*` is an isomorphism, for every target. -/
theorem isIso_evaluationPullback_groundScheme [Algebra ℚ k] (W : Prestack k) :
    IsIso (evaluationPullback (groundScheme k) W) :=
  have := isIso_evaluationTransformation_groundScheme W
  isIso_restrictionFamilyMap (evaluationTransformation (groundScheme k) W)

end FurtherTheory
