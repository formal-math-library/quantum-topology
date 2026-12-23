import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.FurtherTheory.AnimatedColimits.SolutionSet
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Small colimits of animated algebras

A cocone on a small diagram of animated algebras is a transformation from a small diagram of spaces
to the restriction of a product-preserving one, so it factors through a cocone of bounded size.
With small limits this gives small colimits (Lurie, *Higher topos theory*, Proposition 5.5.8.10).

## Main results

* `FurtherTheory.AnimatedColimits.hasColimitsOfShape`: small colimits of animated algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat DerivedGeometry CoherentNerve.Subdiagram

namespace FurtherTheory.AnimatedColimits

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable (k : Type u) [CommRing k]

/-- **Animated algebras have small colimits.** -/
theorem hasColimitsOfShape {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    InfinityCat.HasColimitsOfShape K (animatedAlgebras k) := fun q => by
  let I := opIndex (PolynomialAlgebraCat k)
  have hI : ∀ n, Small.{u} (I.obj n) := small_opIndex _
  have hJ : ∀ n, Small.{u} ((I ⊗ K).obj n) := fun n =>
    small_of_injective (β := I.obj n × K.obj n) (f := fun x => (x.1, x.2))
      fun x y h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let P : ULift.{u} (PolynomialAlgebraCat k × PolynomialAlgebraCat k) →
      ProductShape (PolynomialAlgebraCat k) := fun t =>
    ⟨_, _, _, t.down.1.inl t.down.2, t.down.1.inr t.down.2⟩
  let pt : PUnit.{u + 1} → PolynomialAlgebraCat k := fun _ => ⟨0⟩
  let i := animatedAlgebras.ι k
  have hi : IsFullInclusion i := SSet.isFullInclusion_infinityCat_fullSubcomplex _
  have := hi.mono
  obtain ⟨V, hV, hbound⟩ := exists_bounded_transformations (fst I K) P pt hJ (uncurry (q ≫ i))
  let M : Set ((animatedAlgebras k) _⦋0⦌) := {t | ∀ a, objAt (SSet.homOfVertex t.1) a ∈ V}
  have : Small.{u} M := by
    have := small_diagrams hI V
    refine small_of_injective (β := {p : I ⟶ SimplicialNerve InfinityCat.Kan.{u} //
      ∀ a, objAt p a ∈ V}) (f := fun t => ⟨SSet.homOfVertex t.1.1, t.2⟩) fun t t' h => ?_
    refine Subtype.ext (Subtype.ext ?_)
    rw [← SSet.diagramVertex_homOfVertex_eq t.1.1, ← SSet.diagramVertex_homOfVertex_eq t'.1.1]
    exact congrArg SSet.diagramVertex (congrArg Subtype.val h)
  refine exists_isColimitCocone_of_solutionSet hK (hasSmallFillers k) (hasSmallLimits k) q M
    fun c d h₀ h₁ => ?_
  have hd := (InfinityCat.vertex_mem_fullSubcomplex_iff d.1).1 d.2
  obtain ⟨p', -, Q, R, hV', hP', hpt', -, -, Q₀, Q₁, -, R₁, R₀', R₁'⟩ :=
    hbound (SSet.homOfVertex d.1) ((α_ I K Δ[1]).hom ≫ uncurry (c ≫ i)) (by
      rw [← h₀, Category.assoc, uncurry_natural_left]
      rfl) (by
      rw [← uncurry_const_homOfVertex, show SSet.const d.1 = SSet.const d ≫ i from
        (const_comp d i).symm, ← h₁, Category.assoc, uncurry_natural_left]
      rfl) (fun t => hd.2 _ _) fun _ => hd.1
  let t : (animatedAlgebras k) _⦋0⦌ :=
    ⟨SSet.diagramVertex (X := SSet.infinityCategoryOfSpaces.{u}) p',
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
        ((congrArg (IsProductPreservingAlgebra k) (SSet.homOfVertex_diagramVertex_eq
          (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr
            ⟨hpt' PUnit.unit, fun A B => hP' ⟨(A, B)⟩⟩)⟩
  have ht : t ∈ M := fun a => (congrArg (fun q => objAt q a ∈ V)
    (SSet.homOfVertex_diagramVertex_eq (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr (hV' a)
  have hQ : ∀ (j : Fin 2) (z : (animatedAlgebras k) _⦋0⦌),
      lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Q = SSet.homOfVertex z.1 →
        i.app _ z = (curry Q).app _ (stdSimplex.obj₀Equiv.symm j) := fun j z hz => by
    rw [← SSet.diagramVertex_homOfVertex_eq ((curry Q).app _ _), SSet.homOfVertex_curry_app, hz,
      SSet.diagramVertex_homOfVertex_eq]
    rfl
  have hQ₀ := hQ 0 t (Q₀.trans (SSet.homOfVertex_diagramVertex_eq p').symm)
  have hQ₁ := hQ 1 d Q₁
  obtain ⟨u, hu⟩ : ∃ u : Δ[1] ⟶ animatedAlgebras k, u ≫ i = curry Q :=
    hi.exists_lift (curry Q) fun v => by
      obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective v
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      exacts [⟨t, hQ₀⟩, ⟨d, hQ₁⟩]
  have hu' : ∀ (j : Fin 2) (z : (animatedAlgebras k) _⦋0⦌),
      i.app _ z = (curry Q).app _ (stdSimplex.obj₀Equiv.symm j) →
        u.app _ (stdSimplex.obj₀Equiv.symm j) = z := fun j z hz => hi.app_injective
    ((congrArg (fun f => f.app _ (stdSimplex.obj₀Equiv.symm j)) hu).trans hz.symm)
  let F : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (ihom I).obj SSet.infinityCategoryOfSpaces.{u} :=
    curry ((α_ I (K ⊗ Δ[1]) Δ[1]).inv ≫ ((α_ I K Δ[1]).inv ▷ Δ[1]) ≫ R)
  have F₁ : ι₁ ≫ F = c ≫ i := by
    refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    refine (cancel_epi (α_ I K Δ[1]).hom).1 (Eq.trans ?_ R₁)
    rfl
  have F₀ : (ι₀ ▷ Δ[1]) ≫ F = fst K Δ[1] ≫ q ≫ i := by
    refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    refine (cancel_epi (α_ I K Δ[1]).hom).1 (Eq.trans ?_ (R₀'.trans ?_))
    · rfl
    · rw [uncurry_natural_left]
      rfl
  have Fu : (ι₁ ▷ Δ[1]) ≫ F = snd K Δ[1] ≫ u ≫ i := by
    refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    refine (cancel_epi (α_ I K Δ[1]).hom).1 (Eq.trans ?_ (R₁'.trans ?_))
    · rfl
    · rw [uncurry_natural_left, hu, uncurry_curry]
      rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ animatedAlgebras k, φ ≫ i = F :=
    hi.exists_lift F fun v => by
      obtain ⟨⟨a, s⟩, z⟩ := v
      obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective s
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · refine ⟨q.app _ a, ?_⟩
        exact (congrArg (fun f => f.app (op ⦋0⦌) (a, z)) F₀).symm
      · refine ⟨u.app _ z, ?_⟩
        exact (congrArg (fun f => f.app (op ⦋0⦌) (a, z)) Fu).symm
  refine ⟨t, ht, SSet.Edge.mk (SSet.yonedaEquiv u) ?_ ?_, φ, ?_, ?_, ?_⟩
  · exact (δ_yonedaEquiv_eq_app u 1).trans (hu' 0 t hQ₀)
  · exact (δ_yonedaEquiv_eq_app u 0).trans (hu' 1 d hQ₁)
  · rw [← cancel_mono i, Category.assoc, hφ, F₁]
  · rw [← cancel_mono i, Category.assoc, hφ, F₀, Category.assoc]
  · rw [← cancel_mono i, Category.assoc, hφ, Fu, constEdge, Category.assoc]
    exact congrArg (fun v => snd K Δ[1] ≫ v ≫ i) (Equiv.symm_apply_apply SSet.yonedaEquiv u).symm

end FurtherTheory.AnimatedColimits
