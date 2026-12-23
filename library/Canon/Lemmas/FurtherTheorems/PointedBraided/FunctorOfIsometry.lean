/-
Braided tensor functors of pointed braided fusion categories from homomorphisms that preserve the
self-braidings.
-/
import Canon.Lemmas.FurtherTheorems.PointedBraided.FunctorIso
import Canon.Lemmas.TensorCat.PointedBraided.Classification
import Canon.Lemmas.TensorCat.PointedBraided.Correspondence
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Braided tensor functors and homomorphisms of the groups of simple objects

Let `C` and `D` be pointed braided fusion categories over an algebraically closed field with groups
of simple objects `x : G → C` and `y : H → D`, whose members braid with themselves by the scalars
`q g` and `r h`.

* `FurtherTheorems.PointedBraided.exists_isTensorFunctor`: for every homomorphism `f : G → H` with
  `r (f g) = q g` some braided tensor functor takes `x g` to `y (f g)`.
-/

namespace FurtherTheorems.PointedBraided

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w v v' u u' t t'

/-- A homomorphism of finite abelian groups that carries one abelian 3-cocycle back to another
induces a braided tensor functor of the categories of graded vector spaces. -/
theorem isTensorFunctor_pushforward {k : Type w} [Field k] {G : Type t} [CommGroup G] [Finite G]
    {H : Type t'} [CommGroup H] [Finite H] {ζ : mulAbelianCocycles₃ G kˣ}
    {ζ' : mulAbelianCocycles₃ H kˣ} (φ : VecG.AbelianCocycleHom ζ ζ') :
    IsTensorFunctor k (VecG.pushforward φ.toCocycleHom) := by
  have := preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k
    (VecG.pushforward φ.toCocycleHom)
  have := preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k
    (VecG.pushforward φ.toCocycleHom)
  exact IsTensorFunctor.of_instances _

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {D : Type u'}
  [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  [IsFusion k D] {G : Type t} [CommGroup G] {x : G → C} {H : Type t'} [CommGroup H] {y : H → D}
  {q : G → kˣ} {r : H → kˣ}

/-- Every homomorphism of the groups of simple objects of two pointed braided fusion categories
that preserves the self-braiding scalars is induced by a braided tensor functor. -/
theorem exists_isTensorFunctor (hx : IsGroupOfSimples x) (hy : IsGroupOfSimples y)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g))
    (hr : ∀ h, (β_ (y h) (y h)).hom = (r h : k) • 𝟙 (y h ⊗ y h)) (f : G →* H)
    (hf : ∀ g, r (f g) = q g) :
    ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor k F ∧
      ∀ g, Nonempty (F.obj (x g) ≅ y (f g)) := by
  have := hx.finite
  have := hy.finite
  obtain ⟨ζ, F, _, hF, hF'⟩ := hx.exists_isBraidedEquivalence_to_vecG (k := k)
  obtain ⟨ζ', F₃, _, hF₃, hF₃'⟩ := hy.exists_isBraidedEquivalence_vecG (k := k)
  let φ : VecG.AbelianCocycleHom (mulAbelianCocycles₃.comap f ζ') ζ' :=
    { toMonoidHom := f
      map_cocycle := fun _ _ _ => rfl
      map_braid := fun _ _ => rfl }
  have hζ' (h : H) : ζ'.1.2 h h = r h := by
    obtain ⟨e, he, hs⟩ := hF₃.exists_mulEquiv_braiding_self
      (VecG.isGroupOfSimples_single k _) hy (VecG.braiding_single_self ζ') hr
    rw [← hs, hy.eq_of_iso ((he h).some.symm ≪≫ (hF₃' h).some)]
  obtain ⟨ψ, hω, hc⟩ := mulAbelianCocycles₃.exists_cochain_of_diag_eq (ζ := ζ)
    (ζ' := mulAbelianCocycles₃.comap f ζ') fun g =>
      (hF.diag_eq_of_fix hx hq hF' g).trans ((hf g).symm.trans (hζ' (f g)).symm)
  obtain ⟨F₁, _, hF₁, hF₁'⟩ := VecG.exists_isBraidedEquivalence_of_cohomologous ψ hω hc
  let : (VecG.pushforward φ.toCocycleHom).Braided := VecG.pushforward_braided φ
  exact ⟨F ⋙ F₁ ⋙ VecG.pushforward φ.toCocycleHom ⋙ F₃, inferInstance,
    hF.1.comp (hF₁.1.comp ((isTensorFunctor_pushforward φ).comp hF₃.1)), fun g =>
      ⟨F₃.mapIso ((VecG.pushforward φ.toCocycleHom).mapIso
        (F₁.mapIso (hF' g).some ≪≫ (hF₁' g).some)) ≪≫ (hF₃' (f g)).some⟩⟩

end FurtherTheorems.PointedBraided
