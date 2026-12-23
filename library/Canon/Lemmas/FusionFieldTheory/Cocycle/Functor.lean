/-
Tensor functors from graded vector spaces of a finite extension onto twisted ones.
-/
import Canon.Lemmas.FusionFieldTheory.Cocycle.Trivialization
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# Graded vector spaces map onto twisted graded vector spaces

Over an algebraically closed field, every `Vec_G^ω` of a finite group `G` receives a tensor
functor from `Vec_E` with trivial associator, for a finite group `E` mapping onto `G`; the
functor is essentially surjective.

* `FusionFieldTheory.isTensorFunctor_pushforward`: change of group is a tensor functor.
* `FusionFieldTheory.exists_surjective_isTensorFunctor_vecG`: the functor onto `Vec_G^ω`.
-/

universe u v w

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology

/-- Change of group between categories of graded vector spaces of finite groups is a tensor
functor. -/
theorem isTensorFunctor_pushforward {k : Type u} [Field k] {H : Type v} [Group H] [Finite H]
    {G : Type w} [Group G] [Finite G] {ωH : mulCocycles₃ H kˣ} {ωG : mulCocycles₃ G kˣ}
    (φ : VecG.CocycleHom ωH ωG) : IsTensorFunctor k (VecG.pushforward φ) :=
  ⟨inferInstance, inferInstance, inferInstance,
    preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k _,
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

/-- Change of group along a surjection is essentially surjective. -/
theorem essSurj_pushforward {k : Type u} [Field k] {H : Type v} [Group H]
    {G : Type w} [Group G] {ωH : mulCocycles₃ H kˣ} {ωG : mulCocycles₃ G kˣ}
    (φ : VecG.CocycleHom ωH ωG) (hφ : Function.Surjective φ.toMonoidHom) :
    (VecG.pushforward φ).EssSurj :=
  ⟨fun X => (VecG.essImage_pushforward_iff φ X).2 fun _ => hφ _⟩

/-- Over an algebraically closed field, every `Vec_G^ω` of a finite group `G` is the target of an
essentially surjective tensor functor from `Vec_E`, with trivial associator, for a finite group
`E` with a surjection `p` onto `G`; on objects it relabels degrees along `p`. Moreover a
2-cochain on `G` is a coboundary when its pullback along `p` is one, and a character of `E` of
square one on the kernel of `p` comes from `G` up to one of square one, and `p` kills the centre
of `E`. -/
theorem exists_surjective_isTensorFunctor_vecG {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ) :
    ∃ (E : Type (max u v)) (_ : Group E) (_ : Finite E) (p : E →* G)
      (F : VecG k (1 : mulCocycles₃ E kˣ) ⥤ VecG k ω) (_ : F.Monoidal),
      Function.Surjective p ∧ IsTensorFunctor k F ∧ F.EssSurj ∧
        (∀ X, F.obj X = VecG.Obj.of k ω X.ι fun i => p (X.deg i)) ∧
        (∀ (β : G → G → kˣ) (μ : E → kˣ), (∀ a b, μ a * μ b = β (p a) (p b) * μ (a * b)) →
          ∃ ρ : G → kˣ, ∀ g g', β g g' * ρ (g * g') = ρ g * ρ g') ∧
        (∀ f : E →* kˣ, (∀ e, p e = 1 → f e ^ 2 = 1) →
          ∃ (ε : E →* kˣ) (ρ : G →* kˣ), (∀ e, ε e ^ 2 = 1) ∧ ∀ e, f e = ε e * ρ (p e)) ∧
        ∀ e ∈ Subgroup.center E, p e = 1 := by
  obtain ⟨E, hE, hfin, p, φ, hp, hφ, hinf, hsq, hcen⟩ :=
    exists_finite_surjective_comap_eq_coboundary ω
  let _ := VecG.relabelMonoidal (ω := (1 : mulCocycles₃ E kˣ)) (ω' := mulCocycles₃.comap p ω) φ hφ
  have := essSurj_pushforward (VecG.CocycleHom.ofComap (k := k) p ω) hp
  exact ⟨E, hE, hfin, p,
    VecG.relabel (mulCocycles₃.comap p ω) ⋙ VecG.pushforward (VecG.CocycleHom.ofComap p ω),
    inferInstance, hp,
    (IsTensorFunctor.of_isEquivalence _).comp (isTensorFunctor_pushforward _), inferInstance,
    fun _ => rfl, hinf, hsq, hcen⟩

end FusionFieldTheory
