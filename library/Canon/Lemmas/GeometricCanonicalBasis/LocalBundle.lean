import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal
import Canon.Lemmas.GeometricCanonicalBasis.IrreducibleConstant

/-!
# Direct images of the constant sheaf along bundles

Let `f` be a morphism which is, near every point of the target, a base change of a good morphism
`π`. If the higher direct images of the constant sheaf along `π` are free and the target of `f` is
irreducible, then the higher direct images of the constant sheaf along `f` are free of the same
ranks.

## Main definitions

* `localBaseChanges π`: the morphisms that are locally on the target base changes of `π`.

## Main results

* `nonempty_homology_pushforward_iso_free`: the higher direct images of the constant sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {P S X Y : Scheme.{u}}

/-- The morphisms that are, near every point of the target, base changes of `π`. -/
def localBaseChanges (π : P ⟶ S) : MorphismProperty Scheme.{u} := fun X Y f =>
  ∀ y : Y, ∃ (V X' : Scheme.{u}) (j : V ⟶ Y) (j' : X' ⟶ X) (f' : X' ⟶ V) (u : X' ⟶ P) (v : V ⟶ S),
    IsOpenImmersion j ∧ y ∈ Set.range j ∧ IsPullback j' f' f j ∧ IsPullback u f' π v

/-- Every morphism is locally a base change of itself. -/
theorem localBaseChanges_self (π : P ⟶ S) : localBaseChanges π π := fun y =>
  ⟨S, P, 𝟙 S, 𝟙 P, π, 𝟙 P, 𝟙 S, inferInstance, ⟨y, rfl⟩, .id_horiz π, .id_horiz π⟩

instance (π : P ⟶ S) : (localBaseChanges π).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ g _ _ _} sq h y := by
    obtain ⟨V, X', j, j', f', u, v, _, ⟨x, hx⟩, s₁, s₂⟩ := h (g y)
    obtain ⟨V', X'', i, r, i', f'', l, t₁, t₂, t₃, -⟩ := exists_isPullback_isPullback sq s₁
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback t₁ y x hx.symm
    exact ⟨V', X'', i, i', f'', l ≫ u, r ≫ v, MorphismProperty.of_isPullback t₁.flip ‹_›,
      ⟨z, hz⟩, t₂, t₃.paste_horiz s₂⟩

instance (π : P ⟶ S) : IsZariskiLocalAtTarget (localBaseChanges π) := by
  refine .mk_of_isStableUnderBaseChange fun f 𝒰 h y => ?_
  obtain ⟨n, z, hz⟩ := Scheme.Cover.exists_eq 𝒰 y
  obtain ⟨V, X', j, j', f', u, v, _, ⟨x, hx⟩, s₁, s₂⟩ := h n z
  exact ⟨V, X', j ≫ 𝒰.f n, _, f', u, v, inferInstance, ⟨x, by simp [hx, hz]⟩,
    s₁.paste_horiz (.of_hasPullback f (𝒰.f n)), s₂⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- The cohomology of the direct image of the constant sheaf and base change. -/
noncomputable def pullbackHomologyPushforwardIso {X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (w : g' ≫ f = f' ≫ g)
    [IsIso ((AdicComplex.baseChange w).app (AdicComplex.constant ℓ X))] (n : ℤ) :
    (AdicSheaf.pullback ℓ g).obj ((Plus.homologyFunctor _ n).obj
      ((AdicComplex.pushforward ℓ f).obj (AdicComplex.constant ℓ X))) ≅
        (Plus.homologyFunctor _ n).obj ((AdicComplex.pushforward ℓ f').obj
          (AdicComplex.constant ℓ X')) :=
  (AdicComplex.pullbackHomologyIso ℓ g n).symm.app _ ≪≫ (Plus.homologyFunctor _ n).mapIso
    (asIso ((AdicComplex.baseChange w).app _) ≪≫
      (AdicComplex.pushforward ℓ f').mapIso (AdicComplex.pullbackConstantIso ℓ g'))

/-- Let `f : X ⟶ Y` be, locally on the irreducible scheme `Y`, a base change of finite type of a
good morphism `p`. If a higher direct image of the constant sheaf along `p` is free, then so is the
one along `f`. -/
theorem nonempty_homology_pushforward_iso_free {p : P ⟶ S} (hp : IsGood ℓ k p)
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] {f : X ⟶ Y} [IsNoetherian Y]
    [IrreducibleSpace Y] (hf : ∀ x : Y, ∃ (V X' : Scheme.{u}) (j : V ⟶ Y) (j' : X' ⟶ X)
      (f' : X' ⟶ V) (u : X' ⟶ P) (v : V ⟶ S), IsOpenImmersion j ∧ x ∈ Set.range j ∧
        LocallyOfFiniteType v ∧ QuasiCompact v ∧ IsPullback j' f' f j ∧ IsPullback u f' p v)
    {n : ℤ} {I : Type (u + 1)} [Finite I] (h : Nonempty ((Plus.homologyFunctor _ n).obj
      ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P)) ≅ SheafOfModules.free I)) :
    Nonempty ((Plus.homologyFunctor _ n).obj ((AdicComplex.pushforward ℓ f).obj
      (AdicComplex.constant ℓ X)) ≅ SheafOfModules.free I) := by
  obtain ⟨e⟩ := h
  refine nonempty_iso_free_of_opens fun x => ?_
  obtain ⟨V, X', j, j', f', u, v, _, hx, _, _, s₁, s₂⟩ := hf x
  have := AdicComplex.isIso_baseChange_of_isOpenImmersion s₁ (AdicComplex.constant ℓ X)
  have hc : (AdicComplex.constant ℓ P).IsConstructible := isConstructible_single
    (isConstructible_of_iso unitIsoFree.symm (isConstructible_free PUnit)) 0
  have := hp.isIso_baseChange (.id_horiz p) s₂ s hc
  let F := (Plus.homologyFunctor _ n).obj ((AdicComplex.pushforward ℓ f).obj
    (AdicComplex.constant ℓ X))
  let e' : (AdicSheaf.pullback ℓ j).obj F ≅ SheafOfModules.free I :=
    pullbackHomologyPushforwardIso s₁.w n ≪≫ (pullbackHomologyPushforwardIso s₂.w n).symm ≪≫
      (AdicSheaf.pullback ℓ v).mapIso e ≪≫ pullbackFreeIso _ I
  exact ⟨j.opensRange, hx, j.isoOpensRange_inv_comp ▸ ⟨(AdicSheaf.pullbackComp ℓ _ j).symm.app F ≪≫
    (AdicSheaf.pullback ℓ j.isoOpensRange.inv).mapIso e' ≪≫ pullbackFreeIso _ I⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
