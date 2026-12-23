import Canon.Lemmas.GeometricCanonicalBasis.BaseChangeShift
import Canon.Lemmas.GeometricCanonicalBasis.Duality.DirectSum

/-!
# Base change from duality

Let `f : P ⟶ S` be a bundle of projective lines and `f'` its base change along `g : S' ⟶ S`. Duality
says that the projection from `f_* f^* N` to a complement of `N` makes `f_*` left adjoint to a shift
of `f^*`. If this is true for `f` and `f'`, then the base change map `g^* f_* K ⟶ f'_* g'^* K` is an
isomorphism.

## Main results

* `bijective_mate_app_comp_of_isDirectSum`: base change maps and duality in the language of adjoint
  functors.
* `AdicComplex.isIso_baseChange_of_duality`: the base change map.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Adjunction

variable {S P S' P' : Type*} [Category* S] [Category* P] [Category* S'] [Category* P']
  {L : S ⥤ P} {R : P ⥤ S} (adj : L ⊣ R) {L' : S' ⥤ P'} {R' : P' ⥤ S'} (adj' : L' ⊣ R')
  {A : S ⥤ S'} {B : S' ⥤ S} (adjB : A ⊣ B) {A' : P ⥤ P'} {B' : P' ⥤ P} (adjB' : A' ⊣ B')
  (σ : B' ⋙ R ≅ R' ⋙ B)

/-- Let composition with `t` and `t'` identify morphisms `K ⟶ L (B N)` with morphisms `R K ⟶ T` and
morphisms `A' K ⟶ L' N` with morphisms `R' (A' K) ⟶ T'`. If `t` and `t'` are compatible, then
composition with the base change morphism identifies morphisms `R' (A' K) ⟶ T'` with morphisms
`A (R K) ⟶ T'`. -/
theorem bijective_mate_app_comp {K : P} {N : S'} {T : S} {T' : S'} {t : R.obj (L.obj (B.obj N)) ⟶ T}
    {t' : R'.obj (L'.obj N) ⟶ T'} (κ : B.obj T' ≅ T) [IsIso ((mate adj' adj σ.inv).app N)]
    (h : Function.Bijective fun u : K ⟶ L.obj (B.obj N) => R.map u ≫ t)
    (h' : Function.Bijective fun u : A'.obj K ⟶ L'.obj N => R'.map u ≫ t')
    (ht : R.map ((mate adj' adj σ.inv).app N) ≫ σ.hom.app (L'.obj N) ≫ B.map t' ≫ κ.hom = t) :
    Function.Bijective fun u : R'.obj (A'.obj K) ⟶ T' => (mate adjB' adjB σ.hom).app K ≫ u := by
  have key (u : A'.obj K ⟶ L'.obj N) :
      adjB.homEquiv _ _ ((mate adjB' adjB σ.hom).app K ≫ R'.map u ≫ t') ≫ κ.hom =
        R.map (adjB'.homEquiv _ _ u ≫ inv ((mate adj' adj σ.inv).app N)) ≫ t := by
    have h₁ := unit_app_comp_map_mate_app adjB' adjB σ.hom K
    have h₂ := σ.hom.naturality u
    rw [← ht, ← R.map_comp_assoc]
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.comp_obj, Functor.comp_map,
      Functor.id_obj, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at *
    rw [reassoc_of% h₁, ← reassoc_of% h₂]
  have h₁ : Function.Bijective fun u : A'.obj K ⟶ L'.obj N =>
      R.map (adjB'.homEquiv _ _ u ≫ inv ((mate adj' adj σ.inv).app N)) ≫ t := by
    refine h.comp (Function.Bijective.comp (g := (· ≫ inv ((mate adj' adj σ.inv).app N))) ?_
      (adjB'.homEquiv K (L'.obj N)).bijective)
    exact ⟨fun _ _ h => (cancel_mono (inv ((mate adj' adj σ.inv).app N))).1 h,
      fun v => ⟨v ≫ (mate adj' adj σ.inv).app N, by simp⟩⟩
  simp only [← key] at h₁
  refine (Function.Bijective.of_comp_iff _ h').1 ?_
  refine (Function.Bijective.of_comp_iff' (f := fun v => adjB.homEquiv _ _ v ≫ κ.hom) ?_ _).1 h₁
  refine Function.Bijective.comp (g := (· ≫ κ.hom)) ?_ (adjB.homEquiv _ _).bijective
  exact ⟨fun _ _ h => (cancel_mono κ.hom).1 h, fun v => ⟨v ≫ κ.inv, by simp⟩⟩

variable [Preadditive S] [Preadditive S'] [HasBinaryBiproducts S] [HasBinaryBiproducts S']
  [B.Additive]

/-- The projections to the second summands are compatible with base change if the inclusions of the
second summands are. -/
theorem map_mate_app_comp_directSumSnd {N : S'} {T : S} {T' : S'} {ξ : T ⟶ R.obj (L.obj (B.obj N))}
    {ξ' : T' ⟶ R'.obj (L'.obj N)} (κ : B.obj T' ≅ T) [IsDirectSum (adj.unit.app (B.obj N)) ξ]
    [IsDirectSum (adj'.unit.app N) ξ']
    (hξ : κ.hom ≫ ξ ≫ R.map ((mate adj' adj σ.inv).app N) ≫ σ.hom.app (L'.obj N) = B.map ξ') :
    R.map ((mate adj' adj σ.inv).app N) ≫ σ.hom.app (L'.obj N) ≫
      B.map (directSumSnd (adj'.unit.app N) ξ') ≫ κ.hom =
        directSumSnd (adj.unit.app (B.obj N)) ξ := by
  have h₁ := unit_app_comp_map_mate_app adj' adj σ.inv N
  have := isDirectSum_map (adj'.unit.app N) ξ' B
  have h₂ := comp_directSumSnd_eq (adj.unit.app (B.obj N)) ξ (B.map (adj'.unit.app N)) (B.map ξ')
    (a := 𝟙 _) (b := κ.inv) (g := R.map ((mate adj' adj σ.inv).app N) ≫ σ.hom.app (L'.obj N))
    (by
      simp only [Functor.id_obj, Functor.comp_obj] at h₁ ⊢
      rw [reassoc_of% h₁]
      simp) (by rw [← hξ, Iso.inv_hom_id_assoc])
  rw [map_directSumSnd, ← Category.assoc, ← Category.assoc, h₂, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Let `K ⟶ L (B N)` and `A' K ⟶ L' N` correspond to morphisms from `R K` and `R' (A' K)` to all
complements of the units of the adjunctions. Then composition with the base change morphism
identifies morphisms from `R' (A' K)` to a complement with morphisms from `A (R K)`. -/
theorem bijective_mate_app_comp_of_isDirectSum {K : P} {N : S'} {T' : S'}
    (v' : T' ⟶ R'.obj (L'.obj N)) [IsDirectSum (adj'.unit.app N) v']
    [IsIso ((mate adj' adj σ.inv).app N)]
    (h : ∀ {T : S} (v : T ⟶ R.obj (L.obj (B.obj N))) [IsDirectSum (adj.unit.app (B.obj N)) v],
      Function.Bijective fun u : K ⟶ L.obj (B.obj N) =>
        R.map u ≫ directSumSnd (adj.unit.app (B.obj N)) v)
    (h' : Function.Bijective fun u : A'.obj K ⟶ L'.obj N =>
      R'.map u ≫ directSumSnd (adj'.unit.app N) v') :
    Function.Bijective fun u : R'.obj (A'.obj K) ⟶ T' => (mate adjB' adjB σ.hom).app K ≫ u := by
  let e : R.obj (L.obj (B.obj N)) ≅ B.obj (R'.obj (L'.obj N)) :=
    R.mapIso (asIso ((mate adj' adj σ.inv).app N)) ≪≫ σ.app (L'.obj N)
  have he : adj.unit.app (B.obj N) ≫ e.hom = B.map (adj'.unit.app N) := by
    have h₁ := unit_app_comp_map_mate_app adj' adj σ.inv N
    simp only [Functor.id_obj, Functor.comp_obj] at h₁
    simp [e, reassoc_of% h₁]
  have hv : IsDirectSum (adj.unit.app (B.obj N)) (B.map v' ≫ e.inv) := by
    rw [← isDirectSum_iff_comp _ _ e.hom]
    simp only [he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact isDirectSum_map _ _ _
  refine bijective_mate_app_comp adj adj' adjB adjB' σ (Iso.refl _) (h (B.map v' ≫ e.inv)) h'
    (map_mate_app_comp_directSumSnd adj adj' σ (Iso.refl _) ?_)
  simp [e]

end Adjunction

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {S P S' P' : Scheme.{u}} {g' : P' ⟶ P} {f : P ⟶ S} {f' : P' ⟶ S'}
  {g : S' ⟶ S}

/-- The comparison of the two direct images in a commutative square, read backwards, is that of the
transposed square. -/
theorem pushforwardSquareIso_symm (w : g' ≫ f = f' ≫ g) :
    (pushforwardSquareIso (ℓ := ℓ) w).symm = pushforwardSquareIso w.symm := by
  ext1
  simp [pushforwardSquareIso, pushforwardComp', ← Category.assoc]

/-- Let `f_*` and `f'_*` be left adjoint to shifts of `f^*` and `f'^*` at `K` and `g'^* K`, by the
projections to complements of the units. Then the base change map `g^* f_* K ⟶ f'_* g'^* K` is an
isomorphism. -/
theorem isIso_baseChange_of_duality (w : g' ≫ f = f' ≫ g) {m : ℤ} {K : AdicComplex ℓ P}
    {G : ObjectProperty (AdicComplex ℓ S')} [G.IsStableUnderShift ℤ]
    (h : ∀ N, G N → ∀ (T : AdicComplex ℓ S) (v : T ⟶ _)
      [IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app ((pushforward ℓ g).obj N)) v],
      Function.Bijective fun u : K ⟶ (pullback ℓ f).obj ((pushforward ℓ g).obj N) =>
        (pushforward ℓ f).map u ≫ directSumSnd ((pullbackPushforwardAdjunction ℓ f).unit.app _) v)
    (h' : ∀ N, G N → ∃ (v : N⟦m⟧ ⟶ _)
      (_ : IsDirectSum ((pullbackPushforwardAdjunction ℓ f').unit.app N) v),
      Function.Bijective fun u : (pullback ℓ g').obj K ⟶ (pullback ℓ f').obj N =>
        (pushforward ℓ f').map u ≫ directSumSnd ((pullbackPushforwardAdjunction ℓ f').unit.app _) v)
    (hw : ∀ N, G N → IsIso ((baseChange w.symm).app N))
    (hK : G ((pullback ℓ g).obj ((pushforward ℓ f).obj K)))
    (hK' : G ((pushforward ℓ f').obj ((pullback ℓ g').obj K))) : IsIso ((baseChange w).app K) := by
  have hσ : (pushforwardSquareIso (ℓ := ℓ) w).inv = (pushforwardSquareIso w.symm).hom :=
    congrArg Iso.hom (pushforwardSquareIso_symm w)
  have key (N : AdicComplex ℓ S') (hN : G N) : Function.Bijective
      fun u : (pushforward ℓ f').obj ((pullback ℓ g').obj K) ⟶ N => (baseChange w).app K ≫ u := by
    have hN' : G (N⟦-m⟧) := G.le_shift (-m) _ hN
    obtain ⟨v', _, hv'⟩ := h' _ hN'
    have h₁ := hw _ hN'
    rw [baseChange_eq, ← hσ] at h₁
    have h₃ := bijective_mate_app_comp_of_isDirectSum (pullbackPushforwardAdjunction ℓ f)
      (pullbackPushforwardAdjunction ℓ f') (pullbackPushforwardAdjunction ℓ g)
      (pullbackPushforwardAdjunction ℓ g') (pushforwardSquareIso w) v' (h _ hN' _) hv'
    rw [← baseChange_eq] at h₃
    let e : N⟦-m⟧⟦m⟧ ≅ N := (shiftFunctorCompIsoId _ (-m) m (neg_add_cancel m)).app N
    refine ⟨fun a b hab => (cancel_mono e.inv).1 (h₃.1 ?_), fun v => ?_⟩
    · simpa using hab =≫ e.inv
    · obtain ⟨u, hu⟩ := h₃.2 (v ≫ e.inv)
      refine ⟨u ≫ e.hom, ?_⟩
      simpa using hu =≫ e.hom
  obtain ⟨v, hv⟩ := (key _ hK).2 (𝟙 _)
  exact ⟨v, hv, (key _ hK').1 (by simp [reassoc_of% hv])⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
