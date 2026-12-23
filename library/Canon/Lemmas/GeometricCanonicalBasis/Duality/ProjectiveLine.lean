import Canon.Lemmas.GeometricCanonicalBasis.Duality.SectionComplement
import Canon.Lemmas.GeometricCanonicalBasis.Duality.SectionUnit

/-!
# Duality for projective lines

Let `f : P ⟶ S` be a projective line. If `f_* f^* N` is naturally the direct sum of `N` and a shift
`N⟦-2⟧` for the complexes `N` of a class that is stable under direct and smooth inverse images, then
the morphisms `K ⟶ f^* N` are the morphisms `f_* K ⟶ N⟦-2⟧`. The proof uses the diagonal of `f`.

## Main results

* `AdicComplex.bijective_map_comp_directSumSnd_unit`: duality, with any complement of `N` in
  `f_* f^* N`.
* `AdicComplex.exists_unit`: the morphism `K ⟶ (f^* f_* K)⟦2⟧` that belongs to the duality.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Sums

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D] [HasBinaryBiproducts D]
  {A B B' X : D}

/-- The projections to two complements of the same summand differ by an isomorphism. -/
theorem directSumSnd_comp (u : A ⟶ X) (v : B ⟶ X) (w : B' ⟶ X) [IsDirectSum u v]
    [IsDirectSum u w] : directSumSnd u v ≫ v ≫ directSumSnd u w = directSumSnd u w := by
  rw [← cancel_epi (biprod.desc u v)]
  apply biprod.hom_ext' <;> simp

/-- Whether the projection to the second summand gives a bijection on morphisms does not depend on
the choice of this summand. -/
theorem bijective_comp_directSumSnd {F : C ⥤ D} {K M : C} (u : A ⟶ F.obj M) (v : B ⟶ F.obj M)
    (w : B' ⟶ F.obj M) [IsDirectSum u v] [IsDirectSum u w]
    (h : Function.Bijective fun h : K ⟶ M ↦ F.map h ≫ directSumSnd u v) :
    Function.Bijective fun h : K ⟶ M ↦ F.map h ≫ directSumSnd u w := by
  have := isIso_comp_directSumSnd u w v
  convert (Iso.homToEquiv (asIso (v ≫ directSumSnd u w))).bijective.comp h using 2 with h
  simp [directSumSnd_comp]

/-- Direct sums do not change under isomorphisms of the second summand. -/
theorem isDirectSum_of_comp (u : A ⟶ X) (a : B' ⟶ B) [IsIso a] {v : B ⟶ X}
    [h : IsDirectSum u (a ≫ v)] : IsDirectSum u v := by
  have e : biprod.desc u (a ≫ v) =
      (biprod.mapIso (Iso.refl A) (asIso a)).hom ≫ biprod.desc u v := by
    apply biprod.hom_ext' <;> simp
  rwa [IsDirectSum, e, isIso_comp_left_iff] at h

end Sums

section Adjunction

variable {S P Q : Type*} [Category* S] [Category* P] [Category* Q] {L : S ⥤ P} {R : P ⥤ S}

/-- A complement of the unit of `L₂ ⊣ R₂` is also one of the unit that is composed with an
isomorphism `L ⋙ L₂ ≅ L ⋙ L₁`. -/
theorem isDirectSum_squareMate [Preadditive P] [HasBinaryBiproducts P] (adj : L ⊣ R)
    {L₁ L₂ : P ⥤ Q} {R₁ R₂ : Q ⥤ P} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (σ : R₁ ⋙ R ⟶ R₂ ⋙ R)
    [IsIso σ] {D : Q ⥤ P} (τ : D ⟶ R₂) (N : S)
    [IsDirectSum (adj₂.unit.app (L.obj N)) (τ.app (L₂.obj (L.obj N)))] :
    IsDirectSum (adj₂.unit.app (L.obj N) ≫ R₂.map ((squareMate adj adj₁ adj₂ σ).app N))
      (τ.app (L₁.obj (L.obj N))) := by
  have : IsIso (squareMate adj adj₁ adj₂ σ) := conjugateEquiv_symm_iso _ _ σ
  have : IsDirectSum (adj₂.unit.app (L.obj N) ≫ R₂.map ((squareMate adj adj₁ adj₂ σ).app N))
      (D.map ((squareMate adj adj₁ adj₂ σ).app N) ≫ τ.app (L₁.obj (L.obj N))) := by
    have h := τ.naturality ((squareMate adj adj₁ adj₂ σ).app N)
    simp only [Functor.comp_obj] at h
    rw [h]
    exact (isDirectSum_iff_comp _ _ _).2 ‹_›
  exact isDirectSum_of_comp _ (D.map ((squareMate adj adj₁ adj₂ σ).app N))

/-- The morphisms to the right adjoint of `F` from two left inverses `R₁` and `R₂` of `F` are
compatible with an isomorphism `R₁ ⋙ R ≅ R₂ ⋙ R` if the left inverses are. -/
theorem map_rightAdjointToSection_comp {F : P ⥤ Q} {G : Q ⥤ P} (adj : F ⊣ G) {R₁ R₂ : Q ⥤ P}
    {I : P ⥤ P} (i : 𝟭 P ⟶ I) {K : Q ⥤ S} {R' : P ⥤ S} {a₁ : F ⋙ R₁ ≅ I} {a₂ : F ⋙ R₂ ≅ I}
    {b₁ : R₁ ⋙ R ≅ K} {b₂ : R₂ ⋙ R ≅ K} {c : I ⋙ R ≅ R'} {d : F ⋙ K ≅ R'}
    (h₁ : ∀ A, R.map (a₁.hom.app A) ≫ c.hom.app A = b₁.hom.app (F.obj A) ≫ d.hom.app A)
    (h₂ : ∀ A, R.map (a₂.hom.app A) ≫ c.hom.app A = b₂.hom.app (F.obj A) ≫ d.hom.app A) (M : Q) :
    R.map ((rightAdjointToSection adj (i ≫ a₁.inv)).app M) ≫ (b₁ ≪≫ b₂.symm).hom.app M =
      R.map ((rightAdjointToSection adj (i ≫ a₂.inv)).app M) := by
  let A := G.obj M
  have h : R.map (a₁.hom.app A) =
      b₁.hom.app (F.obj A) ≫ b₂.inv.app (F.obj A) ≫ R.map (a₂.hom.app A) := by
    rw [← cancel_mono (c.hom.app A), Category.assoc, Category.assoc, h₁, h₂]
    simp
  have h' : R.map (a₁.inv.app A) ≫ b₁.hom.app (F.obj A) ≫ b₂.inv.app (F.obj A) =
      R.map (a₂.inv.app A) := by
    rw [← cancel_epi (R.map (a₁.hom.app A)), ← Functor.map_comp_assoc, h]
    simp [← Functor.map_comp]
  have n₁ := b₁.hom.naturality (adj.counit.app M)
  have n₂ := b₂.inv.naturality (adj.counit.app M)
  simp only [rightAdjointToSection_app, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    Iso.trans_hom, Iso.symm_hom, Functor.comp_map, Functor.comp_obj, Functor.id_obj] at *
  rw [reassoc_of% n₁, n₂, reassoc_of% h']

/-- A natural duality `(K ⟶ L (A N)) ≃ (R K ⟶ B (A N))`, where `A ⋙ B` is isomorphic to the
identity, comes from a morphism `K ⟶ T (L (R K))`. -/
theorem bijective_comp_map_map {A B : S ⥤ S} {T : P ⥤ P} (e : 𝟭 S ≅ A ⋙ B) (c : A ⋙ L ≅ L ⋙ T)
    {K : P} {N : S} {q₀ : R.obj (L.obj (A.obj (R.obj K))) ⟶ B.obj (A.obj (R.obj K))}
    {q : R.obj (L.obj (A.obj N)) ⟶ B.obj (A.obj N)}
    (hq : ∀ g : R.obj K ⟶ N, R.map (L.map (A.map g)) ≫ q = q₀ ≫ B.map (A.map g))
    {η : K ⟶ L.obj (A.obj (R.obj K))} (hη : R.map η ≫ q₀ = e.hom.app (R.obj K))
    (h : Function.Bijective fun h : K ⟶ L.obj (A.obj N) ↦ R.map h ≫ q) :
    Function.Bijective fun g : R.obj K ⟶ N ↦ (η ≫ c.hom.app (R.obj K)) ≫ T.map (L.map g) := by
  have he (g : R.obj K ⟶ N) : R.map (η ≫ L.map (A.map g)) ≫ q = g ≫ e.hom.app N := by
    rw [R.map_comp, Category.assoc, hq, reassoc_of% hη]
    exact (e.hom.naturality g).symm
  have hc (g : R.obj K ⟶ N) :
      (η ≫ c.hom.app (R.obj K)) ≫ T.map (L.map g) = (η ≫ L.map (A.map g)) ≫ c.hom.app N := by
    have := c.hom.naturality g
    simp_all
  simp only [hc]
  refine (Iso.homToEquiv (c.app N)).bijective.comp ((Function.Bijective.of_comp_iff' h _).1 ?_)
  simp only [Function.comp_def, he]
  exact (Iso.homToEquiv (e.app N)).bijective

end Adjunction

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false in
/-- The complement of a section of a projective line is quasi-compact. -/
theorem ProjectiveLine.quasiCompact_of_isCompl {S P U : Scheme.{u}} {f : P ⟶ S}
    (L : ProjectiveLine f) {s : S ⟶ P} (hs : s ≫ f = 𝟙 S) {v : U ⟶ P} [IsOpenImmersion v]
    (h : IsCompl (Set.range s) (Set.range v)) : QuasiCompact v := by
  have := L.isProper
  have : QuasiCompact (v ≫ f) := by
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @QuasiCompact) fun x ↦ ?_
    obtain ⟨T, g, g', _, _, hx, sq⟩ := L.exists_isPullback_of_isCompl hs h x
    refine ⟨g.opensRange, hx, ?_⟩
    rw [MorphismProperty.arrow_mk_iso_iff @QuasiCompact (morphismRestrictOpensRange (v ≫ f) g),
      ← sq.isoPullback_inv_snd]
    infer_instance
  exact .of_comp v f

/-- The diagonal of a projective line and its complement. -/
theorem ProjectiveLine.exists_diagonal {S P : Scheme.{u}} {f : P ⟶ S} (L : ProjectiveLine f) :
    ∃ (Q V : Scheme.{u}) (p₁ p₂ : Q ⟶ P) (δ : P ⟶ Q) (v : V ⟶ Q), IsPullback p₁ p₂ f f ∧
      δ ≫ p₁ = 𝟙 P ∧ δ ≫ p₂ = 𝟙 P ∧ IsClosedImmersion δ ∧ IsOpenImmersion v ∧
        IsCompl (Set.range δ) (Set.range v) := by
  have := L.isProper
  obtain ⟨V, hV⟩ := exists_isCompl_range_ι (pullback.diagonal f)
  exact ⟨_, V, _, _, pullback.diagonal f, V.ι, .of_hasPullback f f, pullback.diagonal_fst f,
    pullback.diagonal_snd f, inferInstance, inferInstance, hV⟩

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {S P Q : Scheme.{u}} {f : P ⟶ S} {p₁ p₂ : Q ⟶ P}

/-- The morphisms `δ^! M ⟶ p_* M` for a common section `δ` of `p₁` and `p₂` become equal after
direct image along `f`. -/
theorem map_upperShriek_comp {δ : P ⟶ Q} (h₁ : δ ≫ p₁ = 𝟙 P) (h₂ : δ ≫ p₂ = 𝟙 P)
    (w : p₁ ≫ f = p₂ ≫ f) [(pushforward ℓ δ).IsLeftAdjoint] (M : AdicComplex ℓ Q) :
    (pushforward ℓ f).map ((rightAdjointToSection (upperShriekAdjunction ℓ δ)
        ((pushforwardId ℓ).inv ≫ (pushforwardComp' h₁).inv)).app M) ≫
        (pushforwardSquareIso w).hom.app M =
      (pushforward ℓ f).map ((rightAdjointToSection (upperShriekAdjunction ℓ δ)
        ((pushforwardId ℓ).inv ≫ (pushforwardComp' h₂).inv)).app M) := by
  have w₄ : δ ≫ p₂ ≫ f = f := by rw [reassoc_of% h₂]
  have h : pushforwardSquareIso (ℓ := ℓ) w =
    pushforwardComp' w ≪≫ (pushforwardComp' rfl).symm := rfl
  rw [h]
  exact map_rightAdjointToSection_comp (upperShriekAdjunction ℓ δ) (pushforwardId ℓ).inv
    (c := pushforwardComp' (Category.id_comp f)) (d := pushforwardComp' w₄)
    (fun A => pushforwardComp'_assoc h₁ w _ w₄ A) (fun A => pushforwardComp'_assoc h₂ rfl _ w₄ A) M

/-- The diagonal of a projective line gives complements of the units of both projections. -/
theorem exists_isDirectSum_diagonal (L : ProjectiveLine f) :
    ∃ (Q : Scheme.{u}) (p₁ p₂ : Q ⟶ P) (sq : IsPullback p₁ p₂ f f)
      (D : AdicComplex ℓ Q ⥤ AdicComplex ℓ P) (τ₁ : D ⟶ pushforward ℓ p₁)
      (τ₂ : D ⟶ pushforward ℓ p₂),
      (∀ M, (pushforward ℓ f).map (τ₁.app M) ≫ (pushforwardSquareIso sq.w).hom.app M =
        (pushforward ℓ f).map (τ₂.app M)) ∧
      ∀ K : AdicComplex ℓ P, (∀ {T : Scheme.{u}} (g : T ⟶ P) [IsOpenImmersion g],
        IsIso ((pullbackPushforwardAdjunction ℓ (𝔸(PUnit.{u + 1}; T) ↘ T)).unit.app
          ((pullback ℓ g).obj K))) →
        IsDirectSum ((pullbackPushforwardAdjunction ℓ p₁).unit.app K)
          (τ₁.app ((pullback ℓ p₁).obj K)) ∧
        IsDirectSum ((pullbackPushforwardAdjunction ℓ p₂).unit.app K)
          (τ₂.app ((pullback ℓ p₂).obj K)) := by
  obtain ⟨Q, V, p₁, p₂, δ, v, sq, h₁, h₂, _, _, hV⟩ := L.exists_diagonal
  have := (L.baseChange sq.flip).quasiCompact_of_isCompl h₁ hV
  have : (pushforward ℓ δ).IsLeftAdjoint := (isRecollement hV).isLeftAdjoint
  refine ⟨Q, p₁, p₂, sq, _, _, _, map_upperShriek_comp h₁ h₂ sq.w, fun K hK ↦ ⟨?_, ?_⟩⟩
  · have := isIso_unit_of_section (L.baseChange sq.flip) h₁ hV hK
    exact isDirectSum_rightAdjointToSection h₁ hV K
  · have := isIso_unit_of_section (L.baseChange sq) h₂ hV hK
    exact isDirectSum_rightAdjointToSection h₂ hV K

variable {k : Type u} [Field k] (G : ∀ X : Scheme.{u}, ObjectProperty (AdicComplex ℓ X))
  [∀ X, (G X).IsStableUnderShift ℤ]
  (push : ∀ {X Y : Scheme.{u}} (_ : X ⟶ Spec (.of k)) (f : Y ⟶ X) [QuasiCompact f]
    [QuasiSeparated f] {K}, G Y K → G X ((pushforward ℓ f).obj K))
  (pull : ∀ {X Y : Scheme.{u}} (_ : X ⟶ Spec (.of k)) (f : Y ⟶ X) [Smooth f] {K}, G X K →
    G Y ((pullback ℓ f).obj K))
  (smooth : ∀ {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (_ : X ⟶ Spec (.of k)) (sq : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f]
    [Smooth g] {K}, G Y K → IsIso ((baseChange sq.w).app K))
  (line : ∀ {X : Scheme.{u}} (_ : X ⟶ Spec (.of k)) {K}, G X K →
    IsIso ((pullbackPushforwardAdjunction ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).unit.app K))
  (dir : ∀ {P S : Scheme.{u}} {f : P ⟶ S} (_ : S ⟶ Spec (.of k)) (_ : ProjectiveLine f),
    ∃ ξ : shiftFunctor (AdicComplex ℓ S) (-2 : ℤ) ⟶ pullback ℓ f ⋙ pushforward ℓ f,
      ∀ N, G S N → IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app N) (ξ.app N))
  (s : S ⟶ Spec (.of k)) (L : ProjectiveLine f)

include push pull smooth line dir s L

/-- **Duality for a projective line**: morphisms to an inverse image from the base are the same as
morphisms of the direct images to the second summand. -/
theorem bijective_map_comp_directSumSnd_app {K : AdicComplex ℓ P} (hK : G P K)
    {N : AdicComplex ℓ S} (hN : G S N)
    {ξ : shiftFunctor (AdicComplex ℓ S) (-2 : ℤ) ⟶ pullback ℓ f ⋙ pushforward ℓ f}
    (hξ : ∀ N, G S N → IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app N) (ξ.app N))
    [IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app N) (ξ.app N)] :
    Function.Bijective fun h : K ⟶ (pullback ℓ f).obj N ↦ (pushforward ℓ f).map h ≫
      directSumSnd ((pullbackPushforwardAdjunction ℓ f).unit.app N) (ξ.app N) := by
  have := L.isProper
  have := L.smoothOfRelativeDimension
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨Q, p₁, p₂, sq, D, τ₁, τ₂, hτ, hD⟩ := exists_isDirectSum_diagonal (ℓ := ℓ) L
  obtain ⟨ξ', hξ'⟩ := dir (f ≫ s) (L.baseChange sq.flip)
  have hN' := pull s f hN
  have hD {K : AdicComplex ℓ P} (hK : G P K) := hD K fun g _ ↦ line (g ≫ f ≫ s) (pull (f ≫ s) g hK)
  have := hξ _ ((G S).le_shift (-2 : ℤ) _ hN)
  have := hξ _ (push s f hK)
  have := hξ' _ hK
  have := hξ' _ hN'
  have := (hD hK).1
  have := (hD hN').1
  have := (hD hN').2
  have h₁ := smooth s sq hK
  have h₂ := smooth s sq hN'
  rw [baseChange_eq] at h₁ h₂
  have := isDirectSum_squareMate (pullbackPushforwardAdjunction ℓ f)
    (pullbackPushforwardAdjunction ℓ p₁) (pullbackPushforwardAdjunction ℓ p₂)
    (pushforwardSquareIso sq.w).hom τ₂ N
  exact bijective_map_comp_directSumSnd (pullbackPushforwardAdjunction ℓ f)
    (pullbackPushforwardAdjunction ℓ p₁) (pullbackPushforwardAdjunction ℓ p₂)
    (pushforwardSquareIso sq.w).hom τ₁ τ₂ ξ ξ' hτ K N

/-- **Duality for projective lines**: the projection of `f_* f^* N` to a complement of `N`
identifies the morphisms `K ⟶ f^* N` with the morphisms from `f_* K` to this complement. -/
theorem bijective_map_comp_directSumSnd_unit {K : AdicComplex ℓ P} (hK : G P K)
    {N B : AdicComplex ℓ S} (hN : G S N) (v : B ⟶ (pushforward ℓ f).obj ((pullback ℓ f).obj N))
    [IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app N) v] :
    Function.Bijective fun h : K ⟶ (pullback ℓ f).obj N ↦ (pushforward ℓ f).map h ≫
      directSumSnd ((pullbackPushforwardAdjunction ℓ f).unit.app N) v := by
  obtain ⟨ξ, hξ⟩ := dir s L
  have := hξ N hN
  exact bijective_comp_directSumSnd (F := pushforward ℓ f) _ (ξ.app N) v
    (bijective_map_comp_directSumSnd_app G push pull smooth line dir s L hK hN hξ)

/-- **Duality for projective lines**: the direct image is left adjoint to the inverse image, shifted
by two. -/
theorem exists_unit {K : AdicComplex ℓ P} (hK : G P K) :
    ∃ η : K ⟶ ((pullback ℓ f).obj ((pushforward ℓ f).obj K))⟦(2 : ℤ)⟧, ∀ N, G S N →
      Function.Bijective fun g : (pushforward ℓ f).obj K ⟶ N ↦
        η ≫ ((pullback ℓ f).map g)⟦(2 : ℤ)⟧' := by
  have := L.isProper
  obtain ⟨ξ, hξ⟩ := dir s L
  have h₂ {N : AdicComplex ℓ S} (hN : G S N) :
      IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app (N⟦(2 : ℤ)⟧))
        (ξ.app (N⟦(2 : ℤ)⟧)) := hξ _ ((G S).le_shift _ _ hN)
  have h₃ {N : AdicComplex ℓ S} (hN : G S N)
      [IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app (N⟦(2 : ℤ)⟧))
        (ξ.app (N⟦(2 : ℤ)⟧))] :=
    bijective_map_comp_directSumSnd_app G push pull smooth line dir s L hK
      ((G S).le_shift (2 : ℤ) _ hN) hξ
  have hR := push s f hK
  have := h₂ hR
  let e := shiftFunctorCompIsoId (AdicComplex ℓ S) (2 : ℤ) (-2) (add_neg_cancel 2)
  obtain ⟨η, hη⟩ := (h₃ hR).surjective (e.inv.app ((pushforward ℓ f).obj K))
  refine ⟨η ≫ ((pullback ℓ f).commShiftIso (2 : ℤ)).hom.app _, fun N hN ↦ ?_⟩
  have := h₂ hN
  refine bijective_comp_map_map e.symm ((pullback ℓ f).commShiftIso (2 : ℤ)) (fun g ↦ ?_) hη (h₃ hN)
  exact comp_directSumSnd_eq _ _ _ _ ((pullbackPushforwardAdjunction ℓ f).unit.naturality _).symm
    (ξ.naturality _).symm

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
