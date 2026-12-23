import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleFunctor
import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleTensor
import Canon.Lemmas.GeometricCanonicalBasis.GoodDescent
import Canon.Lemmas.GeometricCanonicalBasis.PointSplit
import Canon.Lemmas.GeometricCanonicalBasis.ProjectionHom
import Canon.Lemmas.GeometricCanonicalBasis.RationalPoints

/-!
# The projection formula

Let `p` be a good morphism of schemes of finite type over an algebraically closed field. For
constructible complexes `K` we prove `p_* ℚ̄_ℓ ⊗ K ≅ p_* p^* K`. The morphism between the two sides
is natural, and it suffices to consider it at rational points. There `K` is a direct sum of shifts
of the constant sheaf.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HomologicalComplex DerivedCategory
  TopologicalSpace

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive AdicSheaf.pullbackMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {P S Z : Scheme.{u}} {p : P ⟶ S}
  {R R' : CochainComplex (AdicSheaf ℓ S) ℤ} {K K' : AdicComplex ℓ S}

/-- A morphism in the derived category from a complex that is bounded above is a fraction whose
denominator is a universally K-flat resolution. -/
theorem exists_fraction (c : DerivedCategory.Q.obj R ⟶ DerivedCategory.Q.obj R') (n : ℤ)
    [R.IsStrictlyLE n] :
    ∃ (E : CochainComplex (AdicSheaf ℓ S) ℤ) (w : E ⟶ R) (φ : E ⟶ R'), IsUniversallyKFlat E ∧
      QuasiIso w ∧ DerivedCategory.Q.map w ≫ c = DerivedCategory.Q.map φ := by
  obtain ⟨E, hE, w, hw, φ, h⟩ := right_fac_of_isStrictlyLE c n
  obtain ⟨E', π, hπ, -, hE₁, hE₂⟩ := AdicSheaf.exists_isKFlat E n
  have := (isIso_Q_map_iff_quasiIso _ w).1 hw
  exact ⟨E', π ≫ w, π ≫ φ, ⟨hE₁, hE₂⟩, inferInstance, by simp [h]⟩

/-- The derived tensor product of two constructible complexes is computed by a K-flat complex. -/
theorem exists_isConstructible_derivedTensor [NoetherianSpace S] {A : AdicComplex ℓ S}
    (hA : A.IsConstructible) (hK : K.IsConstructible) (hR : R.IsKFlat)
    (e : DerivedCategory.Q.obj R ≅ K.obj) : ∃ M : AdicComplex ℓ S, M.IsConstructible ∧
      A.IsTensorProduct K M ∧ Nonempty (M.obj ≅ (derivedTensor hR).obj A.obj) := by
  obtain ⟨M, hM, h⟩ := hA.exists_isTensorProduct hK
  obtain ⟨P₀, Q₀, hP₀, hQ₀, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := id h
  obtain ⟨d⟩ := nonempty_tensorObj_iso₂ (K := P₀) hR hP₀ (Iso.refl _) (e ≪≫ b.symm)
  exact ⟨M, hM, h, ⟨c.symm ≪≫ d.symm ≪≫ (derivedTensorFactors hR).symm.app P₀ ≪≫
    (derivedTensor hR).mapIso a⟩⟩

/-- A morphism of universally K-flat complexes whose inverse image is a quasi-isomorphism induces an
isomorphism of the inverse images of derived tensor products. -/
theorem isIso_map_derivedTensorMap_app (i : Z ⟶ S) (φ : R ⟶ R')
    [QuasiIso (((AdicSheaf.pullback ℓ i).mapHomologicalComplex (.up ℤ)).map φ)]
    (hR : IsUniversallyKFlat R) (hR' : IsUniversallyKFlat R') (A : AdicComplex ℓ S) (n : ℤ)
    [A.obj.IsLE n] : IsIso ((AdicSheaf.pullback ℓ i).mapDerivedCategory.map
      ((derivedTensorMap φ : derivedTensor hR.isKFlat ⟶ derivedTensor hR'.isKFlat).app A.obj)) := by
  obtain ⟨Q, -, hQ, hQ', ⟨a⟩⟩ := A.exists_isKFlat n
  have h := derivedTensorExchange_naturality (hP := hR.isKFlat) (hQ := hR'.isKFlat)
    (hP' := hR.pullback i) (hQ' := hR'.pullback i) φ A.obj
  have := isIso_derivedTensorMap_app (hP := hR.pullback i) (hQ := hR'.pullback i)
    (((AdicSheaf.pullback ℓ i).mapHomologicalComplex (.up ℤ)).map φ) (hQ' i)
    (((AdicSheaf.pullback ℓ i).mapDerivedCategoryFactors.app Q).symm ≪≫
      (AdicSheaf.pullback ℓ i).mapDerivedCategory.mapIso a)
  rw [← isIso_comp_right_iff _ ((derivedTensorExchange hR'.isKFlat (AdicSheaf.pullback ℓ i)
    (hR'.pullback i)).hom.app _), h]
  infer_instance

section Good

variable (hp : IsGood ℓ k p) (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
  (hK : K.IsConstructible)

include hp s

/-- The direct image of the constant sheaf along a good morphism is constructible. -/
theorem IsGood.isConstructible_pushforward_constant :
    AdicComplex.IsConstructible
      ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P)) :=
  hp.isConstructible s isConstructible_constant

include hK in
/-- The source of the morphism of the projection formula is bounded below. -/
theorem IsGood.plus_projectionSource (hR : IsUniversallyKFlat R)
    (e : DerivedCategory.Q.obj R ≅ K.obj) : TStructure.t.plus (projectionSource p hR) := by
  have := isNoetherian_of_finiteType s
  obtain ⟨M, -, -, ⟨m⟩⟩ := exists_isConstructible_derivedTensor
    (hp.isConstructible_pushforward_constant s) hK hR.isKFlat e
  exact TStructure.t.plus.prop_of_iso m M.property

variable (i : Z ⟶ S) [LocallyOfFiniteType i] [QuasiCompact i] (hK' : K'.IsConstructible)
  (f : K ⟶ K') [hf : IsIso ((AdicComplex.pullback ℓ i).map f)]

include hK hK' hf

/-- Let `p` be a good morphism. If the inverse image of a morphism of constructible complexes along
`i` is invertible, then so is the inverse image of its image under `p_* p^*`. -/
theorem IsGood.isIso_pullback_map : IsIso ((AdicComplex.pullback ℓ i).map
    ((AdicComplex.pushforward ℓ p).map ((AdicComplex.pullback ℓ p).map f))) := by
  have sq := IsPullback.of_hasPullback p i
  have h₁ := hp.isIso_baseChange (.id_horiz p) sq s (hK.pullback p)
  have h₂ := hp.isIso_baseChange (.id_horiz p) sq s (hK'.pullback p)
  have h₃ := (AdicComplex.baseChange (ℓ := ℓ) sq.w).naturality ((AdicComplex.pullback ℓ p).map f)
  have h₄ : IsIso ((AdicComplex.pullback ℓ (pullback.fst p i)).map
      ((AdicComplex.pullback ℓ p).map f)) :=
    (NatIso.isIso_map_iff ((AdicComplex.pullbackComp' rfl).symm ≪≫
      AdicComplex.pullbackComp' sq.w.symm) f).2
        (inferInstanceAs (IsIso ((AdicComplex.pullback ℓ (pullback.snd p i)).map
          ((AdicComplex.pullback ℓ i).map f))))
  have h₅ : IsIso ((AdicComplex.pullback ℓ (pullback.fst p i) ⋙
      AdicComplex.pushforward ℓ (pullback.snd p i)).map ((AdicComplex.pullback ℓ p).map f)) :=
    inferInstanceAs (IsIso ((AdicComplex.pushforward ℓ (pullback.snd p i)).map
      ((AdicComplex.pullback ℓ (pullback.fst p i)).map ((AdicComplex.pullback ℓ p).map f))))
  rw [← isIso_comp_right_iff _
    ((AdicComplex.baseChange sq.w).app ((AdicComplex.pullback ℓ p).obj K'))]
  exact h₃ ▸ inferInstance

variable {hR : IsUniversallyKFlat R} {hR' : IsUniversallyKFlat R'}
  {e : DerivedCategory.Q.obj R ≅ K.obj} {e' : DerivedCategory.Q.obj R' ≅ K'.obj} {τ τ'}

variable {f} in
/-- The inverse images of the morphisms of the projection formula for two complexes, if a map of
complexes is invertible there. -/
theorem IsProjectionHom.isIso_map_iff_of_map (hτ : IsProjectionHom p hR e τ)
    (hτ' : IsProjectionHom p hR' e' τ') {φ : R ⟶ R'}
    (hφ : DerivedCategory.Q.map φ ≫ e'.hom = e.hom ≫ Plus.ι.map f) :
    IsIso ((AdicSheaf.pullback ℓ i).mapDerivedCategory.map τ) ↔
      IsIso ((AdicSheaf.pullback ℓ i).mapDerivedCategory.map τ') := by
  let G := (AdicSheaf.pullback ℓ i).mapDerivedCategory
  obtain ⟨n, hn⟩ := (hp.isConstructible_pushforward_constant s).1
  have : ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P)).obj.IsLE n := ⟨hn.1⟩
  have h₁ := pullbackObjIso_naturality (p := i) hφ
  have h₂ : QuasiIso (((AdicSheaf.pullback ℓ i).mapHomologicalComplex (.up ℤ)).map φ) := by
    rw [← isIso_Q_map_iff_quasiIso, ← isIso_comp_right_iff _ (pullbackObjIso i e').hom, h₁]
    infer_instance
  have h₃ := isIso_map_derivedTensorMap_app i φ hR hR'
    ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P)) n
  have h₄ := hp.isIso_pullback_map s hK i hK' f
  have h₅ : IsIso (G.map (Plus.ι.map ((AdicComplex.pushforward ℓ p).map
      ((AdicComplex.pullback ℓ p).map f)))) :=
    inferInstanceAs (IsIso (Plus.ι.map ((AdicComplex.pullback ℓ i).map _)))
  have h₆ := congrArg G.map (hτ.naturality hτ' (hp.plus_projectionSource s hK hR e) hφ)
  rw [G.map_comp, G.map_comp] at h₆
  rw [← isIso_comp_right_iff (G.map τ) (G.map (Plus.ι.map ((AdicComplex.pushforward ℓ p).map
      ((AdicComplex.pullback ℓ p).map f)))), ← h₆, isIso_comp_left_iff]

variable {f} in
/-- The inverse images of the morphisms of the projection formula for two complexes, if a morphism
of these is invertible there. -/
theorem IsProjectionHom.isIso_map_iff (n : ℤ) [R.IsStrictlyLE n]
    (hτ : IsProjectionHom p hR e τ) (hτ' : IsProjectionHom p hR' e' τ') :
    IsIso ((AdicSheaf.pullback ℓ i).mapDerivedCategory.map τ) ↔
      IsIso ((AdicSheaf.pullback ℓ i).mapDerivedCategory.map τ') := by
  obtain ⟨E, w, φ, hE, hw, h⟩ := exists_fraction (e.hom ≫ Plus.ι.map f ≫ e'.inv) n
  let e₁ : DerivedCategory.Q.obj E ≅ K.obj := asIso (DerivedCategory.Q.map w) ≪≫ e
  obtain ⟨σ, hσ⟩ := exists_isProjectionHom (e := e₁) (hp.plus_projectionSource s hK hE e₁)
  exact (hσ.isIso_map_iff_of_map hp s hK i hK (f := 𝟙 K) hτ (φ := w) (by simp [e₁])).symm.trans
    (hσ.isIso_map_iff_of_map hp s hK i hK' (f := f) hτ' (φ := φ) (by simp [← h, e₁]))

end Good

section Point

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite direct sum of shifts of the constant sheaf is represented by a direct sum of shifts of
the unit. -/
theorem exists_isUnitSummand {m : ℕ} (n : Fin m → ℤ) :
    ∃ R : CochainComplex (AdicSheaf ℓ S) ℤ, IsUnitSummand R ∧ Nonempty (DerivedCategory.Q.obj R ≅
      (⨁ fun a ↦ (AdicComplex.constant ℓ S)⟦n a⟧ : AdicComplex ℓ S).obj) :=
  ⟨_, isUnitSummand_biproduct n, ⟨DerivedCategory.Q.mapBiproduct _ ≪≫
    biproduct.mapIso (fun a ↦ (DerivedCategory.Q.commShiftIso (n a)).app _ ≪≫
      (shiftFunctor _ (n a)).mapIso (constantIsoUnit ℓ S).symm ≪≫
        ((Plus.ι.commShiftIso (n a)).app (AdicComplex.constant ℓ S)).symm) ≪≫
          (Plus.ι.mapBiproduct _).symm⟩⟩

variable [IsAlgClosed k]

/-- Every constructible complex at a rational point extends to a direct sum of shifts of the
constant sheaf. -/
theorem exists_pullback_iso_of_point [NoetherianSpace S] (i : Spec (.of k) ⟶ S)
    {V : AdicComplex ℓ (Spec (.of k))} (hV : V.IsConstructible) :
    ∃ (F : AdicComplex ℓ S) (R : CochainComplex (AdicSheaf ℓ S) ℤ), F.IsConstructible ∧
      IsUnitSummand R ∧ Nonempty (DerivedCategory.Q.obj R ≅ F.obj) ∧
        Nonempty ((AdicComplex.pullback ℓ i).obj F ≅ V) := by
  obtain ⟨m, L, n, hL, ⟨v⟩⟩ := isConstructible_point_iff.1 hV
  obtain ⟨R, hR, e⟩ := exists_isUnitSummand (ℓ := ℓ) (S := S) n
  refine ⟨_, R, ?_, hR, e, ⟨(AdicComplex.pullback ℓ i).mapBiproduct _ ≪≫ biproduct.mapIso (fun a ↦
    ((AdicComplex.pullback ℓ i).commShiftIso (n a)).app _ ≪≫ (shiftFunctor _ (n a)).mapIso
      (AdicComplex.pullbackConstantIso ℓ i ≪≫ (hL a).some.symm)) ≪≫ v.symm⟩⟩
  exact shiftSums_le (P := fun P ↦ Nonempty (P ≅ AdicComplex.constant ℓ S))
    (fun _ ⟨e⟩ ↦ isConstructible_complex_of_iso e.symm isConstructible_constant) _
    ⟨m, fun _ ↦ _, n, fun _ ↦ ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

/-- The morphism of the projection formula for a constructible complex is invertible at rational
points. -/
theorem IsProjectionHom.isIso_map_of_point (hp : IsGood ℓ k p) (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (hK : K.IsConstructible) (i : Spec (.of k) ⟶ S)
    [IsClosedImmersion i] {hR : IsUniversallyKFlat R} {e : DerivedCategory.Q.obj R ≅ K.obj} {τ}
    (hτ : IsProjectionHom p hR e τ) (n : ℤ) [R.IsStrictlyLE n] :
    IsIso ((AdicSheaf.pullback ℓ i).mapDerivedCategory.map τ) := by
  have := isNoetherian_of_finiteType s
  let adj := AdicComplex.pullbackPushforwardAdjunction ℓ i
  let N := (AdicComplex.pushforward ℓ i).obj ((AdicComplex.pullback ℓ i).obj K)
  have hN : N.IsConstructible := isConstructible_pushforward_of_isClosedImmersion i (hK.pullback i)
  obtain ⟨F, R₀, hF, hR₀, ⟨e₀⟩, ⟨b⟩⟩ := exists_pullback_iso_of_point i (hK.pullback i)
  obtain ⟨m, hm⟩ := hR₀.exists_isStrictlyLE
  obtain ⟨n', hn'⟩ := hN.1
  have : N.obj.IsLE n' := ⟨hn'.1⟩
  obtain ⟨R', -, h₁, h₂, ⟨e'⟩⟩ := N.exists_isKFlat n'
  have h₀ := hp.plus_projectionSource s hF hR₀.isUniversallyKFlat e₀
  obtain ⟨τ₀, hτ₀⟩ := exists_isProjectionHom (e := e₀) h₀
  obtain ⟨τ', hτ'⟩ := exists_isProjectionHom (e := e')
    (hp.plus_projectionSource s hN ⟨h₁, h₂⟩ e')
  have := hτ₀.isIso h₀ hR₀
  have h₃ {F' : AdicComplex ℓ S} (b : (AdicComplex.pullback ℓ i).obj F' ≅
      (AdicComplex.pullback ℓ i).obj K) :
      IsIso ((AdicComplex.pullback ℓ i).map (adj.homEquiv _ _ b.hom)) := by
    have h := (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply b.hom)
    rw [← isIso_comp_right_iff _ (adj.counit.app _), h]
    infer_instance
  have := h₃ b
  have := h₃ (Iso.refl _)
  exact (hτ.isIso_map_iff hp s hK i hN n hτ' (f := adj.homEquiv _ _ (Iso.refl _).hom)).2
    ((hτ₀.isIso_map_iff hp s hF i hN m hτ' (f := adj.homEquiv _ _ b.hom)).1 inferInstance)

end Point

/-- **The projection formula**: for a good morphism `p` and a constructible complex `K`, the tensor
product of `p_* ℚ̄_ℓ` and `K` is `p_* p^* K`. -/
theorem IsGood.isTensorProduct_pushforward_pullback [IsAlgClosed k] (hp : IsGood ℓ k p)
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] (hK : K.IsConstructible) :
    AdicComplex.IsTensorProduct ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P)) K
      ((AdicComplex.pushforward ℓ p).obj ((AdicComplex.pullback ℓ p).obj K)) := by
  have := isNoetherian_of_finiteType s
  obtain ⟨n, hn⟩ := hK.1
  have : K.obj.IsLE n := ⟨hn.1⟩
  obtain ⟨R, hRn, hR₁, hR₂, ⟨e⟩⟩ := K.exists_isKFlat n
  obtain ⟨M, hM, hT, ⟨m⟩⟩ := exists_isConstructible_derivedTensor
    (hp.isConstructible_pushforward_constant s) hK hR₁ e
  obtain ⟨τ, hτ⟩ := exists_isProjectionHom (hR := ⟨hR₁, hR₂⟩) (e := e)
    (hp.plus_projectionSource s hK _ e)
  let f : M ⟶ (AdicComplex.pushforward ℓ p).obj ((AdicComplex.pullback ℓ p).obj K) :=
    Plus.ι.preimage (m.hom ≫ τ)
  have : IsIso f := by
    refine isIso_of_point s hM (hp.isConstructible s (hK.pullback p)) fun i hi ↦ ?_
    have := isClosedImmersion_of_comp_eq_id s i hi
    have := hτ.isIso_map_of_point hp s hK i n
    have h₁ : IsIso ((AdicSheaf.pullback ℓ i).mapDerivedCategory.map (Plus.ι.map f)) := by
      rw [Functor.map_preimage, Functor.map_comp]
      infer_instance
    exact (isIso_iff_of_reflects_iso ((AdicComplex.pullback ℓ i).map f) Plus.ι).1 h₁
  exact hT.of_iso (Iso.refl _) (Iso.refl _) (asIso f)

end ComparisonTheorems.GeometricCanonicalBasis
