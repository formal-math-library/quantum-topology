import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleTensor
import Canon.Lemmas.GeometricCanonicalBasis.Costalk
import Canon.Lemmas.GeometricCanonicalBasis.FlagDimension
import Canon.Lemmas.GeometricCanonicalBasis.LineConstant
import Canon.Lemmas.GeometricCanonicalBasis.SmoothPair.Purity

/-!
# Lisse sheaves on smooth schemes with supports in the closure of a point

Let `X` be a smooth scheme over an algebraically closed field in which `ℓ` is invertible. With
supports in the closure of a point `x`, a lisse sheaf on `X` lies in degrees at least twice the
codimension of `x`.

## Main results

* `exists_etale_affineSpace_closure`: near `x`, the closure of `x` is a coordinate subspace.
* `isCostalkGE_of_isLisse`: the degrees of a lisse sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard Abelian.hasFiniteBiproducts

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z : Scheme.{u}}

/-- An additive functor that vanishes at the constant sheaf vanishes at the free sheaves of finite
rank. -/
theorem isZero_obj_free {C : Type*} [Category* C] [Preadditive C] (G : AdicSheaf ℓ X ⥤ C)
    [G.Additive] (h : IsZero (G.obj (SheafOfModules.unit (coefficientSheaf ℓ X))))
    (I : Type (u + 1)) [Finite I] : IsZero (G.obj (SheafOfModules.free I)) := by
  have := Fintype.ofFinite I
  let f (_ : I) := SheafOfModules.unit (coefficientSheaf ℓ X)
  let e : SheafOfModules.free I ≅ ⨁ f :=
    (SheafOfModules.isColimitFreeCofan I).coconePointUniqueUpToIso (biproduct.isColimit f)
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) (G.mapIso e)
  rw [← G.map_id]
  refine (congrArg G.map (IsBilimit.total (biproduct.isBilimit f)).symm).trans
    ((G.map_sum _ _).trans (Finset.sum_eq_zero fun i _ ↦ (G.map_comp _ _).trans ?_))
  rw [h.eq_of_tgt (G.map _) 0, zero_comp]

/-- Let `i` be a closed immersion. If `i^!` takes the constant sheaf to a complex in degrees at
least `m`, then it does so with every lisse sheaf. -/
theorem isGE_upperShriek_of_isLisse [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
    {m : ℤ} (h : ((AdicComplex.upperShriek ℓ i).obj (AdicComplex.constant ℓ X)).IsGE m)
    {F : AdicSheaf ℓ X} (hF : F.IsLisse) :
    ((AdicComplex.upperShriek ℓ i).obj ((Plus.singleFunctor _ 0).obj F)).IsGE m := by
  obtain ⟨J, V, hV, hF⟩ := isLisse_iff_pullback.1 hF
  refine (plus_isGE_iff _ m).2 fun n hn ↦
    isZero_of_coversTop (coversTop_proEtBaseChange i hV) fun j ↦ ?_
  obtain ⟨I, _, ⟨e⟩⟩ := hF j
  have sq : IsPullback ((proEtBaseChange i).obj (V j)).hom (proEtBaseChangeFst i (V j)) i
    (V j).hom := (IsPullback.of_hasPullback _ _).flip
  have : IsClosedImmersion (proEtBaseChangeFst i (V j)) := MorphismProperty.of_isPullback sq ‹_›
  have := AdicComplex.isLeftAdjoint_pushforward_of_isPullback (ℓ := ℓ) sq
  obtain ⟨a⟩ := AdicComplex.nonempty_pullback_upperShriek_iso sq (AdicComplex.constant ℓ X)
  obtain ⟨b⟩ := AdicComplex.nonempty_pullback_upperShriek_iso sq ((Plus.singleFunctor _ 0).obj F)
  have := isGE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ
    ((proEtBaseChange i).obj (V j)).hom) ((AdicComplex.upperShriek ℓ i).obj
      (AdicComplex.constant ℓ X)) m
  have h₁ := Plus.TStructure.t.isGE_of_iso (a ≪≫ (AdicComplex.upperShriek ℓ _).mapIso
    (AdicComplex.pullbackConstantIso ℓ (V j).hom)) m
  exact (isZero_obj_free (Plus.singleFunctor _ 0 ⋙ AdicComplex.upperShriek ℓ _ ⋙
    Plus.homologyFunctor _ n) ((plus_isGE_iff _ m).1 h₁ n hn) I).of_iso
      ((AdicComplex.pullbackHomologyIso ℓ _ n).symm.app _ ≪≫ (Plus.homologyFunctor _ n).mapIso
        (b ≪≫ (AdicComplex.upperShriek ℓ _).mapIso ((AdicComplex.pullbackSingleIso ℓ (V j).hom
          0).app F ≪≫ (Plus.singleFunctor _ 0).mapIso e)))

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ} (s : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension d s]

include s in
/-- Near a point `x`, a smooth scheme of dimension `d` is étale over an affine space such that the
closure of `x` is the inverse image of a coordinate subspace of the same dimension. -/
theorem exists_etale_affineSpace_closure (x : X) :
    ∃ (J N : Type u) (_ : Finite J) (_ : Finite N) (U D : Scheme.{u}) (u : U ⟶ X) (i : D ⟶ U)
      (y : U) (φ : U ⟶ 𝔸(J; 𝔸(N; Spec (.of k)))) (ψ : D ⟶ 𝔸(N; Spec (.of k))),
      IsOpenImmersion u ∧ IsClosedImmersion i ∧ u y = x ∧ (∀ z : U, z ∈ Set.range i ↔ y ⤳ z) ∧
        Etale φ ∧ IsPullback i ψ φ (AffineSpace.homOfVector (𝟙 _) 0) ∧
          Nat.card J + pointDim x = d := by
  have : Smooth s := SmoothOfRelativeDimension.smooth d s
  obtain ⟨Z, i, _, _, hi⟩ := Scheme.exists_isClosedImmersion_range_eq_closure x
  have : LocallyOfFinitePresentation (i ≫ s) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have hη := (i ≫ s).genericPoint_mem_smoothLocus_of_perfectField
  obtain ⟨V, hV⟩ : ∃ V : X.Opens, i ⁻¹ᵁ V = (i ≫ s).smoothLocus := by
    obtain ⟨V, hV, h⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.1 (i ≫ s).smoothLocus.2
    exact ⟨⟨V, hV⟩, Opens.ext h⟩
  have : Smooth ((i ∣_ V) ≫ V.ι ≫ s) := by
    rw [morphismRestrict_ι_assoc, ← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq, ← hV]
    exact (i ⁻¹ᵁ V).ι_preimage_self
  have hx : i (genericPoint Z) = x := ((genericPoint_spec Z).image i.continuous).eq (by
    rw [Set.image_univ, hi, closure_closure]
    exact isGenericPoint_closure)
  obtain ⟨J, N, _, _, U, D, u, v, i', φ, ψ, hu, ⟨w, hw⟩, sq, hφ, sq', hs⟩ :=
    exists_etale_affineSpace (i ∣_ V) (V.ι ≫ s) ⟨genericPoint Z, hV.ge hη⟩
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback sq.flip inferInstance
  have hy : (u ≫ V.ι) (i' w) = x := by
    have h : i' ≫ u ≫ V.ι = v ≫ (i ⁻¹ᵁ V).ι ≫ i := by
      rw [← morphismRestrict_ι, reassoc_of% sq.w]
    refine (congrArg (fun f : D ⟶ X ↦ f w) h).trans ?_
    rw [Scheme.Hom.comp_apply, hw]
    exact hx
  have hi' (z : U) : z ∈ Set.range i' ↔ i' w ⤳ z := by
    rw [range_eq_preimage_of_isPullback sq.flip,
      ← (u ≫ V.ι).isEmbedding.isInducing.specializes_iff, hy, specializes_iff_mem_closure, ← hi]
    exact mem_range_morphismRestrict_iff i V
  have := smoothOfRelativeDimension_affineSpace_over (Spec (.of k)) N
  have := smoothOfRelativeDimension_affineSpace_over 𝔸(N; Spec (.of k)) J
  have h₁ : pointDim x = Nat.card N := by
    have : Etale ψ := MorphismProperty.of_isPullback sq' hφ
    have h := (pointDim_le_and_of_field (ψ ≫ 𝔸(N; Spec (.of k)) ↘ Spec (.of k)) (0 + Nat.card N)
      w).2 fun y h ↦ (h.antisymm (i'.isClosedEmbedding.isInducing.specializes_iff.1
        ((hi' _).1 ⟨y, rfl⟩))).eq
    rw [← hy, ← Scheme.Hom.comp_apply, pointDim_apply_eq s, h, zero_add]
  have h₂ : Nat.card J + Nat.card N = d := by
    have : SmoothOfRelativeDimension (0 + (Nat.card J + Nat.card N)) (u ≫ V.ι ≫ s) := by
      rw [← hs]
      infer_instance
    have : Nonempty U := ⟨i' w⟩
    have h := (topologicalKrullDim_of_smoothOfRelativeDimension (u ≫ V.ι ≫ s)
      (0 + (Nat.card J + Nat.card N))).symm.trans
        (topologicalKrullDim_of_smoothOfRelativeDimension (u ≫ V.ι ≫ s) (0 + (0 + d)))
    rw [zero_add, zero_add, zero_add] at h
    exact_mod_cast h
  exact ⟨J, N, inferInstance, inferInstance, U, D, u ≫ V.ι, i', i' w, φ, ψ, inferInstance,
    inferInstance, hy, hi', hφ, sq', h₁ ▸ h₂⟩

variable (hℓ : (ℓ : k) ≠ 0)

include hℓ s

/-- With supports in the closure of a point, a lisse sheaf on a smooth scheme lies in degrees at
least twice the codimension of the point. -/
theorem isCostalkGE_of_isLisse [IsLocallyNoetherian X] {F : AdicSheaf ℓ X} (hF : F.IsLisse)
    (x : X) : AdicComplex.IsCostalkGE ((Plus.singleFunctor _ 0).obj F) x
      (2 * (d - pointDim x)) := by
  obtain ⟨J, N, _, _, U, D, u, i, y, φ, ψ, _, _, rfl, hi, _, sq, hd⟩ :=
    exists_etale_affineSpace_closure (d := d) s x
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsLocallyNoetherian 𝔸(N; Spec (.of k)) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(N; Spec (.of k)) ↘ Spec (.of k))
  obtain ⟨e⟩ := AdicComplex.nonempty_upperShriek_constant_iso
    (hasLinePurity_constant hℓ (𝔸(N; Spec (.of k)) ↘ Spec (.of k))) sq
  have : Plus.IsGE ((AdicComplex.constant ℓ D)⟦-(2 * Nat.card J : ℤ)⟧) (2 * Nat.card J) :=
    Plus.TStructure.t.isGE_shift ((Plus.singleFunctor _ 0).obj _) 0 _ _ (by lia)
  have := isGE_upperShriek_of_isLisse i
    (Plus.TStructure.t.isGE_of_iso e.symm (2 * Nat.card J)) (hF.pullback u)
  refine .of_isOpenImmersion u i hi ?_
  rw [← hd, Nat.cast_add, add_sub_cancel_right]
  exact Plus.TStructure.t.isGE_of_iso (X := (AdicComplex.upperShriek ℓ i).obj
    ((Plus.singleFunctor _ 0).obj ((AdicSheaf.pullback ℓ u).obj F)))
      ((AdicComplex.upperShriek ℓ i).mapIso ((AdicComplex.pullbackSingleIso ℓ u 0).app F)).symm _

end ComparisonTheorems.GeometricCanonicalBasis
