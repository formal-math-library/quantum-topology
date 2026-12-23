import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.LisseRank

/-!
# Constructible sheaves

Extensions and inverse images of constructible sheaves of `ℚ̄_ℓ`-modules are constructible. On a
noetherian scheme, kernels and cokernels are constructible, too.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open scoped ZeroObject

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {F G : AdicSheaf ℓ X}

/-- A noetherian scheme is a finite union of irreducible closed subschemes. -/
theorem exists_irreducibleSpace_cover (X : Scheme.{u}) [NoetherianSpace X] :
    ∃ (ι : Type u) (_ : Finite ι) (Z : ι → Scheme.{u}) (i : ∀ j, Z j ⟶ X),
      (∀ j, IsClosedImmersion (i j)) ∧ (∀ j, IrreducibleSpace (Z j)) ∧
        ∀ x, ∃ j, x ∈ Set.range (i j) := by
  have hT (T : irreducibleComponents X) : IsClosed T.1 :=
    isClosed_of_mem_irreducibleComponents _ T.2
  let I (T : irreducibleComponents X) := Scheme.IdealSheafData.vanishingIdeal ⟨T.1, hT T⟩
  have hI (T : irreducibleComponents X) : Set.range (I T).subschemeι = T.1 :=
    (I T).range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  refine ⟨irreducibleComponents X, NoetherianSpace.finite_irreducibleComponents.to_subtype, _,
    fun T ↦ (I T).subschemeι, fun _ ↦ inferInstance, fun T ↦ ?_, fun x ↦
      ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩⟩
  · have := Subtype.irreducibleSpace ((hI T).symm ▸ T.2.1)
    exact (I T).subschemeι.isEmbedding.toHomeomorph.irreducibleSpace_iff.2 this
  · exact hI ⟨_, _⟩ ▸ mem_irreducibleComponent

/-- A sheaf is constructible if its inverse images along a finite family of immersions that covers
the scheme are lisse. -/
theorem isConstructible_of_finite {ι : Type*} [Finite ι] {Z : ι → Scheme.{u}} (i : ∀ j, Z j ⟶ X)
    [∀ j, IsImmersion (i j)] (hi : ∀ x, ∃ j, x ∈ Set.range (i j))
    (h : ∀ j, ((AdicSheaf.pullback ℓ (i j)).obj F).IsLisse) : F.IsConstructible := by
  refine ⟨Nat.card ι, _, fun k ↦ i ((Finite.equivFin ι).symm k), fun _ ↦ inferInstance, fun x ↦ ?_,
    fun _ ↦ h _⟩
  obtain ⟨j, hj⟩ := hi x
  obtain ⟨k, rfl⟩ := (Finite.equivFin ι).symm.surjective j
  exact ⟨k, hj⟩

/-- If the inverse image of a sheaf along `f` is lisse, so is the one along `g ≫ f`. -/
theorem isLisse_pullback_comp {Z : Scheme.{u}} {f : Y ⟶ X} (g : Z ⟶ Y)
    (h : ((AdicSheaf.pullback ℓ f).obj F).IsLisse) :
    ((AdicSheaf.pullback ℓ (g ≫ f)).obj F).IsLisse :=
  isLisse_of_iso ((AdicSheaf.pullbackComp ℓ g f).app F) (h.pullback g)

/-- Two constructible sheaves are lisse on the members of one finite family of locally closed
subschemes that cover the scheme. -/
theorem exists_isImmersion_isLisse (hF : F.IsConstructible) (hG : G.IsConstructible) :
    ∃ (ι : Type) (_ : Finite ι) (Z : ι → Scheme.{u}) (i : ∀ j, Z j ⟶ X),
      (∀ j, IsImmersion (i j)) ∧ (∀ x, ∃ j, x ∈ Set.range (i j)) ∧
      (∀ j, ((AdicSheaf.pullback ℓ (i j)).obj F).IsLisse) ∧
      ∀ j, ((AdicSheaf.pullback ℓ (i j)).obj G).IsLisse := by
  obtain ⟨n, Z, i, hi, hZ, hF⟩ := hF
  obtain ⟨m, Z', i', hi', hZ', hG⟩ := hG
  refine ⟨Fin n × Fin m, inferInstance, fun p ↦ pullback (i p.1) (i' p.2),
    fun p ↦ pullback.fst (i p.1) (i' p.2) ≫ i p.1, fun _ ↦ inferInstance, fun x ↦ ?_,
    fun p ↦ isLisse_pullback_comp _ (hF _), fun p ↦ ?_⟩
  · obtain ⟨j, z, rfl⟩ := hZ x
    obtain ⟨j', z', hz'⟩ := hZ' (i j z)
    obtain ⟨y, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback z z' hz'.symm
    exact ⟨(j, j'), y, rfl⟩
  · dsimp only
    rw [pullback.condition]
    exact isLisse_pullback_comp _ (hG _)

/-- On a noetherian scheme the members of the family can be taken irreducible. -/
theorem exists_stratification [NoetherianSpace X] (hF : F.IsConstructible)
    (hG : G.IsConstructible) :
    ∃ (ι : Type u) (_ : Finite ι) (Z : ι → Scheme.{u}) (i : ∀ j, Z j ⟶ X),
      (∀ j, IsImmersion (i j)) ∧ (∀ j, IrreducibleSpace (Z j)) ∧ (∀ x, ∃ j, x ∈ Set.range (i j)) ∧
      (∀ j, ((AdicSheaf.pullback ℓ (i j)).obj F).IsLisse) ∧
      ∀ j, ((AdicSheaf.pullback ℓ (i j)).obj G).IsLisse := by
  obtain ⟨ι, hι, Z, i, hi, hZ, hF, hG⟩ := exists_isImmersion_isLisse hF hG
  have (p : ι) : NoetherianSpace (Z p) := (i p).isEmbedding.isInducing.noetherianSpace
  choose κ hκ W w hw hW hc using fun p ↦ exists_irreducibleSpace_cover (Z p)
  refine ⟨Σ p, κ p, inferInstance, fun q ↦ W q.1 q.2, fun q ↦ w q.1 q.2 ≫ i q.1,
    fun q ↦ inferInstance, fun q ↦ hW _ _, fun x ↦ ?_, fun q ↦ isLisse_pullback_comp _ (hF _),
    fun q ↦ isLisse_pullback_comp _ (hG _)⟩
  obtain ⟨j, z, rfl⟩ := hZ x
  obtain ⟨k, y, rfl⟩ := hc j z
  exact ⟨⟨j, k⟩, y, rfl⟩

/-- Inverse images of constructible sheaves are constructible. -/
theorem AdicSheaf.IsConstructible.pullback (hF : F.IsConstructible) (f : Y ⟶ X) :
    ((AdicSheaf.pullback ℓ f).obj F).IsConstructible := by
  obtain ⟨n, Z, i, hi, hZ, h⟩ := hF
  refine ⟨n, _, fun j ↦ pullback.snd (i j) f, fun _ ↦ inferInstance, fun y ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, z, hz⟩ := hZ (f y)
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback z y hz
    exact ⟨j, w, hw⟩
  · have h₁ := isLisse_pullback_comp (pullback.fst (i j) f) (h j)
    rw [pullback.condition] at h₁
    exact isLisse_of_iso ((AdicSheaf.pullbackComp ℓ (pullback.snd (i j) f) f).symm.app F) h₁

section Abelian

instance :
    ObjectProperty.IsClosedUnderIsomorphisms (AdicSheaf.IsConstructible (ℓ := ℓ) (X := X)) :=
  ⟨fun e h ↦ isConstructible_of_iso e h⟩

instance : ObjectProperty.ContainsZero (AdicSheaf.IsConstructible (ℓ := ℓ) (X := X)) :=
  ⟨0, isZero_zero _, isConstructible_of_isZero (isZero_zero _)⟩

/-- Extensions of constructible sheaves are constructible. -/
theorem AdicSheaf.IsConstructible.of_shortExact {S : ShortComplex (AdicSheaf ℓ X)}
    (hS : S.ShortExact) (h₁ : S.X₁.IsConstructible) (h₃ : S.X₃.IsConstructible) :
    S.X₂.IsConstructible := by
  obtain ⟨ι, hι, Z, i, hi, hc, h₁, h₃⟩ := exists_isImmersion_isLisse h₁ h₃
  exact isConstructible_of_finite i hc fun j ↦
    .of_shortExact (hS.map_of_exact (AdicSheaf.pullback ℓ (i j))) (h₁ j) (h₃ j)

instance :
    ObjectProperty.IsClosedUnderExtensions (AdicSheaf.IsConstructible (ℓ := ℓ) (X := X)) :=
  ⟨fun hS h₁ h₃ ↦ .of_shortExact hS h₁ h₃⟩

variable [NoetherianSpace X]

/-- On a noetherian scheme, the kernel of a morphism of constructible sheaves is constructible. -/
theorem AdicSheaf.IsConstructible.kernel (φ : F ⟶ G) (hF : F.IsConstructible)
    (hG : G.IsConstructible) : AdicSheaf.IsConstructible (kernel φ) := by
  obtain ⟨ι, hι, Z, i, hi, hZ, hc, hF, hG⟩ := exists_stratification hF hG
  exact isConstructible_of_finite i hc fun j ↦ isLisse_of_iso (PreservesKernel.iso _ φ).symm
    ((hF j).kernel _ (hG j))

/-- On a noetherian scheme, the cokernel of a morphism of constructible sheaves is constructible. -/
theorem AdicSheaf.IsConstructible.cokernel (φ : F ⟶ G) (hF : F.IsConstructible)
    (hG : G.IsConstructible) : AdicSheaf.IsConstructible (cokernel φ) := by
  obtain ⟨ι, hι, Z, i, hi, hZ, hc, hF, hG⟩ := exists_stratification hF hG
  exact isConstructible_of_finite i hc fun j ↦ isLisse_of_iso (PreservesCokernel.iso _ φ).symm
    ((hF j).cokernel _ (hG j))

instance : ObjectProperty.IsClosedUnderKernels (AdicSheaf.IsConstructible (ℓ := ℓ) (X := X)) where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact isConstructible_of_iso ((kernelIsKernel f).conePointUniqueUpToIso hk) (hf.1.kernel f hf.2)

instance :
    ObjectProperty.IsClosedUnderCokernels (AdicSheaf.IsConstructible (ℓ := ℓ) (X := X)) where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact isConstructible_of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hk)
      (hf.1.cokernel f hf.2)

end Abelian

end ComparisonTheorems.GeometricCanonicalBasis
