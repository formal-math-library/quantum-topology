import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Images

/-!
# Common lattices with the same quotients

## Main results

* `LanglandsStatement.RelativeDet.isExtensionOf_iff`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R : Type u} [CommRing R]

theorem exteriorMap_eq_map {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (f : M →ₗ[R] M') (x : ExteriorAlgebra R M) :
    exteriorMap f x = ExteriorAlgebra.map f x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [exteriorMap_algebraMap, AlgHom.commutes]; rfl
  | ι v => rw [exteriorMap_ι, ExteriorAlgebra.map_apply_ι]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Scalars extended along the identity change nothing. -/
theorem bijective_of_isExtendedQuotient {N P : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
    {π : P →ₗ[R] N} {K : Submodule B P} {L : Submodule A N} (h : IsExtendedQuotient π K L) :
    ∃ g : (P ⧸ K) ≃ₗ[R] N ⧸ L, ∀ v, g (K.mkQ v) = L.mkQ (π v) := by
  obtain ⟨g, Λ, hg, hΛ, hΛg⟩ := h.exists_map
  have e : ⇑g = Λ ∘ (TensorProduct.lid R (P ⧸ K)).symm := funext fun q => (hΛg q).symm
  have hgb : Function.Bijective g := e ▸ hΛ.comp (LinearEquiv.bijective _)
  exact ⟨LinearEquiv.ofBijective g hgb, hg⟩

theorem isExtendedQuotient_iff {N P : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
    {π : P →ₗ[R] N} {K : Submodule B P} {L : Submodule A N} :
    IsExtendedQuotient π K L ↔ ∃ q : (P ⧸ K) ≃ₗ[R] N ⧸ L, IsInducedBy π q :=
  ⟨bijective_of_isExtendedQuotient, fun ⟨q, h⟩ => ⟨q.toLinearMap, h, IsBaseChange.ofEquiv q⟩⟩

/-- Classes are mapped by a map of the quotients as elements by the map of the modules. -/
theorem IsInducedBy.map_classOf {N P : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
    {π : P →ₗ[R] N} {K : Submodule B P} {L : Submodule A N} {q : (P ⧸ K) ≃ₗ[R] N ⧸ L}
    (h : IsInducedBy π q) (x : ExteriorAlgebra R P) :
    map q.toLinearMap (classOf K x) = classOf L (map π x) :=
  (map_map _ _ x).trans ((congrArg (map · x) (LinearMap.ext h)).trans (map_map _ _ x).symm)

variable {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

variable {ω : Family R J Γ} {L : CommonLattice R J Γ} {ω' : Family R JB ΓB}
  {K : CommonLattice R JB ΓB} {q₀ : (P₀ ⧸ K.left) ≃ₗ[R] N₀ ⧸ L.left}
  {q₁ : (P₁ ⧸ K.right) ≃ₗ[R] N₁ ⧸ L.right} (h₀ : IsInducedBy π₀ q₀) (h₁ : IsInducedBy π₁ q₁)

include h₀ h₁ in
/-- When the quotients are the same, a family that carries the images of what another one carries
carries no other images. -/
theorem Carries.of_map (H : ∀ x y, Carries ω' K x y → Carries ω L (map π₀ x) (map π₁ y))
    {x : ExteriorAlgebra R P₀} {y : ExteriorAlgebra R P₁}
    (hxy : Carries ω L (map π₀ x) (map π₁ y)) : Carries ω' K x y := by
  have hx : classOf K.left x ∈ determinant R (P₀ ⧸ K.left) := by
    have := map_mem q₀.symm hxy.1
    rwa [← h₀.map_classOf, map_map, q₀.symm_comp, map_id, AlgHom.id_apply] at this
  obtain ⟨z, hz⟩ := surjective_classOf K.right (ω' K ⟨_, hx⟩).1
  refine ⟨hx, hz.symm.trans (map_injective ⟨q₁.symm.toLinearMap, q₁.symm_comp⟩ ?_)⟩
  rw [h₁.map_classOf, h₁.map_classOf]
  exact (H x z ⟨hx, hz.symm⟩).2.symm.trans hxy.2

include h₀ h₁ in
/-- Two families are the same map of the determinants of the same quotients if the second carries
the images of what the first carries. -/
theorem comp_determinantMap_iff : determinantMap q₁ ∘ₗ ω' K = ω L ∘ₗ determinantMap q₀ ↔
    ∀ x y, Carries ω' K x y → Carries ω L (map π₀ x) (map π₁ y) := by
  refine ⟨fun H x y ⟨hx, hxy⟩ => ?_, fun H => LinearMap.ext fun d => ?_⟩
  · have h := congrArg Subtype.val (LinearMap.congr_fun H ⟨_, hx⟩)
    have e := congrArg (map q₁.toLinearMap) hxy
    exact ⟨h₀.map_classOf x ▸ map_mem q₀ hx, (congrArg (fun z => (ω L z).1)
      (Subtype.ext (h₀.map_classOf x).symm)).trans (h.symm.trans (e.trans (h₁.map_classOf y)))⟩
  · obtain ⟨x, hx⟩ := surjective_classOf K.left d.1
    obtain ⟨y, hy⟩ := surjective_classOf K.right (ω' K d).1
    have hd : classOf K.left x ∈ determinant R (P₀ ⧸ K.left) := hx ▸ d.2
    obtain rfl : d = ⟨_, hd⟩ := Subtype.ext hx.symm
    obtain ⟨hx', h⟩ := H x y ⟨hd, hy.symm⟩
    exact Subtype.ext ((congrArg (map q₁.toLinearMap) hy.symm).trans ((h₁.map_classOf y).trans
      (h.symm.trans (congrArg (fun z => (ω L z).1) (Subtype.ext (h₀.map_classOf x).symm)))))

/-- The canonical isomorphism for a larger disc, by images of common lattices. -/
theorem isExtensionOf_iff {e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB} :
    IsExtensionOf π₀ π₁ e ↔ (∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ Γ) ∧
      ∀ L : CommonLattice R J Γ, ∃ K : CommonLattice R JB ΓB, K.IsImage π₀ π₁ L ∧
        (∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L.pairs → p ∈ K.pairs) ∧
          ∀ ω, CarriesImages π₀ π₁ (e ω).1 K ω.1 L := by
  refine and_congr_right fun _ => forall_congr' fun L => exists_congr fun K => ?_
  simp only [CarriesImages, exteriorMap_eq_map, CommonLattice.IsImage, isExtendedQuotient_iff]
  exact ⟨fun ⟨q₀, q₁, h, h₀, h₁, H⟩ => ⟨⟨fun p hp => (h p (K.2.1 hp)).1 hp, ⟨q₀, h₀⟩, q₁, h₁⟩,
      fun p hp => (h p hp).2, fun ω => (comp_determinantMap_iff h₀ h₁).1 (H ω)⟩,
    fun ⟨⟨h, ⟨q₀, h₀⟩, q₁, h₁⟩, h', H⟩ => ⟨q₀, q₁, fun p hp => ⟨h p, h' p hp⟩, h₀, h₁,
      fun ω => (comp_determinantMap_iff h₀ h₁).2 (H ω)⟩⟩

theorem IsExtensionOf.exists_isImage
    {e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB} (h : IsExtensionOf π₀ π₁ e)
    (L : CommonLattice R J Γ) : ∃ K : CommonLattice R JB ΓB, K.IsImage π₀ π₁ L ∧
      ∀ ω, CarriesImages π₀ π₁ (e ω).1 K ω.1 L :=
  ((isExtensionOf_iff.1 h).2 L).imp fun _ hK => ⟨hK.1, hK.2.2⟩

end LanglandsStatement.RelativeDet
