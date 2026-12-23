import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ExtendedQuotients
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Unique

/-!
# Relative determinants and isomorphisms of lattices

## Main results

* `LanglandsStatement.RelativeDet.isExtensionOf_symm_iff`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
  {N₀' N₁' : Type u} [AddCommGroup N₀'] [Module A N₀'] [Module R N₀'] [IsScalarTower R A N₀']
  [AddCommGroup N₁'] [Module A N₁'] [Module R N₁'] [IsScalarTower R A N₁']
  {Γ' : Submodule A (N₀' × N₁')}

/-- An isomorphism onto an image has the inverse isomorphism back. -/
theorem IsExtendedQuotient.symm {e : N₀ ≃ₗ[R] N₀'} {S : Submodule A N₀} {S' : Submodule A N₀'}
    (h : IsExtendedQuotient e.toLinearMap S S') : IsExtendedQuotient e.symm.toLinearMap S' S := by
  obtain ⟨g, hg⟩ := bijective_of_isExtendedQuotient h
  refine isExtendedQuotient_of_quotientEquiv g.symm fun v => g.symm_apply_eq.2 ?_
  rw [hg]
  exact congrArg S'.mkQ (e.apply_symm_apply v).symm

theorem CommonLattice.IsImage.symm {e₀ : N₀ ≃ₗ[R] N₀'} {e₁ : N₁ ≃ₗ[R] N₁'}
    (h' : ∀ p ∈ Γ', (e₀.symm p.1, e₁.symm p.2) ∈ Γ) (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    {L : CommonLattice R J Γ} {L' : CommonLattice R J Γ'}
    (h : L.IsImage e₀.toLinearMap e₁.toLinearMap L') :
    L'.IsImage e₀.symm.toLinearMap e₁.symm.toLinearMap L := by
  refine ⟨fun p hp => ?_, h.2.1.symm, h.2.2.symm⟩
  obtain ⟨q, hq, hqp⟩ : e₀.symm p.1 ∈ L.left := (h.2.1.mem_iff _).2 (by
    change e₀ (e₀.symm p.1) ∈ _
    rw [e₀.apply_symm_apply]
    exact ⟨p, hp, rfl⟩)
  have := h₀ _ (sub_mem (L.2.1 hq) (h' p (L'.2.1 hp))) (sub_eq_zero.2 hqp)
  exact sub_eq_zero.1 this ▸ hq

theorem exteriorMap_symm {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (g : M ≃ₗ[R] M') (x : ExteriorAlgebra R M) :
    exteriorMap g.symm.toLinearMap (exteriorMap g.toLinearMap x) = x := by
  rw [exteriorMap_comp (fun _ => rfl) (h := (LinearMap.id : M →ₗ[R] M)) fun v =>
    (g.symm_apply_apply v).symm,
    exteriorMap_of_id (fun _ => rfl) fun _ => rfl]

theorem IsPush.symm {M N M' N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] {g₀ : M ≃ₗ[R] M'}
    {g₁ : N ≃ₗ[R] N'} {φ : determinant R M →ₗ[R] determinant R N}
    {φ' : determinant R M' →ₗ[R] determinant R N'} (h : IsPush g₀.toLinearMap g₁.toLinearMap φ φ') :
    IsPush g₀.symm.toLinearMap g₁.symm.toLinearMap φ' φ := fun x y ⟨hx, hy⟩ => by
  have hs : Submodule.span R (Set.range g₀.symm.toLinearMap) = ⊤ := by
    rw [← LinearMap.coe_range, LinearEquiv.range, Submodule.span_eq]
  have hx' := exteriorMap_mem _ hs hx
  obtain ⟨_, h'⟩ := h _ _ ⟨hx', rfl⟩
  refine ⟨hx', ((exteriorMap_symm g₁ _).symm.trans (congrArg _ (h'.symm.trans ?_))).trans
    (congrArg _ hy)⟩
  exact congrArg (fun z => (φ' z).1) (Subtype.ext (exteriorMap_symm g₀.symm x))

/-- What is carried along isomorphisms is carried back. -/
theorem carriesImages_symm {e₀ : N₀ ≃ₗ[R] N₀'} {e₁ : N₁ ≃ₗ[R] N₁'} {L : CommonLattice R J Γ}
    {L' : CommonLattice R J Γ'} (h : L.IsImage e₀.toLinearMap e₁.toLinearMap L') {ω : Family R J Γ}
    {ω' : Family R J Γ'} (H : CarriesImages e₀.toLinearMap e₁.toLinearMap ω L ω' L') :
    CarriesImages e₀.symm.toLinearMap e₁.symm.toLinearMap ω' L' ω L := by
  obtain ⟨g₀, hg₀⟩ := bijective_of_isExtendedQuotient h.2.1
  obtain ⟨g₁, hg₁⟩ := bijective_of_isExtendedQuotient h.2.2
  refine (carriesImages_iff (g₀ := g₀.symm.toLinearMap) (g₁ := g₁.symm.toLinearMap)
    (fun v => ?_) fun v => ?_).2
    ((carriesImages_iff (g₀ := g₀.toLinearMap) (g₁ := g₁.toLinearMap) hg₀ hg₁).1 H).symm
  · exact g₀.symm_apply_eq.2 ((congrArg _ (e₀.apply_symm_apply v).symm).trans (hg₀ _).symm)
  · exact g₁.symm_apply_eq.2 ((congrArg _ (e₁.apply_symm_apply v).symm).trans (hg₁ _).symm)

/-- For isomorphisms of the modules the two kinds of canonical maps agree. -/
theorem isExtensionOf_symm_iff (e₀ : N₀ ≃ₗ[A] N₀') (e₁ : N₁ ≃ₗ[A] N₁')
    (h : ∀ p ∈ Γ, (e₀ p.1, e₁ p.2) ∈ Γ') (h' : ∀ p ∈ Γ', (e₀.symm p.1, e₁.symm p.2) ∈ Γ)
    (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0)
    (e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R J Γ') :
    IsExtensionOf (e₀.symm.toLinearMap.restrictScalars R)
        (e₁.symm.toLinearMap.restrictScalars R) e ↔
      ∀ ω, IsPushedBy (e₀.toLinearMap.restrictScalars R) (e₁.toLinearMap.restrictScalars R)
        ω.1 (e ω).1 := by
  refine isExtensionOf_iff.trans ⟨fun H ω L => ?_, fun H => ⟨h', fun L => ?_⟩⟩
  · obtain ⟨K, hK, -, HK⟩ := H.2 L
    exact ⟨K, hK.symm (e₀ := (e₀.restrictScalars R).symm) (e₁ := (e₁.restrictScalars R).symm) h h₀',
      carriesImages_symm (e₀ := (e₀.restrictScalars R).symm) (e₁ := (e₁.restrictScalars R).symm)
        hK (HK ω)⟩
  · obtain ⟨K, hK⟩ := exists_isImage_of_equiv (R := R) e₀ e₁ h L
    refine ⟨K, hK.symm (e₀ := e₀.restrictScalars R) (e₁ := e₁.restrictScalars R) h' h₀,
      fun p _ hp => ?_, fun ω => ?_⟩
    · have e : (e₀ (e₀.symm p.1), e₁ (e₁.symm p.2)) = p :=
        Prod.ext (e₀.apply_symm_apply p.1) (e₁.apply_symm_apply p.2)
      exact (congrArg (· ∈ K.pairs) e).mp (hK.1 _ hp)
    obtain ⟨K', hK', HK'⟩ := H ω L
    have hd (n : ℕ) : Submodule.span R (Set.range (e₀.toLinearMap.restrictScalars R)) ⊔
        (J ^ n • ⊤ : Submodule A N₀').restrictScalars R = ⊤ := eq_top_iff.2 fun v _ =>
      Submodule.mem_sup_left (Submodule.subset_span ⟨e₀.symm v, e₀.apply_symm_apply v⟩)
    obtain rfl : K' = K :=
      Subtype.ext (le_antisymm (hK.le h₀' hd hK' le_rfl) (hK'.le h₀' hd hK le_rfl))
    exact carriesImages_symm (e₀ := e₀.restrictScalars R) (e₁ := e₁.restrictScalars R) hK HK'

end LanglandsStatement.RelativeDet
