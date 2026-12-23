import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ExtendedQuotients
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FieldTriples
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FreeQuotients

/-!
# Scalars on relative determinants

## Main results

* `LanglandsStatement.RelativeDet.isPushedBy_smul_iff`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

theorem exteriorMap_smul_of_mem {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (c : R) {m : ℕ} {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^m M) :
    exteriorMap (c • LinearMap.id : M →ₗ[R] M) z = c ^ m • z := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    have := (ExteriorAlgebra.ιMulti R m).toMultilinearMap.map_smul_univ (fun _ => c) w
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    refine Eq.trans ?_ this
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    change (List.ofFn fun i => exteriorMap _ (ExteriorAlgebra.ι R (w i))).prod = _
    simp only [exteriorMap_ι]
    exact (ExteriorAlgebra.ιMulti_apply (fun i => c • w i)).symm
  | zero => rw [map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul r a _ ha => rw [exteriorMap_smul, ha, RingHom.id_apply, smul_comm]

variable {F A N₀ N₁ : Type u} [Field F] [CommRing A] [Algebra F A] {J : Ideal A} [AddCommGroup N₀]
  [Module A N₀] [Module F N₀] [IsScalarTower F A N₀] [AddCommGroup N₁] [Module A N₁] [Module F N₁]
  [IsScalarTower F A N₁] {Γ : Submodule A (N₀ × N₁)}

theorem isPush_smul_iff {M N : Type u} [AddCommGroup M] [Module F M] [Module.Finite F M]
    [AddCommGroup N] [Module F N] [Module.Finite F N] (c : F) {m n : ℕ}
    (hm : Module.finrank F M = m) (hn : Module.finrank F N = n)
    (φ φ' : determinant F M →ₗ[F] determinant F N) :
    IsPush (c • LinearMap.id : M →ₗ[F] M) (c • LinearMap.id : N →ₗ[F] N) φ φ' ↔
      c ^ m • φ' = c ^ n • φ := by
  subst hm hn
  have h₀ {x} (hx : x ∈ determinant F M) : exteriorMap (c • LinearMap.id : M →ₗ[F] M) x = _ :=
    exteriorMap_smul_of_mem c (determinant_eq_of_free (R := F) (M := M) ▸ hx)
  have h₁ {x} (hx : x ∈ determinant F N) : exteriorMap (c • LinearMap.id : N →ₗ[F] N) x = _ :=
    exteriorMap_smul_of_mem c (determinant_eq_of_free (R := F) (M := N) ▸ hx)
  refine ⟨fun h => LinearMap.ext fun x => Subtype.ext ?_, fun h x y ⟨hx, hy⟩ => ?_⟩
  · obtain ⟨hx, h⟩ := h x.1 (φ x).1 ⟨x.2, rfl⟩
    rw [h₁ (φ x).2] at h
    refine Eq.trans ?_ h
    rw [LinearMap.smul_apply, ← map_smul]
    exact congrArg (fun z => (φ' z).1) (Subtype.ext (h₀ x.2).symm)
  · rw [← hy, h₀ hx, h₁ (φ ⟨x, hx⟩).2]
    refine ⟨Submodule.smul_mem _ _ hx, ?_⟩
    have := congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩)
    rwa [LinearMap.smul_apply, ← map_smul] at this

/-- A scalar acts on the relative determinant by the difference of the dimensions of the quotients.
-/
theorem isPushedBy_smul_iff (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) {c : F}
    (hc : c ≠ 0) (L : CommonLattice F J Γ) {m n : ℕ} (hm : Module.finrank F (N₀ ⧸ L.left) = m)
    (hn : Module.finrank F (N₁ ⧸ L.right) = n) (ω ω' : relativeDetLine F J Γ) :
    IsPushedBy (c • LinearMap.id : N₀ →ₗ[F] N₀) (c • LinearMap.id : N₁ →ₗ[F] N₁) ω.1 ω'.1 ↔
      c ^ m • ω' = c ^ n • ω := by
  have hdir := exists_common_le (F := F) (J := J) h₀ h₁
  have him (L : CommonLattice F J Γ) : L.IsImage (c • LinearMap.id : N₀ →ₗ[F] N₀)
      (c • LinearMap.id : N₁ →ₗ[F] N₁) L :=
    ⟨fun p hp => (L.pairs.restrictScalars F).smul_mem c hp,
      isExtendedQuotient_of_quotientEquiv (.smulOfNeZero F _ c hc) fun _ => rfl,
      isExtendedQuotient_of_quotientEquiv (.smulOfNeZero F _ c hc) fun _ => rfl⟩
  have hd (n : ℕ) : Submodule.span F (Set.range (c • LinearMap.id : N₀ →ₗ[F] N₀)) ⊔
      (J ^ n • ⊤ : Submodule A N₀).restrictScalars F = ⊤ := eq_top_iff.2 fun v _ =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨c⁻¹ • v, by simp [smul_smul, hc]⟩)
  have := L.2.2.1.1
  have := L.2.2.2.1
  have key (η : relativeDetLine F J Γ) (h : IsPushedBy (c • LinearMap.id : N₀ →ₗ[F] N₀)
      (c • LinearMap.id : N₁ →ₗ[F] N₁) ω.1 η.1) : c ^ m • η = c ^ n • ω := by
    obtain ⟨L', hL', h'⟩ := h L
    obtain rfl : L' = L := Subtype.ext (le_antisymm ((him L).le h₀ hd hL' le_rfl)
      (hL'.le h₀ hd (him L) le_rfl))
    have h'' := (isPush_smul_iff c hm hn _ _).1 ((carriesImages_iff
      (g₀ := (c • LinearMap.id : (N₀ ⧸ L'.left) →ₗ[F] N₀ ⧸ L'.left))
      (g₁ := (c • LinearMap.id : (N₁ ⧸ L'.right) →ₗ[F] N₁ ⧸ L'.right))
      (fun _ => rfl) fun _ => rfl).1 h')
    exact (bijective_valueAt h₀ h₁ hdir L').1 h''
  refine ⟨key ω', fun h => ?_⟩
  refine (exists_isPushedBy h₀ h₁ hdir h₀ h₁ hdir hd (fun L => ⟨L, him L⟩) L).elim fun p hp => ?_
  refine (hp.2 ω ω').2 ?_
  have h' := key (p ω) ((hp.2 _ _).2 rfl)
  rw [← h] at h'
  exact ((smul_right_injective _ (pow_ne_zero m hc)) h').symm

end LanglandsStatement.RelativeDet
