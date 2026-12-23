import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ConstantRank
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Images

/-!
# Automorphisms of two lattices

Automorphisms of two lattices that respect their agreeing pairs act on the relative determinant.  If
the agreeing pairs are a common lattice with quotients of rank `n`, on which the automorphisms are
the scalars `a` and `b`, they act by `(b / a) ^ n`.

## Main results

* `LanglandsStatement.RelativeDet.isPushedBy_iff_of_scalar`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R : Type u} [CommRing R]

section Scalars

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

/-- A scalar acts on the `n`th exterior power by its `n`th power. -/
theorem exteriorMap_smul_id (a : R) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    exteriorMap (a • LinearMap.id : M →ₗ[R] M) x = a ^ n • x := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have h := (ιMulti R n).map_smul_univ (fun _ => a) v
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [← h, ιMulti_apply, ιMulti_apply, map_list_prod, List.map_ofFn]
    exact congrArg (fun w => (List.ofFn w).prod) (funext fun i => exteriorMap_ι _ _)
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [exteriorMap_smul, hx, smul_comm, RingHom.id_apply]

/-- A map of determinants sends images under scalars to images under scalars exactly if it is
multiplied. -/
theorem isPush_smul_id_iff [Module.Finite R M] [Module.Projective R M] [Module.Finite R N]
    [Module.Projective R N] (hM : ∀ p, Module.rankAtStalk (R := R) M p = n)
    (hN : ∀ p, Module.rankAtStalk (R := R) N p = n) {a b : R}
    {φ ψ : determinant R M →ₗ[R] determinant R N} :
    IsPush (a • LinearMap.id : M →ₗ[R] M) (b • LinearMap.id : N →ₗ[R] N) φ ψ ↔
      a ^ n • ψ = b ^ n • φ := by
  have hx (x : determinant R M) := exteriorMap_smul_id a ((determinant_eq hM).le x.2)
  have hy (y : determinant R N) := exteriorMap_smul_id b ((determinant_eq hN).le y.2)
  have e (x : determinant R M) (h) : ψ ⟨exteriorMap (a • LinearMap.id : M →ₗ[R] M) x, h⟩ =
      a ^ n • ψ x := (congrArg ψ (Subtype.ext (hx x))).trans (ψ.map_smul (a ^ n) x)
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    obtain ⟨h₁, h₂⟩ := h x (φ x) ⟨x.2, rfl⟩
    exact (e x h₁).symm.trans (Subtype.ext (h₂.trans (hy (φ x))))
  · rintro h x _ ⟨h₁, rfl⟩
    refine ⟨hx ⟨x, h₁⟩ ▸ (a ^ n • (⟨x, h₁⟩ : determinant R M)).2, ?_⟩
    exact (congrArg Subtype.val ((e ⟨x, h₁⟩ _).trans (LinearMap.congr_fun h _))).trans (hy _).symm

end Scalars

variable {A : Type u} [CommRing A] [Algebra R A] {J : Ideal A}

section Lattice

variable {N : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  (e : N ≃ₗ[A] N) {L : Submodule A N}

/-- An automorphism takes a lattice to a lattice. -/
theorem IsLattice.map_equiv (h : IsLattice R J L) : IsLattice R J (L.map e.toLinearMap) := by
  obtain ⟨_, _, n, hn⟩ := h
  let q : (N ⧸ L) ≃ₗ[R] N ⧸ L.map e.toLinearMap :=
    (Submodule.Quotient.equiv L _ e rfl).restrictScalars R
  have h := Submodule.map_mono (f := e.toLinearMap) hn
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 e.surjective] at h
  exact ⟨Module.Finite.equiv q, Module.Projective.of_equiv q, n, h⟩

variable {e} {σ : R →+* R} {f : N →ₛₗ[σ] N}

/-- The quotients by a lattice and by its image are identified. -/
theorem isExtendedQuotient_map_equiv (hσ : ∀ r, σ r = r) (hf : ∀ v, f v = e v) :
    IsExtendedQuotient f L (L.map e.toLinearMap) := by
  obtain rfl : σ = RingHom.id R := RingHom.ext hσ
  exact ⟨((Submodule.Quotient.equiv L _ e rfl).restrictScalars R).toLinearMap,
    fun v => congrArg (Submodule.mkQ _) (hf v).symm, IsBaseChange.ofEquiv _⟩

end Lattice

variable {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {Γ : Submodule A (N₀ × N₁)}
  {e₀ : N₀ ≃ₗ[A] N₀} {e₁ : N₁ ≃ₗ[A] N₁}

omit [Module R N₀] [IsScalarTower R A N₀] [Module R N₁] [IsScalarTower R A N₁] in
/-- The members of the images of pairs are the images of the members. -/
theorem map_prodCongr (K : Submodule A (N₀ × N₁)) :
    (K.map (e₀.prodCongr e₁).toLinearMap).map (LinearMap.fst A N₀ N₁) =
        (K.map (LinearMap.fst A N₀ N₁)).map e₀.toLinearMap ∧
      (K.map (e₀.prodCongr e₁).toLinearMap).map (LinearMap.snd A N₀ N₁) =
        (K.map (LinearMap.snd A N₀ N₁)).map e₁.toLinearMap := by
  constructor <;> rw [← Submodule.map_comp, ← Submodule.map_comp] <;> rfl

variable (hΓ : ∀ p, (e₀ p.1, e₁ p.2) ∈ Γ ↔ p ∈ Γ)

/-- The image of a common lattice under automorphisms that respect the agreeing pairs. -/
def CommonLattice.image (L : CommonLattice R J Γ) : CommonLattice R J Γ :=
  ⟨L.pairs.map (e₀.prodCongr e₁).toLinearMap, fun _ ⟨p, hp, h⟩ => h ▸ (hΓ p).2 (L.2.1 hp),
    (map_prodCongr L.pairs).1 ▸ L.2.2.1.map_equiv e₀,
    (map_prodCongr L.pairs).2 ▸ L.2.2.2.map_equiv e₁⟩

variable {σ : R →+* R} (hσ : ∀ r, σ r = r) {f₀ : N₀ →ₛₗ[σ] N₀} {f₁ : N₁ →ₛₗ[σ] N₁}
  (hf₀ : ∀ v, f₀ v = e₀ v) (hf₁ : ∀ v, f₁ v = e₁ v)

include hσ hf₀ hf₁ in
theorem CommonLattice.isImage_image (L : CommonLattice R J Γ) : L.IsImage f₀ f₁ (L.image hΓ) := by
  have h₀ : (L.image hΓ).left = L.left.map e₀.toLinearMap := (map_prodCongr L.pairs).1
  have h₁ : (L.image hΓ).right = L.right.map e₁.toLinearMap := (map_prodCongr L.pairs).2
  refine ⟨fun p hp => ⟨p, hp, Prod.ext (hf₀ _).symm (hf₁ _).symm⟩, ?_, ?_⟩
  · rw [h₀]
    exact isExtendedQuotient_map_equiv hσ hf₀
  · rw [h₁]
    exact isExtendedQuotient_map_equiv hσ hf₁

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
    K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) {L : CommonLattice R J Γ} (hL : L.pairs = Γ) {n : ℕ}
  (hn₀ : ∀ p, Module.rankAtStalk (R := R) (N₀ ⧸ L.left) p = n)
  (hn₁ : ∀ p, Module.rankAtStalk (R := R) (N₁ ⧸ L.right) p = n) {a b : R}
  (ha : ∀ v, e₀ v - a • v ∈ L.left) (hb : ∀ v, e₁ v - b • v ∈ L.right) {ω ζ : relativeDetLine R J Γ}

include hΓ hσ hf₀ hf₁ h₀ h₁ hdir hL hn₀ hn₁ ha hb in
/-- **Automorphisms that are scalars on the quotients by all agreeing pairs**, if these are a common
lattice with quotients of rank `n`, push an element to its multiple by `(b / a) ^ n` alone. -/
theorem isPushedBy_iff_of_scalar : IsPushedBy f₀ f₁ ω.1 ζ.1 ↔ a ^ n • ζ = b ^ n • ω := by
  have hI := L.isImage_image hΓ hσ hf₀ hf₁
  have e : L.image hΓ = L := Subtype.ext (le_antisymm ((L.image hΓ).2.1.trans hL.ge) fun p hp =>
    ⟨(e₀.symm p.1, e₁.symm p.2), hL.ge ((hΓ _).1 (by simpa using hL.le hp)), by simp⟩)
  rw [e] at hI
  have key : CarriesImages f₀ f₁ ω.1 L ζ.1 L ↔ a ^ n • ζ = b ^ n • ω := by
    obtain rfl : σ = RingHom.id R := RingHom.ext hσ
    have := L.2.2.1.1
    have := L.2.2.1.2.1
    have := L.2.2.2.1
    have := L.2.2.2.2.1
    refine (carriesImages_iff (g₀ := a • LinearMap.id) (g₁ := b • LinearMap.id)
      (fun v => ?_) fun v => ?_).trans ((isPush_smul_id_iff hn₀ hn₁).trans
        ((bijective_valueAt h₀ h₁ hdir L).1.eq_iff (a := a ^ n • ζ) (b := b ^ n • ω)))
    · rw [hf₀]
      exact ((Submodule.Quotient.eq L.left).2 (ha v)).symm
    · rw [hf₁]
      exact ((Submodule.Quotient.eq L.right).2 (hb v)).symm
  refine ⟨fun h => ?_, fun h M => ?_⟩
  · obtain ⟨L', hL', h'⟩ := h L
    obtain rfl := eq_of_isImage_of_le h₀ hI hL' (L'.2.1.trans hL.ge)
    exact key.1 h'
  · exact ⟨M.image hΓ, M.isImage_image hΓ hσ hf₀ hf₁,
      (carriesImages_iff_of_le h₀ h₁ h₀ h₁ ω.2 ζ.2 hI (M.isImage_image hΓ hσ hf₀ hf₁)
        (M.2.1.trans hL.ge) ((M.image hΓ).2.1.trans hL.ge)).1 (key.2 h)⟩

end LanglandsStatement.RelativeDet

end
