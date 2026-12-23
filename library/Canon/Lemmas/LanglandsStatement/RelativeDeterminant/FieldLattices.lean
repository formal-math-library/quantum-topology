import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Line

/-!
# Common lattices over a field

Over a field, if either member of an agreeing pair determines the other, the intersection of two
common lattices is a common lattice.  So with one common lattice the relative determinant has
dimension one.

## Main results

* `LanglandsStatement.RelativeDet.exists_le_of_field`
* `LanglandsStatement.RelativeDet.finrank_relativeDetLine`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

variable {F A N N₀ N₁ : Type u} [Field F] [CommRing A] [Algebra F A] [AddCommGroup N] [Module A N]
  [Module F N] [IsScalarTower F A N] [AddCommGroup N₀] [Module A N₀] [Module F N₀]
  [IsScalarTower F A N₀] [AddCommGroup N₁] [Module A N₁] [Module F N₁] [IsScalarTower F A N₁]
  {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

omit [Module F N₀] [IsScalarTower F A N₀] [Module F N₁] [IsScalarTower F A N₁] in
/-- If a map is injective on the agreeing pairs, lattices are closed under intersections. -/
theorem IsLattice.map_inf {f : N₀ × N₁ →ₗ[A] N} {K K' : Submodule A (N₀ × N₁)} (hK : K ≤ Γ)
    (hK' : K' ≤ Γ) (hf : ∀ p ∈ Γ, f p = 0 → p = 0) (h : IsLattice F J (K.map f))
    (h' : IsLattice F J (K'.map f)) : IsLattice F J ((K ⊓ K').map f) := by
  obtain ⟨_, -, n, hn⟩ := h
  obtain ⟨_, -, n', hn'⟩ := h'
  have key {p q} (hp : p ∈ K) (hq : q ∈ K') (e : f p = f q) : p ∈ K ⊓ K' :=
    ⟨hp, sub_eq_zero.1 (hf _ (sub_mem (hK hp) (hK' hq)) (by rw [map_sub, e, sub_self])) ▸ hq⟩
  let g : (N ⧸ (K ⊓ K').map f) →ₗ[F] (N ⧸ K.map f) × (N ⧸ K'.map f) :=
    ((Submodule.factor (Submodule.map_mono (f := f) inf_le_left)).prod
      (Submodule.factor (Submodule.map_mono (f := f) inf_le_right))).restrictScalars F
  refine ⟨Module.Finite.of_injective g ((injective_iff_map_eq_zero g).2 fun z hz => ?_),
    inferInstance, n + n', fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨p, hp, hpy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hz)
    obtain ⟨q, hq, hqy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hz)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨p, key hp hq (hpy.trans hqy.symm), hpy⟩
  · obtain ⟨p, hp, e⟩ := hn (Submodule.smul_mono_left (Ideal.pow_le_pow_right (n.le_add_right n')) hx)
    obtain ⟨q, hq, e'⟩ :=
      hn' (Submodule.smul_mono_left (Ideal.pow_le_pow_right (n'.le_add_left n)) hx)
    exact ⟨p, key hp hq (e.trans e'.symm), e⟩

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)

include h₀ h₁

/-- **Over a field the common lattices are directed downwards.** -/
theorem exists_le_of_field (L M : CommonLattice F J Γ) :
    ∃ K : CommonLattice F J Γ, K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs :=
  ⟨⟨L.1 ⊓ M.1, inf_le_left.trans L.2.1, L.2.2.1.map_inf L.2.1 M.2.1 h₀ M.2.2.1,
    L.2.2.2.map_inf L.2.1 M.2.1 h₁ M.2.2.2⟩, inf_le_left, inf_le_right⟩

/-- **With a common lattice the relative determinant over a field has dimension one.** -/
theorem finrank_relativeDetLine (L : CommonLattice F J Γ) :
    Module.finrank F (relativeDetLine F J Γ) = 1 :=
  have := invertible_relativeDetLine h₀ h₁ (exists_le_of_field h₀ h₁) L
  Module.Invertible.finrank_eq_one F _

end LanglandsStatement.RelativeDet

end
