import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Unique

/-!
# Relative determinants over a field

Over a field the intersection of two common lattices is one, so the relative determinant is a line
as soon as there is a common lattice, and its canonical maps exist and are unique.

## Main results

* `LanglandsStatement.RelativeDet.exists_common_le`
* `LanglandsStatement.RelativeDet.existsUnique_isComposite_of_field`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

variable {F A : Type u} [Field F] [CommRing A] [Algebra F A] {J : Ideal A}

section Intersection

variable {N N' : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] [Module F N']
  [IsScalarTower F A N']

/-- Over a field the intersection of two lattices is one. -/
theorem isLattice_inf {S T : Submodule A N'} (hS : IsLattice F J S) (hT : IsLattice F J T) :
    IsLattice F J (S ⊓ T) := by
  obtain ⟨_, _, m, hm⟩ := hS
  obtain ⟨_, _, n, hn⟩ := hT
  refine ⟨?_, inferInstance, max m n, le_inf ?_ ?_⟩
  · refine Module.Finite.of_injective
      (LinearMap.prod (quotientFactor F inf_le_left) (quotientFactor F inf_le_right) :
        (N' ⧸ S ⊓ T) →ₗ[F] (N' ⧸ S) × (N' ⧸ T)) ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨(Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst ha),
        (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd ha)⟩
  · exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left m n))).trans hm
  · exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right m n))).trans hn

omit [Field F] [Algebra F A] [Module F N'] [IsScalarTower F A N'] in
theorem map_inf_of_injOn {f : N →ₗ[A] N'} {Γ S T : Submodule A N} (hf : ∀ p ∈ Γ, f p = 0 → p = 0)
    (hS : S ≤ Γ) (hT : T ≤ Γ) : (S ⊓ T).map f = S.map f ⊓ T.map f := by
  refine le_antisymm (Submodule.map_inf_le f) ?_
  rintro _ ⟨⟨p, hp, rfl⟩, q, hq, h⟩
  have : q = p := sub_eq_zero.1 (hf _ (sub_mem (hT hq) (hS hp)) (by rw [map_sub, h, sub_self]))
  exact ⟨p, ⟨hp, this ▸ hq⟩, rfl⟩

end Intersection

section Pair

variable {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module F N₀] [IsScalarTower F A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module F N₁] [IsScalarTower F A N₁] {Γ : Submodule A (N₀ × N₁)}
  (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)

/-- Over a field the intersection of two common lattices is one. -/
def CommonLattice.inf (L M : CommonLattice F J Γ) : CommonLattice F J Γ :=
  ⟨L.pairs ⊓ M.pairs, inf_le_left.trans L.2.1, by
    rw [map_inf_of_injOn (f := .fst A N₀ N₁) h₀ L.2.1 M.2.1]
    exact isLattice_inf L.2.2.1 M.2.2.1, by
    rw [map_inf_of_injOn (f := .snd A N₀ N₁) h₁ L.2.1 M.2.1]
    exact isLattice_inf L.2.2.2 M.2.2.2⟩

include h₀ h₁ in
theorem exists_common_le (L M : CommonLattice F J Γ) :
    ∃ K : CommonLattice F J Γ, K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs :=
  ⟨.inf h₀ h₁ L M, inf_le_left, inf_le_right⟩

end Pair

section Triple

variable {P₀ P₁ P₂ : Type u} [AddCommGroup P₀] [Module A P₀] [Module F P₀] [IsScalarTower F A P₀]
  [AddCommGroup P₁] [Module A P₁] [Module F P₁] [IsScalarTower F A P₁] [AddCommGroup P₂]
  [Module A P₂] [Module F P₂] [IsScalarTower F A P₂] {Γ₀₁ : Submodule A (P₀ × P₁)}
  {Γ₁₂ : Submodule A (P₁ × P₂)} {Γ₀₂ : Submodule A (P₀ × P₂)}
  (h₀₁ : ∀ p ∈ Γ₀₁, p.1 = 0 → p = 0) (h₀₁' : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0)
  (h₁₂ : ∀ p ∈ Γ₁₂, p.1 = 0 → p = 0) (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0)
  (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0) (h₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0)
  {T T' : Submodule A (P₀ × P₁ × P₂)} {L₀₁ L₀₁' : CommonLattice F J Γ₀₁}
  {L₁₂ L₁₂' : CommonLattice F J Γ₁₂} {L₀₂ L₀₂' : CommonLattice F J Γ₀₂}

theorem IsTriple.mem_of_mem_sup (h : IsTriple T L₀₁ L₁₂ L₀₂) (h' : IsTriple T' L₀₁' L₁₂' L₀₂') {t}
    (ht : t ∈ T ⊔ T') : (t.1, t.2.1) ∈ Γ₀₁ ∧ t.2 ∈ Γ₁₂ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ht
  exact ⟨add_mem (L₀₁.2.1 (mem_pairs_of_triple h ha).1) (L₀₁'.2.1 (mem_pairs_of_triple h' hb).1),
    add_mem (L₁₂.2.1 (mem_pairs_of_triple h ha).2.1) (L₁₂'.2.1 (mem_pairs_of_triple h' hb).2.1)⟩

/-- Over a field the intersection of two lattices contained in all three modules is one. -/
theorem IsTriple.inf (h : IsTriple T L₀₁ L₁₂ L₀₂) (h' : IsTriple T' L₀₁' L₁₂' L₀₂') :
    IsTriple (T ⊓ T') (.inf h₀₁ h₀₁' L₀₁ L₀₁') (.inf h₁₂ h₁₂' L₁₂ L₁₂')
      (.inf h₀₂ h₀₂' L₀₂ L₀₂') := by
  have h₁ (t) (ht : t ∈ T ⊔ T') (e : t.1 = 0) : t = 0 := Prod.ext e (h₁₂ _
    (h.mem_of_mem_sup h' ht).2 (congrArg Prod.snd (h₀₁ _ (h.mem_of_mem_sup h' ht).1 e)))
  refine ⟨?_, ?_, ?_⟩
  · rw [map_inf_of_injOn (fun t ht e => h₁ t ht (congrArg Prod.fst e)) le_sup_left le_sup_right,
      ← h.left, ← h'.left]
    rfl
  · rw [map_inf_of_injOn (fun t ht e => h₁ t ht (congrArg Prod.fst
      (h₀₁' _ (h.mem_of_mem_sup h' ht).1 (congrArg Prod.fst e)))) le_sup_left le_sup_right,
      ← h.right, ← h'.right]
    rfl
  · rw [map_inf_of_injOn (fun t ht e => h₁ t ht (congrArg Prod.fst e)) le_sup_left le_sup_right,
      ← h.outer, ← h'.outer]
    rfl

include h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' in
/-- Over a field three modules with a lattice contained in all have exactly one composition. -/
theorem existsUnique_isComposite_of_field (hT : IsTriple T L₀₁ L₁₂ L₀₂) :
    ∃! γ : relativeDetLine F J Γ₀₁ ⊗[F] relativeDetLine F J Γ₁₂ ≃ₗ[F] relativeDetLine F J Γ₀₂,
      IsComposite γ :=
  existsUnique_isComposite h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' (exists_common_le h₀₁ h₀₁')
    (exists_common_le h₁₂ h₁₂') (exists_common_le h₀₂ h₀₂') (fun T T' _ _ _ _ _ _ h h' =>
      ⟨T ⊓ T', _, _, _, inf_le_left, inf_le_right, h.inf h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' h'⟩) hT

include h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' in
/-- Over a field the composition composes at every lattice contained in all three modules. -/
theorem IsComposite.composesAt_of_field (hT : IsTriple T L₀₁ L₁₂ L₀₂)
    {γ : relativeDetLine F J Γ₀₁ ⊗[F] relativeDetLine F J Γ₁₂ ≃ₗ[F] relativeDetLine F J Γ₀₂}
    (hγ : IsComposite γ) (ω ω') : ComposesAt ω.1 ω'.1 (γ (ω ⊗ₜ ω')).1 L₀₁ L₁₂ L₀₂ :=
  (exists_composesAt h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' (exists_common_le h₀₁ h₀₁')
    (exists_common_le h₁₂ h₁₂') (exists_common_le h₀₂ h₀₂') hT).elim fun _ h' =>
    (existsUnique_isComposite_of_field h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' hT).unique hγ
      ⟨_, _, _, _, hT.left, hT.right, hT.outer, h'⟩ ▸ h' ω ω'

end Triple

end LanglandsStatement.RelativeDet
