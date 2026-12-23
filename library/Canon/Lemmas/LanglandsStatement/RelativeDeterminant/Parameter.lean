import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Line

/-!
# Common lattices for an ideal with a parameter

## Main results

* `LanglandsStatement.RelativeDet.exists_common_le_of_parameter`
-/

noncomputable section

universe u

open scoped TensorProduct Pointwise

namespace LanglandsStatement.RelativeDet

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]

/-- An extension of finite projective modules is finite projective. -/
theorem finite_projective_of_extension {L M N : Type u} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R L]
    [Module.Projective R L] [Module.Finite R N] [Module.Projective R N] {i : L →ₗ[R] M}
    {q : M →ₗ[R] N} (hi : Function.Injective i) (h : Function.Exact i q)
    (hq : Function.Surjective q) : Module.Finite R M ∧ Module.Projective R M := by
  obtain ⟨s, r, hqs, hri, hrs, hsum⟩ := exists_splitting hi h hq
  have hl : LinearMap.coprod i s ∘ₗ LinearMap.prod r q = LinearMap.id := by
    rw [← hsum]
    ext v
    simp [add_comm]
  exact ⟨Module.Finite.of_surjective (LinearMap.coprod i s)
    fun v => ⟨_, LinearMap.congr_fun hl v⟩, Module.Projective.of_split _ _ hl⟩

variable {t : A} (ht : ∀ v : N₀, t • v = 0 → v = 0)
  [Module.Finite R (N₀ ⧸ (t • ⊤ : Submodule A N₀))]
  [Module.Projective R (N₀ ⧸ (t • ⊤ : Submodule A N₀))]

include ht in
/-- The multiples of a power of a parameter form a lattice. -/
theorem isLattice_pow_smul (n : ℕ) : IsLattice R (Ideal.span {t}) (t ^ n • ⊤ : Submodule A N₀) := by
  have h : Module.Finite R (N₀ ⧸ (t ^ n • ⊤ : Submodule A N₀)) ∧
      Module.Projective R (N₀ ⧸ (t ^ n • ⊤ : Submodule A N₀)) := by
    induction n with
    | zero =>
      have : Subsingleton (N₀ ⧸ (t ^ 0 • ⊤ : Submodule A N₀)) := by
        rw [pow_zero, one_smul]
        infer_instance
      exact ⟨inferInstance, inferInstance⟩
    | succ n ih =>
      obtain ⟨_, _⟩ := ih
      let i : (N₀ ⧸ (t ^ n • ⊤ : Submodule A N₀)) →ₗ[R] N₀ ⧸ (t ^ (n + 1) • ⊤ : Submodule A N₀) :=
        LinearMap.restrictScalars R (Submodule.mapQ _ _ (LinearMap.lsmul A N₀ t) (by
          rintro _ ⟨v, -, rfl⟩
          exact ⟨v, trivial, by simp [pow_succ', mul_smul, smul_comm (t ^ n) t v]⟩))
      refine finite_projective_of_extension (i := i) (q := quotientFactor R (T := t • ⊤) ?_)
        ((injective_iff_map_eq_zero _).2 fun a ha => ?_) (fun a => ?_) (surjective_quotientFactor _)
      · rintro _ ⟨v, -, rfl⟩
        exact ⟨t ^ n • v, trivial, by simp [pow_succ', mul_smul, smul_comm (t ^ n) t v]⟩
      · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨w, -, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
        refine (Submodule.Quotient.mk_eq_zero _).2 ⟨w, trivial, sub_eq_zero.1 (ht _ ?_)⟩
        rw [smul_sub, sub_eq_zero]
        simpa [pow_succ', mul_smul] using hw
      · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        constructor
        · intro hv
          obtain ⟨w, -, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hv
          exact ⟨Submodule.Quotient.mk w, rfl⟩
        · rintro ⟨b, hb⟩
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          rw [← hb]
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, trivial, rfl⟩
  exact ⟨h.1, h.2, n, by rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]⟩

include ht in
/-- Two common lattices contain a third when the ideal has a parameter modulo which the first
lattice is finite projective. -/
theorem exists_common_le_of_parameter {Γ : Submodule A (N₀ × N₁)} (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) (L M : CommonLattice R (Ideal.span {t}) Γ) :
    ∃ K : CommonLattice R (Ideal.span {t}) Γ, K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs := by
  obtain ⟨_, _, m, hm⟩ := L.2.2.1
  obtain ⟨_, _, n, hn⟩ := M.2.2.1
  obtain ⟨_, _, s, hs⟩ := L.2.2.2
  let K : Submodule A (N₀ × N₁) := L.pairs ⊓ (t ^ max m n • ⊤ : Submodule A N₀).comap (.fst A N₀ N₁)
  have hKL : K ≤ L.pairs := inf_le_left
  have hp (k : ℕ) (hk : k ≤ max m n) :
    (t ^ max m n • ⊤ : Submodule A N₀) ≤ Ideal.span {t} ^ k • ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul, ← Ideal.span_singleton_pow]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hk)
  have hl : K.map (.fst A N₀ N₁) = t ^ max m n • ⊤ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right) fun v hv => ?_
    obtain ⟨p, hp', rfl⟩ := hm (hp m (le_max_left m n) hv)
    exact ⟨p, ⟨hp', hv⟩, rfl⟩
  have hlat := isLattice_pow_smul (R := R) ht (max m n)
  rw [← hl] at hlat
  obtain ⟨_, _, -⟩ := hlat
  obtain ⟨_, _⟩ := finite_projective_of_exact
    (injective_subquotientMap (R := R) (f := .fst A N₀ N₁) h₀ L.2.1 hKL)
    (exact_subquotientMap hKL) (surjective_quotientFactor _)
  obtain ⟨hf, hpr⟩ := finite_projective_of_extension
    (injective_subquotientMap (R := R) (f := .snd A N₀ N₁) h₁ L.2.1 hKL)
    (exact_subquotientMap hKL) (surjective_quotientFactor _)
  refine ⟨⟨K, hKL.trans L.2.1, ⟨‹_›, ‹_›, max m n, ?_⟩, hf, hpr, max m n + s, ?_⟩, hKL,
    fun p hpK => ?_⟩
  · rw [hl, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  · rw [pow_add, mul_smul, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨p, hpL, rfl⟩ := hs hv
    exact ⟨t ^ max m n • p, ⟨Submodule.smul_mem _ _ hpL, p.1, trivial, rfl⟩, rfl⟩
  · obtain ⟨q, hq, hqp⟩ := hn (hp n (le_max_right m n) hpK.2)
    have : q = p := sub_eq_zero.1 (h₀ _ (sub_mem (M.2.1 hq) (L.2.1 hpK.1)) (by
      rw [Prod.fst_sub, sub_eq_zero]; exact hqp))
    exact this ▸ hq

end LanglandsStatement.RelativeDet
