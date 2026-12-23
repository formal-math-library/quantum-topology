import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Lattices

/-!
# The relative determinant by a lattice that contains both

For two lattices in a larger one, `L`, the relative determinant is `det(L/Λ₀) ⊗ det(L/Λ₁)⁻¹`, the
maps of the determinants of the quotients of `L`.

## Main results

* `LanglandsStatement.RelativeDet.existsUnique_equiv_largerLattice`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

section Exchange

variable {R : Type u} [CommRing R] {P₀ P₁ M Q₀ Q₁ : Type u} [AddCommGroup P₀] [Module R P₀]
  [AddCommGroup P₁] [Module R P₁] [AddCommGroup M] [Module R M] [AddCommGroup Q₀] [Module R Q₀]
  [AddCommGroup Q₁] [Module R Q₁] {i₀ : P₀ →ₗ[R] M} {q₀ : M →ₗ[R] Q₀} {i₁ : P₁ →ₗ[R] M}
  {q₁ : M →ₗ[R] Q₁}

variable (i₀ q₀ i₁ q₁) in
/-- A map of the determinants of two submodules and one of those of the quotients by them correspond
when they give the same products in the determinant of the module. -/
def Exchanges (φ : determinant R P₀ →ₗ[R] determinant R P₁)
    (ψ : determinant R Q₁ →ₗ[R] determinant R Q₀) : Prop :=
  ∀ (x : ExteriorAlgebra R P₀) (y : ExteriorAlgebra R P₁) (a b : ExteriorAlgebra R M),
    SendsTo φ x y → SendsTo ψ (map q₁ a) (map q₀ b) → b * map i₀ x = a * map i₁ y

/-- Each map of the determinants of the submodules corresponds to exactly one of those of the
quotients, linearly. -/
theorem exists_exchange [Module.Finite R P₀] [Module.Projective R P₀] [Module.Finite R P₁]
    [Module.Projective R P₁] [Module.Finite R Q₀] [Module.Projective R Q₀] [Module.Finite R Q₁]
    [Module.Projective R Q₁] (hi₀ : Function.Injective i₀) (h₀ : Function.Exact i₀ q₀)
    (hq₀ : Function.Surjective q₀) (hi₁ : Function.Injective i₁) (h₁ : Function.Exact i₁ q₁)
    (hq₁ : Function.Surjective q₁) :
    ∃ T : (determinant R P₀ →ₗ[R] determinant R P₁) ≃ₗ[R]
        (determinant R Q₁ →ₗ[R] determinant R Q₀),
      ∀ φ ψ, Exchanges i₀ q₀ i₁ q₁ φ ψ ↔ ψ = T φ := by
  obtain ⟨μ₀, hμ₀⟩ := exists_wedgeEquiv hi₀ h₀ hq₀
  obtain ⟨μ₁, hμ₁⟩ := exists_wedgeEquiv hi₁ h₁ hq₁
  let e := TensorProduct.comm R _ _ ≪≫ₗ Module.Invertible.linearEquiv R (determinant R Q₁)
  let e' := TensorProduct.comm R _ _ ≪≫ₗ Module.Invertible.linearEquiv R (determinant R P₀)
  let E := Module.Invertible.rTensorEquiv (determinant R Q₁) (determinant R Q₀) e'
  let T := Module.Invertible.rTensorEquiv (determinant R P₀) (determinant R P₁) e ≪≫ₗ
    LinearEquiv.arrowCongr (TensorProduct.comm R _ _)
      (TensorProduct.comm R _ _ ≪≫ₗ μ₁ ≪≫ₗ μ₀.symm) ≪≫ₗ E.symm
  have hT φ a x : μ₀ (T φ a ⊗ₜ x) = μ₁ (a ⊗ₜ φ x) := by
    have h : E (T φ) (a ⊗ₜ x) = μ₀.symm (μ₁ (a ⊗ₜ φ x)) := by
      rw [show E (T φ) = _ from E.apply_symm_apply _]
      rfl
    exact (congrArg μ₀ h).trans (μ₀.apply_symm_apply _)
  refine ⟨T, fun φ ψ => ⟨fun h => E.injective (TensorProduct.ext' fun a x => ?_), ?_⟩⟩
  · obtain ⟨a, ha⟩ := a
    obtain ⟨a, rfl⟩ := map_surjective_iff.2 hq₁ a
    obtain ⟨b, hb⟩ := map_surjective_iff.2 hq₀ (ψ ⟨_, ha⟩).1
    have e₀ : ψ ⟨_, ha⟩ = ⟨map q₀ b, hb ▸ (ψ ⟨_, ha⟩).2⟩ := Subtype.ext hb.symm
    have key : μ₀ (ψ ⟨_, ha⟩ ⊗ₜ x) = μ₀ (T φ ⟨_, ha⟩ ⊗ₜ x) := by
      rw [hT, e₀]
      refine Subtype.ext ?_
      rw [hμ₀, hμ₁]
      exact h x (φ x) a b ⟨x.2, rfl⟩ ⟨ha, hb.symm⟩
    exact μ₀.injective key
  · rintro rfl x y a b ⟨hx, rfl⟩ ⟨ha, hb⟩
    have e₀ : T φ ⟨_, ha⟩ = ⟨map q₀ b, hb ▸ (T φ ⟨_, ha⟩).2⟩ := Subtype.ext hb
    have h := congrArg Subtype.val (hT φ ⟨_, ha⟩ ⟨x, hx⟩)
    rwa [e₀, hμ₀, hμ₁] at h

end Exchange

/-- An extension of projective modules is projective. -/
theorem projective_of_extension {R L M N : Type u} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Projective R L]
    [Module.Projective R N] {i : L →ₗ[R] M} {q : M →ₗ[R] N} (hi : Function.Injective i)
    (h : Function.Exact i q) (hq : Function.Surjective q) : Module.Projective R M := by
  obtain ⟨s, r, -, -, -, hsr⟩ := exists_splitting hi h hq
  exact Module.Projective.of_split (q.prod r) (s.coprod i) (LinearMap.ext fun v =>
    LinearMap.congr_fun hsr v)

section Inclusion

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N N₀ : Type u} [AddCommGroup N]
  [Module A N] [Module R N] [IsScalarTower R A N] [AddCommGroup N₀] [Module A N₀] [Module R N₀]
  [IsScalarTower R A N₀] {S : Submodule A N₀} {K K' : Submodule A N} {j : N₀ →ₗ[A] N}

variable (R) in
/-- The map of quotients that an inclusion of lattices induces. -/
def quotientInclusion (h : S ≤ K.comap j) : (N₀ ⧸ S) →ₗ[R] N ⧸ K :=
  LinearMap.restrictScalars R (S.mapQ K j h)

theorem injective_quotientInclusion (h : S ≤ K.comap j) (h' : K.comap j ≤ S) :
    Function.Injective (quotientInclusion R h) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact (Submodule.Quotient.mk_eq_zero _).2 (h' ((Submodule.Quotient.mk_eq_zero K).1 ha))

theorem exact_quotientInclusion (h : S ≤ K.comap j) (hK : K ≤ LinearMap.range j) :
    Function.Exact (quotientInclusion R h) (quotientFactor R hK) := by
  intro a
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  constructor
  · intro hv
    obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hv
    exact ⟨Submodule.Quotient.mk w, rfl⟩
  · rintro ⟨b, hb⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [← hb]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩

end Inclusion

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {J : Ideal A} {N N₀ N₁ : Type u}
  [AddCommGroup N] [Module A N] [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]

section Pairs

variable (j₀ : N₀ →ₗ[A] N) (j₁ : N₁ →ₗ[A] N)

/-- The pairs of vectors of two lattices that agree in a larger one. -/
def agreeingPairs : Submodule A (N₀ × N₁) :=
  LinearMap.eqLocus (j₀ ∘ₗ .fst A N₀ N₁) (j₁ ∘ₗ .snd A N₀ N₁)

end Pairs

variable {j₀ : N₀ →ₗ[A] N} {j₁ : N₁ →ₗ[A] N}

/-- A common lattice as a submodule of the larger one. -/
abbrev CommonLattice.toSubmodule (L : CommonLattice R J (agreeingPairs j₀ j₁)) : Submodule A N :=
  L.pairs.map (j₀ ∘ₗ .fst A N₀ N₁)

namespace CommonLattice

variable (L : CommonLattice R J (agreeingPairs j₀ j₁))

theorem left_le : L.left ≤ L.toSubmodule.comap j₀ := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

theorem right_le : L.right ≤ L.toSubmodule.comap j₁ := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, L.2.1 hp⟩

theorem le_left (h₀ : Function.Injective j₀) : L.toSubmodule.comap j₀ ≤ L.left := by
  rintro v ⟨p, hp, h⟩
  exact ⟨p, hp, h₀ h⟩

theorem le_right (h₁ : Function.Injective j₁) : L.toSubmodule.comap j₁ ≤ L.right := by
  rintro v ⟨p, hp, h⟩
  exact ⟨p, hp, h₁ ((L.2.1 hp).symm.trans h)⟩

theorem toSubmodule_le₀ : L.toSubmodule ≤ LinearMap.range j₀ := by
  rintro _ ⟨p, -, rfl⟩
  exact ⟨p.1, rfl⟩

theorem toSubmodule_le₁ : L.toSubmodule ≤ LinearMap.range j₁ := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.2, (L.2.1 hp).symm⟩

variable [Module R N] [IsScalarTower R A N]

/-- The map of the determinants of the quotients by a common lattice and that of the quotients of
the larger lattice give the same products. -/
def IsTurned (φ : determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right))
    (ψ : determinant R (N ⧸ LinearMap.range j₁) →ₗ[R] determinant R (N ⧸ LinearMap.range j₀)) :
    Prop :=
  Exchanges (quotientInclusion R L.left_le) (quotientFactor R L.toSubmodule_le₀)
    (quotientInclusion R L.right_le) (quotientFactor R L.toSubmodule_le₁) φ ψ

end CommonLattice

open CommonLattice

section Quotients

variable [Module R N] [IsScalarTower R A N] (h₀ : Function.Injective j₀)
  (h₁ : Function.Injective j₁) [Module.Projective R (N ⧸ LinearMap.range j₀)]

include h₀ h₁ in
/-- For a smaller common lattice the maps correspond too. -/
theorem IsStep.isTurned {L L' : CommonLattice R J (agreeingPairs j₀ j₁)} {h : L'.pairs ≤ L.pairs}
    {φ φ' ψ} (H : IsStep L L' h φ φ') (hψ : L.IsTurned φ ψ) : L'.IsTurned φ' ψ := by
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := projective_of_extension (injective_quotientInclusion (R := R) L.left_le (L.le_left h₀))
    (exact_quotientInclusion _ L.toSubmodule_le₀) (surjective_quotientFactor _)
  have hΓ : ∀ p ∈ agreeingPairs j₀ j₁, p.1 = 0 → p = 0 := fun p hp h => Prod.ext h <| h₁ <|
    (show j₀ p.1 = j₁ p.2 from hp).symm.trans (by rw [h, map_zero, Prod.snd_zero, map_zero])
  have hΓ' : ∀ p ∈ agreeingPairs j₀ j₁, (j₀ ∘ₗ .fst A N₀ N₁) p = 0 → p = 0 := fun p hp h =>
    hΓ p hp (h₀ (h.trans (map_zero _).symm))
  rintro x y a b ⟨hx, rfl⟩ hab
  let P (x : ExteriorAlgebra R (N₀ ⧸ L'.left)) : Prop := ∃ hx : x ∈ determinant R _,
    b * map (quotientInclusion R L'.left_le) x =
      a * map (quotientInclusion R L'.right_le) (φ' ⟨x, hx⟩ : ExteriorAlgebra R _)
  suffices P x from this.2
  have := L'.2.2.1.1
  have := L'.2.2.1.2.1
  obtain ⟨_, _⟩ := finite_projective_of_exact
    (injective_subquotientMap (R := R) (f := .fst A N₀ N₁) hΓ L.2.1 h) (exact_subquotientMap h)
    (surjective_quotientFactor _)
  refine determinant_induction (motive := P)
    (injective_subquotientMap (R := R) (f := .fst A N₀ N₁) hΓ L.2.1 h)
    (exact_subquotientMap h) (surjective_quotientFactor _) ?_ ?_ ?_ hx
  · refine ⟨zero_mem _, ?_⟩
    rw [show (⟨0, zero_mem _⟩ : determinant R (N₀ ⧸ L'.left)) = 0 from rfl, map_zero, map_zero,
      ZeroMemClass.coe_zero, map_zero, mul_zero, mul_zero]
  · rintro x x' ⟨hx, e⟩ ⟨hx', e'⟩
    refine ⟨add_mem hx hx', ?_⟩
    rw [map_add, mul_add, e, e', ← mul_add, ← map_add]
    exact congrArg (fun z => a * map _ (z : ExteriorAlgebra R _))
      (congrArg Subtype.val (map_add φ' ⟨x, hx⟩ ⟨x', hx'⟩)).symm
  · intro x u hx hu
    obtain ⟨y, hy⟩ := map_surjective_iff.2 (surjective_quotientFactor (R := R)
      (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) h)) (φ ⟨_, hx⟩).1
    obtain ⟨hxu, e⟩ := H x y u hu ⟨hx, hy.symm⟩
    refine ⟨hxu, ?_⟩
    rw [e, map_mul, map_mul, map_map, map_map]
    have e₀ : quotientInclusion R L'.left_le ∘ₗ subquotientMap R (.fst A N₀ N₁) L.pairs L'.pairs =
        subquotientMap R (j₀ ∘ₗ .fst A N₀ N₁) L.pairs L'.pairs := ext_mk fun _ => rfl
    have e₁ : quotientInclusion R L'.right_le ∘ₗ subquotientMap R (.snd A N₀ N₁) L.pairs L'.pairs =
        subquotientMap R (j₀ ∘ₗ .fst A N₀ N₁) L.pairs L'.pairs := ext_mk fun p =>
      congrArg (Submodule.Quotient.mk (p := L'.toSubmodule)) (L.2.1 p.2).symm
    rw [e₀, e₁, ← mul_assoc, ← mul_assoc]
    refine mul_map_eq (injective_subquotientMap hΓ' L.2.1 h) (exact_subquotientMap h)
      (surjective_quotientFactor _) ?_ hu
    have f₀ : quotientFactor R (Submodule.map_mono h) ∘ₗ quotientInclusion R L'.left_le =
        quotientInclusion R L.left_le ∘ₗ quotientFactor R (Submodule.map_mono h) :=
      ext_mk fun _ => rfl
    have f₁ : quotientFactor R (Submodule.map_mono h) ∘ₗ quotientInclusion R L'.right_le =
        quotientInclusion R L.right_le ∘ₗ quotientFactor R (Submodule.map_mono h) :=
      ext_mk fun _ => rfl
    have g₀ : quotientFactor R L.toSubmodule_le₀ ∘ₗ quotientFactor R (Submodule.map_mono h) =
        quotientFactor R L'.toSubmodule_le₀ := ext_mk fun _ => rfl
    have g₁ : quotientFactor R L.toSubmodule_le₁ ∘ₗ quotientFactor R (Submodule.map_mono h) =
        quotientFactor R L'.toSubmodule_le₁ := ext_mk fun _ => rfl
    rw [map_mul, map_mul, map_map, map_map, f₀, f₁, ← map_map, ← map_map]
    refine hψ _ _ _ _ ⟨hx, hy.symm⟩ ?_
    rwa [map_map, map_map, g₀, g₁]

include h₁ in
theorem ext_fst {p q : N₀ × N₁} (hp : p ∈ agreeingPairs j₀ j₁) (hq : q ∈ agreeingPairs j₀ j₁)
    (h : p.1 = q.1) : p = q :=
  Prod.ext h (h₁ (hp.symm.trans ((congrArg j₀ h).trans hq)))

variable [Module.Projective R (N ⧸ LinearMap.range j₁)]

/-- A lattice contained in both, as a common lattice. -/
theorem exists_pairs_eq {K : Submodule A N} [Module.Finite R (N ⧸ K)] [Module.Projective R (N ⧸ K)]
    (k₀ : K ≤ LinearMap.range j₀) (k₁ : K ≤ LinearMap.range j₁) {n : ℕ} (hK : J ^ n • ⊤ ≤ K) :
    ∃ L : CommonLattice R J (agreeingPairs j₀ j₁),
      L.pairs = agreeingPairs j₀ j₁ ⊓ K.comap (j₀ ∘ₗ .fst A N₀ N₁) := by
  have key {N' : Type u} [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']
      {j : N' →ₗ[A] N} [Module.Projective R (N ⧸ LinearMap.range j)] (k : K ≤ LinearMap.range j) :
      IsLattice R J (K.comap j) := by
    obtain ⟨h, h'⟩ := finite_projective_of_exact (injective_quotientInclusion (R := R) (j := j)
      le_rfl le_rfl) (exact_quotientInclusion _ k) (surjective_quotientFactor _)
    refine ⟨h, h', n, Submodule.smul_le.2 fun a ha v _ => hK ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem_smul ha trivial
  have e₀ : (agreeingPairs j₀ j₁ ⊓ K.comap (j₀ ∘ₗ .fst A N₀ N₁)).map (.fst A N₀ N₁) =
      K.comap j₀ := by
    refine le_antisymm ?_ fun v hv => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.2
    · obtain ⟨w, hw⟩ := k₁ hv
      exact ⟨(v, w), ⟨hw.symm, hv⟩, rfl⟩
  have e₁ : (agreeingPairs j₀ j₁ ⊓ K.comap (j₀ ∘ₗ .fst A N₀ N₁)).map (.snd A N₀ N₁) =
      K.comap j₁ := by
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact show j₁ p.2 ∈ K from (show j₀ p.1 = j₁ p.2 from hp.1) ▸ hp.2
    · obtain ⟨v, hv⟩ := k₀ hw
      exact ⟨(v, w), ⟨hv, show j₀ v ∈ K from hv ▸ hw⟩, rfl⟩
  exact ⟨⟨_, inf_le_left, e₀ ▸ key k₀, e₁ ▸ key k₁⟩, rfl⟩

variable (hN : ∀ n : ℕ, Module.Finite R (N ⧸ (J ^ n • ⊤ : Submodule A N)) ∧
    Module.Projective R (N ⧸ (J ^ n • ⊤ : Submodule A N)))
  (l₀ : ∃ n : ℕ, J ^ n • ⊤ ≤ LinearMap.range j₀) (l₁ : ∃ n : ℕ, J ^ n • ⊤ ≤ LinearMap.range j₁)

include h₀ h₁ hN l₀ l₁ in
/-- Two common lattices contain a third. -/
theorem exists_le_of_largerLattice (L M : CommonLattice R J (agreeingPairs j₀ j₁)) :
    ∃ K : CommonLattice R J (agreeingPairs j₀ j₁), K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs := by
  obtain ⟨a, ha⟩ := l₀
  obtain ⟨b, hb⟩ := l₁
  have key (L : CommonLattice R J (agreeingPairs j₀ j₁)) : ∃ n : ℕ, ∀ m ≥ n,
      agreeingPairs j₀ j₁ ⊓ (J ^ m • ⊤ : Submodule A N).comap (j₀ ∘ₗ .fst A N₀ N₁) ≤ L.pairs := by
    obtain ⟨-, -, n, hn⟩ := L.2.2.1
    refine ⟨n + a, fun m hm p hp => ?_⟩
    have h : (J ^ m • ⊤ : Submodule A N) ≤ L.left.map j₀ := by
      refine (Submodule.smul_mono_left (Ideal.pow_le_pow_right hm)).trans ?_
      rw [pow_add, mul_smul]
      refine (Submodule.smul_mono le_rfl ha).trans ?_
      rw [← Submodule.map_top, ← Submodule.map_smul'']
      exact Submodule.map_mono hn
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := h hp.2
    exact ext_fst h₁ (L.2.1 hq) hp.1 (h₀ e) ▸ hq
  obtain ⟨m, hm⟩ := key L
  obtain ⟨n, hn⟩ := key M
  obtain ⟨_, _⟩ := hN (a + b + m + n)
  obtain ⟨K, hK⟩ := exists_pairs_eq (R := R) (J := J)
    ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))).trans ha)
    ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))).trans hb)
    (le_refl (J ^ (a + b + m + n) • ⊤ : Submodule A N))
  exact ⟨K, hK.trans_le (hm _ (by omega)), hK.trans_le (hn _ (by omega))⟩

variable [Module.Finite R (N ⧸ LinearMap.range j₀)] [Module.Finite R (N ⧸ LinearMap.range j₁)]

include h₀ h₁ in
theorem exists_turn (L : CommonLattice R J (agreeingPairs j₀ j₁)) :
    ∃ T : (determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right)) ≃ₗ[R]
        (determinant R (N ⧸ LinearMap.range j₁) →ₗ[R] determinant R (N ⧸ LinearMap.range j₀)),
      ∀ φ ψ, L.IsTurned φ ψ ↔ ψ = T φ := by
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := L.2.2.2.1
  have := L.2.2.2.2.1
  exact exists_exchange (injective_quotientInclusion _ (L.le_left h₀)) (exact_quotientInclusion _ _)
    (surjective_quotientFactor _) (injective_quotientInclusion _ (L.le_right h₁))
    (exact_quotientInclusion _ _) (surjective_quotientFactor _)

end Quotients

/-- **The relative determinant by a lattice that contains both.** Let the lattices `Λ₀` and `Λ₁` lie
in a larger one, `N`, whose quotients by the multiples `Jⁿ N` are finite projective. Their relative
determinant is `Hom(det(N/Λ₁), det(N/Λ₀)) = det(N/Λ₀) ⊗ det(N/Λ₁)⁻¹`, by exactly one isomorphism
such that an element and its image give the same products in `det(N/L)` for every lattice `L`
contained in both. -/
theorem existsUnique_equiv_largerLattice [Module R N] [IsScalarTower R A N]
    (h₀ : Function.Injective j₀) (h₁ : Function.Injective j₁)
    (l₀ : IsLattice R J (LinearMap.range j₀)) (l₁ : IsLattice R J (LinearMap.range j₁))
    (hN : ∀ n : ℕ, Module.Finite R (N ⧸ (J ^ n • ⊤ : Submodule A N)) ∧
      Module.Projective R (N ⧸ (J ^ n • ⊤ : Submodule A N))) :
    ∃! e : relativeDetLine R J (agreeingPairs j₀ j₁) ≃ₗ[R]
        (determinant R (N ⧸ LinearMap.range j₁) →ₗ[R] determinant R (N ⧸ LinearMap.range j₀)),
      ∀ ω (L : CommonLattice R J (agreeingPairs j₀ j₁)) x y a b, Carries ω.1 L x y →
        SendsTo (e ω) (classOf (LinearMap.range j₁) a) (classOf (LinearMap.range j₀) b) →
          classOf L.toSubmodule (b * map (j₀.restrictScalars R) x) =
            classOf L.toSubmodule (a * map (j₁.restrictScalars R) y) := by
  obtain ⟨_, _, l₀⟩ := l₀
  obtain ⟨_, _, l₁⟩ := l₁
  have h₀' : ∀ p ∈ agreeingPairs j₀ j₁, p.1 = 0 → p = 0 := fun p hp h =>
    ext_fst h₁ hp (zero_mem _) h
  have h₁' : ∀ p ∈ agreeingPairs j₀ j₁, p.2 = 0 → p = 0 := fun p hp h => h₀' p hp <| h₀ <|
    (show j₀ p.1 = j₁ p.2 from hp).trans (by rw [h, map_zero, map_zero])
  have hdir := exists_le_of_largerLattice (R := R) h₀ h₁ hN l₀ l₁
  obtain ⟨L₀⟩ : Nonempty (CommonLattice R J (agreeingPairs j₀ j₁)) := by
    obtain ⟨a, ha⟩ := l₀
    obtain ⟨b, hb⟩ := l₁
    obtain ⟨_, _⟩ := hN (a + b)
    exact (exists_pairs_eq ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))).trans ha)
      ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))).trans hb)
      (le_refl (J ^ (a + b) • ⊤ : Submodule A N))).nonempty
  choose T hT using exists_turn (R := R) (J := J) h₀ h₁
  have turned (L : CommonLattice R J (agreeingPairs j₀ j₁)) (φ ψ) : L.IsTurned φ ψ ↔ ∀ x y a b,
      SendsTo φ (classOf L.left x) (classOf L.right y) →
        SendsTo ψ (classOf (LinearMap.range j₁) a) (classOf (LinearMap.range j₀) b) →
          classOf L.toSubmodule (b * map (j₀.restrictScalars R) x) =
            classOf L.toSubmodule (a * map (j₁.restrictScalars R) y) := by
    have e₀ (x) : map (quotientInclusion R L.left_le) (classOf L.left x) =
        classOf L.toSubmodule (map (j₀.restrictScalars R) x) := by
      rw [classOf, classOf, map_map, map_map]
      rfl
    have e₁ (y) : map (quotientInclusion R L.right_le) (classOf L.right y) =
        classOf L.toSubmodule (map (j₁.restrictScalars R) y) := by
      rw [classOf, classOf, map_map, map_map]
      rfl
    refine ⟨fun h x y a b hxy hab => ?_, fun h x y a b hxy hab => ?_⟩
    · rw [map_mul, map_mul, ← e₀, ← e₁]
      exact h _ _ _ _ hxy (by rwa [classOf_factor, classOf_factor])
    · obtain ⟨x, rfl⟩ := surjective_classOf _ x
      obtain ⟨y, rfl⟩ := surjective_classOf _ y
      obtain ⟨a, rfl⟩ := surjective_classOf _ a
      obtain ⟨b, rfl⟩ := surjective_classOf _ b
      rw [classOf_factor, classOf_factor] at hab
      rw [e₀, e₁, ← map_mul, ← map_mul]
      exact h x y a b hxy hab
  have same (ω : relativeDetLine R J (agreeingPairs j₀ j₁)) (L) :
      T L (ω.1 L) = T L₀ (ω.1 L₀) := by
    obtain ⟨K, hK, hK₀⟩ := hdir L L₀
    have key {M} (hM : K.pairs ≤ M.pairs) : T M (ω.1 M) = T K (ω.1 K) := (hT K _ _).1
      (((isCompatible_iff h₁').1 ω.2 M K hM).isTurned h₀ h₁ ((hT M _ _).2 rfl))
    exact (key hK).trans (key hK₀).symm
  refine ⟨LinearEquiv.ofBijective (valueAt L₀) (bijective_valueAt h₀' h₁' hdir L₀) ≪≫ₗ T L₀,
    fun ω L => (turned L _ _).1 ((hT L _ _).2 (same ω L).symm),
    fun e he => LinearEquiv.ext fun ω => (hT L₀ _ _).1 ((turned L₀ _ _).2 (he ω L₀))⟩

end LanglandsStatement.RelativeDet
