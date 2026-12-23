import Canon.Lemmas.LanglandsSpectral.HK.Lattice.Stages
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Composite

/-!
# Composing relative determinants of three lattices

For three lattices with transitive agreeing pairs, determined by either member, and stages given
by the pairs over large powers of an ideal, there are arbitrarily small triples of stages with
the same sublattices.  So any two elements of the relative determinants of the first and the
second and of the second and the third have exactly one composite, bilinear in the two.

## Main definitions

* `LanglandsTheory.RunMul.IsComposable`: the hypotheses on the three lattices.

## Main results

* `LanglandsTheory.RunMul.IsComposable.exists_matched_stages`
* `LanglandsTheory.RunMul.IsComposable.exists_compositeMap`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory.RunMul

section Value

variable {R : Type u} [CommRing R]

/-- A map is the composite of two others read along identifications exactly when it carries what
they carry one after the other. -/
theorem composite_iff {L₀ L₁ L₂ M₀ M₁ M₁' M₂ M₀' M₂' : Type u} [AddCommMonoid L₀] [Module R L₀]
    [AddCommMonoid L₁] [Module R L₁] [AddCommMonoid L₂] [Module R L₂] [AddCommMonoid M₀]
    [Module R M₀] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₁'] [Module R M₁']
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₀'] [Module R M₀'] [AddCommMonoid M₂']
    [Module R M₂'] {a : L₀ →ₗ[R] M₀} {a' : L₀ →ₗ[R] M₀'} {b : L₁ →ₗ[R] M₁} {b' : L₁ →ₗ[R] M₁'}
    {d : L₂ →ₗ[R] M₂} {d' : L₂ →ₗ[R] M₂'} {ι₀ : M₀' →ₗ[R] M₀} {ι₁ : M₁ →ₗ[R] M₁'}
    {ι₂ : M₂ →ₗ[R] M₂'} (ha : Function.Surjective a') (hb : Function.Surjective b)
    (hd : Function.Surjective d) (h₀ : ∀ x, ι₀ (a' x) = a x) (h₁ : ∀ y, ι₁ (b y) = b' y)
    (h₂ : ∀ z, ι₂ (d z) = d' z) (φ : M₀ →ₗ[R] M₁) (ψ : M₁' →ₗ[R] M₂) (χ : M₀' →ₗ[R] M₂') :
    (∀ x y z, φ (a x) = b y → ψ (b' y) = d z → χ (a' x) = d' z) ↔
      χ = ι₂ ∘ₗ ψ ∘ₗ ι₁ ∘ₗ φ ∘ₗ ι₀ := by
  refine ⟨fun h => LinearMap.ext fun X => ?_, fun h x y z hxy hyz => ?_⟩
  · obtain ⟨x, rfl⟩ := ha X
    obtain ⟨y, hy⟩ := hb (φ (a x))
    obtain ⟨z, hz⟩ := hd (ψ (b' y))
    simp only [LinearMap.comp_apply]
    rw [h x y z hy.symm hz.symm, h₀, ← hy, h₁, ← hz, h₂]
  · simp only [h, LinearMap.comp_apply]
    rw [h₀, hxy, h₁, hyz, h₂]

/-- Composites of values of bilinearly varying maps, pulled back along an equivalence. -/
theorem exists_composite_bilinear {E₁ E₂ E₃ M₀ M₁ M₁' M₂ M₀' M₂' : Type u} [AddCommMonoid E₁]
    [Module R E₁] [AddCommMonoid E₂] [Module R E₂] [AddCommMonoid E₃] [Module R E₃]
    [AddCommMonoid M₀] [Module R M₀] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₁']
    [Module R M₁'] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₀'] [Module R M₀']
    [AddCommMonoid M₂'] [Module R M₂'] (ev₁ : E₁ →ₗ[R] M₀ →ₗ[R] M₁)
    (ev₂ : E₂ →ₗ[R] M₁' →ₗ[R] M₂) (ev₃ : E₃ →ₗ[R] M₀' →ₗ[R] M₂')
    (h₃ : Function.Bijective ev₃) (ι₀ : M₀' →ₗ[R] M₀) (ι₁ : M₁ →ₗ[R] M₁')
    (ι₂ : M₂ →ₗ[R] M₂') :
    ∃ c : E₁ →ₗ[R] E₂ →ₗ[R] E₃,
      ∀ ω ω' η, η = c ω ω' ↔ ev₃ η = ι₂ ∘ₗ ev₂ ω' ∘ₗ ι₁ ∘ₗ ev₁ ω ∘ₗ ι₀ := by
  let e := LinearEquiv.ofBijective ev₃ h₃
  refine ⟨LinearMap.mk₂ R (fun ω ω' => e.symm (ι₂ ∘ₗ ev₂ ω' ∘ₗ ι₁ ∘ₗ ev₁ ω ∘ₗ ι₀))
    (fun _ _ _ => by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul])
    (fun _ _ _ => by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul]),
    fun ω ω' η => ?_⟩
  rw [LinearMap.mk₂_apply, LinearEquiv.eq_symm_apply]
  exact Iff.rfl

variable {B : Type u} [CommRing B] [Algebra R B] {P : Type u} [AddCommGroup P] [Module B P]
  [Module R P] [IsScalarTower R B P]

/-- Quotients by equal submodules are identified on exterior powers, compatibly with projecting. -/
theorem exists_quotientCast {S T : Submodule B P} (h : S = T) (n : ℕ) :
    ∃ ι : ⋀[R]^n (P ⧸ S) →ₗ[R] ⋀[R]^n (P ⧸ T), ∀ x,
      ι (exteriorPower.map n (S.mkQ.restrictScalars R) x) =
        exteriorPower.map n (T.mkQ.restrictScalars R) x := by
  subst h
  exact ⟨LinearMap.id, fun _ => rfl⟩

end Value

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂]
  [IsScalarTower R B P₂] {J : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)}

omit [Module R P₀] [IsScalarTower R B P₀] [Module R P₁] [IsScalarTower R B P₁] in
/-- When every multiple by a power of the ideal is the first member of a pair, pairs over higher
powers have second members in powers. -/
theorem snd_mem_of_fst_mem {Γ : Submodule B (P₀ × P₁)} (hΓ : ∀ p ∈ Γ, p.1 = 0 → p = 0) {e N : ℕ}
    (he : J ^ e • (⊤ : Submodule B P₀) ≤ Γ.map (LinearMap.fst B P₀ P₁)) {p : P₀ × P₁} (hp : p ∈ Γ)
    (hp₁ : p.1 ∈ J ^ (N + e) • (⊤ : Submodule B P₀)) : p.2 ∈ J ^ N • (⊤ : Submodule B P₁) := by
  rw [pow_add, Submodule.mul_smul] at hp₁
  have h : p.1 ∈ (J ^ N • Γ).map (LinearMap.fst B P₀ P₁) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl he hp₁
  obtain ⟨z, hz, hzp⟩ := h
  obtain rfl : z = p := sub_eq_zero.1
    (hΓ _ (sub_mem (Submodule.smul_le_right hz) hp) (sub_eq_zero.2 hzp))
  have h' := Submodule.mem_map_of_mem (f := LinearMap.snd B P₀ P₁) hz
  rw [Submodule.map_smul''] at h'
  exact Submodule.smul_mono le_rfl le_top h'

variable (R J Γ₀₁ Γ₁₂ Γ₀₂) in
/-- The hypotheses on three lattices under which relative determinants compose: agreeing pairs
compose and cancel, are determined by either member, have directed stages, and the pairs over
large powers of the ideal are stages of one rank, below every stage. -/
structure IsComposable : Prop where
  comp : ∀ p ∈ Γ₀₁, ∀ q ∈ Γ₁₂, p.2 = q.1 → (p.1, q.2) ∈ Γ₀₂
  cancel : ∀ p ∈ Γ₀₁, ∀ w ∈ Γ₀₂, p.1 = w.1 → (p.2, w.2) ∈ Γ₁₂
  eq_zero₀₁ : ∀ p ∈ Γ₀₁, p.1 = 0 → p = 0
  eq_zero₁₂ : ∀ p ∈ Γ₁₂, p.1 = 0 → p = 0
  eq_zero₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0
  eq_zero₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0
  exists_powerStage : ∃ (e₀ : ℕ) (r : ℕ → ℕ), ∀ e, e₀ ≤ e →
    (IsStage R J Γ₀₁ (powerStage J Γ₀₁ e) (r e) ∧
      (powerStage J Γ₀₁ e).map (LinearMap.fst B P₀ P₁) = J ^ e • ⊤) ∧
    (IsStage R J Γ₀₂ (powerStage J Γ₀₂ e) (r e) ∧
      (powerStage J Γ₀₂ e).map (LinearMap.fst B P₀ P₂) = J ^ e • ⊤)
  powerStage_le₀₁ : ∀ s : Stage R J Γ₀₁, ∃ e₁, ∀ e, e₁ ≤ e → powerStage J Γ₀₁ e ≤ s.1.1
  powerStage_le₀₂ : ∀ s : Stage R J Γ₀₂, ∃ e₁, ∀ e, e₁ ≤ e → powerStage J Γ₀₂ e ≤ s.1.1
  directed₀₁ : ∀ s t : Stage R J Γ₀₁, ∃ u : Stage R J Γ₀₁, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1
  directed₁₂ : ∀ s t : Stage R J Γ₁₂, ∃ u : Stage R J Γ₁₂, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1
  directed₀₂ : ∀ s t : Stage R J Γ₀₂, ∃ u : Stage R J Γ₀₂, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1
  nonempty₁₂ : Nonempty (Stage R J Γ₁₂)

/-- At stages with the same sublattices two families have a composite. -/
theorem exists_compositeAt {k : ℕ} {t₀₁ : Submodule B (P₀ × P₁)}
    {t₁₂ : Submodule B (P₁ × P₂)} {t₀₂ : Submodule B (P₀ × P₂)}
    (φ : ⋀[R]^k (P₀ ⧸ t₀₁.map (LinearMap.fst B P₀ P₁)) →ₗ[R]
      ⋀[R]^k (P₁ ⧸ t₀₁.map (LinearMap.snd B P₀ P₁)))
    (ψ : ⋀[R]^k (P₁ ⧸ t₁₂.map (LinearMap.fst B P₁ P₂)) →ₗ[R]
      ⋀[R]^k (P₂ ⧸ t₁₂.map (LinearMap.snd B P₁ P₂)))
    (ea : t₀₁.map (LinearMap.fst B P₀ P₁) = t₀₂.map (LinearMap.fst B P₀ P₂))
    (eb : t₀₁.map (LinearMap.snd B P₀ P₁) = t₁₂.map (LinearMap.fst B P₁ P₂))
    (ec : t₁₂.map (LinearMap.snd B P₁ P₂) = t₀₂.map (LinearMap.snd B P₀ P₂)) :
    ∃ χ : ⋀[R]^k (P₀ ⧸ t₀₂.map (LinearMap.fst B P₀ P₂)) →ₗ[R]
      ⋀[R]^k (P₂ ⧸ t₀₂.map (LinearMap.snd B P₀ P₂)), ∀ x y z,
      φ (exteriorPower.map k ((t₀₁.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R) x) =
          exteriorPower.map k ((t₀₁.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R) y →
        ψ (exteriorPower.map k ((t₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R) y) =
          exteriorPower.map k ((t₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R) z →
        χ (exteriorPower.map k ((t₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R) x) =
          exteriorPower.map k ((t₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R) z :=
  (exists_quotientCast (R := R) ea.symm k).elim fun ι₀ h₀ =>
  (exists_quotientCast (R := R) eb k).elim fun ι₁ h₁ =>
  (exists_quotientCast (R := R) ec k).elim fun ι₂ h₂ =>
  ⟨ι₂ ∘ₗ ψ ∘ₗ ι₁ ∘ₗ φ ∘ₗ ι₀, fun x y z hxy hyz => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      h₀, hxy, h₁, hyz, h₂]⟩

namespace IsComposable

variable (H : IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂)
include H

/-- Two stages with one sublattice of the first lattice have a third between their second ones. -/
theorem exists_between {n : ℕ}
    {T₀₁ : Submodule B (P₀ × P₁)} {T₀₂ : Submodule B (P₀ × P₂)} (h₀₁ : IsStage R J Γ₀₁ T₀₁ n)
    (h₀₂ : IsStage R J Γ₀₂ T₀₂ n)
    (e : T₀₁.map (LinearMap.fst B P₀ P₁) = T₀₂.map (LinearMap.fst B P₀ P₂)) :
    ∃ T₁₂, IsStage R J Γ₁₂ T₁₂ n ∧
      T₀₁.map (LinearMap.snd B P₀ P₁) = T₁₂.map (LinearMap.fst B P₁ P₂) ∧
      T₁₂.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂) := by
  let T := Γ₁₂ ⊓ (T₀₁.map (LinearMap.snd B P₀ P₁)).comap (LinearMap.fst B P₁ P₂)
  have hfst : T.map (LinearMap.fst B P₁ P₂) = T₀₁.map (LinearMap.snd B P₀ P₁) := by
    refine le_antisymm (fun v ⟨q, hq, e⟩ => e ▸ hq.2) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, hwp⟩ := e.le ⟨p, hp, rfl⟩
    exact ⟨(p.2, w.2), ⟨H.cancel p (h₀₁.1 hp) w (h₀₂.1 hw) hwp.symm, ⟨p, hp, rfl⟩⟩, rfl⟩
  have hsnd : T.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨q, ⟨hq, p, hp, hpq⟩, rfl⟩
      obtain ⟨w, hw, hwp⟩ := e.le ⟨p, hp, rfl⟩
      exact ⟨w, hw, congrArg Prod.snd (sub_eq_zero.1 (H.eq_zero₀₂ _
        (sub_mem (h₀₂.1 hw) (H.comp p (h₀₁.1 hp) q hq hpq)) (sub_eq_zero.2 hwp)))⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨p, hp, hpw⟩ := e.ge ⟨w, hw, rfl⟩
      exact ⟨(p.2, w.2), ⟨H.cancel p (h₀₁.1 hp) w (h₀₂.1 hw) hpw, ⟨p, hp, rfl⟩⟩, rfl⟩
  refine ⟨T, ⟨inf_le_left, ?_, ?_, ?_⟩, hfst.symm, hsnd⟩
  · rw [hfst]
    exact h₀₁.2.2.1
  · rw [hsnd]
    exact h₀₂.2.2.1
  · obtain ⟨-, -, -, a, -, ha⟩ := h₀₁
    obtain ⟨-, -, -, b, -, hb⟩ := h₀₂
    exact ⟨max a b,
      hfst ▸ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left a b))).trans ha,
      hsnd ▸ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right a b))).trans hb⟩

set_option maxHeartbeats 400000 in -- dependent quotient types of three lattices
/-- **Below any three stages lie three of one rank with the same sublattices.** -/
theorem exists_matched_stages (s₀₁ : Stage R J Γ₀₁) (s₁₂ : Stage R J Γ₁₂) (s₀₂ : Stage R J Γ₀₂) :
    ∃ (k : ℕ) (T₀₁ : Submodule B (P₀ × P₁)) (T₁₂ : Submodule B (P₁ × P₂))
      (T₀₂ : Submodule B (P₀ × P₂)),
      (IsStage R J Γ₀₁ T₀₁ k ∧ IsStage R J Γ₁₂ T₁₂ k ∧ IsStage R J Γ₀₂ T₀₂ k) ∧
      (T₀₁ ≤ s₀₁.1.1 ∧ T₁₂ ≤ s₁₂.1.1 ∧ T₀₂ ≤ s₀₂.1.1) ∧
      T₀₁.map (LinearMap.fst B P₀ P₁) = T₀₂.map (LinearMap.fst B P₀ P₂) ∧
      T₀₁.map (LinearMap.snd B P₀ P₁) = T₁₂.map (LinearMap.fst B P₁ P₂) ∧
      T₁₂.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂) := by
  obtain ⟨e₀, r, he₀⟩ := H.exists_powerStage
  obtain ⟨ea, hea⟩ := H.powerStage_le₀₁ s₀₁
  obtain ⟨eb, heb⟩ := H.powerStage_le₀₂ s₀₂
  obtain ⟨N, hN, -⟩ := s₁₂.2.2.2.2
  obtain ⟨e, hge⟩ : ∃ e, N + e₀ + ea + eb ≤ e := ⟨_, le_rfl⟩
  obtain ⟨⟨h₀₁, hf₀₁⟩, h₀₂, hf₀₂⟩ := he₀ e (by omega)
  set T₀₁ := powerStage J Γ₀₁ e
  set T₀₂ := powerStage J Γ₀₂ e
  obtain ⟨T₁₂, h₁₂, hfst, hsnd⟩ := H.exists_between h₀₁ h₀₂ (hf₀₁.trans hf₀₂.symm)
  have hle : T₁₂ ≤ s₁₂.1.1 := by
    intro q hq'
    obtain ⟨p, hp, hpq⟩ := hfst.ge ⟨q, hq', rfl⟩
    have hq := h₁₂.1 hq'
    have hfull : J ^ e₀ • (⊤ : Submodule B P₀) ≤ Γ₀₁.map (LinearMap.fst B P₀ P₁) :=
      ((he₀ e₀ le_rfl).1.2.ge).trans (Submodule.map_mono inf_le_left)
    have hmem : q.1 ∈ J ^ N • (⊤ : Submodule B P₁) :=
      (show p.2 = q.1 from hpq) ▸ snd_mem_of_fst_mem H.eq_zero₀₁ hfull hp.1
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega : N + e₀ ≤ e)) hp.2)
    obtain ⟨z, hz, hzq⟩ := hN hmem
    obtain rfl : z = q := sub_eq_zero.1
      (H.eq_zero₁₂ _ (sub_mem (s₁₂.2.1 hz) hq) (sub_eq_zero.2 hzq))
    exact hz
  exact ⟨r e, T₀₁, T₁₂, T₀₂, ⟨h₀₁, h₁₂, h₀₂⟩,
    ⟨hea e (by omega), hle, heb e (by omega)⟩, hf₀₁.trans hf₀₂.symm, hfst, hsnd⟩

set_option maxHeartbeats 800000 in -- dependent quotient types of three lattices
/-- A map that carries the composite at smaller matched stages is the value of an element that
carries it at larger ones. -/
theorem eq_value_of_le [Nontrivial R] {ω₀₁ : rankedDetLine R J Γ₀₁}
    {ω₁₂ : rankedDetLine R J Γ₁₂} {ω₀₂ : rankedDetLine R J Γ₀₂} {t₀₁ u₀₁ : Stage R J Γ₀₁}
    {t₁₂ u₁₂ : Stage R J Γ₁₂} {t₀₂ u₀₂ : Stage R J Γ₀₂} {n k : ℕ} (hn₀₁ : t₀₁.1.2 = n)
    (hn₁₂ : t₁₂.1.2 = n) (hn₀₂ : t₀₂.1.2 = n) (hk₀₁ : u₀₁.1.2 = k) (hk₁₂ : u₁₂.1.2 = k)
    (hk₀₂ : u₀₂.1.2 = k) (hle₀₁ : u₀₁.1.1 ≤ t₀₁.1.1) (hle₁₂ : u₁₂.1.1 ≤ t₁₂.1.1)
    (hle₀₂ : u₀₂.1.1 ≤ t₀₂.1.1)
    (e₀ : t₀₁.1.1.map (LinearMap.fst B P₀ P₁) = t₀₂.1.1.map (LinearMap.fst B P₀ P₂))
    (e₁ : t₀₁.1.1.map (LinearMap.snd B P₀ P₁) = t₁₂.1.1.map (LinearMap.fst B P₁ P₂))
    (ht : ∀ (x : ⋀[R]^n P₀) (y : ⋀[R]^n P₁) (z : ⋀[R]^n P₂),
      Relates ω₀₁.1 t₀₁ (hn₀₁ ▸ x) (hn₀₁ ▸ y) → Relates ω₁₂.1 t₁₂ (hn₁₂ ▸ y) (hn₁₂ ▸ z) →
        Relates ω₀₂.1 t₀₂ (hn₀₂ ▸ x) (hn₀₂ ▸ z))
    (χ : ⋀[R]^u₀₂.1.2 (P₀ ⧸ u₀₂.1.1.map (LinearMap.fst B P₀ P₂)) →ₗ[R]
      ⋀[R]^u₀₂.1.2 (P₂ ⧸ u₀₂.1.1.map (LinearMap.snd B P₀ P₂)))
    (hu : ∀ (x : ⋀[R]^k P₀) (y : ⋀[R]^k P₁) (z : ⋀[R]^k P₂),
      Relates ω₀₁.1 u₀₁ (hk₀₁ ▸ x) (hk₀₁ ▸ y) → Relates ω₁₂.1 u₁₂ (hk₁₂ ▸ y) (hk₁₂ ▸ z) →
        χ (exteriorPower.map _ ((u₀₂.1.1.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R)
            (hk₀₂ ▸ x)) =
          exteriorPower.map _ ((u₀₂.1.1.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R)
            (hk₀₂ ▸ z)) :
    ω₀₂.1 u₀₂ = χ := by
  obtain ⟨m, hm⟩ := exists_rank_add hle₀₂
  rw [hn₀₂, hk₀₂] at hm
  subst hm
  obtain ⟨⟨T₀₁, _⟩, hT₀₁⟩ := t₀₁
  obtain ⟨⟨T₁₂, _⟩, hT₁₂⟩ := t₁₂
  obtain ⟨⟨T₀₂, _⟩, hT₀₂⟩ := t₀₂
  obtain ⟨⟨U₀₁, _⟩, hU₀₁⟩ := u₀₁
  obtain ⟨⟨U₁₂, _⟩, hU₁₂⟩ := u₁₂
  obtain ⟨⟨U₀₂, _⟩, hU₀₂⟩ := u₀₂
  dsimp only at hn₀₁ hn₁₂ hn₀₂ hk₀₁ hk₁₂ hk₀₂
  subst hn₁₂ hn₀₂ hk₀₁ hk₁₂ hk₀₂
  subst hn₀₁
  obtain ⟨-, ⟨_, _, u₀⟩, -, -⟩ := id hU₀₂
  obtain ⟨-, ⟨_, _, r₀⟩, -, -⟩ := id hT₀₂
  refine LinearMap.ext_on (span_wedgeRight (factor_restrictScalars_surjective
    (Submodule.map_mono (f := LinearMap.fst B P₀ P₂) hle₀₂)) u₀ r₀) ?_
  rintro _ ⟨⟨X, a⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective
    (f := (U₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) X
  have hlift : ∀ i, ∃ w ∈ T₀₂, Submodule.Quotient.mk w.1 =
      (a i : P₀ ⧸ U₀₂.map (LinearMap.fst B P₀ P₂)) := fun i => by
    obtain ⟨c, hc⟩ := a i
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨w, hw, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    exact ⟨w, hw, rfl⟩
  choose w hw hwa using hlift
  choose p hp q hq hpw hpq hqw using fun i =>
    exists_through H.eq_zero₀₂ H.comp hT₀₁.1 hT₁₂.1 hT₀₂.1 e₀ e₁ (hw i)
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective
    (f := (T₀₁.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω₀₁.1 ⟨(T₀₁, _), hT₀₁⟩ (exteriorPower.map _
      ((T₀₁.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R) x))
  obtain ⟨z, hz⟩ := exteriorPower.map_surjective
    (f := (T₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω₁₂.1 ⟨(T₁₂, _), hT₁₂⟩ (exteriorPower.map _
      ((T₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R) y))
  have h₀₁ := isCompatible_iff.1 ω₀₁.2 ⟨(T₀₁, _), hT₀₁⟩ ⟨(U₀₁, _), hU₀₁⟩ hle₀₁ m rfl p hp x y
    (wedgeRight _ (fun i => (w i).1) x) (wedgeRight _ (fun i => (q i).1) y)
    (congrArg (fun f => (wedgeRight _ f x : ExteriorAlgebra R P₀)) (funext fun i => (hpw i).symm))
    (congrArg (fun f => (wedgeRight _ f y : ExteriorAlgebra R P₁)) (funext fun i => (hpq i).symm))
    hy.symm
  have h₁₂ := isCompatible_iff.1 ω₁₂.2 ⟨(T₁₂, _), hT₁₂⟩ ⟨(U₁₂, _), hU₁₂⟩ hle₁₂ m rfl q hq y z
    (wedgeRight _ (fun i => (q i).1) y) (wedgeRight _ (fun i => (w i).2) z) rfl
    (congrArg (fun f => (wedgeRight _ f z : ExteriorAlgebra R P₂)) (funext fun i => (hqw i).symm))
    hz.symm
  have h₀₂ := isCompatible_iff.1 ω₀₂.2 ⟨(T₀₂, _), hT₀₂⟩ ⟨(U₀₂, _), hU₀₂⟩ hle₀₂ m rfl w hw x z
    (wedgeRight _ (fun i => (w i).1) x) (wedgeRight _ (fun i => (w i).2) z) rfl rfl
    (ht x y z hy.symm hz.symm)
  have e := map_wedgeRight ((U₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R)
    (fun i => (w i).1) x
  rw [show ((U₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R) ∘ (fun i => (w i).1) =
    fun i => (a i : P₀ ⧸ U₀₂.map (LinearMap.fst B P₀ P₂)) from funext hwa] at e
  exact (congrArg _ e.symm).trans ((h₀₂.trans (hu _ _ _ h₀₁ h₁₂).symm).trans (congrArg χ e))

set_option maxHeartbeats 800000 in -- dependent quotient types of three lattices
/-- Being composite is composing at one triple of stages with the same sublattices. -/
theorem isComposite_iff_relates [Nontrivial R] {k : ℕ} {T₀₁ : Submodule B (P₀ × P₁)}
    {T₁₂ : Submodule B (P₁ × P₂)} {T₀₂ : Submodule B (P₀ × P₂)}
    (hT₀₁ : IsStage R J Γ₀₁ T₀₁ k) (hT₁₂ : IsStage R J Γ₁₂ T₁₂ k) (hT₀₂ : IsStage R J Γ₀₂ T₀₂ k)
    (ea : T₀₁.map (LinearMap.fst B P₀ P₁) = T₀₂.map (LinearMap.fst B P₀ P₂))
    (eb : T₀₁.map (LinearMap.snd B P₀ P₁) = T₁₂.map (LinearMap.fst B P₁ P₂))
    (ec : T₁₂.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂))
    (ω₀₁ : rankedDetLine R J Γ₀₁) (ω₁₂ : rankedDetLine R J Γ₁₂)
    (ω₀₂ : rankedDetLine R J Γ₀₂) :
    IsComposite ω₀₁.1 ω₁₂.1 ω₀₂.1 ↔ ∀ x y z, Relates ω₀₁.1 ⟨(T₀₁, k), hT₀₁⟩ x y →
      Relates ω₁₂.1 ⟨(T₁₂, k), hT₁₂⟩ y z → Relates ω₀₂.1 ⟨(T₀₂, k), hT₀₂⟩ x z := by
  constructor
  · intro h
    exact h k T₀₁ T₁₂ T₀₂ hT₀₁ hT₁₂ hT₀₂ ea eb ec
  intro h
  refine isComposite_of_small_stages H.eq_zero₀₂ H.comp ω₀₁.2 ω₁₂.2 ω₀₂.2 ?_
  intro s₀₁ s₁₂ s₀₂
  obtain ⟨a, ha, ha'⟩ := H.directed₀₁ s₀₁ ⟨(T₀₁, k), hT₀₁⟩
  obtain ⟨b, hb, hb'⟩ := H.directed₁₂ s₁₂ ⟨(T₁₂, k), hT₁₂⟩
  obtain ⟨d, hd, hd'⟩ := H.directed₀₂ s₀₂ ⟨(T₀₂, k), hT₀₂⟩
  obtain ⟨l, U₀₁, U₁₂, U₀₂, ⟨hU₀₁, hU₁₂, hU₀₂⟩, ⟨la, lb, lc⟩, fa, fb, fc⟩ :=
    H.exists_matched_stages a b d
  refine ⟨l, U₀₁, U₁₂, U₀₂, hU₀₁, hU₁₂, hU₀₂, la.trans ha, lb.trans hb, lc.trans hd, ?_⟩
  obtain ⟨χ, hu⟩ := exists_compositeAt (ω₀₁.1 ⟨(U₀₁, l), hU₀₁⟩) (ω₁₂.1 ⟨(U₁₂, l), hU₁₂⟩) fa fb fc
  have hval := H.eq_value_of_le (t₀₁ := ⟨(T₀₁, k), hT₀₁⟩) (u₀₁ := ⟨(U₀₁, l), hU₀₁⟩)
    (t₁₂ := ⟨(T₁₂, k), hT₁₂⟩) (u₁₂ := ⟨(U₁₂, l), hU₁₂⟩) (t₀₂ := ⟨(T₀₂, k), hT₀₂⟩)
    (u₀₂ := ⟨(U₀₂, l), hU₀₂⟩) rfl rfl rfl rfl rfl rfl (la.trans ha') (lb.trans hb') (lc.trans hd')
    ea eb h χ hu
  intro x y z hxy hyz
  unfold Relates at hxy hyz ⊢
  rw [hval]
  exact hu x y z hxy hyz

set_option maxHeartbeats 2400000 in -- instances of the modules of relative determinants
/-- Composing at one triple of stages is bilinear. -/
theorem exists_compositeMapAt {k : ℕ} {T₀₁ : Submodule B (P₀ × P₁)}
    {T₁₂ : Submodule B (P₁ × P₂)} {T₀₂ : Submodule B (P₀ × P₂)}
    (hT₀₁ : IsStage R J Γ₀₁ T₀₁ k) (hT₁₂ : IsStage R J Γ₁₂ T₁₂ k) (hT₀₂ : IsStage R J Γ₀₂ T₀₂ k)
    (ea : T₀₁.map (LinearMap.fst B P₀ P₁) = T₀₂.map (LinearMap.fst B P₀ P₂))
    (eb : T₀₁.map (LinearMap.snd B P₀ P₁) = T₁₂.map (LinearMap.fst B P₁ P₂))
    (ec : T₁₂.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂)) :
    ∃ c : rankedDetLine R J Γ₀₁ →ₗ[R] rankedDetLine R J Γ₁₂ →ₗ[R] rankedDetLine R J Γ₀₂,
      ∀ ω₀₁ ω₁₂ ω₀₂, ω₀₂ = c ω₀₁ ω₁₂ ↔ ∀ x y z, Relates ω₀₁.1 ⟨(T₀₁, k), hT₀₁⟩ x y →
        Relates ω₁₂.1 ⟨(T₁₂, k), hT₁₂⟩ y z → Relates ω₀₂.1 ⟨(T₀₂, k), hT₀₂⟩ x z :=
  (exists_quotientCast (R := R) ea.symm k).elim fun ι₀ hι₀ =>
  (exists_quotientCast (R := R) eb k).elim fun ι₁ hι₁ =>
  (exists_quotientCast (R := R) ec k).elim fun ι₂ hι₂ =>
  (exists_composite_bilinear (atStage R J Γ₀₁ ⟨(T₀₁, k), hT₀₁⟩)
    (atStage R J Γ₁₂ ⟨(T₁₂, k), hT₁₂⟩) (atStage R J Γ₀₂ ⟨(T₀₂, k), hT₀₂⟩)
    (bijective_atStage H.eq_zero₀₂ H.eq_zero₀₂' H.directed₀₂ _) ι₀ ι₁ ι₂).elim fun c hc =>
  ⟨c, fun ω₀₁ ω₁₂ ω₀₂ => (hc ω₀₁ ω₁₂ ω₀₂).trans (composite_iff
    (a := exteriorPower.map k ((T₀₁.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R))
    (a' := exteriorPower.map k ((T₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R))
    (b := exteriorPower.map k ((T₀₁.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R))
    (b' := exteriorPower.map k ((T₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R))
    (d := exteriorPower.map k ((T₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R))
    (d' := exteriorPower.map k ((T₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R))
    (exteriorPower.map_surjective (Submodule.Quotient.mk_surjective _))
    (exteriorPower.map_surjective (Submodule.Quotient.mk_surjective _))
    (exteriorPower.map_surjective (Submodule.Quotient.mk_surjective _)) hι₀ hι₁ hι₂
    (ω₀₁.1 ⟨(T₀₁, k), hT₀₁⟩) (ω₁₂.1 ⟨(T₁₂, k), hT₁₂⟩) (ω₀₂.1 ⟨(T₀₂, k), hT₀₂⟩)).symm⟩

set_option maxHeartbeats 1200000 in -- instances of the modules of relative determinants
/-- **Composites exist, are unique and are bilinear.** -/
theorem exists_compositeMap :
    ∃ c : rankedDetLine R J Γ₀₁ →ₗ[R] rankedDetLine R J Γ₁₂ →ₗ[R] rankedDetLine R J Γ₀₂,
      ∀ ω₀₁ ω₁₂ ω₀₂, IsComposite ω₀₁.1 ω₁₂.1 ω₀₂.1 ↔ ω₀₂ = c ω₀₁ ω₁₂ :=
  (subsingleton_or_nontrivial R).elim
    (fun _ =>
      have := Module.subsingleton R (rankedDetLine R J Γ₀₂)
      ⟨0, fun _ _ _ => iff_of_true
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (Module.subsingleton R _).elim _ _)
        (Subsingleton.elim _ _)⟩)
    fun _ => H.exists_powerStage.elim fun e he => he.elim fun _ he =>
      H.nonempty₁₂.elim fun s₁₂ =>
        (H.exists_matched_stages ⟨(_, _), (he e le_rfl).1.1⟩ s₁₂
          ⟨(_, _), (he e le_rfl).2.1⟩).elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
            h.elim fun _ h =>
            (H.exists_compositeMapAt h.1.1 h.1.2.1 h.1.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2).elim
              fun c hc => ⟨c, fun ω₀₁ ω₁₂ ω₀₂ => (H.isComposite_iff_relates h.1.1 h.1.2.1 h.1.2.2
                h.2.2.1 h.2.2.2.1 h.2.2.2.2 ω₀₁ ω₁₂ ω₀₂).trans (hc ω₀₁ ω₁₂ ω₀₂).symm⟩

end IsComposable

end LanglandsTheory.RunMul

end
