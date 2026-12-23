import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Line

/-!
# Recognising composites of relative determinants

For three lattices whose agreeing pairs compose, two elements compose to a third as soon as they
do at arbitrarily small triples of stages with the same sublattices.

## Main results

* `LanglandsSpectral.isComposite_of_small_stages`.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂]
  [IsScalarTower R B P₂] {J : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)}

/-- Matched stages have every pair of the composite one through both others. -/
theorem exists_through (hΓ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0)
    (hcomp : ∀ p ∈ Γ₀₁, ∀ q ∈ Γ₁₂, p.2 = q.1 → (p.1, q.2) ∈ Γ₀₂)
    {K₀₁ : Submodule B (P₀ × P₁)} {K₁₂ : Submodule B (P₁ × P₂)} {K₀₂ : Submodule B (P₀ × P₂)}
    (h₀₁ : K₀₁ ≤ Γ₀₁) (h₁₂ : K₁₂ ≤ Γ₁₂) (h₀₂ : K₀₂ ≤ Γ₀₂)
    (e₀ : K₀₁.map (LinearMap.fst B P₀ P₁) = K₀₂.map (LinearMap.fst B P₀ P₂))
    (e₁ : K₀₁.map (LinearMap.snd B P₀ P₁) = K₁₂.map (LinearMap.fst B P₁ P₂))
    {w : P₀ × P₂} (hw : w ∈ K₀₂) :
    ∃ p ∈ K₀₁, ∃ q ∈ K₁₂, p.1 = w.1 ∧ p.2 = q.1 ∧ q.2 = w.2 := by
  obtain ⟨p, hp, hpw⟩ := e₀.ge (Submodule.mem_map_of_mem (f := LinearMap.fst B P₀ P₂) hw)
  obtain ⟨q, hq, hqp⟩ := e₁.le (Submodule.mem_map_of_mem (f := LinearMap.snd B P₀ P₁) hp)
  change p.1 = w.1 at hpw
  change q.1 = p.2 at hqp
  refine ⟨p, hp, q, hq, hpw, hqp.symm, congrArg Prod.snd (sub_eq_zero.1 (hΓ _ (sub_mem
    (hcomp p (h₀₁ hp) q (h₁₂ hq) hqp.symm) (h₀₂ hw)) ?_))⟩
  simp [hpw]

/-- **Recognising a composite.** Two elements compose to a third once they do at smaller triples
of stages with the same sublattices. -/
theorem isComposite_of_small_stages (hΓ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0)
    (hcomp : ∀ p ∈ Γ₀₁, ∀ q ∈ Γ₁₂, p.2 = q.1 → (p.1, q.2) ∈ Γ₀₂)
    {ω₀₁ : Family R J Γ₀₁} {ω₁₂ : Family R J Γ₁₂} {ω₀₂ : Family R J Γ₀₂}
    (hω₀₁ : IsCompatible ω₀₁) (hω₁₂ : IsCompatible ω₁₂) (hω₀₂ : IsCompatible ω₀₂)
    (h : ∀ (s₀₁ : Stage R J Γ₀₁) (s₁₂ : Stage R J Γ₁₂) (s₀₂ : Stage R J Γ₀₂),
      ∃ (k : ℕ) (T₀₁ : Submodule B (P₀ × P₁)) (T₁₂ : Submodule B (P₁ × P₂))
        (T₀₂ : Submodule B (P₀ × P₂)) (h₀₁ : IsStage R J Γ₀₁ T₀₁ k) (h₁₂ : IsStage R J Γ₁₂ T₁₂ k)
        (h₀₂ : IsStage R J Γ₀₂ T₀₂ k), T₀₁ ≤ s₀₁.1.1 ∧ T₁₂ ≤ s₁₂.1.1 ∧ T₀₂ ≤ s₀₂.1.1 ∧
          ∀ x y z, Relates ω₀₁ ⟨(T₀₁, k), h₀₁⟩ x y → Relates ω₁₂ ⟨(T₁₂, k), h₁₂⟩ y z →
            Relates ω₀₂ ⟨(T₀₂, k), h₀₂⟩ x z) :
    IsComposite ω₀₁ ω₁₂ ω₀₂ := by
  intro n K₀₁ K₁₂ K₀₂ hK₀₁ hK₁₂ hK₀₂ e₀ e₁ e₂ x y z hxy hyz
  cases subsingleton_or_nontrivial R
  · exact (Module.subsingleton R _).elim _ _
  obtain ⟨k, T₀₁, T₁₂, T₀₂, hT₀₁, hT₁₂, hT₀₂, hle₀₁, hle₁₂, hle₀₂, htriple⟩ :=
    h ⟨(K₀₁, n), hK₀₁⟩ ⟨(K₁₂, n), hK₁₂⟩ ⟨(K₀₂, n), hK₀₂⟩
  obtain ⟨m, hm⟩ := exists_rank_add (s := ⟨(K₀₂, n), hK₀₂⟩) (t := ⟨(T₀₂, k), hT₀₂⟩) hle₀₂
  obtain rfl : n + m = k := hm
  obtain ⟨-, -, ⟨_, _, r₂⟩, -⟩ := id hK₀₂
  obtain ⟨-, -, ⟨_, _, t₂⟩, -⟩ := id hT₀₂
  let π₂ := (T₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R
  let q₂ := (Submodule.factor
    (Submodule.map_mono (f := LinearMap.snd B P₀ P₂) hle₀₂)).restrictScalars R
  obtain ⟨z', hz'⟩ := exteriorPower.map_surjective
    (f := (K₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω₀₂ ⟨(K₀₂, n), hK₀₂⟩ (exteriorPower.map n
      ((K₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R) x))
  refine hz'.symm.trans (sub_eq_zero.1 ?_)
  have e : ∀ v : ⋀[R]^n P₂, exteriorPower.map n q₂ (exteriorPower.map n π₂ v) =
      exteriorPower.map n ((K₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R) v := fun v => by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]; rfl
  rw [← e, ← e, ← map_sub]
  refine map_eq_zero_of_wedgeRight_eq_zero (factor_restrictScalars_surjective _) t₂ r₂
    (S := Set.univ) (Submodule.span_univ (R := R)) fun a _ => ?_
  have hv : ∀ i, ∃ v ∈ K₀₂, π₂ v.2 = (a i : P₂ ⧸ T₀₂.map (LinearMap.snd B P₀ P₂)) := fun i => by
    obtain ⟨b, hb⟩ := a i
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨v, hv, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
    exact ⟨v, hv, rfl⟩
  choose w hw hwa using hv
  choose p hp q hq hpw hpq hqw using fun i =>
    exists_through hΓ hcomp hK₀₁.1 hK₁₂.1 hK₀₂.1 e₀ e₁ (hw i)
  have h₀₁ := isCompatible_iff.1 hω₀₁ ⟨(K₀₁, n), hK₀₁⟩ ⟨(T₀₁, n + m), hT₀₁⟩ hle₀₁ m rfl p hp x y
    (wedgeRight n (fun i => (w i).1) x) (wedgeRight n (fun i => (q i).1) y)
    (congrArg (fun f => (wedgeRight n f x : ExteriorAlgebra R P₀)) (funext fun i => (hpw i).symm))
    (congrArg (fun f => (wedgeRight n f y : ExteriorAlgebra R P₁)) (funext fun i => (hpq i).symm))
    hxy
  have h₁₂ := isCompatible_iff.1 hω₁₂ ⟨(K₁₂, n), hK₁₂⟩ ⟨(T₁₂, n + m), hT₁₂⟩ hle₁₂ m rfl q hq y z
    (wedgeRight n (fun i => (q i).1) y) (wedgeRight n (fun i => (w i).2) z) rfl
    (congrArg (fun f => (wedgeRight n f z : ExteriorAlgebra R P₂)) (funext fun i => (hqw i).symm))
    hyz
  have h₀₂ := isCompatible_iff.1 hω₀₂ ⟨(K₀₂, n), hK₀₂⟩ ⟨(T₀₂, n + m), hT₀₂⟩ hle₀₂ m rfl w hw x z'
    _ _ rfl rfl hz'.symm
  have h' := h₀₂.symm.trans (htriple _ _ _ h₀₁ h₁₂)
  rw [map_wedgeRight, map_wedgeRight] at h'
  rw [map_sub, sub_eq_zero, ← funext hwa]
  exact h'

end LanglandsSpectral
