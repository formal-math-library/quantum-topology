import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal

/-!
# Angles of planes over a section

Two totally real planes of a vector space that projects to a smaller one are determined, over a
section, by planes of the smaller space, and normally to it the second one is `i` times the first.
Then their angles are those of the small planes and right angles.

## Main results

* `SeidelSmith.exists_angles_of_section`
-/

open Set Module

namespace SeidelSmith

/-- **The angles of two planes over a section** are those of the planes in the small space, and
right angles. -/
theorem exists_angles_of_section {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] {d m : ℕ} {p : V →ₗ[ℂ] V'}
    {s : V' →ₗ[ℂ] V} (hps : ∀ v, p (s v) = v) {T₀ T₁ : Submodule ℝ V} (hd₀ : finrank ℝ T₀ = d)
    (hd₁ : finrank ℝ T₁ = d) (ht : T₀ ⊓ T₁ = ⊥) {e' : Fin m → V'} {α' : Fin m → ℝ}
    (he' : LinearIndependent ℂ e') (hα' : ∀ j, α' j ∈ Ioo (0 : ℝ) 1)
    (h₀ : ∀ v, s v ∈ T₀ ↔ v ∈ Submodule.span ℝ (range e'))
    (h₁ : ∀ v, s v ∈ T₁ ↔
      v ∈ Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α' j) : ℂ) • e' j))
    (hp₀ : ∀ v ∈ T₀, s (p v) ∈ T₀) (hi : ∀ v ∈ T₀, p v = 0 → Complex.I • v ∈ T₁) :
    ∃ (e : Fin d → V) (α : Fin d → ℝ), LinearIndependent ℂ e ∧ (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧
      Submodule.span ℝ (range e) = T₀ ∧
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) = T₁ ∧
      ∑ j, α j = ∑ j, α' j + (d - m : ℝ) / 2 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  -- the plane is the sum of the small one and its vectors along the fibre
  let q : T₀ →ₗ[ℝ] V' := (p.restrictScalars ℝ).comp T₀.subtype
  have hq : LinearMap.range q = Submodule.span ℝ (range e') := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact (h₀ _).1 (hp₀ w w.2)
    · exact fun hv => ⟨⟨s v, (h₀ v).2 hv⟩, hps v⟩
  have he'r : LinearIndependent ℝ e' := he'.restrict_scalars (by simp [Function.Injective])
  have hdim : m + finrank ℝ (LinearMap.ker q) = d := by
    rw [← hd₀, ← LinearMap.finrank_range_add_finrank_ker q, hq, finrank_span_eq_card he'r,
      Fintype.card_fin]
  subst hdim
  let f₀ := finBasis ℝ (LinearMap.ker q)
  let f : Fin (finrank ℝ (LinearMap.ker q)) → V := fun l => ((f₀ l : T₀) : V)
  have hfr : LinearIndependent ℝ f := f₀.linearIndependent.map'
    (T₀.subtype.comp (LinearMap.ker q).subtype) (LinearMap.ker_eq_bot.2
      (Subtype.val_injective.comp Subtype.val_injective))
  have hf : ∀ l, f l ∈ T₀ ∧ p (f l) = 0 := fun l => ⟨(f₀ l : T₀).2, (f₀ l).2⟩
  have hfs : ∀ x ∈ Submodule.span ℝ (range f), x ∈ T₀ ∧ p x = 0 := fun x hx =>
    (Submodule.span_le (p := T₀ ⊓ (LinearMap.ker p).restrictScalars ℝ)).2
      (range_subset_iff.2 hf) hx
  have hfc : LinearIndependent ℂ f := linearIndependent_of_totallyReal hfr fun x hx hx' => by
    have h2 : Complex.I • x ∈ T₀ ⊓ T₁ := ⟨(hfs _ hx').1, hi x (hfs x hx).1 (hfs x hx).2⟩
    rw [ht, Submodule.mem_bot] at h2
    exact (smul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
  let ε : Fin m ⊕ Fin (finrank ℝ (LinearMap.ker q)) ≃ Fin (m + finrank ℝ (LinearMap.ker q)) :=
    finSumFinEquiv
  let g : Fin m ⊕ Fin (finrank ℝ (LinearMap.ker q)) → V := Sum.elim (s ∘ e') f
  let γ : Fin m ⊕ Fin (finrank ℝ (LinearMap.ker q)) → ℝ := Sum.elim α' fun _ => 1 / 2
  have hg : LinearIndependent ℂ g := (he'.map' s (LinearMap.ker_eq_bot.2
    (Function.LeftInverse.injective hps))).sum_type hfc (Submodule.disjoint_def.2 fun x hx hx' => by
      obtain ⟨u, rfl⟩ := (Submodule.span_le (p := LinearMap.range s)).2
        (range_subset_iff.2 fun j => ⟨e' j, rfl⟩) hx
      have h2 := (Submodule.span_le (p := LinearMap.ker p)).2
        (range_subset_iff.2 fun l => (hf l).2) hx'
      rw [LinearMap.mem_ker, hps] at h2
      rw [h2, map_zero])
  have he : LinearIndependent ℂ (g ∘ ε.symm) := (linearIndependent_equiv ε.symm).2 hg
  -- families of the right size in a plane span it
  have hspan : ∀ {T : Submodule ℝ V} {v : Fin (m + finrank ℝ (LinearMap.ker q)) → V},
      finrank ℝ T = m + finrank ℝ (LinearMap.ker q) → LinearIndependent ℂ v → (∀ j, v j ∈ T) →
        Submodule.span ℝ (range v) = T := fun {T v} hT hv hvT =>
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hvT)) (by
      rw [finrank_span_eq_card (hv.restrict_scalars (by simp [Function.Injective])),
        Fintype.card_fin, hT])
  refine ⟨g ∘ ε.symm, γ ∘ ε.symm, he, fun j => ?_, hspan hd₀ he fun j => ?_,
    hspan hd₁ (he.units_smul fun j => Circle.toUnits (Circle.exp (Real.pi * (γ ∘ ε.symm) j)))
      fun j => ?_, ?_⟩
  · change γ (ε.symm j) ∈ Ioo (0 : ℝ) 1
    rcases ε.symm j with i | l
    exacts [hα' i, ⟨one_half_pos, one_half_lt_one⟩]
  · change g (ε.symm j) ∈ T₀
    rcases ε.symm j with i | l
    exacts [(h₀ _).2 (Submodule.subset_span (mem_range_self i)), (hf l).1]
  · change (Circle.exp (Real.pi * γ (ε.symm j)) : ℂ) • g (ε.symm j) ∈ T₁
    rcases ε.symm j with i | l
    · have h2 := (h₁ _).2 (Submodule.subset_span (mem_range_self i))
      rwa [map_smul] at h2
    · have h2 : (Circle.exp (Real.pi * (1 / 2)) : ℂ) = Complex.I := by
        rw [Circle.coe_exp, mul_one_div, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.exp_pi_div_two_mul_I]
      simpa only [γ, g, Sum.elim_inr, h2] using hi _ (hf l).1 (hf l).2
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp ε.symm γ, Fintype.sum_sum_type]
    simp [γ]
    ring

end SeidelSmith
