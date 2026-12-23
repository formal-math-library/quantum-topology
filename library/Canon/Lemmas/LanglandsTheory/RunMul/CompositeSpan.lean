import Canon.Lemmas.LanglandsTheory.RunMul.CompositeStages

/-!
# Composites of relative determinants span

At stages with the same sublattices every map of determinants is a combination of composites
through the determinant of the middle quotient, as this is a line.  So the composites of two
relative determinants span the third.

## Main results

* `LanglandsTheory.RunMul.IsComposable.span_range_compositeMap`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory.RunMul

variable {R : Type u} [CommRing R]

/-- Maps through a line span the maps between the lines at the ends. -/
theorem exists_sum_composites {M₀ M₀' M₁ M₁' M₂ M₂' : Type u} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₀'] [Module R M₀'] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₁']
    [Module R M₁'] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₂'] [Module R M₂']
    {α β : Type} [Fintype α] [Fintype β] (v : α → M₁) (F : α → Module.Dual R M₁)
    (hv : ∑ i, F i (v i) = 1) (u : β → M₂) (G : β → Module.Dual R M₂)
    (hu : ∀ z, ∑ j, G j z • u j = z) (ι₀ : M₀ →ₗ[R] M₀') (ι₁ : M₁' →ₗ[R] M₁) (ι₂ : M₂ →ₗ[R] M₂')
    (ι₂' : M₂' →ₗ[R] M₂) (h₂ : ∀ z, ι₂ (ι₂' z) = z) (χ : M₀' →ₗ[R] M₂') :
    ∃ (φ : α × β → M₀ →ₗ[R] M₁) (ψ : α × β → M₁' →ₗ[R] M₂),
      ∀ x x' (y : α × β → M₁') (z : α × β → M₂), ι₀ x = x' →
        (∀ i, ι₁ (y i) = φ i x) → (∀ i, ψ i (y i) = z i) → ∑ i, ι₂ (z i) = χ x' := by
  refine ⟨fun i => (G i.2 ∘ₗ ι₂' ∘ₗ χ ∘ₗ ι₀).smulRight (v i.1),
    fun i => (F i.1 ∘ₗ ι₁).smulRight (u i.2), fun x x' y z hx hy hz => ?_⟩
  have hz' : ∀ i, z i = (G i.2 (ι₂' (χ x')) * F i.1 (v i.1)) • u i.2 := fun i => by
    rw [← hz i, LinearMap.smulRight_apply, LinearMap.comp_apply, hy i, LinearMap.smulRight_apply,
      map_smul, smul_eq_mul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx]
  simp only [hz', Fintype.sum_prod_type, mul_comm (G _ _), mul_smul, map_smul, ← Finset.smul_sum]
  rw [← Finset.sum_smul, hv, one_smul]
  simp only [← map_smul, ← map_sum, hu, h₂]

variable {B : Type u} [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂]
  [IsScalarTower R B P₂] {J : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)}

/-- At stages with the same sublattices every map is a combination of maps through the middle. -/
theorem exists_sum_through {k : ℕ} {T₀₁ : Submodule B (P₀ × P₁)} {T₁₂ : Submodule B (P₁ × P₂)}
    {T₀₂ : Submodule B (P₀ × P₂)} (hT₀₁ : IsStage R J Γ₀₁ T₀₁ k) (hT₁₂ : IsStage R J Γ₁₂ T₁₂ k)
    (ea : T₀₁.map (LinearMap.fst B P₀ P₁) = T₀₂.map (LinearMap.fst B P₀ P₂))
    (eb : T₀₁.map (LinearMap.snd B P₀ P₁) = T₁₂.map (LinearMap.fst B P₁ P₂))
    (ec : T₁₂.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂))
    (χ : ⋀[R]^k (P₀ ⧸ T₀₂.map (LinearMap.fst B P₀ P₂)) →ₗ[R]
      ⋀[R]^k (P₂ ⧸ T₀₂.map (LinearMap.snd B P₀ P₂))) :
    ∃ (n : ℕ) (φ : Fin n → ⋀[R]^k (P₀ ⧸ T₀₁.map (LinearMap.fst B P₀ P₁)) →ₗ[R]
        ⋀[R]^k (P₁ ⧸ T₀₁.map (LinearMap.snd B P₀ P₁)))
      (ψ : Fin n → ⋀[R]^k (P₁ ⧸ T₁₂.map (LinearMap.fst B P₁ P₂)) →ₗ[R]
        ⋀[R]^k (P₂ ⧸ T₁₂.map (LinearMap.snd B P₁ P₂))),
      ∀ x, ∃ (y : Fin n → ⋀[R]^k P₁) (z : Fin n → ⋀[R]^k P₂), (∀ i, φ i (exteriorPower.map k
          ((T₀₁.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R) x) =
          exteriorPower.map k ((T₀₁.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R) (y i)) ∧
        (∀ i, ψ i (exteriorPower.map k
          ((T₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R) (y i)) =
          exteriorPower.map k ((T₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R) (z i)) ∧
        χ (exteriorPower.map k ((T₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R) x) =
          ∑ i, exteriorPower.map k ((T₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R)
            (z i) := by
  obtain ⟨-, -, ⟨_, _, r₁⟩, -⟩ := hT₀₁
  obtain ⟨-, -, ⟨_, _, r₂⟩, -⟩ := hT₁₂
  obtain ⟨ι₀, hι₀⟩ := exists_quotientCast (R := R) ea k
  obtain ⟨ι₁, hι₁⟩ := exists_quotientCast (R := R) eb.symm k
  obtain ⟨ι₂, hι₂⟩ := exists_quotientCast (R := R) ec k
  obtain ⟨ι₂', hι₂'⟩ := exists_quotientCast (R := R) ec.symm k
  obtain ⟨α, v, f, hvf⟩ := exists_topFrame r₁
  obtain ⟨β, u, g, hug⟩ := exists_topFrame r₂
  have h₂ : ∀ z, ι₂ (ι₂' z) = z := fun z => by
    obtain ⟨w, rfl⟩ := exteriorPower.map_surjective
      (f := (T₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _) z
    rw [hι₂', hι₂]
  obtain ⟨φ, ψ, hφψ⟩ := exists_sum_composites (fun i => ιMulti R k (v i))
    (fun i => pairingDual R _ k (ιMulti R k (f i))) hvf (fun j => ιMulti R k (u j))
    (fun j => pairingDual R _ k (ιMulti R k (g j))) (sum_pairingDual_smul r₂ u g hug)
    ι₀ ι₁ ι₂ ι₂' h₂ χ
  let e := (Fintype.equivFin (Fin α × Fin β)).symm
  refine ⟨_, φ ∘ e, ψ ∘ e, fun x => ?_⟩
  choose y hy using fun i => exteriorPower.map_surjective
    (f := (T₀₁.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (φ i (exteriorPower.map k
      ((T₀₁.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R) x))
  choose z hz using fun i => exteriorPower.map_surjective
    (f := (T₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ψ i (exteriorPower.map k
      ((T₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R) (y i)))
  refine ⟨y ∘ e, z ∘ e, fun i => (hy _).symm, fun i => (hz _).symm,
    (hφψ _ _ _ _ (hι₀ x) (fun i => (hι₁ (y i)).trans (hy i)) fun i => (hz i).symm).symm.trans
      ((Finset.sum_congr rfl fun i _ => hι₂ (z i)).trans (e.sum_comp _).symm)⟩

set_option maxHeartbeats 800000 in -- instances of the modules of relative determinants
/-- An element whose value at a stage is that of a sum is the sum. -/
theorem mem_span_of_atStage {A N₀ N₁ : Type u} [CommRing A] [Algebra R A] [AddCommGroup N₀]
    [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁]
    [Module R N₁] [IsScalarTower R A N₁] {J' : Ideal A} {Γ : Submodule A (N₀ × N₁)}
    (s : Stage R J' Γ) (hs : Function.Injective (atStage R J' Γ s)) {n : ℕ}
    (ω : rankedDetLine R J' Γ) (η : Fin n → rankedDetLine R J' Γ)
    (h : ∀ x, ω.1 s (exteriorPower.map s.1.2
        ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x) =
      ∑ i, (η i).1 s (exteriorPower.map s.1.2
        ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x)) :
    ω ∈ Submodule.span R (Set.range η) := by
  suffices e : ω = ∑ i, η i from
    e ▸ Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  refine hs ?_
  rw [map_sum]
  refine LinearMap.ext fun X => ?_
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective
    (f := (s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) X
  rw [LinearMap.sum_apply]
  exact h x

variable (H : IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂)
include H

set_option maxHeartbeats 1600000 in -- dependent quotient types of three lattices
/-- **Composites span.** -/
theorem IsComposable.span_range_compositeMap (h₀₁' : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0)
    (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0)
    {c : rankedDetLine R J Γ₀₁ →ₗ[R] rankedDetLine R J Γ₁₂ →ₗ[R] rankedDetLine R J Γ₀₂}
    (hc : ∀ ω₀₁ ω₁₂ ω₀₂, IsComposite ω₀₁.1 ω₁₂.1 ω₀₂.1 ↔ ω₀₂ = c ω₀₁ ω₁₂) :
    Submodule.span R (Set.range fun p : _ × _ => c p.1 p.2) = ⊤ :=
  H.exists_powerStage.elim fun e he => he.elim fun _ he => H.nonempty₁₂.elim fun s₁₂ =>
    (H.exists_matched_stages ⟨(_, _), (he e le_rfl).1.1⟩ s₁₂
      ⟨(_, _), (he e le_rfl).2.1⟩).elim fun k h => h.elim fun T₀₁ h => h.elim fun T₁₂ h =>
        h.elim fun T₀₂ h => top_unique fun ω _ =>
          (exists_sum_through h.1.1 h.1.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
            (ω.1 ⟨(T₀₂, k), h.1.2.2⟩)).elim fun _ hn => hn.elim fun φ hn => hn.elim fun ψ hn =>
            let hs₀₁ := (bijective_atStage H.eq_zero₀₁ h₀₁' H.directed₀₁ ⟨(T₀₁, k), h.1.1⟩).2
            let hs₁₂ := (bijective_atStage H.eq_zero₁₂ h₁₂' H.directed₁₂ ⟨(T₁₂, k), h.1.2.1⟩).2
            Submodule.span_mono (t := Set.range fun p : _ × _ => c p.1 p.2)
              (fun _ hi => hi.elim fun i e =>
                (⟨((hs₀₁ (φ i)).choose, (hs₁₂ (ψ i)).choose), e⟩ : ∃ p : _ × _, c p.1 p.2 = _))
              (mem_span_of_atStage ⟨(T₀₂, k), h.1.2.2⟩
                (bijective_atStage H.eq_zero₀₂ H.eq_zero₀₂' H.directed₀₂ _).1 ω
                (fun i => c (hs₀₁ (φ i)).choose (hs₁₂ (ψ i)).choose) fun x =>
                (hn x).elim fun y hy => hy.elim fun z hz => hz.2.2.trans
                  (Finset.sum_congr rfl fun i _ => ((hc _ _ _).2 rfl k T₀₁ T₁₂ T₀₂ h.1.1 h.1.2.1
                    h.1.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x (y i) (z i)
                    ((LinearMap.congr_fun (hs₀₁ (φ i)).choose_spec _).trans (hz.1 i))
                    ((LinearMap.congr_fun (hs₁₂ (ψ i)).choose_spec _).trans (hz.2.1 i))).symm))

end LanglandsTheory.RunMul

end
