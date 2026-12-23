import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.Tder
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Derivation
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Divergence

/-!
# Cyclic words and the divergence

The proofs form the space of cyclic words from the series whose homogeneous parts are combinations
of commutators of polynomials, the official definition from the span of the commutators of series.
For finitely many letters the two quotients agree, over every field, and so do the divergences of
tangential derivations.

## Main definition

* `Published2.Links.KashiwaraVergne.trEquiv`: the spaces of cyclic words.

## Main results

* `Published2.Links.KashiwaraVergne.trEquiv_divergence`: the divergences agree.
* `Published2.Links.KashiwaraVergne.trEquiv_comp_divergenceHom`: they agree as linear maps.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

variable {K : Type*} [Field K] {X : Type*} [Fintype X]

/-- A combination of commutators of polynomials is one of commutators with the variables. -/
theorem exists_eq_sum_commutator {p : FreeAlgebra K X} (hp : p ∈ Canon.commutatorSpan K X) :
    ∃ b : X → FreeAlgebra K X,
      p = ∑ x, (FreeAlgebra.ι K x * b x - b x * FreeAlgebra.ι K x) := by
  classical
  have key : ∀ a c : FreeAlgebra K X, ∃ b : X → FreeAlgebra K X,
      a * c - c * a = ∑ x, (FreeAlgebra.ι K x * b x - b x * FreeAlgebra.ι K x) := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r => exact fun c => ⟨0, by simp [Algebra.commutes r c]⟩
    | grade1 y =>
      refine fun c => ⟨Pi.single y c, ?_⟩
      rw [Finset.sum_eq_single y (fun x _ hx => by simp [Pi.single_eq_of_ne hx])
        (fun h => absurd (Finset.mem_univ y) h), Pi.single_eq_same]
    | mul a₁ a₂ h₁ h₂ =>
      intro c
      obtain ⟨b₁, e₁⟩ := h₁ (a₂ * c)
      obtain ⟨b₂, e₂⟩ := h₂ (c * a₁)
      refine ⟨b₁ + b₂, ?_⟩
      have h : a₁ * a₂ * c - c * (a₁ * a₂) =
          (a₁ * (a₂ * c) - a₂ * c * a₁) + (a₂ * (c * a₁) - c * a₁ * a₂) := by noncomm_ring
      rw [h, e₁, e₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.add_apply]
      noncomm_ring
    | add a₁ a₂ h₁ h₂ =>
      intro c
      obtain ⟨b₁, e₁⟩ := h₁ c
      obtain ⟨b₂, e₂⟩ := h₂ c
      refine ⟨b₁ + b₂, ?_⟩
      have h : (a₁ + a₂) * c - c * (a₁ + a₂) = (a₁ * c - c * a₁) + (a₂ * c - c * a₂) := by
        noncomm_ring
      rw [h, e₁, e₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.add_apply]
      noncomm_ring
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hp
  · rintro _ ⟨⟨a, c⟩, rfl⟩
    exact key a c
  · rintro _ _ _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
    refine ⟨b₁ + b₂, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.add_apply]
    noncomm_ring
  · rintro r _ _ ⟨b, rfl⟩
    refine ⟨r • b, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- The series that are killed on the way to the cyclic words agree. -/
theorem seriesEquiv_mem_trKer_iff {s : Canon.FreeSeries K X} :
    seriesEquiv K X s ∈ KV.trKer K X ↔ s ∈ Canon.cyclicRelations K X := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle : KV.trKer K X ≤
        (Canon.cyclicRelations K X).comap (seriesEquiv K X).symm.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ (rfl | ⟨a, b, rfl⟩)
      · exact (map_one (algebraMap K (Canon.FreeSeries K X))) ▸
          Canon.FreeSeries.algebraMap_mem_cyclicRelations (1 : K)
      · exact Canon.FreeSeries.commutator_mem_cyclicRelations _ _
    exact hle h
  · choose b hb using fun k => exists_eq_sum_commutator (Canon.FreeSeries.mem_cyclicRelations.1 h k)
    choose β hβ using fun x => KV.Ass.exists_coeff_eq (K := K) fun v : List X =>
      KV.Ass.coeff v (FreeAlgebra.lift K (KV.Ass.gen : X → KV.Ass K X) (b v.length x))
    have hs : seriesEquiv K X s = KV.Ass.coeff [] (seriesEquiv K X s) • 1 +
        ∑ x, (KV.Ass.gen x * β x - β x * KV.Ass.gen x) := by
      refine KV.Ass.ext fun w => ?_
      rcases eq_or_ne w [] with rfl | hw
      · simp [KV.Ass.coeff_one, KV.Ass.coeff_gen_mul, KV.Ass.coeff_mul_gen]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hw)
        have h1 := KV.Ass.coeff_lift_gen_component (k + 1) (seriesEquiv K X s) w
        rw [if_pos hk, component_seriesEquiv, hb] at h1
        rw [← h1]
        simp [KV.Ass.coeff_one, KV.Ass.coeff_gen_mul, KV.Ass.coeff_mul_gen, hw, hβ, hk]
    rw [hs]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.sum_mem _ fun x _ => Submodule.subset_span (Or.inr ⟨_, _, rfl⟩))

variable (K X) in
/-- The spaces of cyclic words agree. -/
def trEquiv : Canon.CyclicWords K X ≃ₗ[K] KV.tr K X :=
  Submodule.Quotient.equiv _ (KV.trKer K X) (seriesEquiv K X).toLinearEquiv (by
    ext f
    obtain ⟨s, rfl⟩ := (seriesEquiv K X).surjective f
    rw [seriesEquiv_mem_trKer_iff]
    exact ⟨fun ⟨_, ht, e⟩ => (seriesEquiv K X).injective e ▸ ht, fun h => ⟨s, h, rfl⟩⟩)

/-- The isomorphism keeps the classes of series. -/
theorem trEquiv_tr (s : Canon.FreeSeries K X) :
    trEquiv K X (Canon.CyclicWords.tr K X s) = KV.tr.mk (seriesEquiv K X s) :=
  rfl

variable {n : ℕ}

/-- **The divergences agree.**  The official divergence of the tuple of a tangential derivation is
the divergence of the proofs. -/
theorem trEquiv_divergence (u : Canon.TangentialDerivation K n) :
    trEquiv K (Fin n) u.divergence = KV.div (tderEquiv u : Fin n → KV.Ass K (Fin n)) := by
  rw [Canon.TangentialDerivation.divergence, trEquiv_tr, KV.div_apply,
    Canon.TangentialDerivation.divergenceSeries, map_sum]
  simp only [map_mul, seriesEquiv_var, seriesEquiv_rightDeriv]
  rfl

/-- The divergences agree as linear maps on the space of tangential derivations. -/
theorem trEquiv_comp_divergenceHom :
    (trEquiv K (Fin n)).toLinearMap ∘ₗ Canon.TangentialDerivation.divergenceHom =
      KV.div ∘ₗ (KV.tder K n).subtype ∘ₗ tderEquiv.toLinearMap :=
  LinearMap.ext trEquiv_divergence

end Published2.Links.KashiwaraVergne
