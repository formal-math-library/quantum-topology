/-
Shuffles of decreasing sequences of heights.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Shuffles of decreasing sequences

The domain of an iterated integral consists of the strictly decreasing sequences of heights. Two
such sequences, of `a` and of `b` heights without a common height, are the two parts of exactly one
strictly decreasing sequence of `a + b` heights, and a shuffle says which places belong to which
part. So the integral of a function over the pairs of sequences is the sum, over the shuffles, of
the integrals of its composites with the two parts.

## Main definitions and results

* `FurtherTheory.StringLinkIntegral.shuffles`: the shuffles of `a` and `b` places.
* `FurtherTheory.StringLinkIntegral.existsUnique_shuffle`: the shuffle of two sequences.
* `FurtherTheory.StringLinkIntegral.sum_setIntegral_shuffles`: the sum over the shuffles.
-/

open MeasureTheory Set

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Kontsevich.Invariance

variable {a b d : ℕ}

open Classical in
/-- The shuffles of `a` and `b` places: the bijections from the two sets of places onto `d` places
that keep the order of each of the two sets. -/
def shuffles (a b d : ℕ) : Finset (Fin a ⊕ Fin b ≃ Fin d) :=
  Finset.univ.filter fun e =>
    StrictMono (fun i => e (Sum.inl i)) ∧ StrictMono fun j => e (Sum.inr j)

theorem mem_shuffles {e : Fin a ⊕ Fin b ≃ Fin d} :
    e ∈ shuffles a b d ↔
      StrictMono (fun i => e (Sum.inl i)) ∧ StrictMono fun j => e (Sum.inr j) := by
  rw [shuffles, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)

/-- Two strictly decreasing sequences without a common term are the parts of one strictly
decreasing sequence, for exactly one shuffle. -/
theorem existsUnique_shuffle (hd : a + b = d) {σ : Fin a → ℝ} {ρ : Fin b → ℝ} (hσ : StrictAnti σ)
    (hρ : StrictAnti ρ) (hne : ∀ i j, σ i ≠ ρ j) :
    ∃ e ∈ shuffles a b d, StrictAnti (fun i => Sum.elim σ ρ (e.symm i)) ∧
      ∀ e' : Fin a ⊕ Fin b ≃ Fin d, StrictAnti (fun i => Sum.elim σ ρ (e'.symm i)) → e' = e := by
  classical
  have hv : Function.Injective (Sum.elim σ ρ) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hσ.injective h)
    · exact absurd h (hne i j)
    · exact absurd h.symm (hne j i)
    · exact congrArg Sum.inr (hρ.injective h)
  let v : Fin a ⊕ Fin b → ℝᵒᵈ := fun x => OrderDual.toDual (Sum.elim σ ρ x)
  have hv' : Function.Injective v := hv
  let s : Finset ℝᵒᵈ := Finset.univ.image v
  have hs : s.card = d := by
    rw [Finset.card_image_of_injective _ hv', Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, hd]
  let f : Fin a ⊕ Fin b ≃ s := Equiv.ofBijective
    (fun x => ⟨v x, Finset.mem_image_of_mem v (Finset.mem_univ x)⟩)
    ⟨fun x y h => hv' (congrArg Subtype.val h), fun y => by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let e : Fin a ⊕ Fin b ≃ Fin d := f.trans (s.orderIsoOfFin hs).symm.toEquiv
  have he : ∀ x y, e x < e y ↔ Sum.elim σ ρ y < Sum.elim σ ρ x := fun x y =>
    (s.orderIsoOfFin hs).symm.lt_iff_lt
  have hanti : StrictAnti fun i => Sum.elim σ ρ (e.symm i) := fun i j hij => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
    exact hij
  refine ⟨e, mem_shuffles.mpr ⟨fun i j hij => (he _ _).mpr (hσ hij),
    fun i j hij => (he _ _).mpr (hρ hij)⟩, hanti, fun e' he' => ?_⟩
  have h1 : StrictMono fun i => v (e'.symm i) := fun i j hij => he' hij
  have h2 : StrictMono fun i => v (e.symm i) := fun i j hij => hanti hij
  have h := (h1.range_inj h2).mp
    ((e'.symm.surjective.range_comp v).trans (e.symm.surjective.range_comp v).symm)
  refine Equiv.symm_bijective.injective (Equiv.ext fun i => hv' (congrFun h i))

/-- A shuffle splits the levels in two families, and this preserves the volume. -/
theorem setIntegral_strictAnti_comp (e : Fin a ⊕ Fin b ≃ Fin d)
    (G : (Fin a → ℝ) × (Fin b → ℝ) → ℂ) :
    ∫ τ in {τ : Fin d → ℝ | StrictAnti τ},
        G (fun i => τ (e (Sum.inl i)), fun j => τ (e (Sum.inr j))) =
      ∫ p in {p : (Fin a → ℝ) × (Fin b → ℝ) | StrictAnti fun i => Sum.elim p.1 p.2 (e.symm i)},
        G p := by
  let E : (Fin d → ℝ) ≃ᵐ (Fin a → ℝ) × (Fin b → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ)
  have hE : MeasurePreserving E volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) e).symm).trans
      (volume_measurePreserving_sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ)
  have hval : ∀ τ, E τ = (fun i => τ (e (Sum.inl i)), fun j => τ (e (Sum.inr j))) := fun τ => rfl
  have h := hE.setIntegral_preimage_emb E.measurableEmbedding G
    {p | StrictAnti fun i => Sum.elim p.1 p.2 (e.symm i)}
  have hpre : E ⁻¹' {p | StrictAnti fun i => Sum.elim p.1 p.2 (e.symm i)} = {τ | StrictAnti τ} := by
    ext τ
    have hτ : (fun i => Sum.elim (E τ).1 (E τ).2 (e.symm i)) = τ := by
      funext i
      obtain ⟨x | x, rfl⟩ := e.surjective i <;> rw [e.symm_apply_apply, hval] <;> rfl
    rw [mem_preimage, mem_ofPred_eq, hτ, mem_ofPred_eq]
  rw [hpre] at h
  exact h

/-- **The sum over the shuffles.** The integral of a function over the pairs of strictly decreasing
sequences is the sum over the shuffles of the integrals, over the strictly decreasing sequences, of
the function at the two parts of the sequence. -/
theorem sum_setIntegral_shuffles (hd : a + b = d) {G : (Fin a → ℝ) × (Fin b → ℝ) → ℂ}
    (hG : IntegrableOn G ({σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ})) :
    ∑ e ∈ shuffles a b d, ∫ τ in {τ : Fin d → ℝ | StrictAnti τ},
        G (fun i => τ (e (Sum.inl i)), fun j => τ (e (Sum.inr j))) =
      ∫ p in {σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ}, G p := by
  classical
  let A : (Fin a ⊕ Fin b ≃ Fin d) → Set ((Fin a → ℝ) × (Fin b → ℝ)) := fun e =>
    {p | StrictAnti fun i => Sum.elim p.1 p.2 (e.symm i)}
  have hA : ∀ e, MeasurableSet (A e) := fun e => by
    refine (measurableSet_strictAnti d).preimage (measurable_pi_lambda _ fun i => ?_)
    rcases e.symm i with x | x
    · exact (measurable_pi_apply x).comp measurable_fst
    · exact (measurable_pi_apply x).comp measurable_snd
  have hB : MeasurableSet ({σ : Fin a → ℝ | StrictAnti σ} ×ˢ {ρ : Fin b → ℝ | StrictAnti ρ}) :=
    (measurableSet_strictAnti a).prod (measurableSet_strictAnti b)
  have hsub : ∀ e ∈ shuffles a b d,
      A e ⊆ {σ : Fin a → ℝ | StrictAnti σ} ×ˢ {ρ : Fin b → ℝ | StrictAnti ρ} := by
    intro e he p hp
    obtain ⟨h1, h2⟩ := mem_shuffles.mp he
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have h := hp (h1 hij)
      simpa using h
    · have h := hp (h2 hij)
      simpa using h
  have hN : ∀ᵐ p : (Fin a → ℝ) × (Fin b → ℝ), ∀ i j, p.1 i ≠ p.2 j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hmeas : MeasurableSet {p : (Fin a → ℝ) × (Fin b → ℝ) | p.1 i = p.2 j} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)
    have h0 : (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ))) {p | p.1 i = p.2 j} = 0 := by
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hmeas]
      refine Filter.Eventually.of_forall fun σ => ?_
      change volume (Prod.mk σ ⁻¹' {p : (Fin a → ℝ) × (Fin b → ℝ) | p.1 i = p.2 j}) = 0
      have e : Prod.mk σ ⁻¹' {p : (Fin a → ℝ) × (Fin b → ℝ) | p.1 i = p.2 j} =
          {ρ | ρ j = σ i} := by
        ext ρ
        exact eq_comm
      rw [e]
      exact Measure.pi_hyperplane (fun _ : Fin b => (volume : Measure ℝ)) j (σ i)
    exact measure_eq_zero_iff_ae_notMem.1 h0
  rw [Finset.sum_congr rfl fun e _ => setIntegral_strictAnti_comp e G,
    Finset.sum_congr rfl fun e _ => (integral_indicator (hA e)).symm,
    ← integral_finsetSum _ fun e he =>
      (integrable_indicator_iff (hA e)).mpr (hG.mono_set (hsub e he)), ← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [hN] with p hp
  by_cases hpB : p ∈ {σ : Fin a → ℝ | StrictAnti σ} ×ˢ {ρ : Fin b → ℝ | StrictAnti ρ}
  · obtain ⟨e, he, heA, hu⟩ := existsUnique_shuffle hd hpB.1 hpB.2 hp
    rw [indicator_of_mem hpB, Finset.sum_eq_single e
      (fun e' _ hne => indicator_of_notMem (fun h => hne (hu e' h)) _)
      (fun h => absurd he h), indicator_of_mem heA]
  · rw [indicator_of_notMem hpB]
    exact Finset.sum_eq_zero fun e he => indicator_of_notMem (fun h => hpB (hsub e he h)) _

end FurtherTheory.StringLinkIntegral

end
