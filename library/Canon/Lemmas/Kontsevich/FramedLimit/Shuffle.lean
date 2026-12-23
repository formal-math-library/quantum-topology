/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sort

/-!
# The product of two simplices of decreasing sequences

A pair of decreasing sequences of `p` and of `q` numbers, without common members, is the same as a
decreasing sequence of `p + q` numbers with a set of `p` places, those of the first sequence.  So
the integral of a function over the pairs is the sum, over the sets `J` of `p` places, of its
integrals over the decreasing sequences of `p + q` numbers, split into the members at the places
in `J` and the others.  This is the shuffle product of iterated integrals.

## Main results

* `Kontsevich.FramedLimit.splitEquiv`: the splitting of the sequences for a set of places.
* `Kontsevich.FramedLimit.sum_setIntegral_splitEquiv`: the shuffle product.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich.FramedLimit

variable {n p q : ℕ} {J : Finset (Fin n)}

/-- The splitting of a sequence into the members at the places in `J` and the others. -/
def splitEquiv (hp : J.card = p) (hq : Jᶜ.card = q) :
    (Fin n → ℝ) ≃ᵐ (Fin p → ℝ) × (Fin q → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finSumEquivOfFinset hp hq)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)

/-- The two parts of a sequence. -/
theorem splitEquiv_apply (hp : J.card = p) (hq : Jᶜ.card = q) (τ : Fin n → ℝ) :
    splitEquiv hp hq τ =
      (fun l => τ (J.orderEmbOfFin hp l), fun l => τ (Jᶜ.orderEmbOfFin hq l)) :=
  rfl

/-- The splitting of the sequences preserves the volume. -/
theorem measurePreserving_splitEquiv (hp : J.card = p) (hq : Jᶜ.card = q) :
    MeasurePreserving (splitEquiv hp hq) :=
  (volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finSumEquivOfFinset hp hq)).symm _)

/-- The sequence with given members at the places in `J` and at the others. -/
theorem splitEquiv_symm_apply (hp : J.card = p) (hq : Jᶜ.card = q)
    (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    (splitEquiv hp hq).symm x = Sum.elim x.1 x.2 ∘ (finSumEquivOfFinset hp hq).symm := by
  refine (splitEquiv hp hq).symm_apply_eq.2 (Prod.ext (funext fun l => ?_) (funext fun l => ?_))
  · change x.1 l = (Sum.elim x.1 x.2 ∘ (finSumEquivOfFinset hp hq).symm) (J.orderEmbOfFin hp l)
    rw [← finSumEquivOfFinset_inl hp hq, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  · change x.2 l = (Sum.elim x.1 x.2 ∘ (finSumEquivOfFinset hp hq).symm) (Jᶜ.orderEmbOfFin hq l)
    rw [← finSumEquivOfFinset_inr hp hq, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

/-- The pairs of sequences that make a decreasing sequence when they are put at the places in `J`
and at the others. -/
def shufflePairs (hp : J.card = p) (hq : Jᶜ.card = q) : Set ((Fin p → ℝ) × (Fin q → ℝ)) :=
  {x | StrictAnti ((splitEquiv hp hq).symm x)}

/-- The pairs that make a decreasing sequence form a measurable set. -/
theorem measurableSet_shufflePairs (hp : J.card = p) (hq : Jᶜ.card = q) :
    MeasurableSet (shufflePairs hp hq) :=
  (splitEquiv hp hq).symm.measurable (Invariance.measurableSet_strictAnti n)

/-- The two parts of a decreasing sequence are decreasing. -/
theorem shufflePairs_subset (hp : J.card = p) (hq : Jᶜ.card = q) :
    shufflePairs hp hq ⊆ {σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ} := fun x hx => by
  have h := splitEquiv_apply hp hq ((splitEquiv hp hq).symm x)
  rw [MeasurableEquiv.apply_symm_apply] at h
  have hx' : StrictAnti ((splitEquiv hp hq).symm x) := hx
  rw [h]
  exact ⟨hx'.comp_strictMono (J.orderEmbOfFin hp).strictMono,
    hx'.comp_strictMono (Jᶜ.orderEmbOfFin hq).strictMono⟩

/-- Different sets of places have different pairs of sequences. -/
theorem eq_of_mem_shufflePairs {J' : Finset (Fin n)} {hp : J.card = p} {hq : Jᶜ.card = q}
    {hp' : J'.card = p} {hq' : J'ᶜ.card = q} {x : (Fin p → ℝ) × (Fin q → ℝ)}
    (hx : x ∈ shufflePairs hp hq) (hx' : x ∈ shufflePairs hp' hq') : J = J' := by
  have h1 : StrictAnti ((splitEquiv hp hq).symm x) := hx
  have h2 : StrictAnti ((splitEquiv hp' hq').symm x) := hx'
  rw [splitEquiv_symm_apply] at h1 h2
  have h3 := (h1.range_inj h2).1 (by
    rw [(Equiv.surjective _).range_comp, (Equiv.surjective _).range_comp])
  have hinj : Function.Injective (Sum.elim x.1 x.2) := by
    have h := h1.injective.comp (finSumEquivOfFinset hp hq).injective
    rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h
  have h4 : ∀ {I : Finset (Fin n)} (hI : I.card = p) (hI' : Iᶜ.card = q) (i : Fin n),
      i ∈ I ↔ ∃ l, (finSumEquivOfFinset hI hI').symm i = Sum.inl l := fun {I} hI hI' i => by
    constructor
    · intro hi
      have hr : i ∈ Set.range (I.orderEmbOfFin hI) := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨l, rfl⟩ := hr
      exact ⟨l, by rw [Equiv.symm_apply_eq, finSumEquivOfFinset_inl]⟩
    · rintro ⟨l, hl⟩
      rw [Equiv.symm_apply_eq, finSumEquivOfFinset_inl] at hl
      rw [hl]
      exact Finset.orderEmbOfFin_mem _ _ _
  ext i
  rw [h4 hp hq, h4 hp' hq', hinj (congrFun h3 i)]

/-- Two decreasing sequences without common members are the two parts of a decreasing sequence. -/
theorem exists_mem_shufflePairs (hn : p + q = n) {x : (Fin p → ℝ) × (Fin q → ℝ)}
    (h1 : StrictAnti x.1) (h2 : StrictAnti x.2) (hx : ∀ i j, x.1 i ≠ x.2 j) :
    ∃ (J : Finset (Fin n)) (hp : J.card = p) (hq : Jᶜ.card = q), x ∈ shufflePairs hp hq := by
  set g : Fin p ⊕ Fin q → ℝ := Sum.elim x.1 x.2
  have hg : Function.Injective g := h1.injective.sumElim h2.injective hx
  let e₀ : Fin n ≃ Fin p ⊕ Fin q := (finCongr hn.symm).trans finSumFinEquiv.symm
  let π : Fin n ≃ Fin p ⊕ Fin q := (Tuple.sort fun i => -g (e₀ i)).trans e₀
  have hπ : StrictAnti (g ∘ π) := by
    have h := (Tuple.monotone_sort fun i => -g (e₀ i)).strictMono_of_injective
      ((neg_injective.comp (hg.comp e₀.injective)).comp (Equiv.injective _))
    exact fun i j hij => neg_lt_neg_iff.1 (h hij)
  let J : Finset (Fin n) := Finset.univ.map (Function.Embedding.inl.trans π.symm.toEmbedding)
  have hJ : ∀ l, π.symm (Sum.inl l) ∈ J := fun l => Finset.mem_map_of_mem _ (Finset.mem_univ l)
  have hJ' : ∀ l, π.symm (Sum.inr l) ∈ Jᶜ := fun l => by
    rw [Finset.mem_compl, Finset.mem_map]
    rintro ⟨l', -, h⟩
    exact Sum.inl_ne_inr (π.symm.injective h)
  have hp : J.card = p := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hq : Jᶜ.card = q := by rw [Finset.card_compl, hp, Fintype.card_fin]; omega
  have hf : finSumEquivOfFinset hp hq = π.symm := by
    ext (l | l)
    · rw [finSumEquivOfFinset_inl, ← Finset.orderEmbOfFin_unique hp hJ fun l l' hll => ?_]
      exact hπ.lt_iff_gt.1 (by simpa [g] using h1 hll)
    · rw [finSumEquivOfFinset_inr, ← Finset.orderEmbOfFin_unique hq hJ' fun l l' hll => ?_]
      exact hπ.lt_iff_gt.1 (by simpa [g] using h2 hll)
  refine ⟨J, hp, hq, ?_⟩
  change StrictAnti ((splitEquiv hp hq).symm x)
  rwa [splitEquiv_symm_apply, hf]

/-- Almost no pair of sequences has a common member. -/
theorem ae_forall_ne (p q : ℕ) :
    ∀ᵐ x : (Fin p → ℝ) × (Fin q → ℝ), ∀ i j, x.1 i ≠ x.2 j := by
  rw [ae_all_iff]
  refine fun i => ae_all_iff.2 fun j => ?_
  have hm : MeasurableSet {x : (Fin p → ℝ) × (Fin q → ℝ) | ¬ x.1 i ≠ x.2 j} := by
    simp only [ne_eq, not_not]
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  refine (Measure.measure_prod_null hm).2 (Filter.Eventually.of_forall fun σ => ?_)
  have h : Prod.mk σ ⁻¹' {x : (Fin p → ℝ) × (Fin q → ℝ) | ¬ x.1 i ≠ x.2 j} =
      {ρ | ρ j = σ i} := by
    ext ρ
    simp [eq_comm]
  beta_reduce
  rw [Pi.zero_apply, h]
  exact Measure.pi_hyperplane (α := fun _ => ℝ) (fun _ => volume) j (σ i)

/-- The number of the places that are not in `J`. -/
theorem card_compl_of_add_eq (hn : p + q = n) (hp : J.card = p) : Jᶜ.card = q := by
  rw [Finset.card_compl, hp, Fintype.card_fin]
  omega

/-- **The shuffle product**: the integral of a function over the pairs of decreasing sequences is
the sum, over the sets `J` of `p` places, of its integrals over the decreasing sequences, split
into the members at the places in `J` and the others. -/
theorem sum_setIntegral_splitEquiv (hn : p + q = n) {G : (Fin p → ℝ) × (Fin q → ℝ) → ℂ}
    (hG : IntegrableOn G ({σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ})) :
    ∑ J : {J : Finset (Fin n) // J.card = p}, ∫ τ in {τ : Fin n → ℝ | StrictAnti τ},
        G (splitEquiv J.2 (card_compl_of_add_eq hn J.2) τ) =
      ∫ x in {σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ}, G x := by
  have h1 : ∀ J : {J : Finset (Fin n) // J.card = p}, ∫ τ in {τ : Fin n → ℝ | StrictAnti τ},
      G (splitEquiv J.2 (card_compl_of_add_eq hn J.2) τ) =
        ∫ x in shufflePairs J.2 (card_compl_of_add_eq hn J.2), G x := fun J => by
    rw [← (measurePreserving_splitEquiv J.2 (card_compl_of_add_eq hn J.2)).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _)]
    congr 3
    ext τ
    change _ ↔ StrictAnti ((splitEquiv _ _).symm (splitEquiv _ _ τ))
    rw [MeasurableEquiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun J _ => h1 J, ← integral_iUnion_fintype
    (fun J => measurableSet_shufflePairs J.2 _) (fun J J' hJ => ?_)
    fun J => hG.mono_set (shufflePairs_subset J.2 _)]
  · refine setIntegral_congr_set ?_
    filter_upwards [ae_forall_ne p q] with x hx
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨J, hJ⟩ := mem_iUnion.1 h
      exact shufflePairs_subset J.2 _ hJ
    · obtain ⟨J, hp, hq, hJ⟩ := exists_mem_shufflePairs hn h.1 h.2 hx
      exact mem_iUnion.2 ⟨⟨J, hp⟩, hJ⟩
  · exact Set.disjoint_left.2 fun x hx hx' => hJ (Subtype.ext (eq_of_mem_shufflePairs hx hx'))

end Kontsevich.FramedLimit

end
