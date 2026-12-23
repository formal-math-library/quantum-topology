/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChordDiagram.CoproductEndpoints
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamilyBasic
import Canon.Lemmas.Kontsevich.FramedLimit.Shuffle

/-!
# The iterated integrals of a family of moving chords are group-like

The coproduct of the iterated integral of degree `n` of a finite family of moving chords is the
sum of the tensors of its iterated integrals of degrees `p` and `q`, `p + q = n`: a word of `n`
chords with a set of `p` of them is a pair of words, and the heights of the pair are arbitrary up
to a null set.

## Main results

* `ChordFamily.comul_term`: the coproduct of the iterated integrals.
-/

open ChordDiagram MeasureTheory
open scoped TensorProduct

noncomputable section

namespace Kontsevich.FramedLimit.ChordFamily

variable {E : Type*} (F : ChordFamily E) {n p q : ℕ}

/-- The integrand of a pair of words with the values of a function of pairs of chord diagrams. -/
def pairIntegrand (h : OnCircles 1 → OnCircles 1 → ℂ) (v : Fin p → E) (w : Fin q → E)
    (x : (Fin p → ℝ) × (Fin q → ℝ)) : ℂ :=
  (∏ j, F.form (v j) (x.1 j)) *
    ((∏ j, F.form (w j) (x.2 j)) * h (F.diagram v x.1) (F.diagram w x.2))

/-- The integrand of a pair of words is integrable. -/
theorem integrable_pairIntegrand (hform : ∀ q, Integrable (F.form q))
    (hfoot : ∀ q b, Measurable (F.foot q b)) (h : OnCircles 1 → OnCircles 1 → ℂ) (v : Fin p → E)
    (w : Fin q → E) : Integrable (F.pairIntegrand h v w) := by
  classical
  have h1 : F.pairIntegrand h v w = fun x =>
      ∑ D ∈ (OnCircles.finite_order 1 p).toFinset, ∑ D' ∈ (OnCircles.finite_order 1 q).toFinset,
        ((∏ j, F.form (v j) (x.1 j)) * Set.indicator {D} (fun _ => 1) (F.diagram v x.1)) *
          ((∏ j, F.form (w j) (x.2 j)) *
            (Set.indicator {D'} (fun _ => h D D') (F.diagram w x.2))) := by
    funext x
    rw [Finset.sum_eq_single (F.diagram v x.1), Finset.sum_eq_single (F.diagram w x.2)]
    · simp [pairIntegrand]
    · intro D _ hD
      rw [Set.indicator_of_notMem (s := {D}) (by simpa using hD.symm), mul_zero, mul_zero]
    · exact fun h => absurd ((OnCircles.finite_order 1 q).mem_toFinset.2 (F.order_diagram w _)) h
    · intro D _ hD
      refine Finset.sum_eq_zero fun D' _ => ?_
      rw [Set.indicator_of_notMem (s := {D}) (by simpa using hD.symm), mul_zero, zero_mul]
    · exact fun h => absurd ((OnCircles.finite_order 1 p).mem_toFinset.2 (F.order_diagram v _)) h
  rw [h1]
  exact integrable_finsetSum _ fun D _ => integrable_finsetSum _ fun D' _ =>
    (F.integrable_integrand hform hfoot v _).mul_prod (F.integrable_integrand hform hfoot w _)

/-- The chord diagram of the chords of a word at the places in `J`. -/
theorem ofEndpoints_subEndpoints {J : Finset (Fin n)} (hp : J.card = p) (w : Fin n → E)
    (τ : Fin n → ℝ) :
    ofEndpoints (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) J) =
      F.diagram (fun l => w (J.orderEmbOfFin hp l)) fun l => τ (J.orderEmbOfFin hp l) := by
  subst hp
  rfl

/-- The integrand of a word, with a function of the diagrams of the chords at the places in `J` and
at the others, is that of a pair of words. -/
theorem prod_form_mul_eq_pairIntegrand {J : Finset (Fin n)} (hp : J.card = p) (hq : Jᶜ.card = q)
    (h : OnCircles 1 → OnCircles 1 → ℂ) (w : Fin n → E) (τ : Fin n → ℝ) :
    (∏ j, F.form (w j) (τ j)) *
        h (ofEndpoints (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) J))
          (ofEndpoints (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) Jᶜ)) =
      F.pairIntegrand h (fun l => w (J.orderEmbOfFin hp l)) (fun l => w (Jᶜ.orderEmbOfFin hq l))
        (splitEquiv hp hq τ) := by
  rw [F.ofEndpoints_subEndpoints hp, F.ofEndpoints_subEndpoints hq, splitEquiv_apply,
    ← (finSumEquivOfFinset hp hq).prod_comp, Fintype.prod_sum_type, mul_assoc]
  rfl

variable [Fintype E]

/-- The iterated integral of degree `p` whose values are iterated integrals of degree `q` is an
integral over the pairs of decreasing sequences. -/
theorem value_value (hform : ∀ q, Integrable (F.form q)) (hfoot : ∀ q b, Measurable (F.foot q b))
    (p q : ℕ) (h : OnCircles 1 → OnCircles 1 → ℂ) :
    (F.value p fun D => F.value q fun D' => h D D') = ∑ x : (Fin p → E) × (Fin q → E),
      ∫ y in {σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ}, F.pairIntegrand h x.1 x.2 y := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ w : Fin q → E, ∫ y in {σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ},
      F.pairIntegrand h v w y = ∫ σ in {σ : Fin p → ℝ | StrictAnti σ},
        (∏ j, F.form (v j) (σ j)) * ∫ ρ in {ρ : Fin q → ℝ | StrictAnti ρ},
          (∏ j, F.form (w j) (ρ j)) * h (F.diagram v σ) (F.diagram w ρ) := fun w => by
    rw [Measure.volume_eq_prod, setIntegral_prod _
      (F.integrable_pairIntegrand hform hfoot h v w).integrableOn]
    simp only [pairIntegrand, integral_const_mul]
  rw [Finset.sum_congr rfl fun w _ => h1 w, ← integral_finsetSum _ fun w _ =>
    (F.integrable_integrand hform hfoot v fun D => ∫ ρ in {ρ : Fin q → ℝ | StrictAnti ρ},
      (∏ j, F.form (w j) (ρ j)) * h D (F.diagram w ρ)).integrableOn]
  simp only [value, Finset.mul_sum]

/-- The iterated integral of degree `p + q` with the sum, over the sets of `p` chords, of a function
of the diagram of these chords and that of the others. -/
theorem sum_setIntegral_subEndpoints (hform : ∀ q, Integrable (F.form q))
    (hfoot : ∀ q b, Measurable (F.foot q b)) (hn : p + q = n)
    (h : OnCircles 1 → OnCircles 1 → ℂ) :
    ∑ J : {J : Finset (Fin n) // J.card = p}, ∑ w : Fin n → E,
        ∫ τ in {τ : Fin n → ℝ | StrictAnti τ}, (∏ j, F.form (w j) (τ j)) *
          h (ofEndpoints (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) J.1))
            (ofEndpoints (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) J.1ᶜ)) =
      F.value p fun D => F.value q fun D' => h D D' := by
  have h1 : ∀ J : {J : Finset (Fin n) // J.card = p}, ∑ w : Fin n → E,
      ∫ τ in {τ : Fin n → ℝ | StrictAnti τ}, (∏ j, F.form (w j) (τ j)) *
          h (ofEndpoints (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) J.1))
            (ofEndpoints (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) J.1ᶜ)) =
      ∑ x : (Fin p → E) × (Fin q → E), ∫ τ in {τ : Fin n → ℝ | StrictAnti τ},
        F.pairIntegrand h x.1 x.2 (splitEquiv J.2 (card_compl_of_add_eq hn J.2) τ) := fun J => by
    refine Fintype.sum_equiv (((finSumEquivOfFinset J.2
      (card_compl_of_add_eq hn J.2)).symm.arrowCongr (Equiv.refl E)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun w => ?_
    simp only [F.prod_form_mul_eq_pairIntegrand J.2 (card_compl_of_add_eq hn J.2)]
    rfl
  rw [Finset.sum_congr rfl fun J _ => h1 J, Finset.sum_comm, F.value_value hform hfoot]
  exact Finset.sum_congr rfl fun x _ => sum_setIntegral_splitEquiv hn
    (F.integrable_pairIntegrand hform hfoot h x.1 x.2).integrableOn

/-- The sum over the sets of indices, by the number of their members. -/
theorem sum_antidiagonal_sum_card {M : Type*} [AddCommMonoid M] (f : Finset (Fin n) → M) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ J : {J : Finset (Fin n) // J.card = x.1}, f J.1 =
      ∑ J, f J := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range n.succ)
      fun J _ => Finset.mem_range_succ_iff.2
        ((Finset.card_le_univ J).trans_eq (Fintype.card_fin n))]
  exact Finset.sum_congr rfl fun p _ => (Finset.sum_subtype _ (by simp) f).symm

/-- **The iterated integrals are group-like.** -/
theorem comul_term (hform : ∀ q, Integrable (F.form q)) (hfoot : ∀ q b, Measurable (F.foot q b))
    (n : ℕ) :
    comul ℂ 1 (F.term n) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F.term p.1 ⊗ₜ[ℂ] F.term p.2 := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro Φ
  rw [map_sub, sub_eq_zero, map_sum]
  have h1 : ∀ p q : ℕ, Φ (F.term p ⊗ₜ[ℂ] F.term q) =
      F.value p fun D => F.value q fun D' => Φ (Space.of ℂ D ⊗ₜ[ℂ] Space.of ℂ D') := fun p q => by
    have h2 := F.map_term hform hfoot p (Φ ∘ₗ (TensorProduct.mk ℂ _ _).flip (F.term q))
    refine h2.trans (congrArg (F.value p) (funext fun D => ?_))
    exact F.map_term hform hfoot q (Φ ∘ₗ TensorProduct.mk ℂ _ _ (Space.of ℂ D))
  rw [Finset.sum_congr rfl fun p hp => (h1 p.1 p.2).trans (F.sum_setIntegral_subEndpoints hform
    hfoot (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) _).symm]
  rw [sum_antidiagonal_sum_card fun J => ∑ w : Fin n → E,
    ∫ τ in {τ : Fin n → ℝ | StrictAnti τ}, (∏ j, F.form (w j) (τ j)) *
      Φ (Space.of ℂ (ofEndpoints
          (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) J)) ⊗ₜ[ℂ]
        Space.of ℂ (ofEndpoints
          (subEndpoints (fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))) Jᶜ))), Finset.sum_comm]
  refine (F.map_term hform hfoot n (Φ ∘ₗ comul ℂ 1)).trans (Finset.sum_congr rfl fun w _ => ?_)
  rw [← integral_finsetSum _ fun J _ => ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [diagram, LinearMap.comp_apply, comul_ofEndpoints, map_sum, Finset.mul_sum]
  · simp only [F.prod_form_mul_eq_pairIntegrand (J := J) rfl rfl
      fun D D' => Φ (Space.of ℂ D ⊗ₜ[ℂ] Space.of ℂ D')]
    exact ((measurePreserving_splitEquiv rfl rfl).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 (F.integrable_pairIntegrand hform hfoot _ _ _)
        |>.integrableOn

end Kontsevich.FramedLimit.ChordFamily

end
