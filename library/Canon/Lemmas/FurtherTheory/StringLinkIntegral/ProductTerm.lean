/-
The Kontsevich integral of a product of string links, without framing.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Convergence
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Pairings

/-!
# The integral of a product of string links

The preliminary Kontsevich integral of a product of string links in Morse position is the product
of the integrals of the factors. In degree `d` the domain of integration, the decreasing sequences
of `d` regular levels, is cut by the level at which the factors meet, up to a null set, into `d + 1`
products of domains; on each of them the integrand is a product.

## Main results

* `FurtherTheory.StringLinkIntegral.setIntegral_pairingSum`: the integral over one of the domains.
* `FurtherTheory.StringLinkIntegral.unframedTerm_of_isProduct`: multiplicativity in degree `d`.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Jacobi Kontsevich Kontsevich.stringLinkIntegral Kontsevich.Invariance TangleB
open MeasureTheory Set

variable {m d : ℕ} {k : Fin (d + 1)} {T₁ T₂ T : TangleB m 0} {φ ψ : Fin m → ℝ → ℝ}

/-- The decreasing sequences of `d` regular levels of a tangle. -/
def levels (T : TangleB m 0) (d : ℕ) : Set (Fin d → ℝ) :=
  {τ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)}

/-- The decreasing sequences of regular levels of a product, with `k` levels in the upper factor,
are the pairs of such sequences of the factors. -/
theorem preimage_cutGlue_levels (hφ : IsSlab T₁ T T₂.height φ) (hψ : IsSlab T₂ T 0 ψ)
    (hh : T.height = T₁.height + T₂.height) :
    cutGlue d k ⁻¹' (levels T d ∩ splitSet d T₂.height k) =
      ((fun t j => t j - T₂.height) ⁻¹' levels T₁ k) ×ˢ levels T₂ (d - k) := by
  have h₁ : ∀ x : ℝ, T₂.height < x ∧ IsRegularLevel T x ↔ IsRegularLevel T₁ (x - T₂.height) := by
    intro x
    have h1 : x - T₂.height ∈ Ioo 0 T₁.height →
        (IsRegularLevel T x ↔ IsRegularLevel T₁ (x - T₂.height)) := fun hx => by
      rw [← hφ.isRegularLevel_iff T₂.height_pos.le (by rw [hh, add_comm]) hx, sub_add_cancel]
    constructor
    · rintro ⟨h2, h3⟩
      exact (h1 ⟨sub_pos.2 h2, by linarith [h3.2.1]⟩).1 h3
    · intro h2
      exact ⟨sub_pos.1 h2.1, (h1 ⟨h2.1, h2.2.1⟩).2 h2⟩
  have h₂ : ∀ x : ℝ, x < T₂.height ∧ IsRegularLevel T x ↔ IsRegularLevel T₂ x := by
    intro x
    have h1 : x ∈ Ioo 0 T₂.height → (IsRegularLevel T x ↔ IsRegularLevel T₂ x) := fun hx => by
      rw [← hψ.isRegularLevel_iff le_rfl (by linarith [T₁.height_pos]) hx, add_zero]
    exact ⟨fun h => (h1 ⟨h.2.1, h.1⟩).1 h.2, fun h => ⟨h.2.1, (h1 ⟨h.1, h.2.1⟩).2 h⟩⟩
  ext p
  have h3 : (∀ j, IsRegularLevel T (cutGlue d k p j)) ↔
      (∀ j, IsRegularLevel T (p.1 j)) ∧ ∀ j, IsRegularLevel T (p.2 j) := by
    rw [← (cutEquiv d k).forall_congr_right, Sum.forall]
    simp only [cutGlue_apply_cutEquiv, Sum.elim_inl, Sum.elim_inr]
  have h4 : (StrictAnti fun j => p.1 j - T₂.height) ↔ StrictAnti p.1 :=
    ⟨fun h i j hij => sub_lt_sub_iff_right _ |>.1 (h hij),
      fun h i j hij => sub_lt_sub_iff_right _ |>.2 (h hij)⟩
  have h5 : cutGlue d k p ∈ levels T d ∩ splitSet d T₂.height k ↔
      cutGlue d k p ∈ splitSet d T₂.height k ∧ ∀ j, IsRegularLevel T (cutGlue d k p j) :=
    ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
  rw [mem_preimage, h5, h3, cutGlue_mem_splitSet_iff, mem_prod, mem_preimage]
  simp only [levels, mem_ofPred_eq, h4, ← h₁, ← h₂, forall_and]
  tauto

/-- The integral of the sum over the pairings of a product of string links, over the sequences of
levels of which `k` lie in the upper factor: for a product of two chord diagrams it is the product
of the integrals of the factors, and for the other diagrams it vanishes. -/
theorem setIntegral_pairingSum (hφ : IsSlab T₁ T T₂.height φ) (hψ : IsSlab T₂ T 0 ψ)
    (hm : ∀ i, φ i 1 = ψ i 0) (hh : T.height = T₁.height + T₂.height)
    (hs₁ : MeasurableSet (levels T₁ k)) (hs₂ : MeasurableSet (levels T₂ (d - k)))
    (hf₁ : ∀ t, IsRegularLevel T₁ t → {q | IsChord T₁ t q}.Finite)
    (hf₂ : ∀ t, IsRegularLevel T₂ t → {q | IsChord T₂ t q}.Finite) :
    (∀ U V, ∫ τ in levels T d ∩ splitSet d T₂.height k, pairingSum T (stackFeet U V) τ =
        (∫ t in levels T₁ k, pairingSum T₁ U t) * ∫ t in levels T₂ (d - k), pairingSum T₂ V t) ∧
      ∀ W, (∀ U V, stackFeet (k := k) U V ≠ W) →
        ∫ τ in levels T d ∩ splitSet d T₂.height k, pairingSum T W τ = 0 := by
  have hsub : MeasurePreserving (fun (t : Fin k → ℝ) j => t j - T₂.height) volume volume :=
    measurePreserving_sub_right volume fun _ => T₂.height
  have hA : MeasurableSet ((fun (t : Fin k → ℝ) j => t j - T₂.height) ⁻¹' levels T₁ k) :=
    hsub.measurable hs₁
  have hcut : ∀ W, ∫ τ in levels T d ∩ splitSet d T₂.height k, pairingSum T W τ =
      ∫ p in ((fun t j => t j - T₂.height) ⁻¹' levels T₁ k) ×ˢ levels T₂ (d - k),
        pairingSum T W (cutGlue d k p) := fun W => by
    rw [← preimage_cutGlue_levels hφ hψ hh]
    exact ((measurePreserving_cutGlue d k).setIntegral_preimage_emb
      (cutGlue d k).measurableEmbedding _ _).symm
  have hglue : ∀ p : (Fin k → ℝ) × (Fin (d - k) → ℝ),
      cutGlue d k p = cutGlue d k (fun j => (p.1 j - T₂.height) + T₂.height, p.2) := fun p => by
    simp only [sub_add_cancel]
  refine ⟨fun U V => ?_, fun W hW => ?_⟩
  · rw [hcut, setIntegral_congr_fun (g := fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) =>
        pairingSum T₁ U (fun j => p.1 j - T₂.height) * pairingSum T₂ V p.2) (hA.prod hs₂)
        fun p hp => ?_, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun t : Fin k → ℝ => pairingSum T₁ U fun j => t j - T₂.height)]
    · exact congrArg (· * _) (hsub.setIntegral_preimage_emb
        (measurableEmbedding_subRight fun _ : Fin k => T₂.height) _ _)
    · rw [hglue]
      exact pairingSum_stackFeet hφ hψ hm (fun j => ⟨(hp.1.2 j).1, (hp.1.2 j).2.1⟩)
        (fun j => ⟨(hp.2.2 j).1, (hp.2.2 j).2.1⟩) (fun j => hf₁ _ (hp.1.2 j))
        fun j => hf₂ _ (hp.2.2 j)
  · rw [hcut]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    rw [hglue]
    exact pairingSum_eq_zero hφ hψ hm (fun j => ⟨(hp.1.2 j).1, (hp.1.2 j).2.1⟩)
      (fun j => ⟨(hp.2.2 j).1, (hp.2.2 j).2.1⟩) hW

/-- The diagrams with `d` chords on `m` strands, given by the lists of their feet, are finitely
many. -/
theorem finite_isFeetCode (m d : ℕ) : {W : Fin m → List (Fin d × Bool) | IsFeetCode W}.Finite :=
  (Set.Finite.pi' fun _ => (Set.finite_coe_iff.1
    (inferInstanceAs (Finite {l : List (Fin d × Bool) // l.Nodup})) :
      {l : List (Fin d × Bool) | l.Nodup}.Finite)).subset fun _ hW => hW.1

/-- The term of degree `d` of the preliminary integral as a sum over the chord diagrams. -/
theorem unframedTerm_eq_sum (T : TangleB m 0) (d : ℕ) :
    unframedTerm T d = ∑ W ∈ (finite_isFeetCode m d).toFinset, coefficient T d W • deframed W := by
  refine finsum_eq_sum_of_support_subset _ fun W hW => ?_
  rw [Set.Finite.coe_toFinset]
  by_contra h
  exact hW (smul_eq_zero_of_left (coefficient_eq_zero_of_not_isFeetCode T h) _)

variable {p : Fin m → ℝ}

/-- The coefficient of a chord diagram in the integral of a string link in Morse position, as a sum
over the number of levels above a given one. -/
theorem coefficient_eq_sum_splitSet (hT : T.IsStringLink p) (hM : T.IsMorse) (a : ℝ)
    {W : Fin m → List (Fin d × Bool)} (hW : deframed W ≠ 0) :
    coefficient T d W = ∑ k, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∫ τ in levels T d ∩ splitSet d a k, pairingSum T W τ := by
  have hs : MeasurableSet (levels T d) := measurableSet_levels hT hM d
  have hf : IntegrableOn (pairingSum T W) (levels T d) := integrableOn_pairings hT hM hW
  have hae : levels T d =ᵐ[volume] ⋃ k, levels T d ∩ splitSet d a k := by
    rw [← inter_iUnion]
    have h1 := (Filter.EventuallyEq.refl _ (levels T d)).inter (ae_eq_iUnion_splitSet d a)
    have h2 : levels T d ∩ {τ | StrictAnti τ} = levels T d := inter_eq_left.2 fun τ hτ => hτ.1
    rwa [h2] at h1
  rw [← Finset.mul_sum, ← integral_iUnion_fintype
    (fun k => hs.inter (measurableSet_splitSet d a k))
    (fun k k' h => (pairwise_disjoint_splitSet d a h).mono inter_subset_right inter_subset_right)
    fun k => hf.mono_set inter_subset_left,
    ← setIntegral_congr_set hae]
  rfl

/-- **Multiplicativity of the preliminary integral.** The preliminary Kontsevich integral of a
product of string links in Morse position is the product of the integrals of the factors. -/
theorem unframedTerm_of_isProduct (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p)
    (hT : T.IsStringLink p) (hM₁ : T₁.IsMorse) (hM₂ : T₂.IsMorse) (h : IsProduct T₁ T₂ T) (d : ℕ) :
    unframedTerm T d = ∑ q ∈ Finset.antidiagonal d, unframedTerm T₁ q.1 * unframedTerm T₂ q.2 := by
  classical
  obtain ⟨φ, ψ, hφ, hψ, hm⟩ := exists_isSlab h₁ h₂ hT h
  have hM := isMorse_of_isProduct h₁ h₂ hT hM₁ hM₂ h
  have hI := fun k : Fin (d + 1) => setIntegral_pairingSum (k := k) hφ hψ (fun i => (hm i).2.1)
    h.2.2.1 (measurableSet_levels h₁ hM₁ k) (measurableSet_levels h₂ hM₂ (d - k))
    (fun _ => finite_isChord h₁ hM₁) (fun _ => finite_isChord h₂ hM₂)
  have hsum : ∀ W : Fin m → List (Fin d × Bool), coefficient T d W • deframed W =
      ∑ k, (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
        ∫ τ in levels T d ∩ splitSet d T₂.height k, pairingSum T W τ) • deframed W := fun W => by
    by_cases hW : deframed W = 0
    · simp only [hW, smul_zero, Finset.sum_const_zero]
    · rw [← Finset.sum_smul, ← coefficient_eq_sum_splitSet hT hM _ hW]
  rw [unframedTerm_eq_sum, Finset.sum_congr rfl fun W _ => hsum W, Finset.sum_comm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => unframedTerm T₁ i * unframedTerm T₂ j,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [unframedTerm_eq_sum, unframedTerm_eq_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_of_injOn (fun q => stackFeet q.1 q.2) (stackFeet_injective.injOn)
    (fun q hq => ?_) (fun W hW hne => ?_) fun q hq => ?_).symm
  · rw [Finset.coe_product, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset] at hq
    rw [Set.Finite.coe_toFinset]
    exact isFeetCode_stackFeet hq.1 hq.2
  · rw [(hI k).2 W fun U V e => hne ⟨(U, V), ?_, e⟩, mul_zero, zero_smul]
    rw [Finset.coe_product, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    rw [Set.Finite.mem_toFinset] at hW
    exact isFeetCode_of_stackFeet (show IsFeetCode (stackFeet U V) from e ▸ hW)
  · rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hq
    rw [(hI k).1, deframed_stackFeet hq.1 hq.2, smul_mul_smul_comm]
    rw [← pow_mul_pow_sub _ (Nat.lt_succ_iff.1 k.2)]
    exact congrArg (· • _) (mul_mul_mul_comm _ _ _ _)

end FurtherTheory.StringLinkIntegral

end
