/-
The form of a two-handle triple in the values on longitudes and meridians.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopTorsion
import Canon.Lemmas.FloerTheory.CobordismDegree.TripleForm

/-!
# The form of a two-handle triple on a framed link

In a two-handle triple the meridians and framings are all pairs of circles with non-zero
intersection number.  When the framings are, up to sign, the longitudes of the link, the form of
the triple is minus the sum of the products of the values on longitudes and meridians.

## Main results

* `FloerTheory.CobordismDegree.exists_eq_of_algebraicIntersection_ne_zero`: the pairs.
* `FloerTheory.CobordismDegree.partnerForm_eq_neg_sum`: the form.
-/

open FloerAnalysis FloerTheory.AbsoluteGrading Function Set

noncomputable section

namespace FloerTheory.CobordismDegree

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {K : Type*} [Field K]

/-- **The meridians and framings of a two-handle triple** are all pairs of circles with non-zero
intersection number, and each framing belongs to one meridian. -/
theorem exists_eq_of_algebraicIntersection_ne_zero (hT : IsTwoHandleTriple a b c z n)
    {m k : Fin n → Fin d} (hm : Injective m)
    (hmk : ∀ l, (range (b (m l)) ∩ range (c (k l))).ncard = 1) :
    Injective k ∧ ∀ i j, algebraicIntersection (b i) (c j) ≠ 0 → ∃ l, m l = i ∧ k l = j := by
  have := hT.1.1.compactSpace
  obtain ⟨⟨-, -, hb, hc, -, -, hbc, -⟩, σ, L, hL, hoff, -, htwo⟩ := id hT
  have hσ : ∀ l, k l = σ (m l) := fun l => by
    by_contra hl
    have h1 := hmk l
    rw [(disjoint_iff_inter_eq_empty.1 (hoff _ _ hl)), ncard_empty] at h1
    exact zero_ne_one h1
  have hmL : ∀ l, m l ∈ L := fun l => by
    by_contra hl
    have h1 := hmk l
    rw [hσ, (htwo _ hl).1] at h1
    exact absurd h1 (by decide)
  refine ⟨fun l l' h => hm (σ.injective (by rw [← hσ, ← hσ, h])), fun i j hij => ?_⟩
  have hj : j = σ i := by
    by_contra hj
    exact hij (algebraicIntersection_eq_zero_of_disjoint (hoff i j hj))
  have hi : i ∈ L := by
    by_contra hi
    obtain ⟨-, F, hF, h0, hinj, hr, -⟩ := htwo i hi
    rw [hj] at hij
    exact hij (algebraicIntersection_eq_zero_of_homotopic (hb.1 i) (hc.1 _) (hbc i (σ i)) hF h0
      hinj hr)
  have himg : Finset.univ.image m = L := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun l _ => hmL l)
    (by rw [Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_fin, hL])
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (himg ▸ hi)
  exact ⟨l, rfl, (hσ l).trans hj.symm⟩

/-- **The form of a two-handle triple in longitudes and meridians.** -/
theorem partnerForm_eq_neg_sum (hT : IsTwoHandleTriple a b c z n)
    {m k : Fin n → Fin d} (hm : Injective m)
    (hmk : ∀ l, (range (b (m l)) ∩ range (c (k l))).ncard = 1) {p q : (Fin d → K) × (Fin d → K)}
    {ζ : Fin n → ℤ} {u v : Fin n → K} (hu : ∀ l, u l = ζ l * q.2 (k l))
    (hv : ∀ i, p.1 i = ∑ l, ζ l * crossingMatrix K b c i (k l) * v l) :
    partnerForm (crossingMatrix K b c) p q = -∑ l, u l * v l := by
  obtain ⟨hk, hne⟩ := exists_eq_of_algebraicIntersection_ne_zero hT hm hmk
  have hM : ∀ l, crossingMatrix K b c (m l) (k l) * crossingMatrix K b c (m l) (k l) = 1 :=
    fun l => by
      obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 (hmk l)
      have h1 := algebraicIntersection_mul_self_of_meet_once (hT.1.2.2.1.isCurveFamily.injective _)
        (hT.1.2.2.2.1.isCurveFamily.injective _) hp (hT.1.2.2.2.2.2.2.1 _ _)
      rw [← Int.cast_mul, h1, Int.cast_one]
  have h0 : ∀ i j, (∀ l, m l = i → k l ≠ j) → crossingMatrix K b c i j = 0 := fun i j h => by
    by_contra hij
    obtain ⟨l, h1, h2⟩ := hne i j fun h => hij (by rw [crossingMatrix, h, Int.cast_zero])
    exact h l h1 h2
  have hp : ∀ l, p.1 (m l) = ζ l * crossingMatrix K b c (m l) (k l) * v l := fun l => by
    rw [hv, Finset.sum_eq_single l]
    · intro l' _ hl
      rw [h0 _ _ fun l'' h1 h2 => hl (hk (h2.symm.trans (congrArg k (hm h1)))), mul_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ l)).elim
  rw [partnerForm_apply, neg_inj, ← Fintype.sum_prod_type']
  refine (Finset.sum_of_injOn (fun l => (m l, k l)) (fun l _ l' _ h => hm (congrArg Prod.fst h))
    (fun _ _ => Finset.mem_univ _) (fun r _ hr => ?_) fun l _ => ?_).symm
  · rw [h0 r.1 r.2 fun l h1 h2 => hr ⟨l, Finset.mem_coe.2 (Finset.mem_univ l), Prod.ext h1 h2⟩,
      zero_mul, zero_mul]
  · rw [hu, hp]
    linear_combination (-(ζ l : K) * q.2 (k l) * v l) * hM l

end FloerTheory.CobordismDegree

end
