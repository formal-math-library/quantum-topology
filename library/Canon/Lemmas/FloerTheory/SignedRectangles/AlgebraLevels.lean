/-
Lemmas only: configurations of one total multiplicity give identities of convolutions.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.WeightedFibres
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Weighted configurations sorted by multiplicity

A configuration of two pieces through an intermediate generator has the sum of the multiplicities
of the pieces.  So the weighted sum over the configurations of one multiplicity is a convolution
of the weighted counts of the pieces.  When the configurations glue to classes and their weights
add up to zero over each class, they still do after a weight for each class.

## Main results

* `FloerTheory.SignedRectangles.finsum_sigma_mul_eq_convolve`: one kind of configurations.
* `FloerTheory.SignedRectangles.finsum_classWeight_mul_eq_zero`: weights of classes.
-/

open FloerAnalysis.FlavourLevels
open FloerTheory.TriangleLevels (finsum_mul_eq_sum_fibres finsum_subtype_sigma finsum_subtype_sum)

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R]

/-- **One kind of configurations.**  The pairs through the intermediate generators of total
multiplicity `n` are finitely many, and their weights add up to the convolution of the weighted
counts of each multiplicity. -/
theorem finsum_sigma_mul_eq_convolve {I X Z : Type*} [Finite I] {F G : I → Type*}
    {P : ∀ i, F i → ℤ → Prop} {Q : ∀ i, G i → ℤ → Prop}
    (hP : ∀ i a, ∃! k, P i a k) (hQ : ∀ i b, ∃! k, Q i b k)
    (hP₀ : ∀ i a k, P i a k → 0 ≤ k) (hQ₀ : ∀ i b k, Q i b k → 0 ≤ k)
    (hPf : ∀ i, Nonempty (G i) → ∀ k, Finite {a // P i a k})
    (hQf : ∀ i, Nonempty (F i) → ∀ k, Finite {b // Q i b k})
    {S : (Σ i, F i × G i) → Prop} {n : ℤ}
    (hS : ∀ i a b k m, P i a k → Q i b m → (S ⟨i, a, b⟩ ↔ k + m = n))
    (wF : ∀ i, F i → R) (wG : ∀ i, G i → R)
    {f : X → I → ℤ → R} {g : I → Z → ℤ → R} {x : X} {z : Z}
    (hf : ∀ i k, f x i k = ∑ᶠ a : {a // P i a k}, wF i a.1)
    (hg : ∀ i k, g i z k = ∑ᶠ b : {b // Q i b k}, wG i b.1) :
    Finite {t // S t} ∧
      ∑ᶠ t : {t // S t}, wF t.1.1 t.1.2.1 * wG t.1.1 t.1.2.2 = convolve f g x z n := by
  have := Fintype.ofFinite I
  have e := fun i => finsum_mul_eq_sum_fibres (hP i) (hQ i) (hP₀ i) (hQ₀ i) (hPf i) (hQf i)
    (S := fun t => S ⟨i, t⟩) (hS i) (wF i) (wG i)
  have := fun i => (e i).1
  obtain ⟨hfin, hsum⟩ :=
    finsum_subtype_sigma S fun t => wF t.1 t.2.1 * wG t.1 t.2.2
  refine ⟨hfin, hsum.trans ?_⟩
  rw [convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => (e i).2.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [hf, hg]

/-- **Weights of classes.**  If the weights add up to zero over each class of a set, they do so
over all configurations that glue into the set, also after multiplying by a weight of the
classes. -/
theorem finsum_classWeight_mul_eq_zero {T K : Type*} {S : T → Prop} [Finite {t // S t}]
    (glue : T → K) {L : K → Prop} (hS : ∀ t, S t ↔ L (glue t)) (Ω : K → R) (w : T → R)
    (h : ∀ k, L k → Finite {t // glue t = k} → ∑ᶠ t : {t // glue t = k}, w t.1 = 0) :
    ∑ᶠ t : {t // S t}, Ω (glue t.1) * w t.1 = 0 := by
  classical
  have := Fintype.ofFinite {t // S t}
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image fun t : {t // S t} => glue t.1) (g := fun t : {t // S t} => glue t.1)
    fun t ht => Finset.mem_image_of_mem _ ht]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨t₀, -, rfl⟩ := Finset.mem_image.1 hk
  let e : {t : {t // S t} // glue t.1 = glue t₀.1} ≃ {t // glue t = glue t₀.1} :=
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun t => ⟨⟨t.1, (hS _).2 (t.2.symm ▸ (hS _).1 t₀.2)⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hzero := h _ ((hS _).1 t₀.2) (Finite.of_equiv _ e)
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype] at hzero
  rw [Finset.sum_congr rfl fun t (ht : t ∈ Finset.univ.filter _) => show Ω (glue t.1) * w t.1 =
      Ω (glue t₀.1) * w t.1 by rw [(Finset.mem_filter.1 ht).2],
    ← Finset.mul_sum, Finset.sum_subtype (p := fun t : {t // S t} => glue t.1 = glue t₀.1) _
      (fun t => by simp) fun t : {t // S t} => w t.1]
  exact mul_eq_zero_of_right _ hzero

end FloerTheory.SignedRectangles
