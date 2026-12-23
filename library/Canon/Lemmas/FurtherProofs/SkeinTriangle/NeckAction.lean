/-
Maps made inside a neck whose products are known.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckMaps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NullHomotopic

/-!
# Products of maps made inside a neck

A differential group has endomorphisms `m θ`, one for each class `θ` on a neck.  If their products
are combinations of them, up to homotopy and sign, then so are the products of any two combinations.

## Main definitions

* `FurtherProofs.SkeinTriangle.IsNeckAction u p d m`: the products have the coefficients `p`, and
  the identity has the coefficients `u`.
* `FurtherProofs.SkeinTriangle.neckWord u p x`: the coefficients of the products of combinations.

## Main result

* `FurtherProofs.SkeinTriangle.IsNeckAction.isNeckMap`
-/

open Finset

namespace FurtherProofs.SkeinTriangle

variable {Θ : Type*} [Fintype Θ]

/-- Up to homotopy and sign, the endomorphisms `m` of a differential group are closed under
products, which have the coefficients `p`, and the combination with the coefficients `u` is the
identity. -/
structure IsNeckAction (u : Θ → ℤ) (p : Θ → Θ → Θ → ℤ) {A : Type*} [AddCommGroup A]
    (d : AddMonoid.End A) (m : Θ → AddMonoid.End A) : Prop where
  mul_self : d * d = 0
  commute (θ : Θ) : Commute d (m θ)
  exists_one : ∃ (s : ℤˣ) (h : AddMonoid.End A), ∑ θ, u θ • m θ - s • 1 = d * h + h * d
  exists_mul : ∃ s : ℤˣ, ∀ θ θ', ∃ h : AddMonoid.End A,
    ∑ η, p θ θ' η • m η - s • (m θ * m θ') = d * h + h * d

/-- The endomorphisms may be changed by homotopies and by one sign. -/
theorem IsNeckAction.of_sub_mem {u : Θ → ℤ} {p : Θ → Θ → Θ → ℤ} {A : Type*} [AddCommGroup A]
    {d : AddMonoid.End A} {m m' : Θ → AddMonoid.End A} (h : IsNeckAction u p d m) {s : ℤˣ}
    (hm : ∀ θ, m' θ - s • m θ ∈ nullHomotopic d) : IsNeckAction u p d m' := by
  have h1 (θ : Θ) := mul_eq_of_sub_mem_nullHomotopic h.mul_self (hm θ) (h.commute θ)
  have h2 (q : Θ → ℤ) : ∑ η, q η • m η - (1 : ℤˣ) • ∑ η, q η • m η ∈ nullHomotopic d := by
    rw [one_smul, sub_self]
    exact zero_mem _
  refine ⟨h.mul_self, h1, ?_, ?_⟩
  · obtain ⟨t, l, hl⟩ := h.exists_one
    obtain ⟨k, hk⟩ := sum_sub_mem_nullHomotopic (fun θ => sub_smul_mem_nullHomotopic (hm θ)) (h2 u)
      (sub_smul_mem_nullHomotopic ⟨l, hl.symm⟩) (x := 1) (e₄ := 1) (by simp)
    exact ⟨_, k, hk.symm⟩
  · obtain ⟨t, ht⟩ := h.exists_mul
    refine ⟨s * 1 * t * (s * s), fun θ θ' => ?_⟩
    obtain ⟨l, hl⟩ := ht θ θ'
    obtain ⟨k, hk⟩ := sum_sub_mem_nullHomotopic (fun θ => sub_smul_mem_nullHomotopic (hm θ))
      (h2 (p θ θ')) (sub_smul_mem_nullHomotopic ⟨l, hl.symm⟩) (sub_smul_mem_nullHomotopic
        (mul_sub_mem_nullHomotopic (hm θ) (hm θ') (h1 θ) (h.commute θ')))
    exact ⟨k, hk.symm⟩

/-- The coefficients of the products of at most two of the combinations `x i`. -/
def neckWord (u : Θ → ℤ) (p : Θ → Θ → Θ → ℤ) (x : Bool → Θ → ℤ) : List Bool → Θ → ℤ
  | [] => u
  | [i] => x i
  | [i, j] => ∑ θ, ∑ θ', (x i θ * x j θ') • p θ θ'
  | _ => 0

/-- The product of two combinations, up to homotopy. -/
private theorem sum_smul_sub_smul {S : Type*} [Ring S] {d : S} {m : Θ → S} {p : Θ → Θ → Θ → ℤ}
    {s : ℤˣ} {k : Θ → Θ → S}
    (hk : ∀ θ θ', ∑ η, p θ θ' η • m η - s • (m θ * m θ') = d * k θ θ' + k θ θ' * d)
    (x y : Θ → ℤ) : ∑ η, (∑ θ, ∑ θ', (x θ * y θ') • p θ θ') η • m η -
      s • ((∑ θ, x θ • m θ) * ∑ θ, y θ • m θ) = d * (∑ θ, ∑ θ', (x θ * y θ') • k θ θ') +
        (∑ θ, ∑ θ', (x θ * y θ') • k θ θ') * d := by
  have h1 : ∑ η, (∑ θ, ∑ θ', (x θ * y θ') • p θ θ') η • m η =
      ∑ θ, ∑ θ', (x θ * y θ') • ∑ η, p θ θ' η • m η := by
    simp only [Finset.sum_apply, Pi.smul_apply, sum_smul, smul_sum, smul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun θ _ => sum_comm
  have h2 : s • ((∑ θ, x θ • m θ) * ∑ θ, y θ • m θ) =
      ∑ θ, ∑ θ', (x θ * y θ') • s • (m θ * m θ') := by
    rw [sum_mul_sum, smul_sum]
    refine sum_congr rfl fun θ _ => smul_sum.trans (sum_congr rfl fun θ' _ => ?_)
    rw [smul_mul_smul_comm, smul_comm]
  rw [h1, h2, ← sum_sub_distrib]
  simp only [← sum_sub_distrib, ← smul_sub, hk, smul_add, sum_add_distrib, mul_sum, sum_mul,
    mul_smul_comm, smul_mul_assoc]

/-- **All combinations are made inside the neck.** -/
theorem IsNeckAction.isNeckMap {u : Θ → ℤ} {p : Θ → Θ → Θ → ℤ} {A : Type*} [AddCommGroup A]
    {d : AddMonoid.End A} {m : Θ → AddMonoid.End A} (h : IsNeckAction u p d m) (x : Bool → Θ → ℤ) :
    IsNeckMap (neckWord u p x) d m fun i => ∑ θ, x i θ • m θ where
  mul_self := h.mul_self
  commute := h.commute
  commute_letter i := Commute.sum_right _ _ _ fun θ _ => (h.commute θ).smul_right (x i θ)
  exists_sub_eq w hw := by
    rcases w with _ | ⟨i, _ | ⟨j, _ | _⟩⟩
    · exact h.exists_one
    · exact ⟨1, 0, by simp [neckWord]⟩
    · obtain ⟨s, hs⟩ := h.exists_mul
      choose k hk using hs
      refine ⟨s, _, Eq.trans ?_ (sum_smul_sub_smul hk (x i) (x j))⟩
      rw [List.map_cons, List.map_singleton, List.prod_pair]
      rfl
    · simp at hw

end FurtherProofs.SkeinTriangle
