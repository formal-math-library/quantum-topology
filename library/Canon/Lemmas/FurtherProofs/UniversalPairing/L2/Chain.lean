/-
Restrictions of cocycles are isotropic for a chain that bounds.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Cocycle
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Isotropy

/-!
# Chains on the boundary groups

Groups `L i` are mapped to a group `X`, and `d i` are two-cycles on them whose sum bounds in `X`.
Then the restrictions to the `L i` of cocycles of `X` with values in functions on a finite quotient
are isotropic for the pairing that the `d i` give, also up to coboundaries on each `L i`.

## Main definitions

* `Canon.ProfiniteBoundary.chain F d a`: the chain of a pairing.

## Main results

* `Canon.ProfiniteBoundary.pairing_chain`: the value of the pairing.
* `Canon.ProfiniteBoundary.sum_linearCombination_eq_zero`: restrictions of cocycles are isotropic.
-/

open Finset

noncomputable section

namespace Canon.ProfiniteBoundary

variable {I : Type*} [Fintype I] {L : I → Type*} [∀ i, Group (L i)]

section Chain

variable {P G : Type*} [Group P] [Group G]

/-- The chain with coefficients in `P` given by finitely supported functions on pairs of elements
of the groups `L i`. -/
def chain (F : ∀ i, Finset (L i)) (d : ∀ i, L i × L i →₀ ℝ) (a : ∀ i, L i → P) :
    (Σ i, F i) × (Σ i, F i) × P →₀ ℝ :=
  ∑ i, ∑ g : F i, ∑ h : F i, Finsupp.single (⟨i, g⟩, ⟨i, h⟩, a i g) (d i (g, h))

theorem pairing_sum {M α : Type*} (f : P →* G) (s : Finset α) (c : α → M × M × P →₀ ℝ)
    (A B : M × G → ℝ) : pairing f (∑ k ∈ s, c k) A B = ∑ k ∈ s, pairing f (c k) A B :=
  (Finsupp.sum_finsetSum_index (by simp) (by intros; ring)).symm

omit [∀ i, Group (L i)] in
/-- The value of the pairing on families of functions on the groups `L i`. -/
theorem pairing_chain (f : P →* G) {F : ∀ i, Finset (L i)} {d : ∀ i, L i × L i →₀ ℝ}
    (a : ∀ i, L i → P) (hF : ∀ i, ∀ g ∈ (d i).support, g.1 ∈ F i ∧ g.2 ∈ F i)
    (Z Z' : ∀ i, L i → G → ℝ) :
    pairing f (chain F d a) (fun m => Z m.1.1 m.1.2 m.2) (fun m => Z' m.1.1 m.1.2 m.2) =
      ∑ i, Finsupp.linearCombination ℝ
        (fun g => ∑' x, Z i g.1 x * Z' i g.2 (x * f (a i g.1))) (d i) := by
  rw [chain, pairing_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_sum, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
    (s := F i ×ˢ F i) (fun g hg => mem_product.2 (hF i g hg)) _ (by simp), sum_product,
    ← sum_coe_sort (F i)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [pairing_sum, ← sum_coe_sort (F i)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [pairing, Finsupp.sum_single_index (by simp), smul_eq_mul]

end Chain

section Isotropy

variable {X G : Type*} [Group X] [Group G] [Fintype G] {f : X →* G} {a : ∀ i, L i →* X}
  {d : ∀ i, L i × L i →₀ ℝ}

/-- The pairing of cocycles with values in functions is a two-cocycle. -/
theorem sum_mul_isCocycle {w w' : X → G → ℝ} (hw : IsCocycle f w) (hw' : IsCocycle f w')
    (x y z : X) : (∑ u, w y u * w' z (u * f y)) + ∑ u, w x u * w' (y * z) (u * f x) =
      (∑ u, w (x * y) u * w' z (u * f (x * y))) + ∑ u, w x u * w' y (u * f x) := by
  have h : ∑ u, w y u * w' z (u * f y) = ∑ u, w y (u * f x) * w' z (u * f x * f y) :=
    (Equiv.sum_comp (Equiv.mulRight (f x)) fun u => w y u * w' z (u * f y)).symm
  rw [h, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [hw x y u, hw' y z, map_mul, mul_assoc]
  ring

/-- **Restrictions of cocycles are isotropic** for two-cycles whose sum bounds. -/
theorem sum_linearCombination_eq_zero
    (hd : ∀ i (h : L i → ℝ),
      Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) (d i) = 0)
    (hb : ∀ b : X → X → ℝ, (∀ x y z, b y z + b x (y * z) = b (x * y) z + b x y) →
      ∑ i, Finsupp.linearCombination ℝ (fun g => b (a i g.1) (a i g.2)) (d i) = 0)
    {w w' : X → G → ℝ} (hw : IsCocycle f w) (hw' : IsCocycle f w') {t t' : I → G → ℝ}
    {Z Z' : ∀ i, L i → G → ℝ} (hZ : ∀ i g x, Z i g x = w (a i g) x + t i (x * f (a i g)) - t i x)
    (hZ' : ∀ i g x, Z' i g x = w' (a i g) x + t' i (x * f (a i g)) - t' i x) :
    ∑ i, Finsupp.linearCombination ℝ (fun g => ∑ x, Z i g.1 x * Z' i g.2 (x * f (a i g.1)))
      (d i) = 0 := by
  rw [← hb _ (sum_mul_isCocycle hw hw')]
  refine sum_congr rfl fun i _ => ?_
  -- the difference is a coboundary
  set β : L i → ℝ := fun g => (∑ x, t i x * Z' i g x) - ∑ x, w (a i g) x * t' i (x * f (a i g))
  have h : (fun g : L i × L i => ∑ x, Z i g.1 x * Z' i g.2 (x * f (a i g.1))) =
      (fun g => ∑ x, w (a i g.1) x * w' (a i g.2) (x * f (a i g.1))) +
        fun g => β g.1 + β g.2 - β (g.1 * g.2) := by
    ext ⟨g, h⟩
    have e1 : ∑ x, t i x * Z' i h x = ∑ x, t i (x * f (a i g)) * Z' i h (x * f (a i g)) :=
      (Equiv.sum_comp (Equiv.mulRight (f (a i g))) fun x => t i x * Z' i h x).symm
    have e2 : ∑ x, w (a i h) x * t' i (x * f (a i h)) =
        ∑ x, w (a i h) (x * f (a i g)) * t' i (x * f (a i g) * f (a i h)) :=
      (Equiv.sum_comp (Equiv.mulRight (f (a i g))) fun x =>
        w (a i h) x * t' i (x * f (a i h))).symm
    simp only [β, Pi.add_apply, e1, e2]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hZ, hZ', hZ' i (g * h), hZ' i g, map_mul, hw, hw', map_mul, mul_assoc]
    ring
  have hadd (u v : L i × L i → ℝ) : Finsupp.linearCombination ℝ (u + v) (d i) =
      Finsupp.linearCombination ℝ u (d i) + Finsupp.linearCombination ℝ v (d i) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← sum_add_distrib, Pi.add_apply,
      smul_add]
  rw [h, hadd, hd i β, add_zero]

end Isotropy

end Canon.ProfiniteBoundary
