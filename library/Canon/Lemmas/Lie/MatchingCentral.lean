import Canon.Lemmas.Lie.MatchingStateSum
import Mathlib.Tactic.NoncommRing

/-!
# Invariance of the state sum over a matching

For a basis `b` of a space with a nondegenerate bilinear form `B` and the dual basis, the tensor
`∑ i, b i ⊗ bⁱ` is killed by every endomorphism `δ` that is skew for `B`. Hence the state sum of
a multilinear map over a perfect matching of its slots, for `b` and its dual basis, is killed by
the derivation that `δ` induces (`MultilinearMap.sum_filter_matching_update_dualBasis`). With
unmatched slots the derivation in the matched slots alone kills the state sum
(`MultilinearMap.sum_filter_partialMatching_update_dualBasis`).

For ordered products in an algebra this says that Kontsevich's state sum commutes with every
element `a` whose commutator with the images of the vectors is given by a skew endomorphism
(`LinearMap.BilinForm.mul_sum_filter_prod_ofFn_dualBasis_comm`); for an invariant form on a Lie
algebra, the weight of a chord diagram commutes with the Lie algebra.
-/

open Finset

namespace MultilinearMap

variable {K L M P ι : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M]
  [Module K M] [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]

/-- The state sum of a multilinear map over a partial matching `σ` of its slots (an involution;
its fixed points are the unmatched slots): a basis `b` at the matched slots chosen by `first`,
the dual basis at the other matched slots, and vectors `y q i` depending on the colour at the
unmatched slots `q`. It is killed by the derivation, in the matched slots, of endomorphisms `δ f`
that are skew for the form and depend on the colouring `f` through the unmatched slots only: the
sum over the colourings and over the matched slots of the values with `δ f` applied in one slot
vanishes. -/
theorem sum_filter_partialMatching_update_dualBasis (m : MultilinearMap K (fun _ : P => L) M)
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (b : Module.Basis ι K L)
    (σ : P → P) (hσ : Function.Involutive σ) (first : P → Prop) [DecidablePred first]
    (hfirst : ∀ p, σ p ≠ p → (first (σ p) ↔ ¬ first p)) (y : P → ι → L)
    (δ : (P → ι) → L →ₗ[K] L) (hδ : ∀ f u v, B (δ f u) v = -B u (δ f v))
    (hδσ : ∀ f g : P → ι, (∀ p, σ p = p → f p = g p) → δ f = δ g) :
    ∑ f ∈ univ.filter (fun f : P → ι => ∀ p, f (σ p) = f p),
      ∑ p ∈ univ.filter (fun p => σ p ≠ p),
        m (Function.update (fun q => if σ q = q then y q (f q) else
            if first q then b (f q) else B.dualBasis hB b (f q)) p
          (δ f (if first p then b (f p) else B.dualBasis hB b (f p)))) = 0 := by
  classical
  set C := univ.filter (fun f : P → ι => ∀ p, f (σ p) = f p) with hC
  set w : (P → ι) → P → L := fun f q => if σ q = q then y q (f q) else
    if first q then b (f q) else B.dualBasis hB b (f q) with hw
  set v : (P → ι) → P → L := fun f q => if first q then b (f q) else B.dualBasis hB b (f q)
    with hv
  have hmemC : ∀ f, f ∈ C ↔ ∀ p, f (σ p) = f p := fun f => by
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
  change ∑ f ∈ C, ∑ p ∈ univ.filter (fun p => σ p ≠ p),
    m (Function.update (w f) p (δ f (v f p))) = 0
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not (univ.filter fun p => σ p ≠ p) first]
  -- the second slots, indexed by the first ones
  have hsecond : ∑ p ∈ (univ.filter fun p => σ p ≠ p).filter (fun p => ¬ first p),
      ∑ f ∈ C, m (Function.update (w f) p (δ f (v f p))) =
      ∑ p ∈ (univ.filter fun p => σ p ≠ p).filter first,
        ∑ f ∈ C, m (Function.update (w f) (σ p) (δ f (v f (σ p)))) := by
    refine Finset.sum_nbij' σ σ ?_ ?_ (fun p _ => hσ p) (fun p _ => hσ p) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨fun h => hp.1 (by rw [hσ p] at h; exact h.symm), (hfirst p hp.1).mpr hp.2⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨fun h => hp.1 (by rw [hσ p] at h; exact h.symm), fun h' => (hfirst p hp.1).mp h' hp.2⟩
    · intro p _
      rw [hσ p]
  rw [hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hne : σ p ≠ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  replace hp : first p := (Finset.mem_filter.mp hp).2
  have hσp : ¬ first (σ p) := fun h => (hfirst p hne).mp h hp
  have hneσ : σ (σ p) ≠ σ p := by rw [hσ p]; exact Ne.symm hne
  -- the two terms of the pair of `p`, expanded in the basis and in the dual basis
  have h1 : ∀ f, m (Function.update (w f) p (δ f (v f p))) =
      ∑ j, B (B.dualBasis hB b j) (δ f (b (f p))) • m (Function.update (w f) p (b j)) := by
    intro f
    have hvp : v f p = b (f p) := if_pos hp
    rw [hvp]
    conv_lhs => rw [← b.sum_repr (δ f (b (f p)))]
    rw [m.map_update_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [m.map_update_smul, LinearMap.BilinForm.repr_eq_apply_dualBasis B hB b]
  have h2 : ∀ f, m (Function.update (w f) (σ p) (δ f (v f (σ p)))) =
      ∑ j, B (δ f (B.dualBasis hB b (f (σ p)))) (b j) •
        m (Function.update (w f) (σ p) (B.dualBasis hB b j)) := by
    intro f
    have hvp : v f (σ p) = B.dualBasis hB b (f (σ p)) := if_neg hσp
    rw [hvp]
    conv_lhs => rw [← (B.dualBasis hB b).sum_repr (δ f (B.dualBasis hB b (f (σ p))))]
    rw [m.map_update_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [m.map_update_smul, LinearMap.BilinForm.dualBasis_repr_apply]
  simp_rw [h1, h2]
  -- recolouring the pair of `p`
  set rc : (P → ι) → ι → P → ι := fun f j => Function.update (Function.update f p j) (σ p) j
    with hrc
  have hrcp : ∀ f j, rc f j p = j := fun f j => by
    simp only [hrc]
    rw [Function.update_of_ne (Ne.symm hne), Function.update_self]
  have hrcσp : ∀ f j, rc f j (σ p) = j := fun f j => by
    simp only [hrc]
    rw [Function.update_self]
  have hrcq : ∀ f j q, q ≠ p → q ≠ σ p → rc f j q = f q := fun f j q hq hq' => by
    simp only [hrc]
    rw [Function.update_of_ne hq', Function.update_of_ne hq]
  have hrcC : ∀ f ∈ C, ∀ j, rc f j ∈ C := by
    intro f hf j
    rw [hmemC] at hf ⊢
    intro q
    by_cases hq : q = p
    · rw [hq, hrcp, hrcσp]
    · by_cases hq' : q = σ p
      · rw [hq', hσ p, hrcp, hrcσp]
      · rw [hrcq f j q hq hq', hrcq f j (σ q) (fun h => hq' (by rw [← h, hσ q]))
          (fun h => hq (hσ.injective h)), hf q]
  have hrc_rc : ∀ f ∈ C, ∀ j, rc (rc f j) (f p) = f := by
    intro f hf j
    rw [hmemC] at hf
    funext q
    by_cases hq : q = p
    · rw [hq, hrcp]
    · by_cases hq' : q = σ p
      · rw [hq', hrcσp, hf p]
      · rw [hrcq _ _ q hq hq', hrcq f j q hq hq']
  have hδrc : ∀ f j, δ (rc f j) = δ f := fun f j =>
    hδσ _ _ fun q hq => hrcq f j q (fun h => hne (by rw [← h]; exact hq))
      (fun h => hneσ (by rw [← h]; exact hq))
  have hwrc : ∀ f ∈ C, ∀ j, Function.update (w f) (σ p) (B.dualBasis hB b j) =
      Function.update (w (rc f j)) p (b (f p)) := by
    intro f hf j
    funext q
    by_cases hq : q = p
    · rw [hq, Function.update_self, Function.update_of_ne (Ne.symm hne)]
      simp only [hw]
      rw [if_neg hne, if_pos hp]
    · by_cases hq' : q = σ p
      · rw [hq', Function.update_self, Function.update_of_ne hne]
        simp only [hw]
        rw [if_neg hneσ, if_neg hσp, hrcσp]
      · rw [Function.update_of_ne hq', Function.update_of_ne hq]
        simp only [hw]
        rw [hrcq f j q hq hq']
  have h3 : ∑ f ∈ C, ∑ j, B (δ f (B.dualBasis hB b (f (σ p)))) (b j) •
        m (Function.update (w f) (σ p) (B.dualBasis hB b j)) =
      ∑ f ∈ C, ∑ j, B (δ f (B.dualBasis hB b j)) (b (f p)) •
        m (Function.update (w f) p (b j)) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_nbij' (fun x => (rc x.1 x.2, x.1 p)) (fun x => (rc x.1 x.2, x.1 p))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product] at hx ⊢
      exact ⟨hrcC x.1 hx.1 x.2, Finset.mem_univ _⟩
    · intro x hx
      rw [Finset.mem_product] at hx ⊢
      exact ⟨hrcC x.1 hx.1 x.2, Finset.mem_univ _⟩
    · intro x hx
      rw [Finset.mem_product] at hx
      exact Prod.ext (hrc_rc x.1 hx.1 x.2) (hrcp x.1 x.2)
    · intro x hx
      rw [Finset.mem_product] at hx
      exact Prod.ext (hrc_rc x.1 hx.1 x.2) (hrcp x.1 x.2)
    · intro x hx
      rw [Finset.mem_product] at hx
      have hf := (hmemC x.1).mp hx.1
      simp only
      rw [hrcp, hwrc x.1 hx.1 x.2, hf p, hδrc]
  rw [h3, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_smul, hδ f (B.dualBasis hB b j) (b (f p)), add_neg_cancel, zero_smul]

/-- The state sum of a multilinear map over a perfect matching `σ` of its slots, for a basis `b`
at the slots chosen by `first` and the dual basis at the other ones, is killed by the derivation
of an endomorphism `δ` that is skew for the form: the sum over the colourings and over the slots
of the values with `δ` applied in one slot vanishes. -/
theorem sum_filter_matching_update_dualBasis (m : MultilinearMap K (fun _ : P => L) M)
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (b : Module.Basis ι K L)
    (δ : L →ₗ[K] L) (hδ : ∀ u v, B (δ u) v = -B u (δ v))
    (σ : P → P) (hσ : Function.Involutive σ) (first : P → Prop) [DecidablePred first]
    (hfirst : ∀ p, first (σ p) ↔ ¬ first p) :
    ∑ f ∈ univ.filter (fun f : P → ι => ∀ p, f (σ p) = f p),
      ∑ p, m (Function.update (fun q => if first q then b (f q) else B.dualBasis hB b (f q)) p
        (δ (if first p then b (f p) else B.dualBasis hB b (f p)))) = 0 := by
  have hne : ∀ p, σ p ≠ p := fun p h => by
    have h' := hfirst p
    rw [h] at h'
    exact (iff_not_self h').elim
  have h := sum_filter_partialMatching_update_dualBasis m B hB b σ hσ first
    (fun p _ => hfirst p) (fun _ _ => 0) (fun _ => δ) (fun _ => hδ) (fun _ _ _ => rfl)
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.filter_true_of_mem fun p _ => hne p]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  funext q
  rw [if_neg (hne q)]

end MultilinearMap

/-- The commutator of an element `a` of a ring with an ordered product, when the commutators of
`a` with the factors `φ y` are the `φ (δ y)`: the sum of the products with `δ` applied to one
factor. -/
theorem List.mul_prod_ofFn_sub_prod_ofFn_mul {A L : Type*} [Ring A] (φ : L → A)
    (δ : L → L) (a : A) (ha : ∀ y, a * φ y - φ y * a = φ (δ y)) {N : ℕ} (w : Fin N → L) :
    a * (List.ofFn fun p => φ (w p)).prod - (List.ofFn fun p => φ (w p)).prod * a =
      ∑ p, (List.ofFn fun q => φ (Function.update w p (δ (w p)) q)).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons,
      Function.update_self]
    have h0 : (List.ofFn fun i : Fin N => φ (Function.update w 0 (δ (w 0)) i.succ)).prod =
        (List.ofFn fun i : Fin N => φ (w i.succ)).prod := by
      have h : (fun i : Fin N => φ (Function.update w 0 (δ (w 0)) i.succ)) =
          fun i : Fin N => φ (w i.succ) :=
        funext fun i => by rw [Function.update_of_ne (Fin.succ_ne_zero i)]
      rw [h]
    have hs : ∀ p : Fin N,
        (List.ofFn fun q => φ (Function.update w p.succ (δ (w p.succ)) q)).prod =
          φ (w 0) * (List.ofFn fun q =>
            φ (Function.update (fun i : Fin N => w i.succ) p (δ (w p.succ)) q)).prod := by
      intro p
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero p).symm]
      have h : (fun i : Fin N => φ (Function.update w p.succ (δ (w p.succ)) i.succ)) =
          fun i : Fin N => φ (Function.update (fun i : Fin N => w i.succ) p (δ (w p.succ)) i) :=
        funext fun i => by
          by_cases hi : i = p
          · rw [hi, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hi,
              Function.update_of_ne fun h => hi (Fin.succ_injective _ h)]
      rw [h]
    rw [h0, Finset.sum_congr rfl fun p _ => hs p, ← Finset.mul_sum,
      ← ih (fun i : Fin N => w i.succ), ← ha (w 0)]
    noncomm_ring

namespace LinearMap.BilinForm

variable {K L A ι : Type*} [Field K] [AddCommGroup L] [Module K L] [Ring A] [Algebra K A]
  [Fintype ι] [DecidableEq ι]

/-- Kontsevich's state sum over a matching of `Fin N`, for a basis and its dual basis, commutes
with every element `a` of the algebra whose commutators with the `φ y` are the `φ (δ y)` for an
endomorphism `δ` that is skew for the form. -/
theorem mul_sum_filter_prod_ofFn_dualBasis_comm (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (b : Module.Basis ι K L) (φ : L →ₗ[K] A) (δ : L →ₗ[K] L)
    (hδ : ∀ u v, B (δ u) v = -B u (δ v)) (a : A) (ha : ∀ y, a * φ y - φ y * a = φ (δ y))
    {N : ℕ} (pair : ℕ → ℕ) (hpp : ∀ i, pair (pair i) = i) (hlt : ∀ i < N, pair i < N)
    (hne : ∀ i < N, pair i ≠ i) :
    a * ∑ f ∈ univ.filter (fun f : Fin N → ι => ∀ p q : Fin N, (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin N =>
          φ (if (p : ℕ) < pair p then b (f p) else B.dualBasis hB b (f p))).prod =
      (∑ f ∈ univ.filter (fun f : Fin N → ι => ∀ p q : Fin N, (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin N =>
          φ (if (p : ℕ) < pair p then b (f p) else B.dualBasis hB b (f p))).prod) * a := by
  classical
  set σ : Fin N → Fin N := fun p => ⟨pair p, hlt p p.2⟩ with hσdef
  have hσ : Function.Involutive σ := fun p => Fin.ext (hpp p)
  have hfirst : ∀ p : Fin N, ((σ p : Fin N) : ℕ) < pair (σ p) ↔ ¬ (p : ℕ) < pair p := by
    intro p
    have := hne p p.2
    simp only [hσdef, hpp]
    omega
  set m : MultilinearMap K (fun _ : Fin N => L) A :=
    (MultilinearMap.mkPiAlgebraFin K N A).compLinearMap (fun _ => φ) with hm
  have hmv : ∀ v : Fin N → L, (List.ofFn fun p => φ (v p)).prod = m v := fun v => by
    simp [hm]
  have h := MultilinearMap.sum_filter_matching_update_dualBasis m B hB b δ hδ σ hσ
    (fun p : Fin N => (p : ℕ) < pair p) hfirst
  rw [← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun f _ => List.mul_prod_ofFn_sub_prod_ofFn_mul (fun y => φ y)
    (fun y => δ y) a ha (fun p : Fin N =>
      if (p : ℕ) < pair p then b (f p) else B.dualBasis hB b (f p))]
  simp_rw [hmv]
  rw [← h]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h p => h p (σ p) rfl, fun h p q hq => ?_⟩
  rw [← h p]
  exact congrArg f (Fin.ext hq)

end LinearMap.BilinForm
