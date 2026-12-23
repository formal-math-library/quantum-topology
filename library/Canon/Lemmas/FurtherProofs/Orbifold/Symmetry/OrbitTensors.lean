/-
Tensor products of matrices of orbits which are homotopic to the unit matrix.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitDifferential
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitProducts

/-!
# Tensor products of matrices of orbits

A disjoint union of two bordisms from slices to themselves has the products of the numbers of
solutions on its parts.  If these are the unit matrix up to a boundary, so is their product.

## Main result

* `FurtherProofs.Orbifold.OrbitEntries.mul_sub_mem_range_boundary`
-/

open Function

noncomputable section

namespace FurtherProofs.Orbifold

section Sums

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : ι ⊕ κ → Type*}
  [∀ i, Fintype (A i)] {D : ∀ i, Matrix (A i) (A i) ℤ} {d : ∀ i, A i → ZMod 2} {r : ι ⊕ κ → ℕ}

private theorem degreeSign_add (p q : ZMod 2) :
    degreeSign (p + q) = degreeSign p * degreeSign q := by
  revert p q
  decide

/-- The differential of a product, if the factors `κ` come last. -/
private theorem signedSum_mul (hr : ∀ i k, r (.inl i) < r (.inr k)) (f : (∀ i, A (.inl i)) → ℤ)
    (g : (∀ k, A (.inr k)) → ℤ) (x : ∀ i, A i) :
    signedSum D (fun x => f (fun i => x (.inl i)) * g fun k => x (.inr k)) x r d =
      degreeSign (∑ k, d (.inr k) (x (.inr k))) * (signedSum (fun i => D (.inl i)) f
          (fun i => x (.inl i)) (fun i => r (.inl i)) (fun i => d (.inl i)) *
            g fun k => x (.inr k)) +
        f (fun i => x (.inl i)) * signedSum (fun k => D (.inr k)) g
          (fun k => x (.inr k)) (fun k => r (.inr k)) fun k => d (.inr k) := by
  have h0 : degreeSign 0 = 1 := rfl
  have h1 (i : ι) (s : A (.inl i)) : (fun j => update x (.inl i) s (.inl j)) =
      update (fun j => x (.inl j)) i s := update_comp_eq_of_injective' x Sum.inl_injective i s
  have h2 (i : ι) (s : A (.inl i)) : (fun j => update x (.inl i) s (.inr j)) =
      fun j => x (.inr j) := update_comp_eq_of_forall_ne' x (i := .inl i) s fun _ => Sum.inr_ne_inl
  have h3 (k : κ) (s : A (.inr k)) : (fun j => update x (.inr k) s (.inr j)) =
      update (fun j => x (.inr j)) k s := update_comp_eq_of_injective' x Sum.inr_injective k s
  have h4 (k : κ) (s : A (.inr k)) : (fun j => update x (.inr k) s (.inl j)) =
      fun j => x (.inl j) := update_comp_eq_of_forall_ne' x (i := .inr k) s fun _ => Sum.inl_ne_inr
  simp only [signedSum, Fintype.sum_sum_type, h1, h2, h3, h4, Finset.sum_filter, hr,
    (hr _ _).not_gt, if_true, if_false, Finset.sum_const_zero, degreeSign_add, h0, one_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

end Sums

/-- The differential of a product with a function of the degree. -/
private theorem signedSum_degree_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {D : ∀ i, Matrix (A i) (A i) ℤ} {d : ∀ i, A i → ZMod 2}
    (hD : ∀ i s t, D i s t ≠ 0 → d i t = d i s + 1) (φ : ZMod 2 → ℤ) (f : (∀ i, A i) → ℤ)
    (x : ∀ i, A i) (r : ι → ℕ) :
    signedSum D (fun x => φ (∑ i, d i (x i)) * f x) x r d =
      φ (∑ i, d i (x i) + 1) * signedSum D f x r d := by
  simp only [signedSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : D i (x i) s = 0
  · simp [h]
  · have h1 : ∑ j, d j (update x i s j) = ∑ j, d j (x j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => d j (x j)) (Finset.mem_univ i), update_self, hD i _ _ h,
        Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
      ring
    rw [h1]
    ring

namespace OrbitEntries

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {N : ι ⊕ κ → FloerSlice} {S : ∀ i, (N i).Symmetry} {r : ι ⊕ κ → ℕ}

private theorem signedSum_mul_degree (hr : ∀ i k, r (.inl i) < r (.inr k))
    (D : ∀ i, Matrix (S i).Orbit (S i).Orbit ℤ)
    (hD : ∀ i s t, D i s t ≠ 0 → (S i).degree t = (S i).degree s + 1)
    (f : (∀ i, (S (.inl i)).Orbit) → ℤ) (φ : ZMod 2 → ℤ) (g : (∀ k, (S (.inr k)).Orbit) → ℤ)
    (x : ∀ i, (S i).Orbit) :
    signedSum D (fun x => f (fun i => x (.inl i)) *
        (φ (∑ k, (S (.inr k)).degree (x (.inr k))) * g fun k => x (.inr k))) x r
          (fun i => (S i).degree) =
      degreeSign (∑ k, (S (.inr k)).degree (x (.inr k))) * (signedSum (fun i => D (.inl i)) f
          (fun i => x (.inl i)) (fun i => r (.inl i)) (fun i => (S (.inl i)).degree) *
            (φ (∑ k, (S (.inr k)).degree (x (.inr k))) * g fun k => x (.inr k))) +
        f (fun i => x (.inl i)) * (φ (∑ k, (S (.inr k)).degree (x (.inr k)) + 1) *
          signedSum (fun k => D (.inr k)) g (fun k => x (.inr k)) (fun k => r (.inr k))
            fun k => (S (.inr k)).degree) := by
  refine (signedSum_mul (d := fun i => (S i).degree) hr f
    (fun x => φ (∑ k, (S (.inr k)).degree (x k)) * g x) x).trans ?_
  rw [signedSum_degree_mul fun k => hD (.inr k)]

/-- The boundary of a product, if the factors `κ` come last. -/
private theorem boundary_mul (hr : ∀ i k, r (.inl i) < r (.inr k))
    (f : OrbitEntries (fun i => S (.inl i)) fun i => S (.inl i)) (φ : ZMod 2 → ZMod 2 → ℤ)
    (g : OrbitEntries (fun k => S (.inr k)) fun k => S (.inr k)) (s t : ∀ i, (S i).Orbit) :
    let a := ∑ k, (S (.inr k)).degree (s (.inr k))
    let b := ∑ k, (S (.inr k)).degree (t (.inr k))
    boundary r r (fun s t => f (fun i => s (.inl i)) (fun i => t (.inl i)) *
        (φ (∑ k, (S (.inr k)).degree (s (.inr k))) (∑ k, (S (.inr k)).degree (t (.inr k))) *
          g (fun k => s (.inr k)) fun k => t (.inr k))) s t =
      (degreeSign a * f.differentialRight (fun i => r (.inl i)) (fun i => s (.inl i))
          (fun i => t (.inl i)) + degreeSign b * f.differentialLeft (fun i => r (.inl i))
            (fun i => s (.inl i)) fun i => t (.inl i)) *
          (φ a b * g (fun k => s (.inr k)) fun k => t (.inr k)) +
        f (fun i => s (.inl i)) (fun i => t (.inl i)) *
          (φ (a + 1) b * g.differentialRight (fun k => r (.inr k)) (fun k => s (.inr k))
            (fun k => t (.inr k)) + φ a (b + 1) * g.differentialLeft (fun k => r (.inr k))
              (fun k => s (.inr k)) fun k => t (.inr k)) := by
  intro a b
  have h1 := signedSum_mul_degree hr (fun i => (S i).differential)
    (fun i _ _ => (S i).degree_of_differential_ne_zero)
    (fun s => f s fun i => t (.inl i)) (φ · b) (fun s => g s fun k => t (.inr k)) s
  have h2 := signedSum_mul_degree hr (fun i => (S i).differential.transpose)
    (fun i s t h => by
      rw [(S i).degree_of_differential_ne_zero h, add_assoc, CharTwo.add_self_eq_zero, add_zero])
    (f fun i => s (.inl i)) (φ a) (g fun k => s (.inr k)) t
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  simp only [differentialRight, differentialLeft]
  ring

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem sum_eq {p q : ZMod 2} {a b c c' d x x' y y' z δ δ' : ℤ} (h : a + b = c - δ)
    (h' : x' + y' = c' - δ') (hc : c' ≠ 0 → p = q) (hδ : δ' ≠ 0 → p = q) :
    (degreeSign p * a + degreeSign q * b) * (degreeSign p * c') +
        d * (degreeSign (p + 1) * x + degreeSign p * x) +
      ((degreeSign p * y + degreeSign q * y) * ((p + q).val * z) +
        δ * ((p + 1 + q).val * x' + (p + (q + 1)).val * y')) = c * c' - δ * δ' := by
  have h1 (p : ZMod 2) : degreeSign p * degreeSign p = 1 ∧ degreeSign (p + 1) = -degreeSign p ∧
      p + p = 0 := by
    revert p
    decide
  obtain ⟨h2, h3, h4⟩ := h1 p
  have h5 (p q : ZMod 2) : p ≠ q → degreeSign q = -degreeSign p ∧ p + q = 1 := by
    revert p q
    decide
  rw [← add_assoc p q 1, add_right_comm p 1, h3]
  by_cases hpq : p = q
  · subst hpq
    rw [h4, zero_add, ZMod.val_zero, ZMod.val_one]
    linear_combination (a + b) * c' * h2 + c' * h + δ * h'
  · obtain ⟨h6, h7⟩ := h5 p q hpq
    rw [h6, h7, not_not.1 (mt hc hpq), not_not.1 (mt hδ hpq), show (1 + 1 : ZMod 2) = 0 from rfl,
      ZMod.val_zero, ZMod.val_one]
    ring

private theorem mul_sub_mem_range_boundary_aux (hr : ∀ i k, r (.inl i) < r (.inr k))
    {c : OrbitEntries (fun i => S (.inl i)) fun i => S (.inl i)}
    {c' : OrbitEntries (fun k => S (.inr k)) fun k => S (.inr k)}
    (hc : (c - fun s t => if s = t then 1 else 0) ∈
      (boundary (fun i => r (.inl i)) fun i => r (.inl i)).range)
    (hc' : (c' - fun s t => if s = t then 1 else 0) ∈
      (boundary (fun k => r (.inr k)) fun k => r (.inr k)).range)
    (h1 : c'.differentialRight (fun k => r (.inr k)) = c'.differentialLeft fun k => r (.inr k))
    (h2 : ∀ s t, c' s t ≠ 0 →
      ∑ k, (S (.inr k)).degree (s k) = ∑ k, (S (.inr k)).degree (t k)) :
    ((fun s t => c (fun i => s (.inl i)) (fun i => t (.inl i)) *
        c' (fun k => s (.inr k)) fun k => t (.inr k) : OrbitEntries S S) -
          fun s t => if s = t then 1 else 0) ∈ (boundary r r).range := by
  obtain ⟨h, hc⟩ := hc
  obtain ⟨h', hc'⟩ := hc'
  refine ⟨(fun s t => h (fun i => s (.inl i)) (fun i => t (.inl i)) *
      (degreeSign (∑ k, (S (.inr k)).degree (s (.inr k))) *
        c' (fun k => s (.inr k)) fun k => t (.inr k))) +
    fun s t => (if (fun i => s (.inl i)) = fun i => t (.inl i) then 1 else 0) *
      ((∑ k, (S (.inr k)).degree (s (.inr k)) + ∑ k, (S (.inr k)).degree (t (.inr k))).val *
        h' (fun k => s (.inr k)) fun k => t (.inr k)), funext₂ fun s t => ?_⟩
  rw [map_add]
  refine (congrArg₂ (· + ·) (boundary_mul hr h (fun p _ => degreeSign p) c' s t)
    (boundary_mul hr (fun s t => if s = t then 1 else 0) (fun p q => (p + q).val) h' s t)).trans ?_
  have h3 : s = t ↔ ((fun i => s (.inl i)) = fun i => t (.inl i)) ∧
      (fun k => s (.inr k)) = fun k => t (.inr k) :=
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2))⟩
  have h4 := differentialLeft_eq_sum (r' := fun i => r (.inl i))
    (fun s t : ∀ i, (S (.inl i)).Orbit => if s = t then 1 else 0) (fun i => s (.inl i))
      fun i => t (.inl i)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h4
  rw [h1, h4]
  refine (sum_eq (congrFun₂ hc _ _) (congrFun₂ hc' _ _) (h2 _ _) fun h => ?_).trans ?_
  · have h5 := of_not_not fun h' => h (if_neg h')
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun h5 k)
  · rw [Pi.sub_apply, Pi.sub_apply, if_congr h3 rfl rfl, ite_and, ite_mul, one_mul, zero_mul]

/-- **Products of matrices** which are the unit matrix up to a boundary, if the factors `κ` come
last. -/
theorem mul_sub_mem_range_boundary {N₁ : ι → FloerSlice} {N₂ : κ → FloerSlice}
    {S₁ : ∀ i, (N₁ i).Symmetry} {S₂ : ∀ k, (N₂ k).Symmetry}
    (hr : ∀ i k, r (.inl i) < r (.inr k)) {c : OrbitEntries S₁ S₁} {c' : OrbitEntries S₂ S₂}
    (hc : (c - fun s t => if s = t then 1 else 0) ∈
      (boundary (fun i => r (.inl i)) fun i => r (.inl i)).range)
    (hc' : (c' - fun s t => if s = t then 1 else 0) ∈
      (boundary (fun k => r (.inr k)) fun k => r (.inr k)).range)
    (h1 : c'.differentialRight (fun k => r (.inr k)) = c'.differentialLeft fun k => r (.inr k))
    (h2 : ∀ s t, c' s t ≠ 0 → ∑ k, (S₂ k).degree (s k) = ∑ k, (S₂ k).degree (t k)) :
    ((fun s t => c (fun i => s (.inl i)) (fun i => t (.inl i)) *
        c' (fun k => s (.inr k)) fun k => t (.inr k) :
          OrbitEntries (N := Sum.elim N₁ N₂) (N' := Sum.elim N₁ N₂) (Sum.rec S₁ S₂)
            (Sum.rec S₁ S₂)) - fun s t => if s = t then 1 else 0) ∈ (boundary r r).range := by
  have h := mul_sub_mem_range_boundary_aux (N := Sum.elim N₁ N₂) (S := Sum.rec S₁ S₂) hr (c := c)
    (c' := c')
  exact h hc hc' h1 h2

end OrbitEntries

end FurtherProofs.Orbifold
