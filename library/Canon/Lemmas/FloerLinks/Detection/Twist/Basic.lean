/-
Twisted tilde grid complexes: weights vanishing exactly at the marks.
-/
import Canon.Lemmas.Dowlin.DestabilisedGrid

/-!
# Twisted tilde grid complexes

A twist of a grid diagram over a field is a system of weights on the cells that vanishes exactly
at the cells of the decorations (`FloerLinks.Detection.IsTwist`); its weighted boundary counts
the empty rectangles without decorations.  The pairing of the twist with a class of columns is
the product, over the columns of the class, of the weights of the row of their `O` divided by the
weights of the column (`FloerLinks.Detection.twistPairing`).

## Main declarations

* `FloerLinks.Detection.IsExactMap`, and its passage along equivalences.
* `FloerLinks.Detection.IsTwist`, `FloerLinks.Detection.twistPairing`.
* `FloerLinks.Detection.TwistedTildeVanishes`: some twist with the given pairings has exact
  weighted boundary.
-/

open Finset Grid

namespace FloerLinks.Detection

/-! ### Exact endomorphisms -/

section Exact

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Every cycle of the endomorphism is a boundary. -/
def IsExactMap (D : M →ₗ[R] M) : Prop :=
  LinearMap.ker D ≤ LinearMap.range D

variable {D : M →ₗ[R] M} {D' : M' →ₗ[R] M'}

/-- Exactness passes along a linear equivalence commuting with the endomorphisms. -/
theorem isExactMap_congr (e : M ≃ₗ[R] M') (h : ∀ v, D' (e v) = e (D v)) :
    IsExactMap D' ↔ IsExactMap D := by
  constructor
  · intro hD v hv
    obtain ⟨b, hb⟩ := hD (show D' (e v) = 0 by rw [h, LinearMap.mem_ker.1 hv, map_zero])
    refine ⟨e.symm b, e.injective ?_⟩
    rw [← h, e.apply_symm_apply, hb]
  · intro hD v hv
    obtain ⟨b, hb⟩ := hD (show D (e.symm v) = 0 from e.injective (by
      rw [← h, e.apply_symm_apply, LinearMap.mem_ker.1 hv, map_zero]))
    exact ⟨e b, by rw [h, hb, e.apply_symm_apply]⟩

/-- Exactness passes along a homotopy equivalence. -/
theorem isExactMap_of_homotopyEquivalence (e : LinearMap.HomotopyEquivalence D D') :
    IsExactMap D ↔ IsExactMap D' := by
  constructor
  · intro hD v hv
    have hv : D' v = 0 := hv
    obtain ⟨b, hb⟩ := hD (show D (e.invMap v) = 0 by rw [e.invMap_comm, hv, map_zero])
    refine ⟨e.toMap b - e.homotopy' v, ?_⟩
    rw [map_sub, e.toMap_comm, hb, e.toMap_invMap, hv, map_zero, add_zero, add_sub_cancel_right]
  · intro hD v hv
    have hv : D v = 0 := hv
    obtain ⟨b, hb⟩ := hD (show D' (e.toMap v) = 0 by rw [e.toMap_comm, hv, map_zero])
    refine ⟨e.invMap b - e.homotopy v, ?_⟩
    rw [map_sub, e.invMap_comm, hb, e.invMap_toMap, hv, map_zero, add_zero, add_sub_cancel_right]

/-- The extension by the zero pair is exact exactly when the endomorphism is. -/
theorem isExactMap_pairExtend_zero : IsExactMap (D.pairExtend 0 0) ↔ IsExactMap D := by
  constructor
  · intro hD v hv
    obtain ⟨b, hb⟩ := hD (show D.pairExtend 0 0 (v, 0) = 0 by
      simp [LinearMap.mem_ker.1 hv])
    exact ⟨b.1, by simpa using congrArg Prod.fst hb⟩
  · rintro hD ⟨u, v⟩ huv
    have h := LinearMap.mem_ker.1 huv
    simp only [LinearMap.pairExtend_apply, zero_smul, add_zero, zero_sub, Prod.mk_eq_zero,
      neg_eq_zero] at h
    obtain ⟨a, ha⟩ := hD (LinearMap.mem_ker.2 h.1)
    obtain ⟨b, hb⟩ := hD (LinearMap.mem_ker.2 h.2)
    exact ⟨(a, -b), by simp [ha, hb]⟩

/-- An involution anticommuting with the endomorphism may be composed with it. -/
theorem isExactMap_comp_iff (σ : M →ₗ[R] M) (hσ : ∀ v, σ (σ v) = v)
    (hD : ∀ v, D (σ v) = -σ (D v)) : IsExactMap (D ∘ₗ σ) ↔ IsExactMap D := by
  have hker : ∀ v, (D ∘ₗ σ) v = 0 ↔ D v = 0 := fun v => by
    rw [LinearMap.comp_apply, hD, neg_eq_zero]
    exact ⟨fun h => by rw [← hσ (D v), h, map_zero], fun h => by rw [h, map_zero]⟩
  constructor
  · intro h v hv
    obtain ⟨b, hb⟩ := h ((hker v).2 hv)
    exact ⟨σ b, hb⟩
  · intro h v hv
    obtain ⟨b, hb⟩ := h ((hker v).1 hv)
    exact ⟨σ b, by rw [LinearMap.comp_apply, hσ, hb]⟩

end Exact

/-! ### Twists -/

section Twist

variable {n l : ℕ} {k : Type*} [Field k] (G : Grid.Diagram n)

/-- The weights vanish exactly at the cells of the decorations. -/
def IsTwist (w : Fin n × Fin n → k) : Prop :=
  ∀ p, w p = 0 ↔ p.2 = G.O p.1 ∨ p.2 = G.X p.1

open Classical in
/-- The weights with the zeros replaced by one. -/
noncomputable def fillWeight (w : Fin n × Fin n → k) (p : Fin n × Fin n) : k :=
  if w p = 0 then 1 else w p

/-- The weights of the row of the `O` of the column `c` over those of the column `c`. -/
noncomputable def twistRatio (w : Fin n × Fin n → k) (c : Fin n) : k :=
  (∏ x, fillWeight w (x, G.O c)) / ∏ y, fillWeight w (c, y)

/-- The pairing of a twist with the columns of label `i`. -/
noncomputable def twistPairing (lab : Fin n → Fin l) (w : Fin n × Fin n → k) (i : Fin l) : k :=
  ∏ c ∈ univ.filter (fun c => lab c = i), twistRatio G w c

variable {G} {w : Fin n × Fin n → k}

omit G in
/-- The filled weights are not zero. -/
theorem fillWeight_ne_zero (w : Fin n × Fin n → k) (p : Fin n × Fin n) : fillWeight w p ≠ 0 := by
  unfold fillWeight
  split_ifs with h <;> simp [h]

omit G in
/-- Away from the zeros the filled weights are the weights. -/
theorem fillWeight_of_ne_zero {p : Fin n × Fin n} (h : w p ≠ 0) : fillWeight w p = w p :=
  if_neg h

omit G in
/-- At the zeros the filled weights are one. -/
theorem fillWeight_of_eq_zero {p : Fin n × Fin n} (h : w p = 0) : fillWeight w p = 1 :=
  if_pos h

variable (G) in
/-- The ratio of a column is not zero. -/
theorem twistRatio_ne_zero (w : Fin n × Fin n → k) (c : Fin n) : twistRatio G w c ≠ 0 :=
  div_ne_zero (prod_ne_zero_iff.2 fun _ _ => fillWeight_ne_zero w _)
    (prod_ne_zero_iff.2 fun _ _ => fillWeight_ne_zero w _)

/-- The pairings are not zero. -/
theorem twistPairing_ne_zero (lab : Fin n → Fin l) (w : Fin n × Fin n → k) (i : Fin l) :
    twistPairing G lab w i ≠ 0 :=
  prod_ne_zero_iff.2 fun c _ => twistRatio_ne_zero G w c

/-- The product of all pairings is one. -/
theorem prod_twistPairing (lab : Fin n → Fin l) (w : Fin n × Fin n → k) :
    ∏ i, twistPairing G lab w i = 1 := by
  simp only [twistPairing, prod_fiberwise_eq_prod_filter, mem_univ, filter_true]
  simp only [twistRatio, prod_div_distrib]
  rw [Equiv.prod_comp G.O fun y => ∏ x, fillWeight w (x, y), Finset.prod_comm,
    div_self (prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => fillWeight_ne_zero w _)]

/-- Some twist with the pairings `τ` has exact weighted boundary. -/
def TwistedTildeVanishes (G : Grid.Diagram n) (e : G.Component ≃ Fin l) (τ : Fin l → k) : Prop :=
  ∃ (S : SignAssignment n) (w : Fin n × Fin n → k), IsTwist G w ∧
    (∀ i, twistPairing G (fun c => e (G.comp c)) w i = τ i) ∧ IsExactMap (weightedBoundary S w)

/-- The pairings of a twist with exact boundary are not zero and have product one. -/
theorem TwistedTildeVanishes.prod_eq_one {e : G.Component ≃ Fin l} {τ : Fin l → k}
    (h : TwistedTildeVanishes G e τ) : (∀ i, τ i ≠ 0) ∧ ∏ i, τ i = 1 := by
  obtain ⟨S, w, -, hτ, -⟩ := h
  exact ⟨fun i => hτ i ▸ twistPairing_ne_zero _ w i,
    by rw [← prod_twistPairing (G := G) (fun c => e (G.comp c)) w]
       exact prod_congr rfl fun i _ => (hτ i).symm⟩

open Classical in
/-- **Every system of non-zero values of product one is the system of pairings of a twist.** -/
theorem exists_isTwist_pairing (e : G.Component ≃ Fin l) {τ : Fin l → k} (h0 : ∀ i, τ i ≠ 0)
    (h1 : ∏ i, τ i = 1) :
    ∃ w : Fin n × Fin n → k, IsTwist G w ∧
      ∀ i, twistPairing G (fun c => e (G.comp c)) w i = τ i := by
  set lab : Fin n → Fin l := fun c => e (G.comp c) with hlab
  rcases isEmpty_or_nonempty (Fin l) with hl | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ => 0, fun p => (IsEmpty.false (lab p.1)).elim, fun i => isEmptyElim i⟩
  have hsurj : Function.Surjective lab := e.surjective.comp G.comp_surjective
  obtain ⟨rep, hrep⟩ := hsurj.hasRightInverse
  set c₀ := rep i₀
  let t : Fin n → k := fun c => if c = rep (lab c) ∧ lab c ≠ i₀ then τ (lab c) else 1
  let w : Fin n × Fin n → k := fun p =>
    if p.2 = G.O p.1 ∨ p.2 = G.X p.1 then 0 else if p.1 = c₀ then t (G.O.symm p.2) else 1
  have ht : ∀ c, t c ≠ 0 := fun c => by
    simp only [t]
    split_ifs <;> simp [h0]
  have htw : IsTwist G w := fun p => by
    simp only [w]
    split_ifs with h <;> simp [h, ht]
  have hmark : ∀ c, (c₀ = c ∨ G.O c = G.X c₀) → t c = 1 := fun c hc => by
    refine if_neg fun h => h.2 ?_
    rcases hc with rfl | hc
    · exact hrep i₀
    · have : G.next c = c₀ := by rw [G.next_apply, hc, Equiv.symm_apply_apply]
      have h' : lab c₀ = lab c := by rw [← this]; exact congrArg e (G.comp_next c)
      rw [← h', hrep i₀]
  have hfill : ∀ x c, fillWeight w (x, G.O c) = if x = c₀ then t c else 1 := fun x c => by
    by_cases hm : G.O c = G.O x ∨ G.O c = G.X x
    · rw [fillWeight_of_eq_zero (show w (x, G.O c) = 0 from (htw (x, G.O c)).2 hm)]
      split_ifs with hx
      · subst hx
        exact (hmark c (hm.imp (fun h => (G.O.injective h).symm) id)).symm
      · rfl
    · have hv : w (x, G.O c) = if x = c₀ then t c else 1 := by
        simp only [w, hm, if_false, Equiv.symm_apply_apply]
      rw [fillWeight_of_ne_zero (fun h => hm ((htw _).1 h)), hv]
  have hratio : ∀ c, twistRatio G w c = t c / if c = c₀ then ∏ d, t d else 1 := fun c => by
    rw [twistRatio, Finset.prod_congr rfl fun x _ => hfill x c, prod_ite_eq',
      if_pos (mem_univ _), ← Equiv.prod_comp G.O fun y => fillWeight w (c, y),
      Finset.prod_congr rfl fun d _ => hfill c d]
    split_ifs <;> simp
  have hprod : ∀ i, ∏ c ∈ univ.filter (fun c => lab c = i), t c = if i = i₀ then 1 else τ i := by
    intro i
    rw [prod_eq_single (rep i)]
    · simp only [t, hrep i, true_and]
      split_ifs <;> simp_all
    · exact fun c hc hne => if_neg fun h => hne (by rw [h.1, (mem_filter.1 hc).2])
    · exact fun h => absurd (by simp [hrep i]) h
  have htot : ∏ d, t d = (τ i₀)⁻¹ := by
    rw [← prod_fiberwise univ lab t, Finset.prod_congr rfl fun i _ => hprod i]
    have hu := mul_prod_erase univ τ (mem_univ i₀)
    rw [h1] at hu
    rw [← mul_prod_erase univ (fun i => if i = i₀ then (1 : k) else τ i) (mem_univ i₀), if_pos rfl,
      one_mul, Finset.prod_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)]
    exact eq_inv_of_mul_eq_one_right hu
  refine ⟨w, htw, fun i => ?_⟩
  rw [twistPairing, Finset.prod_congr rfl fun c _ => hratio c, prod_div_distrib, hprod, htot,
    prod_ite_eq']
  have hmem : c₀ ∈ univ.filter (fun c => lab c = i) ↔ i = i₀ := by
    simp only [mem_filter, mem_univ, true_and, c₀, hrep i₀, eq_comm]
  by_cases hi : i = i₀
  · rw [if_pos hi, if_pos (hmem.2 hi), one_div, inv_inv, hi]
  · rw [if_neg hi, if_neg (mt hmem.1 hi), div_one]

end Twist

end FloerLinks.Detection
