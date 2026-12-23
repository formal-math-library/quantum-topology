/-
Twists with the same pairings give isomorphic twisted tilde grid complexes.
-/
import Canon.Lemmas.FloerLinks.Detection.Twist.Basic
import Canon.Lemmas.Grid.TileSurface.TileCount

/-!
# Gauge of twists

Two systems of non-zero weights whose pairings with every component agree differ, on every empty
rectangle without decorations, by the ratio of a function of the states at its two ends
(`FloerLinks.Detection.exists_weightPotential`).  Hence the exactness of a twisted tilde
complex only depends on the pairings
(`FloerLinks.Detection.TwistedTildeVanishes.isExactMap`).

## Main results

* `FloerLinks.Detection.exists_weightPotential`.
* `FloerLinks.Detection.TwistedTildeVanishes.isExactMap`.
-/

open Finset Grid

namespace FloerLinks.Detection

variable {n : ℕ}

/-- A function of total zero on every component is a difference `u ∘ next - u`. -/
theorem exists_next_difference_eq {A : Type*} [AddCommGroup A] (G : Grid.Diagram n)
    (f : Fin n → A) (hf : ∀ i₀, ∑ i ∈ univ.filter (fun i => G.comp i = G.comp i₀), f i = 0) :
    ∃ u : Fin n → A, ∀ i, u (G.next i) - u i = f i := by
  classical
  have hreach : ∀ i, ∃ q : ℕ, (G.next ^ q) (G.comp i).out = i := fun i =>
    (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid G.next) i).exists_nat_pow_eq
  let q : Fin n → ℕ := fun i => Nat.find (hreach i)
  have hroot : ∀ i, (G.comp (G.next i)).out = (G.comp i).out := fun i => by rw [G.comp_next]
  have hspec : ∀ i, (G.next ^ q i) (G.comp i).out = i := fun i => Nat.find_spec (hreach i)
  have hstep : ∀ i, G.next i ≠ (G.comp i).out → q (G.next i) = q i + 1 := by
    intro i hi
    refine le_antisymm (Nat.find_min' _ ?_) ?_
    · rw [hroot, pow_succ', Equiv.Perm.mul_apply, hspec]
    rcases Nat.eq_zero_or_pos (q (G.next i)) with h0 | hpos
    · have h := hspec (G.next i)
      rw [h0, pow_zero, Equiv.Perm.one_apply, hroot] at h
      exact absurd h.symm hi
    · obtain ⟨p, hp⟩ : ∃ p, q (G.next i) = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      have h := hspec (G.next i)
      rw [hp, hroot, pow_succ', Equiv.Perm.mul_apply] at h
      have : q i ≤ p := Nat.find_min' _ (G.next.injective h)
      omega
  let u : Fin n → A := fun i => ∑ p ∈ range (q i), f ((G.next ^ p) (G.comp i).out)
  have hoff : ∀ i, G.next i ≠ (G.comp i).out → u (G.next i) - u i - f i = 0 := fun i hi => by
    simp only [u, hstep i hi, hroot, sum_range_succ, hspec i]
    abel
  refine ⟨u, fun i => ?_⟩
  by_cases hi : G.next i = (G.comp i).out
  · set s := univ.filter (fun j => G.comp j = G.comp i) with hs
    have h := sum_eq_single_of_mem (f := fun j => u (G.next j) - u j - f j) i
      (mem_filter.2 ⟨mem_univ i, rfl⟩ : i ∈ s) fun j hj hne => hoff j fun h => hne
        (G.next.injective (h.trans (by rw [(mem_filter.1 hj).2, hi])))
    have hcomp : ∑ j ∈ s, u (G.next j) = ∑ j ∈ s, u j :=
      sum_equiv G.next (fun j => by simp [hs, G.comp_next]) fun j _ => rfl
    rw [sum_sub_distrib, sum_sub_distrib, hcomp, hf i, sub_self, sub_zero] at h
    exact (sub_eq_zero.1 h.symm)
  · exact sub_eq_zero.1 (hoff i hi)

/-- The number of points of a state to the upper right of a cell. -/
private def upperCount (x : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : ℤ :=
  ∑ i, (if p.1 < i then 1 else 0) * (if p.2 < x i then 1 else 0)

/-- Across an empty rectangle the number of points to the upper right of a cell changes by its
multiplicity, up to terms that only depend on the row or only on the column of the cell. -/
private theorem upperCount_src_sub_tgt (r : EmptyRectB n) (p : Fin n × Fin n) :
    upperCount r.src p - upperCount r.tgt p = r.rect.chain p
      - (if r.rect.top < r.rect.bottom then 1 else 0)
          * (if InArc r.rect.left r.rect.right p.1 then 1 else 0)
      - (if r.rect.right < r.rect.left then 1 else 0)
          * (if InArc r.rect.bottom r.rect.top p.2 then 1 else 0)
      + (if r.rect.right < r.rect.left then 1 else 0)
          * (if r.rect.top < r.rect.bottom then 1 else 0) := by
  unfold upperCount
  rw [r.sum_src_sub_sum_tgt fun i t => (if p.1 < i then 1 else 0) * (if p.2 < t then 1 else 0)]
  have h1 : ((if p.1 < r.rect.left then 1 else 0) - (if p.1 < r.rect.right then 1 else 0) : ℤ) =
      -stepDiff r.rect.left r.rect.right p.1 := by
    unfold stepDiff
    split_ifs <;> omega
  have h2 : ((if p.2 < r.rect.bottom then 1 else 0) - (if p.2 < r.rect.top then 1 else 0) : ℤ) =
      -stepDiff r.rect.bottom r.rect.top p.2 := by
    unfold stepDiff
    split_ifs <;> omega
  have hchain : r.rect.chain p = (if InArc r.rect.left r.rect.right p.1 then 1 else 0) *
      (if InArc r.rect.bottom r.rect.top p.2 then 1 else 0) := by
    unfold RectB.chain
    rw [ite_and]
    split_ifs <;> simp
  rw [hchain]
  linear_combination (((if p.2 < r.rect.bottom then 1 else 0)
    - (if p.2 < r.rect.top then 1 else 0) : ℤ)) * h1
    + (-stepDiff r.rect.left r.rect.right p.1) * h2
    + stepDiff r.rect.bottom r.rect.top p.2 * stepDiff_eq r.rect.left_ne_right p.1
    + ((if InArc r.rect.left r.rect.right p.1 then 1 else 0)
      - (if r.rect.right < r.rect.left then 1 else 0) : ℤ)
      * stepDiff_eq r.rect.bottom_ne_top p.2

/-- **Potentials for weights on the cells.**  Weights in a commutative group whose rows of `O`s
and columns have equal sums over each component are, on the empty rectangles without decorations,
the drops of a function of the states. -/
theorem exists_weightPotential {A : Type*} [AddCommGroup A] (G : Grid.Diagram n)
    (f : Fin n × Fin n → A)
    (hf : ∀ i₀, ∑ c ∈ univ.filter (fun c => G.comp c = G.comp i₀),
      ((∑ y, f (c, y)) - ∑ x, f (x, G.O c)) = 0) :
    ∃ Φ : Equiv.Perm (Fin n) → A, ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.X i) = 0) →
      (∀ i, r.rect.chain (i, G.O i) = 0) →
        Φ r.src - Φ r.tgt = ∑ p, r.rect.chain p • f p := by
  classical
  obtain ⟨u, hu⟩ := exists_next_difference_eq G (fun c => (∑ y, f (c, y)) - ∑ x, f (x, G.O c)) hf
  set g : Fin n × Fin n → A := fun p => f p + (if p.2 = G.X p.1 then u p.1 else 0) +
    (if p.2 = G.O p.1 then -(∑ y, f (p.1, y)) - u p.1 else 0) with hg
  have hcol : ∀ c, ∑ y, g (c, y) = 0 := fun c => by
    simp only [hg, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    abel
  have hrow : ∀ y, ∑ x, g (x, y) = 0 := by
    intro y
    obtain ⟨c, rfl⟩ := G.O.surjective y
    have h1 : ∑ x, (if G.O c = G.X x then u x else 0) = u (G.next c) := by
      rw [Fintype.sum_eq_single (G.next c)]
      · rw [G.next_apply, Equiv.apply_symm_apply, if_pos rfl]
      · exact fun x hx => if_neg fun h => hx (by rw [G.next_apply, h, Equiv.symm_apply_apply])
    simp only [hg, sum_add_distrib, h1, EmbeddingLike.apply_eq_iff_eq, sum_ite_eq, mem_univ,
      if_true]
    rw [show u (G.next c) = u c + ((∑ y, f (c, y)) - ∑ x, f (x, G.O c)) from by
      rw [← hu c]; abel]
    abel
  refine ⟨fun x => ∑ p, upperCount x p • g p, fun r hX hO => ?_⟩
  beta_reduce
  rw [← sum_sub_distrib]
  simp_rw [← sub_smul, upperCount_src_sub_tgt, add_smul, sub_smul, sum_add_distrib]
  have z1 : ∀ (ε : ℤ) (a : Fin n → ℤ), ∑ p : Fin n × Fin n, (ε * a p.1) • g p = 0 := fun ε a => by
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun c _ => by dsimp only; rw [← smul_sum, hcol, smul_zero]
  have z2 : ∀ (ε : ℤ) (a : Fin n → ℤ), ∑ p : Fin n × Fin n, (ε * a p.2) • g p = 0 := fun ε a => by
    rw [Fintype.sum_prod_type_right]
    exact sum_eq_zero fun c _ => by dsimp only; rw [← smul_sum, hrow, smul_zero]
  rw [sum_sub_distrib, sum_sub_distrib,
    z1 _ (fun i => if InArc r.rect.left r.rect.right i then 1 else 0),
    z2 _ (fun i => if InArc r.rect.bottom r.rect.top i then 1 else 0), ← smul_sum,
    show ∑ p, g p = 0 from by rw [Fintype.sum_prod_type]; exact sum_eq_zero fun c _ => hcol c,
    smul_zero, sub_zero, sub_zero, add_zero]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : r.rect.chain p = 0
  · rw [h, zero_smul, zero_smul]
  · have h1 : p.2 ≠ G.X p.1 := fun e => h (by rw [← hX p.1, ← e])
    have h2 : p.2 ≠ G.O p.1 := fun e => h (by rw [← hO p.1, ← e])
    simp only [hg, if_neg h1, if_neg h2, add_zero]

variable {l : ℕ} {k : Type*} [Field k] {G : Grid.Diagram n}

/-- Multiplying the states by units. -/
noncomputable def scaleStates (ψ : Equiv.Perm (Fin n) → kˣ) :
    (Equiv.Perm (Fin n) →₀ k) ≃ₗ[k] (Equiv.Perm (Fin n) →₀ k) :=
  LinearEquiv.ofLinearMap (Finsupp.linearCombination k fun x => Finsupp.single x (ψ x : k))
    (Finsupp.linearCombination k fun x => Finsupp.single x ((ψ x)⁻¹ : kˣ).val)
    (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp))
    (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp))

/-- **Two twists with the same pairings** are exact together. -/
theorem isExactMap_iff_of_twistPairing_eq {e : G.Component ≃ Fin l} {w w' : Fin n × Fin n → k}
    (hw : IsTwist G w) (hw' : IsTwist G w') (S : SignAssignment n)
    (hp : ∀ i, twistPairing G (fun c => e (G.comp c)) w i =
      twistPairing G (fun c => e (G.comp c)) w' i) :
    IsExactMap (weightedBoundary S w) ↔ IsExactMap (weightedBoundary S w') := by
  classical
  let f : Fin n × Fin n → Additive kˣ := fun p => Additive.ofMul
    (Units.mk0 (fillWeight w' p) (fillWeight_ne_zero w' p) /
      Units.mk0 (fillWeight w p) (fillWeight_ne_zero w p))
  obtain ⟨Φ, hΦ⟩ := exists_weightPotential G f fun i₀ => by
    have h := hp (e (G.comp i₀))
    rw [twistPairing, twistPairing, show univ.filter (fun c => e (G.comp c) = e (G.comp i₀)) =
      univ.filter (fun c => G.comp c = G.comp i₀) from filter_congr fun c _ => by
        simp [e.apply_eq_iff_eq]] at h
    apply Additive.toMul.injective
    simp only [f, toMul_sum, toMul_sub, toMul_zero, toMul_ofMul]
    refine Units.ext ?_
    push_cast
    simp only [prod_div_distrib, twistRatio, Units.val_mk0] at h ⊢
    have hne : ∀ (v : Fin n × Fin n → k) (g : Fin n → Fin n → Fin n × Fin n) (t : Finset (Fin n)),
        ∏ c ∈ t, ∏ x, fillWeight v (g c x) ≠ 0 := fun v g t =>
      prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => fillWeight_ne_zero v _
    have := hne w (fun c x => (x, G.O c)) (univ.filter fun c => G.comp c = G.comp i₀)
    have := hne w (fun c y => (c, y)) (univ.filter fun c => G.comp c = G.comp i₀)
    have := hne w' (fun c x => (x, G.O c)) (univ.filter fun c => G.comp c = G.comp i₀)
    have := hne w' (fun c y => (c, y)) (univ.filter fun c => G.comp c = G.comp i₀)
    field_simp at h ⊢
    linear_combination h
  let ψ : Equiv.Perm (Fin n) → kˣ := fun x => (Additive.toMul (Φ x))⁻¹
  have key : ∀ r : EmptyRectB n, (ψ r.src : k) * cellWeight w' r.rect.chain =
      cellWeight w r.rect.chain * (ψ r.tgt : k) := by
    intro r
    by_cases hmark : ∃ p, w p = 0 ∧ r.rect.chain p ≠ 0
    · obtain ⟨p, hp0, hc⟩ := hmark
      have hpos : (r.rect.chain p).toNat ≠ 0 := by
        have := RectB.chain_nonneg r.rect p; omega
      have hz : ∀ v : Fin n × Fin n → k, v p = 0 → cellWeight v r.rect.chain = 0 := fun v hv =>
        prod_eq_zero (mem_univ p) (by rw [hv, zero_pow hpos])
      rw [hz w hp0, hz w' ((hw' p).2 ((hw p).1 hp0)), mul_zero, zero_mul]
    push Not at hmark
    have hav : ∀ p, p.2 = G.O p.1 ∨ p.2 = G.X p.1 → r.rect.chain p = 0 := fun p hp =>
      hmark p ((hw p).2 hp)
    have hd : Additive.toMul (Φ r.src - Φ r.tgt) = Additive.toMul (∑ p, r.rect.chain p • f p) :=
      congrArg _ (hΦ r (fun i => hav (i, G.X i) (Or.inr rfl)) fun i => hav (i, G.O i) (Or.inl rfl))
    simp only [toMul_sub, toMul_sum, toMul_zsmul, f, toMul_ofMul] at hd
    replace hd := congrArg Units.val hd
    push_cast at hd
    simp only [Units.val_mk0] at hd
    have hcell : cellWeight w' r.rect.chain = (∏ p, (fillWeight w' p / fillWeight w p) ^
        r.rect.chain p) * cellWeight w r.rect.chain := by
      rw [cellWeight, cellWeight, ← prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      by_cases hc : r.rect.chain p = 0
      · simp [hc]
      have hp0 : w p ≠ 0 := fun h => hc (hmark p h)
      have hp0' : w' p ≠ 0 := fun h => hp0 ((hw p).2 ((hw' p).1 h))
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (RectB.chain_nonneg r.rect p)
      rw [fillWeight_of_ne_zero hp0, fillWeight_of_ne_zero hp0', ha, Int.toNat_natCast,
        zpow_natCast, ← mul_pow, div_mul_cancel₀ _ hp0]
    rw [hcell, ← hd]
    simp only [ψ, Units.val_inv_eq_inv_val]
    field_simp
  refine (isExactMap_congr (scaleStates ψ) fun v => ?_).symm
  refine LinearMap.congr_fun (f := weightedBoundary S w' ∘ₗ (scaleStates ψ).toLinearMap)
    (g := (scaleStates ψ).toLinearMap ∘ₗ weightedBoundary S w) ?_ v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [weightedBoundary, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    scaleStates, LinearEquiv.coe_ofLinearMap, Finsupp.linearCombination_single, one_smul]
  rw [← Finsupp.smul_single_one x (ψ x : k), map_smul, rectCount_single, rectCount_single,
    map_sum, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  simp [← (mem_filter.1 hr).2, Finsupp.smul_single, mul_left_comm _ (S.sign r : k), key, mul_assoc]

/-- Exactness of a weighted boundary does not depend on the sign assignment. -/
theorem isExactMap_weightedBoundary_iff (S₁ S₂ : SignAssignment n) (w : Fin n × Fin n → k) :
    IsExactMap (weightedBoundary S₁ w) ↔ IsExactMap (weightedBoundary S₂ w) := by
  obtain ⟨F, hF⟩ := S₁.exists_gauge S₂
  exact isExactMap_congr
    (LinearEquiv.ofInvolutive (gaugeStates F) (gaugeStates_gaugeStates F))
    fun v => gaugeStates_comp_rectCount hF _ v

/-- **Exactness only depends on the pairings**: if it vanishes, the boundary of every twist with
these pairings is exact, for all signs. -/
theorem TwistedTildeVanishes.isExactMap {e : G.Component ≃ Fin l} {τ : Fin l → k}
    (h : TwistedTildeVanishes G e τ) {w : Fin n × Fin n → k} (hw : IsTwist G w)
    (hτ : ∀ i, twistPairing G (fun c => e (G.comp c)) w i = τ i) (S : SignAssignment n) :
    IsExactMap (weightedBoundary S w) := by
  obtain ⟨S₀, w₀, hw₀, hτ₀, h₀⟩ := h
  exact (isExactMap_weightedBoundary_iff S₀ S w).1
    ((isExactMap_iff_of_twistPairing_eq hw₀ hw S₀ fun i => (hτ₀ i).trans (hτ i).symm).1 h₀)

/-- Whether it vanishes is decided by any twist with the pairings. -/
theorem twistedTildeVanishes_iff {e : G.Component ≃ Fin l} {τ : Fin l → k}
    {w : Fin n × Fin n → k} (hw : IsTwist G w)
    (hτ : ∀ i, twistPairing G (fun c => e (G.comp c)) w i = τ i) (S : SignAssignment n) :
    TwistedTildeVanishes G e τ ↔ IsExactMap (weightedBoundary S w) :=
  ⟨fun h => h.isExactMap hw hτ S, fun h => ⟨S, w, hw, hτ, h⟩⟩

end FloerLinks.Detection
