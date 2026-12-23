/-
Elementary properties of the line system of a diagram on a plane of feet.
-/
import Canon.Lemmas.Jacobi.Strands.Plane
import Canon.Lemmas.Jacobi.Strands.LineExchange

/-!
# The line system of a diagram on a plane of feet

## Main results

* `Jacobi.Strands.planeDiff_eq_zero`: an edge that is level on the line is collapsed.
* `Jacobi.Strands.endValue_tails`: the choice of tails does not matter.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  {T T' : Finset (HalfEdge (Fin t) (Fin s))}

theorem planeDiff_pair (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    planeDiff p v w col D (D.pair h) i = -planeDiff p v w col D h i := by
  simp [planeDiff, D.pair_pair]

theorem planeSystem_num (h : HalfEdge (Fin t) (Fin s)) :
    (planeSystem p v w col D T).num h =
      planeDiff p v w col D (tailIn D T h) (if h ∈ T then 0 else 1) := rfl

theorem planeSystem_den (h : HalfEdge (Fin t) (Fin s)) :
    (planeSystem p v w col D T).den h = planeDiff p v w col D (tailIn D T h) 2 := rfl

theorem planeSystem_norm_eq (T T' : Finset (HalfEdge (Fin t) (Fin s))) :
    (planeSystem p v w col D T').norm = (planeSystem p v w col D T).norm := rfl

theorem planeSystem_norm_apply (T : Finset (HalfEdge (Fin t) (Fin s))) (x : PlaneCoord t s) :
    (planeSystem p v w col D T).norm x = (s : ℝ)⁻¹ * ∑ l : Fin s, x (Sum.inl (Sum.inr l)) := by
  simp [planeSystem]

/-- An edge that is level at a configuration of a line is collapsed there. -/
theorem planeDiff_eq_zero (hT : D.IsEdgeDirection T) {u : HalfEdge (Fin t) (Fin s) → ℝ}
    {x : PlaneCoord t s} (hx : (planeSystem p v w col D T).OnLine u x)
    {h : HalfEdge (Fin t) (Fin s)} (h0 : planeDiff p v w col D h 2 x = 0) (i : Fin 3) :
    planeDiff p v w col D h i x = 0 := by
  have key : ∀ a ∈ T, planeDiff p v w col D a 2 x = 0 → ∀ i, planeDiff p v w col D a i x = 0 := by
    intro a ha e i
    have h1 := hx.1 a
    have h2 := hx.1 (D.pair a)
    have hb : D.pair a ∉ T := (hT a).1 ha
    simp only [planeSystem_num, planeSystem_den, tailIn, if_pos ha, if_neg hb, D.pair_pair,
      e, mul_zero] at h1 h2
    fin_cases i <;> assumption
  by_cases hh : h ∈ T
  · exact key h hh h0 i
  · have hh' : D.pair h ∈ T := (hT _).2 (by rwa [D.pair_pair])
    have := key _ hh' (by rw [planeDiff_pair]; simpa using h0) i
    rw [planeDiff_pair] at this
    simpa using this

/-- The foot of a leg in coordinates. -/
theorem planePoint_inr_foot (l : Fin s) (j : Fin 2) (x : PlaneCoord t s) :
    planePoint (t := t) p v w col (Sum.inr l) j.castSucc x =
      p (col l) j + planeParameter x 0 * v (col l) j + planeParameter x 1 * w (col l) j := by
  fin_cases j <;> simp [planePoint, footMap, planeParameter, mul_comm]

/-- The feet are distinct at a pair of parameters. -/
def FeetDistinct (P : Fin 2 → ℝ) : Prop :=
  Function.Injective fun i j => p i j + P 0 * v i j + P 1 * w i j

/-- Two legs at one point are on one line. -/
theorem col_eq_of_planePoint_eq {x : PlaneCoord t s} (hP : FeetDistinct p v w (planeParameter x))
    {l l' : Fin s}
    (h : ∀ i, planePoint (t := t) p v w col (Sum.inr l) i x =
      planePoint p v w col (Sum.inr l') i x) : col l = col l' := by
  refine hP (funext fun j => ?_)
  have := h j.castSucc
  rwa [planePoint_inr_foot, planePoint_inr_foot] at this

variable (Φ : (LegPair col → SignType) → ℝ) (ψ : PlaneCoord t s → ℝ)

/-- A change of the sign of the rates reverses the jump. -/
theorem jump_neg_rate {C : Type*} (F : (C → SignType) → ℝ) (a b : C → ℝ) :
    jump F a (fun c => -b c) = -jump F a b := by
  have e : ∀ s : SignType, sideSigns a (fun c => -b c) s = sideSigns a b (-s) := fun s => by
    funext c
    simp only [sideSigns, Left.sign_neg]
    split_ifs
    · rw [mul_neg, neg_mul]
    · rfl
  simp [jump, e]

/-- The exchange of the tail and the head on the edges whose tails differ. -/
theorem exists_tails_perm (hT : D.IsEdgeDirection T) (hT' : D.IsEdgeDirection T') :
    ∃ π : Equiv.Perm (HalfEdge (Fin t) (Fin s)),
      ((Equiv.Perm.sign π : ℤ) : ℝ) = (-1) ^ (T \ T').card ∧
      ∀ h, π h = if h ∈ T ↔ h ∈ T' then h else D.pair h := by
  obtain ⟨π, hs, hπ⟩ := exists_flip (p := D.pair) D.pair_pair hT (T \ T') Finset.sdiff_subset
  refine ⟨π, hs, fun h => ?_⟩
  by_cases hh : h ∈ T
  · rw [(hπ h hh).1]
    by_cases h' : h ∈ T' <;> simp [hh, h']
  · have hh' : D.pair h ∈ T := (hT _).2 (by rwa [D.pair_pair])
    have e := (hπ _ hh').2
    rw [D.pair_pair] at e
    rw [e]
    have := hT' h
    by_cases h' : h ∈ T'
    · simp [hh, hh', h', this.1 h']
    · have h'' : D.pair h ∈ T' := by_contra fun c => h' (this.2 c)
      simp [hh, h', h'']

/-- The oriented weights for two choices of tails. -/
theorem orientedWeight_tails (hT : D.IsEdgeDirection T) (hT' : D.IsEdgeDirection T')
    {σ : Constraint t col → SignType} (hσ : ∀ h, σ (Sum.inl (D.pair h)) = -σ (Sum.inl h)) :
    orientedWeight col T' Φ σ = (-1 : ℝ) ^ (T \ T').card * orientedWeight col T Φ σ := by
  rw [orientedWeight, orientedWeight]
  split_ifs
  · rw [mul_zero]
  · rw [← mul_assoc]
    congr 1
    have e : ∏ h ∈ T', (σ (Sum.inl h) : ℝ) =
        ∏ a ∈ T, (σ (Sum.inl (if a ∈ T' then a else D.pair a)) : ℝ) := by
      refine (Finset.prod_nbij' (fun a => if a ∈ T' then a else D.pair a)
        (fun a => if a ∈ T then a else D.pair a) ?_ ?_ ?_ ?_ fun a _ => rfl).symm
      · intro a _
        split_ifs with h'
        · exact h'
        · exact (hT' _).2 (by rwa [D.pair_pair])
      · intro a _
        split_ifs with h'
        · exact h'
        · exact (hT _).2 (by rwa [D.pair_pair])
      · intro a ha
        by_cases h' : a ∈ T'
        · simp [h', Finset.mem_coe.1 ha]
        · simp [h', (hT a).1 (Finset.mem_coe.1 ha)]
      · intro a ha
        by_cases h' : a ∈ T
        · simp [h', Finset.mem_coe.1 ha]
        · simp [h', (hT' a).1 (Finset.mem_coe.1 ha)]
    rw [e]
    have e' : ∀ a ∈ T, (σ (Sum.inl (if a ∈ T' then a else D.pair a)) : ℝ) =
        (if a ∈ T' then (1 : ℝ) else -1) * (σ (Sum.inl a) : ℝ) := fun a _ => by
      by_cases h' : a ∈ T'
      · simp [h']
      · simp [h', hσ]
    rw [Finset.prod_congr rfl e', Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
      one_mul, Finset.prod_const, Finset.filter_notMem_eq_sdiff]

/-- Another choice of tails renames the slopes and changes nothing else. -/
theorem exists_tails_exchange (hT : D.IsEdgeDirection T) (hT' : D.IsEdgeDirection T') :
    ∃ π : Equiv.Perm (HalfEdge (Fin t) (Fin s)),
      (∀ u, slopeProduct D T' (u ∘ π) = slopeProduct D T u) ∧
      (∀ u c, endTerm p v w col D T' Φ ψ c (u ∘ π) = endTerm p v w col D T Φ ψ c u) ∧
      ∀ u c, endTerm p v w col D T Φ ψ c u ≠ 0 →
        (planeSystem p v w col D T').crossing (planeConstraint p v w col D c) (u ∘ π) =
          (planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u := by
  obtain ⟨π, hs, hπ⟩ := exists_tails_perm D hT hT'
  set S := planeSystem p v w col D T with hS
  set S' := planeSystem p v w col D T' with hS'
  set k := (T \ T').card
  set ε : HalfEdge (Fin t) (Fin s) → ℝ := fun h => if h ∈ T ↔ h ∈ T' then 1 else -1
  have hrow : ∀ h, S'.num h = ε h • S.num (π h) ∧ S'.den h = ε h • S.den (π h) := fun h => by
    have hp := hT h
    have hp' := hT' h
    simp only [hS, hS', planeSystem_num, planeSystem_den, tailIn, ε, hπ]
    by_cases h1 : h ∈ T <;> by_cases h2 : h ∈ T'
    · simp [h1, h2]
    · have h3 : D.pair h ∉ T := hp.1 h1
      simp [h1, h2, h3, planeDiff_pair, D.pair_pair]
    · have h3 : D.pair h ∈ T := by_contra fun c => h1 (hp.2 c)
      simp [h1, h2, h3, planeDiff_pair]
    · simp [h1, h2]
  have hflip : ∏ h, ε h = 1 := by
    rw [prod_eq_prod_tails D.pair_pair hT]
    refine Finset.prod_eq_one fun h hh => ?_
    have hp := hT h
    have hp' := hT' h
    by_cases h2 : h ∈ T'
    · simp [ε, hh, h2, hp.1 hh, hp'.1 h2]
    · have h3 : D.pair h ∈ T' := by_contra fun c => h2 (hp'.2 c)
      simp [ε, hh, h2, hp.1 hh, h3]
  have hdet : ∀ c u, (S'.borderedMatrix c (u ∘ π)).det = (-1 : ℝ) ^ k * (S.borderedMatrix c u).det :=
    fun c u => by
      rw [LineSystem.det_rename S S' π ε (fun h => by rw [(hrow h).1]; rfl)
        (fun h => by rw [(hrow h).2]; rfl) (by rw [hS', planeSystem_norm_eq]) c u, hflip, hs,
        one_mul]
  have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcross : ∀ c u, (S.borderedMatrix c u).det ≠ 0 →
      S'.crossing c (u ∘ π) = S.crossing c u := fun c u hc => by
    obtain ⟨⟨hline, hn⟩, hz⟩ := LineSystem.onLine_crossing hc
    refine (LineSystem.eq_crossing (by rw [hdet]; exact mul_ne_zero hne hc)
      ⟨fun h => ?_, by rw [hS', planeSystem_norm_eq, ← hS, hn]⟩ hz).symm
    rw [(hrow h).1, (hrow h).2]
    simp only [AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul, hline (π h), Function.comp_apply]
    ring
  have hrate : ∀ u c', constraintRate p v w col D T' (u ∘ π) c' =
      (-1 : ℝ) ^ k * constraintRate p v w col D T u c' := fun u c' => by
    simp only [constraintRate, LineSystem.linear_direction, ← hS, ← hS', hdet]
  have hterm : ∀ u c, endTerm p v w col D T' Φ ψ c (u ∘ π) = endTerm p v w col D T Φ ψ c u := by
    intro u c
    rw [endTerm, endTerm]
    by_cases hc : constraintRate p v w col D T u c = 0
    · rw [if_pos hc, if_pos (by rw [hrate, hc, mul_zero])]
    rw [if_neg hc, if_neg (by rw [hrate]; exact mul_ne_zero hne hc)]
    have hc' : (S.borderedMatrix (planeConstraint p v w col D c) u).det ≠ 0 := by
      rwa [← LineSystem.linear_direction]
    have hv : crossingValue p v w col D T' c (u ∘ π) = crossingValue p v w col D T c u := by
      funext c'
      rw [crossingValue, crossingValue, ← hS, ← hS', hcross _ _ hc']
    have hr : constraintRate p v w col D T' (u ∘ π) =
        fun c' => (-1 : ℝ) ^ k * constraintRate p v w col D T u c' := funext (hrate u)
    rw [hv, ← hS, ← hS', hcross _ _ hc', hr]
    set a := crossingValue p v w col D T c u
    set b := constraintRate p v w col D T u
    have hcount : tightCount a (fun c' => (-1 : ℝ) ^ k * b c') = tightCount a b := by
      simp [tightCount]
    have hσ : ∀ (sg : SignType) (h : HalfEdge (Fin t) (Fin s)),
        sideSigns a b sg (Sum.inl (D.pair h)) = -sideSigns a b sg (Sum.inl h) := fun sg h => by
      simp only [sideSigns, a, b, crossingValue, constraintRate, planeConstraint, Sum.elim_inl,
        planeDiff_pair]
      simp only [AffineMap.coe_neg, Pi.neg_apply, AffineMap.neg_linear, LinearMap.neg_apply,
        neg_eq_zero, Left.sign_neg]
      split_ifs <;> simp
    have hjump : jump (orientedWeight col T' Φ) a (fun c' => (-1 : ℝ) ^ k * b c') =
        jump (orientedWeight col T Φ) a b := by
      have e : jump (orientedWeight col T' Φ) a b =
          (-1 : ℝ) ^ k * jump (orientedWeight col T Φ) a b := by
        simp only [jump, orientedWeight_tails col D Φ hT hT' (hσ _)]
        ring
      rcases Nat.even_or_odd k with hk | hk
      · simp only [hk.neg_one_pow, one_mul] at e ⊢
        exact e
      · simp only [hk.neg_one_pow, neg_mul, one_mul] at e ⊢
        rw [jump_neg_rate, e, neg_neg]
    rw [hcount, hjump]
  refine ⟨π, fun u => ?_, hterm, fun u c hne => ?_⟩
  · simp only [slopeProduct, Function.comp_apply]
    refine Finset.prod_nbij' (fun h => if h ∈ T then h else D.pair h)
      (fun h => if h ∈ T' then h else D.pair h) ?_ ?_ ?_ ?_ fun h hh => ?_
    · intro h _
      split_ifs with h'
      · exact h'
      · exact (hT _).2 (by rwa [D.pair_pair])
    · intro h _
      split_ifs with h'
      · exact h'
      · exact (hT' _).2 (by rwa [D.pair_pair])
    · intro h hh
      by_cases h' : h ∈ T
      · simp [h', Finset.mem_coe.1 hh]
      · simp [h', (hT' h).1 (Finset.mem_coe.1 hh)]
    · intro h hh
      by_cases h' : h ∈ T'
      · simp [h', Finset.mem_coe.1 hh]
      · simp [h', (hT h).1 (Finset.mem_coe.1 hh)]
    · have hp : D.pair h ∉ T' := (hT' h).1 hh
      by_cases h1 : h ∈ T
      · simp [h1, hπ, hh, (hT h).1 h1, hp]
      · have h2 : D.pair h ∈ T := by_contra fun c => h1 ((hT h).2 c)
        simp [h1, hπ, hh, h2, hp, D.pair_pair]
  · rw [endTerm] at hne
    split_ifs at hne with hc
    · exact absurd rfl hne
    · exact hcross _ u (by rwa [← LineSystem.linear_direction])

/-- A renaming of the slopes preserves the integral. -/
theorem integral_comp_perm {H : Type*} [Fintype H] (π : Equiv.Perm H) (g : (H → ℝ) → ℝ) :
    ∫ u : H → ℝ, g (u ∘ π) = ∫ u, g u := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : H => ℝ) π.symm) :=
    volume_measurePreserving_piCongrLeft _ _
  rw [← hmp.integral_comp' (g := g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => congrArg g (funext fun h => ?_))
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : H => ℝ) π.symm u (π h)).symm

/-- **The choice of tails does not matter.** -/
theorem endValue_tails (hT : D.IsEdgeDirection T) (hT' : D.IsEdgeDirection T') :
    endValue p v w col D T' Φ ψ = endValue p v w col D T Φ ψ := by
  obtain ⟨π, h1, h2, -⟩ := exists_tails_exchange p v w col D Φ ψ hT hT'
  rw [endValue, endValue, ← integral_comp_perm π (endDensity p v w col D T' Φ ψ)]
  simp only [endDensity, h1, h2]

end Jacobi.Strands

end
