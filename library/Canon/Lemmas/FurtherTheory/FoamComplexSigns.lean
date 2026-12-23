/-
Rules of signs under which signed sums of step foams square to zero.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly

/-!
# Rules of signs for the maps of the steps

A scalar for every step gives a map from the chains of one homological degree to those of the
next.  These maps compose to zero in succession as soon as the two ways round every square of
steps at two different crossings have opposite products of scalars.

* `FurtherTheory.stepSum_comp`: the criterion.
* `FurtherTheory.alternates_weighted`: the signs of the differential times any weight that depends
  on the crossing and on the choice there.
* `FurtherTheory.alternates_positive`, `FurtherTheory.alternates_crossingSign`: two such weights.
* `FurtherTheory.alternates_later`, `FurtherTheory.alternates_through`: parities of the choices at
  the later crossings, or up to and including the crossing of the step.
* `FurtherTheory.stepSum_single`: the part of such a sum at one step.
-/

namespace FurtherTheory

set_option maxSynthPendingDepth 3

open GlFoam GlFoam.DrawnDiagram

variable {D : DrawnDiagram}

/-- Weights that depend only on the crossing and the choice there keep the alternation of the
signs of the differential. -/
theorem alternates_weighted (w : Fin D.numCrossings → ℕ → ℤ) {c d : Fin D.numCrossings}
    {r r₁ r₂ : D.State} (hcd : c ≠ d) (h : D.IsStepAt c r r₁) (h₂ : D.IsStepAt d r r₂) :
    w d (r₁ d) * D.stepSign d r₁ * (w c (r c) * D.stepSign c r) +
      w c (r₂ c) * D.stepSign c r₂ * (w d (r d) * D.stepSign d r) = 0 := by
  rw [h.1 d hcd.symm, h₂.1 c hcd, D.stepSign_step h d, D.stepSign_step h₂ c]
  rcases hcd.lt_or_gt with hl | hl
  · rw [if_pos hl, if_neg hl.not_gt]; ring
  · rw [if_neg hl.not_gt, if_pos hl]; ring

open Classical in
/-- The signs of the differential at the positive crossings, and `0` at the others, alternate. -/
theorem alternates_positive {c d : Fin D.numCrossings} {r r₁ r₂ : D.State} (hcd : c ≠ d)
    (h : D.IsStepAt c r r₁) (h₂ : D.IsStepAt d r r₂) :
    (if D.IsPositive d then D.stepSign d r₁ else 0) *
        (if D.IsPositive c then D.stepSign c r else 0) +
      (if D.IsPositive c then D.stepSign c r₂ else 0) *
        (if D.IsPositive d then D.stepSign d r else 0) = 0 := by
  have := alternates_weighted (fun c _ => if D.IsPositive c then 1 else 0) hcd h h₂
  split_ifs at this ⊢ <;> simp_all

/-- The signs of the differential times the signs of the crossings alternate. -/
theorem alternates_crossingSign {c d : Fin D.numCrossings} {r r₁ r₂ : D.State} (hcd : c ≠ d)
    (h : D.IsStepAt c r r₁) (h₂ : D.IsStepAt d r r₂) :
    D.crossingSign d * D.stepSign d r₁ * (D.crossingSign c * D.stepSign c r) +
      D.crossingSign c * D.stepSign c r₂ * (D.crossingSign d * D.stepSign d r) = 0 :=
  alternates_weighted (fun c _ => D.crossingSign c) hcd h h₂

/-- A step changes the parity of the choices over any set of crossings exactly if it lies in it. -/
theorem parity_step {c : Fin D.numCrossings} {r r₁ : D.State} (h : D.IsStepAt c r r₁)
    (S : Finset (Fin D.numCrossings)) :
    (((∑ x ∈ S, ((r₁ x : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) =
      if c ∈ S then -(((∑ x ∈ S, ((r x : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ)
      else (((∑ x ∈ S, ((r x : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) := by
  classical
  by_cases hc : c ∈ S
  · rw [if_pos hc]
    have e : (∑ x ∈ S, ((r₁ x : ℕ) : ℤ)) =
        (∑ x ∈ S, ((r x : ℕ) : ℤ)) + (((r₁ c : ℕ) : ℤ) - (r c : ℕ)) := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_single c (fun x _ hx => by rw [h.1 x hx, sub_self]) fun hn => absurd hc hn
    have hu : (((r₁ c : ℕ) : ℤ) - (r c : ℕ)).negOnePow = -1 := by
      have hstep := h.2
      split_ifs at hstep with hp <;> rw [hstep] <;> push_cast <;> simp
    rw [e, Int.negOnePow_add, hu]
    simp
  · rw [if_neg hc, Finset.sum_congr rfl fun x hx => by rw [h.1 x fun e => hc (e ▸ hx)]]

/-- The parities of the choices at the later crossings alternate round a square. -/
theorem alternates_later {c d : Fin D.numCrossings} {r r₁ r₂ : D.State} (hcd : c ≠ d)
    (h : D.IsStepAt c r r₁) (h₂ : D.IsStepAt d r r₂) :
    (((∑ x ∈ Finset.univ.filter (d < ·), ((r₁ x : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) *
        ((∑ x ∈ Finset.univ.filter (c < ·), ((r x : ℕ) : ℤ)).negOnePow : ℤˣ) +
      (((∑ x ∈ Finset.univ.filter (c < ·), ((r₂ x : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) *
        ((∑ x ∈ Finset.univ.filter (d < ·), ((r x : ℕ) : ℤ)).negOnePow : ℤˣ) = 0 := by
  rw [parity_step h, parity_step h₂]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hcd.lt_or_gt with hl | hl
  · rw [if_neg hl.not_gt, if_pos hl]; ring
  · rw [if_pos hl, if_neg hl.not_gt]; ring

/-- The parities of the choices up to and including the crossing alternate round a square. -/
theorem alternates_through {c d : Fin D.numCrossings} {r r₁ r₂ : D.State} (hcd : c ≠ d)
    (h : D.IsStepAt c r r₁) (h₂ : D.IsStepAt d r r₂) :
    (((∑ x ∈ Finset.univ.filter (· ≤ d), ((r₁ x : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) *
        ((∑ x ∈ Finset.univ.filter (· ≤ c), ((r x : ℕ) : ℤ)).negOnePow : ℤˣ) +
      (((∑ x ∈ Finset.univ.filter (· ≤ c), ((r₂ x : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) *
        ((∑ x ∈ Finset.univ.filter (· ≤ d), ((r x : ℕ) : ℤ)).negOnePow : ℤˣ) = 0 := by
  rw [parity_step h, parity_step h₂]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hcd.lt_or_gt with hl | hl
  · rw [if_pos hl.le, if_neg hl.not_ge]; ring
  · rw [if_neg hl.not_ge, if_pos hl.le]; ring

variable (D) (N : ℕ) (k : Type) [CommRing k]

-- a product of two sums over states of foam maps between state spaces
set_option maxHeartbeats 400000 in
open Classical in
/-- **The criterion.**  If the scalars alternate round every square of steps at two different
crossings, the signed sums of the maps of the steps compose to zero. -/
theorem stepSum_comp (σ : Fin D.numCrossings → D.State → ℤ)
    (hσ : ∀ {c d : Fin D.numCrossings} {r r₁ r₂ : D.State}, c ≠ d → D.IsStepAt c r r₁ →
      D.IsStepAt d r r₂ → σ d r₁ * σ c r + σ c r₂ * σ d r = 0) (i : ℤ) :
    let Φ : ∀ a : ℤ, D.Chain N k a →ₗ[SymPoly N k] D.Chain N k (a + 1) := fun a =>
      LinearMap.pi fun r' => ∑ r : {r : D.State // D.stateDegree r = a},
        (∑ c, if h : D.IsStepAt c r.1 r'.1 then
          σ c r.1 • StateSpace.foamMap N k (D.stepFoam h) else 0).comp (LinearMap.proj r)
    (Φ (i + 1)).comp (Φ i) = 0 := by
  intro Φ
  let t : ∀ r r' : D.State,
      StateSpace N k (D.resolution r) →ₗ[SymPoly N k] StateSpace N k (D.resolution r') :=
    fun r r' => ∑ c, if h : D.IsStepAt c r r' then
      σ c r • StateSpace.foamMap N k (D.stepFoam h) else 0
  have hΦ : ∀ a, Φ a = LinearMap.pi fun r' => ∑ r : {r : D.State // D.stateDegree r = a},
      (t r.1 r'.1).comp (LinearMap.proj r) := fun _ => rfl
  clear_value Φ
  have key : ∀ (r r₁ r' : D.State) (x : StateSpace N k (D.resolution r)),
      t r₁ r' (t r r₁ x) = ∑ p : Fin D.numCrossings × Fin D.numCrossings,
        if h : D.IsStepAt p.1 r r₁ then
          if h' : D.IsStepAt p.2 r₁ r' then
            (σ p.2 r₁ * σ p.1 r) •
              StateSpace.foamMap N k (D.stepFoam h') (StateSpace.foamMap N k (D.stepFoam h) x)
          else 0
        else 0 := fun r r₁ r' x => by
    simp only [t, LinearMap.coe_sum, Finset.sum_apply, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp [map_zsmul, smul_smul, mul_comm]
  clear_value t
  refine LinearMap.ext fun x => funext fun r'' => ?_
  simp only [hΦ, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply, Pi.zero_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  let T : D.State × Fin D.numCrossings × Fin D.numCrossings →
      StateSpace N k (D.resolution r''.1) := fun a =>
    if h : D.IsStepAt a.2.1 r.1 a.1 then
      if h' : D.IsStepAt a.2.2 a.1 r''.1 then
        (σ a.2.2 a.1 * σ a.2.1 r.1) •
          StateSpace.foamMap N k (D.stepFoam h') (StateSpace.foamMap N k (D.stepFoam h) (x r))
      else 0
    else 0
  have hT : ∑ a, T a = 0 := by
    let S := Finset.univ.filter fun a : D.State × Fin D.numCrossings × Fin D.numCrossings =>
      a.2.1 ≠ a.2.2 ∧ D.IsStepAt a.2.1 r.1 a.1 ∧ D.IsStepAt a.2.2 a.1 r''.1
    rw [← Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_]
    · refine Finset.sum_involution
        (fun a _ => (Function.update r.1 a.2.2 (r''.1 a.2.2), a.2.2, a.2.1)) (fun a ha => ?_)
        (fun a ha _ e => (Finset.mem_filter.1 ha).2.1
          (congrArg (fun b => b.2.1) e).symm) (fun a ha => ?_) fun a ha => ?_
      · obtain ⟨r₁, c, d⟩ := a
        obtain ⟨-, hcd, h, h'⟩ := Finset.mem_filter.1 ha
        obtain ⟨h₂, h₂', -⟩ := D.isStepAt_exchange hcd h h'
        dsimp only at hcd h h' h₂ h₂' ⊢
        have hsign : σ d r₁ * σ c r.1 =
            -(σ c (Function.update r.1 d (r''.1 d)) * σ d r.1) :=
          eq_neg_of_add_eq_zero_left (hσ hcd h h₂)
        have hmap := LinearMap.congr_fun (foamMap_stepFoam_comm N k hcd h h' h₂ h₂') (x r)
        simp only [LinearMap.comp_apply] at hmap
        simp only [T, dif_pos h, dif_pos h', dif_pos h₂, dif_pos h₂', hmap, hsign, neg_smul,
          neg_add_cancel]
      · obtain ⟨r₁, c, d⟩ := a
        obtain ⟨-, hcd, h, h'⟩ := Finset.mem_filter.1 ha
        obtain ⟨h₂, h₂', -⟩ := D.isStepAt_exchange hcd h h'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcd.symm, h₂, h₂'⟩
      · obtain ⟨r₁, c, d⟩ := a
        obtain ⟨-, hcd, h, h'⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, -, e⟩ := D.isStepAt_exchange hcd h h'
        exact Prod.ext e rfl
    · obtain ⟨r₁, c, d⟩ := a
      simp only [T]
      split_ifs with h h'
      · obtain rfl : c = d :=
          by_contra fun e => ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, h, h'⟩)
        have h0 := LinearMap.congr_fun (D.foamMap_stepFoam_comp (N := N) k h h') (x r)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        rw [h0, smul_zero]
      · rfl
      · rfl
  refine Eq.trans ?_ hT
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun r₁ hr₁ => ?_) fun r₁ => ?_
  · refine Finset.sum_eq_zero fun p _ => ?_
    simp only [T]
    split_ifs with h h'
    · refine absurd ⟨⟨r₁, ?_⟩, rfl⟩ hr₁
      rw [D.stateDegree_step h, r.2]
    · rfl
    · rfl
  · exact key r.1 r₁.1 r''.1 (x r)

open Classical in
/-- At a step the signed sum has the map of the step with its scalar as its only part. -/
theorem stepSum_single (σ : Fin D.numCrossings → D.State → ℤ) {i i' : ℤ}
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D.State // D.stateDegree r = i'})
    {c : Fin D.numCrossings} (h : D.IsStepAt c r.1 r'.1)
    (x : StateSpace N k (D.resolution r.1)) :
    (LinearMap.pi fun r' : {r : D.State // D.stateDegree r = i'} =>
        ∑ r : {r : D.State // D.stateDegree r = i}, (∑ c, if h : D.IsStepAt c r.1 r'.1 then
          σ c r.1 • StateSpace.foamMap N k (D.stepFoam h) else 0).comp
            (LinearMap.proj (φ := fun r : {r : D.State // D.stateDegree r = i} =>
              StateSpace N k (D.resolution r.1)) r))
      (Pi.single r x) r' = σ c r.1 • StateSpace.foamMap N k (D.stepFoam h) x := by
  simp only [LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single r (fun s _ hs => by simp [Pi.single_eq_of_ne hs])
    (fun hr => absurd (Finset.mem_univ r) hr), Pi.single_eq_same,
    Finset.sum_eq_single c (fun c' _ hc' => ?_) (fun hr => absurd (Finset.mem_univ c) hr),
    dif_pos h, LinearMap.smul_apply]
  rw [dif_neg fun hs => ?_, LinearMap.zero_apply]
  have h' := h.2
  have he : (r'.1 c : ℕ) = r.1 c := congrArg Fin.val (hs.1 c (Ne.symm hc'))
  split_ifs at h' <;> omega

end FurtherTheory
