/-
The signs on long necks over orbifolds for all orders of the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SignLaw
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Matrix

/-!
# Signs on long necks over orbifolds and orders of the ends

Two four-orbifolds are joined in long necks, and the ends of the parts and of the whole are put in
order.  Then coherent signs on the whole are products of coherent signs on the parts, up to signs
which depend on the degrees of the limits.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.IsDegree`: the functions of the degrees which give these signs.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_isDegree`: such functions exist if the ends that meet come
  last and in the same order.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.exists_isGlued_of_isDegree`: **the union law of
  signs**.
-/

open scoped ContDiff Topology
open Function Module
open FurtherProofs.InstantonKnot
  (ImaginaryForm Orientation exists_unionDegree laterSum)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

section Degree

variable {η κ κ' : Type*} [Fintype η] [Fintype κ] [Fintype κ'] [DecidableEq η] [DecidableEq κ]
  [DecidableEq κ']

/-- Two four-orbifolds with the ends `η ⊕ κ` and `η ⊕ κ'` in the orders `r₁` and `r₂` are joined at
the ends `η`, and `r` is the order of the other ends.  The function `q` of the degrees at the other
ends and of the sum of the degrees at the joined ends gives the signs on the whole, if the parities on
the halves are `c₁` and `c₂` plus the sums of the degrees. -/
def IsDegree (ε : κ → ℝ) (ε' : κ' → ℝ) (r₁ : η ⊕ κ → ℕ) (r₂ : η ⊕ κ' → ℕ) (r : κ ⊕ κ' → ℕ)
    (K : η → FloerSlice) (N : κ → FloerSlice) (N' : κ' → FloerSlice) (c₁ c₂ : ZMod 2)
    (q : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2) : Prop :=
  IsUnionDegree ε ε' r₁ r₂ r (fun k => (K k).degree) (fun k => (N k).degree)
    (fun k => (N' k).degree)
    (fun x => c₁ + ∑ k, (K k).degree (x (.inl k)) + ∑ k, (N k).degree (x (.inr k)))
    (fun x => c₂ + ∑ k, (K k).degree (x (.inl k)) + ∑ k, (N' k).degree (x (.inr k)))
    fun z x y => q (fun k => (N k).degree (x k)) (fun k => (N' k).degree (y k))
      (∑ k, (K k).degree (z k))

variable {ε : κ → ℝ} {ε' : κ' → ℝ} {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}

/-- The sum of the degrees if the class at one end is changed. -/
theorem sum_update {κ : Type*} [Fintype κ] [DecidableEq κ] {N : κ → Type*}
    (d : ∀ k, N k → ZMod 2) (x : ∀ k, N k) (k : κ) (t : N k) :
    ∑ j, d j (update x k t j) = ∑ j, d j (x j) + (d k (x k) + d k t) := by
  rw [Finset.sum_congr rfl fun j _ => apply_update d x k t j,
    Finset.sum_update_of_mem (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun j => d j (x j)) (Finset.mem_univ k),
    Finset.sdiff_singleton_eq_erase, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add, add_comm]

/-- Such functions exist if the joined ends come last and in the same order. -/
theorem exists_isDegree (hε : ∀ k, ε k = 1 ∨ ε k = -1) (hε' : ∀ k, ε' k = 1 ∨ ε' k = -1)
    (h₁ : ∀ j k, ε j = ε k → r₁ (.inr j) = r₁ (.inr k) → j = k)
    (h₂ : ∀ j k, ε' j = ε' k → r₂ (.inr j) = r₂ (.inr k) → j = k)
    (hr : ∀ j k, Sum.elim ε ε' j = Sum.elim ε ε' k → r j = r k → j = k)
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hl₁ : ∀ k, ε k = 1 → ∀ j, r₁ (.inr k) < r₁ (.inl j))
    (hl₂ : ∀ k, ε' k = -1 → ∀ j, r₂ (.inr k) < r₂ (.inl j)) (K : η → FloerSlice)
    (N : κ → FloerSlice) (N' : κ' → FloerSlice) (c₁ c₂ : ZMod 2) :
    ∃ q, IsDegree ε ε' r₁ r₂ r K N N' c₁ c₂ q := by
  obtain ⟨q, hq⟩ := exists_unionDegree hε hε' h₁ h₂ hr hη hl₁ hl₂ c₁ c₂
  have h0 (a b : ZMod 2) : a + (a + b) = b := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine ⟨q, fun z x y k t => ?_, fun z x y k t => ?_, fun z x y k t => ?_⟩
  · rw [sum_update fun k => (K k).degree]
    exact (hq _ _ _ _).1 k
  · have h1 : (fun j => (N j).degree (update x k t j)) =
        update (fun j => (N j).degree (x j)) k ((N k).degree t) :=
      funext fun j => apply_update (fun j => (N j).degree) x k t j
    have h2 := (hq (fun j => (K j).degree (z j)) (fun j => (N j).degree (x j))
      (fun j => (N' j).degree (y j)) ((N k).degree (x k) + (N k).degree t)).2.1 k
    rw [h0] at h2
    rw [h1]
    exact h2
  · have h1 : (fun j => (N' j).degree (update y k t j)) =
        update (fun j => (N' j).degree (y j)) k ((N' k).degree t) :=
      funext fun j => apply_update (fun j => (N' j).degree) y k t j
    have h2 := (hq (fun j => (K j).degree (z j)) (fun j => (N j).degree (x j))
      (fun j => (N' j).degree (y j)) ((N' k).degree (y k) + (N' k).degree t)).2.2 k
    rw [h0] at h2
    rw [h1]
    exact h2

end Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {ρ : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)} {η κ κ' : Type*} {K : η → FloerSlice}
  {N : κ → FloerSlice} {N' : κ' → FloerSlice} {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  {W' : F'.Ends (Sum.elim (fun k => (K k).datum) fun k => (N k).datum) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun k => (K k).datum) fun k => (N' k).datum)
    (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim (fun k => (N k).datum) fun k => (N' k).datum) (Sum.elim ε ε')}
  {Q' : Family F' Λ'} {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')}
  {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **The union law of signs** for a function `q` of the degrees.  Here the parities on the halves are
`c₁` and `c₂` plus the sums of the degrees. -/
theorem IsStretching.exists_isGlued_of_isDegree [l.NeBot] [Fintype η] [Fintype κ] [Fintype κ']
    [DecidableEq η] [DecidableEq κ] [DecidableEq κ']
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hQ : ∀ i, (Q i).IsCylindrical (W i)) {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
    {q : ZMod 2 → ZMod 2 → (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2}
    (hq : ∀ c₁ c₂, IsDegree ε ε' r₁ r₂ r K N N' c₁ c₂ (q c₁ c₂))
    {oK : ∀ k, (K k).datum.Signs} {oN : ∀ k, (N k).datum.Signs} {oN' : ∀ k, (N' k).datum.Signs}
    {o' : ∀ x, Q'.Signs (W'.withLimits x)} {o'' : ∀ x, Q''.Signs (W''.withLimits x)}
    {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
    (ho' : W'.IsCoherent r₁ (Sum.rec (fun k => (K k).degree) fun k => (N k).degree)
      (Sum.rec oK oN) Q' o')
    (ho'' : W''.IsCoherent r₂ (Sum.rec (fun k => (K k).degree) fun k => (N' k).degree)
      (Sum.rec oK oN') Q'' o'')
    (ho : ∀ i, (W i).IsCoherent r (Sum.rec (fun k => (N k).degree) fun k => (N' k).degree)
      (Sum.rec oN oN') (Q i) (o i)) :
    ∃ (χ : ι → ℤˣ) (c₁ c₂ : ZMod 2),
      W'.HasParity Q' (fun x => c₁ + ∑ k, (K k).degree (x (.inl k)) +
        ∑ k, (N k).degree (x (.inr k))) ∧
      W''.HasParity Q'' (fun x => c₂ + ∑ k, (K k).degree (x (.inl k)) +
        ∑ k, (N' k).degree (x (.inr k))) ∧
      ∀ (x : ∀ k, (N k).datum.CriticalClass) (y : ∀ k, (N' k).datum.CriticalClass) (l₁ : Λ')
        (l₂ : Λ'') (B : ∀ k, {B // (Sum.elim (fun k => (K k).datum)
          (fun k => (N k).datum) k).term.IsCritical B})
        (B' : ∀ k, {B // (Sum.elim (fun k => (K k).datum)
          (fun k => (N' k).datum) k).term.IsCritical B}),
        (∀ k, B (.inl k) = B' (.inl k)) →
        (∀ k, (⟦B (.inr k)⟧ : (N k).datum.CriticalClass) = x k) →
        (∀ k, (⟦B' (.inr k)⟧ : (N' k).datum.CriticalClass) = y k) →
        ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂, Orientation.IsGlued l
          (fun i => (X i).pieces (ImaginaryForm 4)
            (h.isGluedProblem i).left.isIdentification_imaginaryForms
            (h.isGluedProblem i).right.isIdentification_imaginaryForms)
          (fun i _ _ => χ i * (-1) ^ (q c₁ c₂ (fun k => (N k).degree (x k))
            (fun k => (N' k).degree (y k)) (∑ k, (K k).degree ⟦B (.inl k)⟧)).val)
          (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B'))
          (W'.nearSigns o' U₁ B) (W''.nearSigns o'' U₂ B') := by
  obtain ⟨c₁, hc₁⟩ := W'.exists_hasParity_sum h.isCylindrical_left
    (by rintro (k | k); exacts [(K k).isRegular, (N k).isRegular])
    (d := Sum.rec (fun k => (K k).degree) fun k => (N k).degree)
    (by rintro (k | k); exacts [(K k).hasParity_cylinder, (N k).hasParity_cylinder])
  obtain ⟨c₂, hc₂⟩ := W''.exists_hasParity_sum h.isCylindrical_right
    (by rintro (k | k); exacts [(K k).isRegular, (N' k).isRegular])
    (d := Sum.rec (fun k => (K k).degree) fun k => (N' k).degree)
    (by rintro (k | k); exacts [(K k).hasParity_cylinder, (N' k).hasParity_cylinder])
  simp only [Fintype.sum_sum_type, ← add_assoc] at hc₁ hc₂
  obtain ⟨χ, hχ, h1⟩ := h.exists_isGlued hQ (fun k => (K k).isRegular)
    (fun k => (N k).isRegular) (fun k => (N' k).isRegular) h.isCylindrical_left.isStraight
    h.isCylindrical_right.isStraight (fun i => (hQ i).isStraight) (fun k => (K k).hasParity_cylinder)
    (fun k => (N k).hasParity_cylinder) (fun k => (N' k).hasParity_cylinder) ho' ho'' ho hc₁ hc₂
    (hq c₁ c₂)
  refine ⟨fun i => ⟨χ i, χ i, hχ i, hχ i⟩, c₁, c₂, hc₁, hc₂, fun x y l₁ l₂ B B' hB hx hy => ?_⟩
  obtain rfl : (fun k => ⟦B (.inr k)⟧) = x := funext hx
  obtain rfl : (fun k => ⟦B' (.inr k)⟧) = y := funext hy
  exact h1 l₁ l₂ B B' hB

end FurtherProofs.Orbifold.LongNeck
