/-
The signs on long necks for all orders of the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SignLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.SliceParity

/-!
# Signs on long necks and orders of the ends

Two four-manifolds are joined in long necks, and the ends of the parts and of the whole are put in
order.  If the ends that meet come last and in the same order, then coherent signs on the whole are
products of coherent signs on the parts, up to signs which depend on the degrees of the limits.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isGlued_of_order`
-/

open scoped ContDiff Topology
open Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

section Degree

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The function for a union depends on the degrees of the limits alone. -/
private theorem exists_isUnionDegree [Fintype η] [Fintype κ] [Fintype κ'] [DecidableEq η]
    [DecidableEq κ] [DecidableEq κ'] (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (hε' : ∀ k, ε' k = 1 ∨ ε' k = -1) {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
    (h₁ : ∀ j k, ε j = ε k → r₁ (.inr j) = r₁ (.inr k) → j = k)
    (h₂ : ∀ j k, ε' j = ε' k → r₂ (.inr j) = r₂ (.inr k) → j = k)
    (hr : ∀ j k, Sum.elim ε ε' j = Sum.elim ε ε' k → r j = r k → j = k)
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hl₁ : ∀ k, ε k = 1 → ∀ j, r₁ (.inr k) < r₁ (.inl j))
    (hl₂ : ∀ k, ε' k = -1 → ∀ j, r₂ (.inr k) < r₂ (.inl j)) (dK : ∀ k, (K k).CriticalClass → ZMod 2)
    (dN : ∀ k, (N k).CriticalClass → ZMod 2) (dN' : ∀ k, (N' k).CriticalClass → ZMod 2)
    (c₁ c₂ : ZMod 2) : ∃ q : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2,
      IsUnionDegree ε ε' r₁ r₂ r dK dN dN'
        (fun x => c₁ + ∑ j, dK j (x (.inl j)) + ∑ j, dN j (x (.inr j)))
        (fun x => c₂ + ∑ j, dK j (x (.inl j)) + ∑ j, dN' j (x (.inr j)))
        fun z x y => q (fun k => dN k (x k)) (fun k => dN' k (y k)) (∑ k, dK k (z k)) := by
  obtain ⟨q, hq⟩ := exists_unionDegree hε hε' h₁ h₂ hr hη hl₁ hl₂ c₁ c₂
  have h0 (a b : ZMod 2) : a + (a + b) = b := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine ⟨q, fun z x y k t => ?_, fun z x y k t => ?_, fun z x y k t => ?_⟩
  · have h1 := (hq (fun j => dK j (z j)) (fun j => dN j (x j)) (fun j => dN' j (y j))
      (dK k (z k) + dK k t)).1 k
    have h2 : ∑ j, dK j (update z k t j) = ∑ j, dK j (z j) + (dK k (z k) + dK k t) := by
      rw [Finset.sum_congr rfl fun j _ => apply_update (fun j => dK j) z k t j,
        Finset.sum_update_of_mem (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun j => dK j (z j)) (Finset.mem_univ k),
        Finset.sdiff_singleton_eq_erase, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add,
        add_comm]
    rw [h2, h1]
  · have h1 := (hq (fun j => dK j (z j)) (fun j => dN j (x j)) (fun j => dN' j (y j))
      (dN k (x k) + dN k t)).2.1 k
    rw [h0] at h1
    have h2 : (fun j => dN j (update x k t j)) = update (fun j => dN j (x j)) k (dN k t) :=
      funext fun j => apply_update (fun j => dN j) x k t j
    rw [h2, h1]
  · have h1 := (hq (fun j => dK j (z j)) (fun j => dN j (x j)) (fun j => dN' j (y j))
      (dN' k (y k) + dN' k t)).2.2 k
    rw [h0] at h1
    have h2 : (fun j => dN' j (update y k t j)) = update (fun j => dN' j (y j)) k (dN' k t) :=
      funext fun j => apply_update (fun j => dN' j) y k t j
    rw [h2, h1]

end Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {ρ : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)}
  {η κ κ' : Type*} {K : η → FloerSlice} {N : κ → FloerSlice} {N' : κ' → FloerSlice} {ε : κ → ℝ}
  {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  {W' : F'.Ends (Sum.elim (fun k => (K k).datum) fun k => (N k).datum) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun k => (K k).datum) fun k => (N' k).datum)
    (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim (fun k => (N k).datum) fun k => (N' k).datum) (Sum.elim ε ε')}
  {Q' : Family F' Λ'} {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')}
  {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **The union law of signs** for all orders of the ends in which the ends that meet come last. -/
theorem IsStretching.exists_isGlued_of_order [l.NeBot] [Fintype η] [Fintype κ] [Fintype κ']
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hQ : ∀ i, (Q i).IsCylindrical (W i)) (hE : finrank ℝ E = 4) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (hε' : ∀ k, ε' k = 1 ∨ ε' k = -1) {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
    (h₁ : ∀ j k, ε j = ε k → r₁ (.inr j) = r₁ (.inr k) → j = k)
    (h₂ : ∀ j k, ε' j = ε' k → r₂ (.inr j) = r₂ (.inr k) → j = k)
    (hr : ∀ j k, Sum.elim ε ε' j = Sum.elim ε ε' k → r j = r k → j = k)
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hl₁ : ∀ k, ε k = 1 → ∀ j, r₁ (.inr k) < r₁ (.inl j))
    (hl₂ : ∀ k, ε' k = -1 → ∀ j, r₂ (.inr k) < r₂ (.inl j))
    {oK : ∀ k, (K k).datum.Signs} {oN : ∀ k, (N k).datum.Signs} {oN' : ∀ k, (N' k).datum.Signs}
    {o' : ∀ x, Q'.Signs (W'.withLimits x)} {o'' : ∀ x, Q''.Signs (W''.withLimits x)}
    {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
    (ho' : W'.IsCoherent r₁ (Sum.rec (fun k => (K k).degree) fun k => (N k).degree)
      (Sum.rec oK oN) Q' o')
    (ho'' : W''.IsCoherent r₂ (Sum.rec (fun k => (K k).degree) fun k => (N' k).degree)
      (Sum.rec oK oN') Q'' o'')
    (ho : ∀ i, (W i).IsCoherent r (Sum.rec (fun k => (N k).degree) fun k => (N' k).degree)
      (Sum.rec oN oN') (Q i) (o i)) :
    ∃ (χ : ι → ℤˣ) (τ : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ℤˣ),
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
          (fun i _ _ => χ i * τ (fun k => (N k).degree (x k)) (fun k => (N' k).degree (y k))
            (∑ k, (K k).degree ⟦B (.inl k)⟧))
          (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B'))
          (W'.nearSigns o' U₁ B) (W''.nearSigns o'' U₂ B') := by
  classical
  obtain ⟨c₁, hc₁⟩ := W'.exists_hasParity_sum
    (by rintro (k | k); exacts [(K k).isRegular, (N k).isRegular])
    (d := Sum.rec (fun k => (K k).degree) fun k => (N k).degree)
    (by rintro (k | k); exacts [(K k).intCast_hessianFlow, (N k).intCast_hessianFlow])
    h.isCylindrical_left.isAdapted h.isCylindrical_left.posDef
  obtain ⟨c₂, hc₂⟩ := W''.exists_hasParity_sum
    (by rintro (k | k); exacts [(K k).isRegular, (N' k).isRegular])
    (d := Sum.rec (fun k => (K k).degree) fun k => (N' k).degree)
    (by rintro (k | k); exacts [(K k).intCast_hessianFlow, (N' k).intCast_hessianFlow])
    h.isCylindrical_right.isAdapted h.isCylindrical_right.posDef
  simp only [Fintype.sum_sum_type, ← add_assoc] at hc₁ hc₂
  obtain ⟨q, hq⟩ := exists_isUnionDegree hε hε' h₁ h₂ hr hη hl₁ hl₂ (fun k => (K k).degree)
    (fun k => (N k).degree) (fun k => (N' k).degree) c₁ c₂
  obtain ⟨χ, hχ, h1⟩ := h.exists_isGlued hQ hE (by simp) (fun k => (K k).isRegular)
    (fun k => (N k).isRegular) (fun k => (N' k).isRegular) h.isCylindrical_left.posDef
    h.isCylindrical_right.posDef (fun i => (hQ i).posDef) (fun k => (K k).hasParity_cylinder)
    (fun k => (N k).hasParity_cylinder) (fun k => (N' k).hasParity_cylinder) ho' ho'' ho hc₁ hc₂ hq
  refine ⟨fun i => ⟨χ i, χ i, hχ i, hχ i⟩,
    fun a b t => ⟨(-1) ^ (q a b t).val, _, neg_one_pow_mul_self _, neg_one_pow_mul_self _⟩,
    fun x y l₁ l₂ B B' hB hx hy => ?_⟩
  obtain rfl : (fun k => ⟦B (.inr k)⟧) = x := funext hx
  obtain rfl : (fun k => ⟦B' (.inr k)⟧) = y := funext hy
  exact h1 l₁ l₂ B B' hB

end FurtherProofs.InstantonKnot.LongNeck
