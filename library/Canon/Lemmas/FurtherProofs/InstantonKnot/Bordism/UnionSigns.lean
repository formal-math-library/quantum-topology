/-
The signs on the parts of a composite and on the whole.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ModelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OrderedSigns

/-!
# Signs on composites

The ends of a composite and of its parts are put in order.  If the ends that meet come last and in
the same order, then coherent signs on the whole are products of coherent signs on the parts, up to
signs which depend on the degrees of the limits.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.exists_isGlued`: **the union law of signs** in a composite.
-/

open scoped Topology
open Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

/-- An order of the incoming ends and one of the outgoing ends tell ends of one sign apart. -/
private theorem eq_of_endSign_eq {ι κ α : Type} {r : ι → ℕ} {r' : κ → ℕ} (hr : Injective r)
    (hr' : Injective r') {e : α → ι ⊕ κ} (he : Injective e) {ε : α → ℝ}
    (hε : ∀ j, ε j = endSign ι κ (e j)) (j k : α) (h : ε j = ε k)
    (h' : Sum.elim r r' (e j) = Sum.elim r r' (e k)) : j = k := by
  rw [hε, hε] at h
  refine he ?_
  generalize e j = j at *
  generalize e k = k at *
  rcases j with j | j <;> rcases k with k | k
  · exact congrArg _ (hr h')
  · norm_num [endSign] at h
  · norm_num [endSign] at h
  · exact congrArg _ (hr' h')

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Fintype η]
  [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice}
  {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {m₁ : L.Model} {m₂ : R.Model} {s : L.Space → ℝ}
  {s' : R.Space → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → ℝ} {m : ι → X.Model}
  {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)} {P' : Family m₁.bundle Unit}
  {P'' : Family m₂.bundle Unit} {Q : ∀ i, Family (m i).bundle (Unit × Unit)} {a : ℝ} {ha : 0 ≤ a}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {o' : ∀ x, P'.Signs (m₁.ends.withLimits x)}
  {o'' : ∀ x, P''.Signs (m₂.ends.withLimits x)} {o : ∀ i x, (Q i).Signs ((m i).ends.withLimits x)}
  {r r' r₁ r₁' r₂ r₂'}

/-- **The union law of signs** in a composite in which the ends that meet come last and in the same
order. -/
theorem exists_isGlued (h : LongNeck.IsStretching l Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
      (fun i => (m i).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
        fun _ _ _ => ((), ()))
    (hQ : ∀ i, (Q i).IsCylindrical ((m i).outerEnds.late ha))
    (ho' : IsCoherent o₀ r₁ r₁' P' o') (ho'' : IsCoherent o₀ r₂ r₂' P'' o'')
    (ho : ∀ i, IsCoherent o₀ r r' (Q i) (o i)) (hr : Injective r) (hr' : Injective r')
    (hr₁ : Injective r₁) (hr₁' : Injective r₁') (hr₂ : Injective r₂) (hr₂' : Injective r₂')
    (hk : ∀ k j, r₁' (.inl k) < r₁' (.inr j)) (hi : ∀ i j, r₂ (.inl i) < r₂ (.inr j))
    (hj : ∀ j j', r₁' (.inr j) < r₁' (.inr j') → r₂ (.inr j) < r₂ (.inr j')) :
    ∃ (χ : ι → ℤˣ) (τ : (ι₁ ⊕ κ₁ → ZMod 2) → (ι₂ ⊕ κ₂ → ZMod 2) → ZMod 2 → ℤˣ),
      ∀ (x : ∀ k, (slice N₁ N₁' k).CriticalClass) (y : ∀ k, (slice N₂ N₂' k).CriticalClass)
        (l₁ l₂ : Unit)
        (B : ∀ k, {B // (Sum.elim (fun k => (K k).datum) (slice N₁ N₁') k).term.IsCritical B})
        (B' : ∀ k, {B // (Sum.elim (fun k => (K k).datum) (slice N₂ N₂') k).term.IsCritical B}),
        (∀ k, B (.inl k) = B' (.inl k)) →
        (∀ k, (⟦B (.inr k)⟧ : (slice N₁ N₁' k).CriticalClass) = x k) →
        (∀ k, (⟦B' (.inr k)⟧ : (slice N₂ N₂' k).CriticalClass) = y k) →
        ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂, Orientation.IsGlued l (fun i => (Y i).pieces (ImaginaryForm 4)
            (h.isGluedProblem i).left.isIdentification_imaginaryForms
            (h.isGluedProblem i).right.isIdentification_imaginaryForms)
          (fun i _ _ => χ i * τ (fun k => (Sum.elim N₁ N₁' k).degree (x k))
            (fun k => (Sum.elim N₂ N₂' k).degree (y k)) (∑ k, (K k).degree ⟦B (.inl k)⟧))
          (fun i => ((m i).outerEnds.late ha).nearSigns ((m i).outerSigns ha (o i)) (U₁ ×ˢ U₂)
            (LongNeck.outerLimits B B'))
          ((m₁.leftEnds.late ha).nearSigns (m₁.leftSigns ha o') U₁ B)
          ((m₂.rightEnds.late ha).nearSigns (m₂.rightSigns ha o'') U₂ B') := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  have := Fintype.ofFinite κ₁
  have := Fintype.ofFinite κ₂
  have hε {ι κ : Type} (k : ι ⊕ κ) : endSign ι κ k = 1 ∨ endSign ι κ k = -1 := by
    rcases k with k | k
    · exact .inr rfl
    · exact .inl rfl
  exact h.exists_isGlued_of_order (N := Sum.elim N₁ N₁') (N' := Sum.elim N₂ N₂') hQ (by simp) hε hε
    (r₁ := fun k => Sum.elim r₁ r₁' (leftOrder ι₁ κ₁ η η' k))
    (r₂ := fun k => Sum.elim r₂ r₂' (rightOrder ι₂ κ₂ η η' k))
    (r := fun k => Sum.elim r r' (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂ k))
    (eq_of_endSign_eq hr₁ hr₁' ((leftOrder ι₁ κ₁ η η').injective.comp Sum.inr_injective)
      (by rintro (k | k) <;> rfl))
    (eq_of_endSign_eq hr₂ hr₂' ((rightOrder ι₂ κ₂ η η').injective.comp Sum.inr_injective)
      (by rintro (k | k) <;> rfl))
    (eq_of_endSign_eq hr hr' (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂).injective
      (by rintro ((k | k) | (k | k)) <;> rfl))
    (fun j k => ⟨hj j k, fun h => lt_of_not_ge fun h' => h.not_ge <| h'.eq_or_lt.elim
      (fun h' => (congrArg (fun j => r₂ (.inr j)) (Sum.inr_injective (hr₁' h'))).le)
        fun h' => (hj _ _ h').le⟩)
    (by rintro (k | k) h; exacts [by norm_num [endSign] at h, hk k])
    (by rintro (k | k) h; exacts [hi k, by norm_num [endSign] at h])
    (ho'.leftSigns ha) (ho''.rightSigns ha) fun i => (ho i).outerSigns ha

end FurtherProofs.InstantonKnot.Bordism
