/-
The signs on the parts of a composite over orbifolds and on the whole.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrderedSigns

/-!
# Signs on composites over orbifolds

The ends of a composite and of its parts are put in order.  Then coherent signs on the whole are
products of coherent signs on the parts, up to signs which depend on the degrees of the limits.

## Main definition

* `FurtherProofs.Orbifold.Bordism.IsDegree`: the functions of the degrees which give these signs.

## Main results

* `FurtherProofs.Orbifold.Bordism.exists_isDegree`: such functions exist if the ends that meet come
  last and in the same order.
* `FurtherProofs.Orbifold.Bordism.exists_isGlued`: **the union law of signs** in a composite.
-/

open scoped Topology
open Function
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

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

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [IsEmpty η'] [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  [Fintype η] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq η]
  {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice}
  {K : η → FloerSlice} {r : ι₁ ⊕ ι₂ → ℕ} {r' : κ₁ ⊕ κ₂ → ℕ} {r₁ : ι₁ ⊕ η' → ℕ} {r₁' : κ₁ ⊕ η → ℕ}
  {r₂ : ι₂ ⊕ η → ℕ} {r₂' : κ₂ ⊕ η' → ℕ}

variable (N₁ N₂ N₁' N₂' K r r' r₁ r₁' r₂ r₂') in
/-- Let the ends of a composite have the orders `r` and `r'`, and those of its parts the orders `r₁`,
`r₁'` and `r₂`, `r₂'`.  The function `q` of the degrees at the ends of the first part, of those at
the ends of the second part and of the sum of the degrees on the neck gives the signs of the
composite. -/
def IsDegree (c₁ c₂ : ZMod 2) (q : (ι₁ ⊕ κ₁ → ZMod 2) → (ι₂ ⊕ κ₂ → ZMod 2) → ZMod 2 → ZMod 2) :
    Prop :=
  LongNeck.IsDegree (endSign ι₁ κ₁) (endSign ι₂ κ₂)
    (fun k => Sum.elim r₁ r₁' (leftOrder ι₁ κ₁ η η' k))
    (fun k => Sum.elim r₂ r₂' (rightOrder ι₂ κ₂ η η' k))
    (fun k => Sum.elim r r' (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂ k)) K (Sum.elim N₁ N₁')
    (Sum.elim N₂ N₂') c₁ c₂ q

/-- **Such functions exist** if the ends that meet come last and in the same order. -/
theorem exists_isDegree (hr : Injective r) (hr' : Injective r') (hr₁ : Injective r₁)
    (hr₁' : Injective r₁') (hr₂ : Injective r₂) (hr₂' : Injective r₂')
    (hk : ∀ k j, r₁' (.inl k) < r₁' (.inr j)) (hi : ∀ i j, r₂ (.inl i) < r₂ (.inr j))
    (hj : ∀ j j', r₁' (.inr j) < r₁' (.inr j') → r₂ (.inr j) < r₂ (.inr j')) (c₁ c₂ : ZMod 2) :
    ∃ q, IsDegree N₁ N₂ N₁' N₂' K r r' r₁ r₁' r₂ r₂' c₁ c₂ q := by
  have hε {ι κ : Type} (k : ι ⊕ κ) : endSign ι κ k = 1 ∨ endSign ι κ k = -1 := by
    rcases k with k | k
    · exact .inr rfl
    · exact .inl rfl
  exact LongNeck.exists_isDegree hε hε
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
    (by rintro (k | k) h; exacts [hi k, by norm_num [endSign] at h]) _ _ _ c₁ c₂

variable {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {m₁ : L.Model} {m₂ : R.Model} {s : L.Space → ℝ}
  {s' : R.Space → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → ℝ} {m : ι → X.Model}
  {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)} {P' : Family m₁.bundle Unit}
  {P'' : Family m₂.bundle Unit} {Q : ∀ i, Family (m i).bundle (Unit × Unit)} {a : ℝ} {ha : 0 ≤ a}
  {o' : ∀ x, P'.Signs (m₁.ends.withLimits x)} {o'' : ∀ x, P''.Signs (m₂.ends.withLimits x)}
  {o : ∀ i x, (Q i).Signs ((m i).ends.withLimits x)}

/-- **The union law of signs** in a composite.  The parities on the parts are `c₁` and `c₂` plus the
sums of the degrees. -/
theorem exists_isGlued (h : LongNeck.IsStretching l Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
      (fun i => (m i).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
        fun _ _ _ => ((), ()))
    (hQ : ∀ i, (Q i).IsCylindrical ((m i).outerEnds.late ha)) (ho' : IsCoherent r₁ r₁' P' o')
    (ho'' : IsCoherent r₂ r₂' P'' o'') (ho : ∀ i, IsCoherent r r' (Q i) (o i))
    {q : ZMod 2 → ZMod 2 → (ι₁ ⊕ κ₁ → ZMod 2) → (ι₂ ⊕ κ₂ → ZMod 2) → ZMod 2 → ZMod 2}
    (hq : ∀ c₁ c₂, IsDegree N₁ N₂ N₁' N₂' K r r' r₁ r₁' r₂ r₂' c₁ c₂ (q c₁ c₂)) :
    ∃ (χ : ι → ℤˣ) (c₁ c₂ : ZMod 2),
      (m₁.leftEnds.late ha).HasParity P' (fun x => c₁ + ∑ k, (K k).degree (x (.inl k)) +
        ∑ k, (Sum.elim N₁ N₁' k).degree (x (.inr k))) ∧
      (m₂.rightEnds.late ha).HasParity P'' (fun x => c₂ + ∑ k, (K k).degree (x (.inl k)) +
        ∑ k, (Sum.elim N₂ N₂' k).degree (x (.inr k))) ∧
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
          (fun i _ _ => χ i * (-1) ^ (q c₁ c₂ (fun k => (Sum.elim N₁ N₁' k).degree (x k))
            (fun k => (Sum.elim N₂ N₂' k).degree (y k)) (∑ k, (K k).degree ⟦B (.inl k)⟧)).val)
          (fun i => ((m i).outerEnds.late ha).nearSigns ((m i).outerSigns ha (o i)) (U₁ ×ˢ U₂)
            (LongNeck.outerLimits B B'))
          ((m₁.leftEnds.late ha).nearSigns (m₁.leftSigns ha o') U₁ B)
          ((m₂.rightEnds.late ha).nearSigns (m₂.rightSigns ha o'') U₂ B') :=
  h.exists_isGlued_of_isDegree (N := Sum.elim N₁ N₁') (N' := Sum.elim N₂ N₂') hQ hq
    (ho'.leftSigns ha) (ho''.rightSigns ha) fun i => (ho i).outerSigns ha

end FurtherProofs.Orbifold.Bordism
