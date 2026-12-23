/-
The matrix of a composite over orbifolds, with signs which belong to two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CompositeMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedForms

/-!
# The matrix of a composite and two-forms

Self-dual two-forms on a composite with a long neck and on its parts agree.  If they choose the
signs of the solutions, then the numbers of solutions on the composite are sums of products of those
on the parts, without a further sign.

## Main result

* `FurtherProofs.Orbifold.Bordism.eventually_entries_eq_of_isOrientedBy`
-/

open scoped Topology
open Filter Function Set
open FurtherProofs.InstantonKnot (Orientation)
open FurtherProofs.Orbifold.LongNeck (AreGluedForms bothSigns)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [Fintype η]
  [IsEmpty η'] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq η]
  [Fintype η'] [DecidableEq η']
  {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice}
  {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {m₁ : L.Model} {m₂ : R.Model} {s : L.Space → ℝ}
  {s' : R.Space → ℝ} {ι : Type} {l : Filter ι} [l.NeBot] {ρ : ι → ℝ} {m : ι → X.Model}
  {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)} {P' : Family m₁.bundle Unit}
  {P'' : Family m₂.bundle Unit} {Q : ∀ i, Family (m i).bundle (Unit × Unit)} {a : ℝ} {ha : 0 ≤ a}
  {o' : ∀ x, P'.Signs (m₁.ends.withLimits x)} {o'' : ∀ x, P''.Signs (m₂.ends.withLimits x)}
  {o : ∀ i x, (Q i).Signs ((m i).ends.withLimits x)} {r : ι₁ ⊕ ι₂ → ℕ} {r' : κ₁ ⊕ κ₂ → ℕ}
  {r₁ : ι₁ ⊕ η' → ℕ} {r₁' : κ₁ ⊕ η → ℕ} {r₂ : ι₂ ⊕ η → ℕ} {r₂' : κ₂ ⊕ η' → ℕ}
  {DK : ∀ k, (K k).datum.NormalSigns} {D₁ : ∀ k, (slice N₁ N₁' k).NormalSigns}
  {D₂ : ∀ k, (slice N₂ N₂' k).NormalSigns}
  {DL : ∀ k, (slice (Sum.elim N₁ K') (Sum.elim N₁' K) k).NormalSigns}
  {DR : ∀ k, (slice (Sum.elim N₂ K) (Sum.elim N₂' K') k).NormalSigns}
  {D : ∀ k, (slice (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') k).NormalSigns}
  {w' : m₁.bundle.TwoForm} {w'' : m₂.bundle.TwoForm} {w : ∀ i, (m i).bundle.TwoForm}
  {q : (ι₁ ⊕ κ₁ → ZMod 2) → (ι₂ ⊕ κ₂ → ZMod 2) → ZMod 2 → ZMod 2}

/-- **The numbers of solutions on composites with long necks** are sums over the generators on the
neck of products of the numbers on the parts, if two-forms which agree choose the signs. -/
theorem eventually_entries_eq_of_isOrientedBy
    (h : LongNeck.IsStretching l Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
      (fun i => (m i).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
        fun _ _ _ => ((), ()))
    (hP' : P'.IsRegularOver m₁.ends (fun _ _ => ()) univ 0)
    (hP'' : P''.IsRegularOver m₂.ends (fun _ _ => ()) univ 0)
    (hQ : ∀ i, (Q i).IsCylindrical ((m i).outerEnds.late ha)) (hm' : P'.metric () = 1)
    (hm'' : P''.metric () = 1) (hm : ∀ i, (Q i).metric ((), ()) = 1)
    (ho' : IsCoherent r₁ r₁' P' o') (ho'' : IsCoherent r₂ r₂' P'' o'')
    (ho : ∀ i, IsCoherent r r' (Q i) (o i))
    (hL : ∀ k, HEq (bothSigns DK D₁ k) (DL (leftOrder ι₁ κ₁ η η' k)))
    (hR : ∀ k, HEq (bothSigns DK D₂ k) (DR (rightOrder ι₂ κ₂ η η' k)))
    (hD : ∀ k, HEq (bothSigns D₁ D₂ k) (D (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂ k)))
    (hDK : ∀ k B, (DK k).degree (.inl B) = (K k).degree ⟦B⟧)
    (hD₁ : ∀ k B, (D₁ k).degree (.inl B) = (Sum.elim N₁ N₁' k).degree ⟦B⟧)
    (hD₂ : ∀ k B, (D₂ k).degree (.inl B) = (Sum.elim N₂ N₂' k).degree ⟦B⟧)
    (hw' : m₁.ends.IsAtEnds (fun k => (DL k).unitForm) w')
    (hw'' : m₂.ends.IsAtEnds (fun k => (DR k).unitForm) w'')
    (hw : ∀ i, (m i).ends.IsAtEnds (fun k => (D k).unitForm) (w i))
    (hwY : ∀ᶠ i in l, AreGluedForms (Y i) w' w'' (w i))
    (hwo' : m₁.ends.IsOrientedBy DL (Sum.elim r₁ r₁') w' o')
    (hwo'' : m₂.ends.IsOrientedBy DR (Sum.elim r₂ r₂') w'' o'')
    (hwo : ∀ i, (m i).ends.IsOrientedBy D (Sum.elim r r') (w i) (o i))
    (hq : LongNeck.IsFormDegree (endSign ι₁ κ₁) (endSign ι₂ κ₂)
      (fun k => Sum.elim r₁ r₁' (leftOrder ι₁ κ₁ η η' k))
      (fun k => Sum.elim r₂ r₂' (rightOrder ι₂ κ₂ η η' k))
      (fun k => Sum.elim r r' (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂ k)) q)
    (x : ∀ i, (Sum.elim N₁ N₂ i).Generator) (y : ∀ k, (Sum.elim N₁' N₂' k).Generator) :
    ∀ᶠ i in l, entries (o i) ((Q i).problem fun _ _ => ((), ())) univ x y =
      Nat.card ((η → ℤˣ) ⧸ (m₁.leftEnds.late ha).neckSigns (m₂.rightEnds.late ha)) *
        ∑ s : ∀ k, (K k).Generator,
          (-1) ^ (q (Sum.elim (fun i => degrees x (.inl i)) fun k => degrees y (.inl k))
            (Sum.elim (fun i => degrees x (.inr i)) fun k => degrees y (.inr k))
              (∑ k, degrees s k)).val *
            (entries o' (P'.problem fun _ _ => ()) univ (Sum.rec (fun i => x (.inl i)) isEmptyElim)
              (Sum.rec (fun k => y (.inl k)) s) *
            entries o'' (P''.problem fun _ _ => ()) univ (Sum.rec (fun i => x (.inr i)) s)
              (Sum.rec (fun k => y (.inr k)) isEmptyElim)) := by
  have hK (k : η) := (K k).isMorse.isRegular
  have hN (k : ι₁ ⊕ κ₁) := (Sum.elim N₁ N₁' k).isMorse.isRegular
  have hN' (k : ι₂ ⊕ κ₂) := (Sum.elim N₂ N₂' k).isMorse.isRegular
  have h1 := (m₁.leftEnds.isShift_late ha).isOrientedBy
    (m₁.isReindexed_leftEnds.isOrientedBy hL (fun _ => rfl) hwo')
  have h2 := (m₂.rightEnds.isShift_late ha).isOrientedBy
    (m₂.isReindexed_rightEnds.isOrientedBy hR (fun _ => rfl) hwo'')
  have h3 (i : ι) := ((m i).outerEnds.isShift_late ha).isOrientedBy
    ((m i).isReindexed_outerEnds.isOrientedBy hD (fun _ => rfl) (hwo i))
  have h4 := (m₁.leftEnds.isShift_late ha).isAtEnds (m₁.isReindexed_leftEnds.isAtEnds hL hw')
  have h5 := (m₂.rightEnds.isShift_late ha).isAtEnds (m₂.isReindexed_rightEnds.isAtEnds hR hw'')
  have h6 (i : ι) := ((m i).outerEnds.isShift_late ha).isAtEnds
    ((m i).isReindexed_outerEnds.isAtEnds hD (hw i))
  refine (eventually_entries_eq h hP' hP'' ho' ho'' ho (χ := fun _ => 1)
    (τ := fun p p' t => (-1) ^ (q p p' t).val) (fun x y l₁ l₂ B B' hB hx hy => ?_) x y).mono
      fun i hi => ?_
  · obtain ⟨U₁, hU₁, U₂, hU₂, h7⟩ := h.exists_isGlued_of_isOrientedBy hK hN hN' hq hQ hm' hm'' hm h1
      h2 h3 h4 h5 h6 hwY l₁ l₂ hB
    have e₁ : (fun k => (D₁ k).degree (.inl (B (.inr k)))) = fun k => (Sum.elim N₁ N₁' k).degree
      (x k) := funext fun k => (hD₁ k _).trans (congrArg _ (hx k))
    have e₂ : (fun k => (D₂ k).degree (.inl (B' (.inr k)))) = fun k => (Sum.elim N₂ N₂' k).degree
      (y k) := funext fun k => (hD₂ k _).trans (congrArg _ (hy k))
    have e₃ : ∑ k, (DK k).degree (.inl (B (.inl k))) = ∑ k, (K k).degree ⟦B (.inl k)⟧ :=
      Finset.sum_congr rfl fun k _ => hDK k _
    refine ⟨U₁, hU₁, U₂, hU₂, (congrArg (fun χ => Orientation.IsGlued l _ χ _ _ _)
      (funext fun i => funext fun _ => funext fun _ => ?_)).mp h7⟩
    exact (congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (congr (congrArg₂ q e₁ e₂) e₃)).trans
      (one_mul _).symm
  · simpa only [one_mul] using hi

end FurtherProofs.Orbifold.Bordism
