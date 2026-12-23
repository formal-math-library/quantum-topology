/-
The parities of flattenings along closed normal paths that turn back.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening

/-!
# Parities along closed normal paths that turn back

A strong flattening has parity zero along every closed normal path that leaves each tetrahedron by
another triangle than the one by which it entered.  A path may also turn back: then it passes no
edge of that tetrahedron.  The three parity parameters at a vertex of a tetrahedron add up to one,
so an excursion through a triangle and back changes the parity along a path.  Hence the parity along
a path that turns back is the number of its turnings, and no flattenings have parity zero along all
closed normal paths, those that turn back included.

## Main results

* `FurtherNotions.Agreement.forall_parityAlong_eq_zero_iff`
* `FurtherNotions.Agreement.exists_parityAlong_eq_one`
-/

namespace FurtherNotions.Agreement

open FlattenedBloch StrongFlattening

variable {K : OrderedGluing}

/-- The parity along a closed normal path: the sum of the parity parameters of the edges passed.  A
passage that leaves a tetrahedron by its entry triangle passes no edge. -/
def parityAlong (F : Fin K.numTet → Flattening) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) : ZMod 2 :=
  ∑ k with (γ k).2.1 ≠ (γ k).2.2, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2

/-- The number of passages of a closed normal path that turn back. -/
def turns {m : ℕ} (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) : ℕ :=
  Finset.card {k | (γ k).2.1 = (γ k).2.2}

/-- The parity along a path that never turns back is the sum over all passages. -/
theorem parityAlong_eq_sum (F : Fin K.numTet → Flattening) {m : ℕ}
    {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} (h : ∀ k, (γ k).2.1 ≠ (γ k).2.2) :
    parityAlong F γ = ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 := by
  rw [parityAlong, Finset.filter_true_of_mem fun k _ => h k]

/-- **Paths that turn back.** The parity is zero along every closed normal path that never turns
back exactly when along every closed normal path it is the number of turnings modulo two. -/
theorem forall_parityAlong_eq_zero_iff (F : Fin K.numTet → Flattening) :
    (∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
      (∀ k, (γ k).2.1 ≠ (γ k).2.2) → parityAlong F γ = 0) ↔
    ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
      parityAlong F γ = turns γ := by
  constructor
  · intro h m γ hγ
    obtain ⟨ε, hε⟩ := K.orientable
    have he : K.IsOrientation fun t => (ε t : ℤ) :=
      ⟨fun t => (Int.units_eq_one_or (ε t)).imp (congrArg Units.val) (congrArg Units.val),
        fun f => by simpa using congrArg Units.val (hε f)⟩
    have hs := sum_eq_zero_of_forall_noBacktrack (σ := K.partner) (ctx := Prod.fst)
      (Q := fun x : Fin K.numTet × Fin 4 => sideExponent (F x.1) x.2) K.partner_ne
      K.partner_partner (fun m γ hγ => by
        have hij : ∀ k, (γ k).1.2 ≠ (γ k).2.2 := fun k hij => (hγ k).2.1 (Prod.ext (hγ k).1 hij)
        have hn : K.IsNormalPath fun k => ((γ k).1.1, (γ k).1.2, (γ k).2.2) := fun k => by
          rw [finRotate_apply, show ((γ k).1.1, (γ k).2.2) = (γ k).2 from Prod.ext (hγ k).1 rfl]
          exact (hγ k).2.2
        have hz := h m _ hn hij
        rw [parityAlong_eq_sum F hij] at hz
        simp only [edgeParity_eq _ (hij _)] at hz
        rw [Finset.sum_add_distrib, sum_sides_eq_zero he hn, add_zero] at hz
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hz
        rw [← (hγ k).1, CharTwo.sub_eq_add, add_comm])
      m (fun k => ((γ k).1, (γ k).2.2)) fun k => by rw [hγ k, finRotate_apply]
    have hz : ∑ k, (sideExponent (F (γ k).1) (γ k).2.1 + sideExponent (F (γ k).1) (γ k).2.2) =
        0 := by
      rw [Finset.sum_sub_distrib, CharTwo.sub_eq_add, add_comm] at hs
      rw [Finset.sum_add_distrib, ← hs]
      refine congrArg (· + _) (Eq.trans ?_ (Finset.sum_congr rfl fun k _ => by
        rw [hγ k, finRotate_apply]))
      exact (Equiv.sum_comp (Equiv.addRight 1) fun k => sideExponent (F (γ k).1) (γ k).2.1).symm
    rw [← CharTwo.add_eq_zero, parityAlong, turns, Finset.natCast_card_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    have hsum := congrArg₂ (· + ·) hz (sum_sides_eq_zero he hγ)
    rw [← Finset.sum_add_distrib, add_zero] at hsum
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hsum
    by_cases hk : (γ k).2.1 = (γ k).2.2
    · simp [hk, CharTwo.add_self_eq_zero]
    · simp [hk, edgeParity_eq]
  · intro h m γ hγ hne
    rw [h m γ hγ, turns, Finset.filter_false_of_mem fun k _ => hne k]
    rfl

/-- **No flattenings have parity zero along all closed normal paths**, as soon as those that turn
back are admitted: around a vertex of a tetrahedron, with three turnings, the parity is one. -/
theorem exists_parityAlong_eq_one (F : Fin K.numTet → Flattening) (t : Fin K.numTet) :
    ∃ γ : Fin 6 → Fin K.numTet × Fin 4 × Fin 4, K.IsNormalPath γ ∧ parityAlong F γ = 1 := by
  let turn : Fin 4 → Fin K.numTet × Fin 4 × Fin 4 := fun i =>
    ((K.partner (t, i)).1, (K.partner (t, i)).2, (K.partner (t, i)).2)
  refine ⟨![(t, 0, 1), turn 1, (t, 1, 2), turn 2, (t, 2, 0), turn 0], fun k => ?_, ?_⟩
  · fin_cases k <;> simp [turn, K.partner_partner]
  · have h : ∀ p q : ZMod 2, p + q + (p + q + 1) = 1 := by decide
    rw [parityAlong, Finset.sum_filter]
    rw [Fin.sum_univ_six]
    simp [turn, Flattening.edgeParity, edgePair, Flattening.parity]
    exact h _ _

end FurtherNotions.Agreement
