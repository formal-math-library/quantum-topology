/-
The strong flattenings of labelled 3-cycles are those of the library.
-/
import Canon.Lemmas.Checks.Bloch.AdmissibleFlattenings
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.FurtherNotions.Agreement.StrongFlattening

/-!
# Strong flattenings of labelled 3-cycles

A strong flattening of a labelled 3-cycle is a strong flattening of its ordered gluing by
flattenings of the cross-ratios that the labels give.

## Main results

* `FurtherNotions.LabelledCycle.isStrongFlattening_iff`
-/

noncomputable section

open FlattenedBloch StrongFlattening
open scoped LinearAlgebra.Projectivization

namespace FurtherNotions.LabelledCycle

section Gluing

variable {K : OrderedGluing} {ε : Fin K.numTet → ℤ}

/-- The log-parameter along a closed normal path in the link of a vertex is the sum of the
differences of the logarithms at the two sides of each passage. -/
theorem linkLogParam_eq_sum (hε : K.IsOrientation ε) (F : Fin K.numTet → Flattening) {m : ℕ}
    {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} {a : Fin m → Fin 4} (hγ : K.IsLinkCurve γ a) :
    linkLogParam K ε F γ a =
      ∑ k, (sideLog (F (γ k).1) (a k) (γ k).2.2 - sideLog (F (γ k).1) (a k) (γ k).2.1) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hi, l, hl, -⟩ := hγ.2 k
  by_cases h : (γ k).2.1 = (γ k).2.2
  · rw [h, sub_self, OrderedGluing.cornerSign]
    simp
  · rw [cornerSign_smul_smul (hε.1 _), cornerSign_smul_edgeParam _ hi
      (hl ▸ Fin.succAbove_ne _ _) h]

/-- **Paths that turn back, for log-parameters.** If the log-parameter is zero along every closed
normal path in the link of a vertex that never turns back, it is zero along all of them. -/
theorem linkLogParam_eq_zero (hε : K.IsOrientation ε) (F : Fin K.numTet → Flattening)
    (h : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4),
      K.IsLinkCurve γ a → (∀ k, (γ k).2.1 ≠ (γ k).2.2) → linkLogParam K ε F γ a = 0)
    {m : ℕ} {γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4} {a : Fin (m + 1) → Fin 4}
    (hγ : K.IsLinkCurve γ a) : linkLogParam K ε F γ a = 0 := by
  choose hi l hl hl' using hγ.2
  have hs := sum_eq_zero_of_forall_noBacktrack
    (σ := fun x : (Fin K.numTet × Fin 4) × Fin 3 => (K.partner x.1, x.2))
    (ctx := fun x => (x.1.1, x.1.2.succAbove x.2))
    (Q := fun x => sideLog (F x.1.1) (x.1.2.succAbove x.2) x.1.2)
    (fun x hx => K.partner_ne x.1 (congrArg Prod.fst hx))
    (fun x => Prod.ext (K.partner_partner x.1) rfl) (fun m γ hγ => by
      have ht : ∀ k, (γ k).1.1.1 = (γ k).2.1.1 := fun k => (Prod.ext_iff.1 (hγ k).1).1
      have ha : ∀ k, (γ k).1.1.2.succAbove (γ k).1.2 = (γ k).2.1.2.succAbove (γ k).2.2 :=
        fun k => (Prod.ext_iff.1 (hγ k).1).2
      have hij : ∀ k, (γ k).1.1.2 ≠ (γ k).2.1.2 := fun k hij => (hγ k).2.1
        (Prod.ext (Prod.ext (ht k) hij) (Fin.succAbove_right_injective (by rw [ha k, hij])))
      have hc : K.IsLinkCurve (fun k => ((γ k).1.1.1, (γ k).1.1.2, (γ k).2.1.2))
          fun k => (γ k).1.1.2.succAbove (γ k).1.2 :=
        ⟨fun k => by
          rw [finRotate_apply, ht k]
          exact (Prod.ext_iff.1 (hγ k).2.2).1,
        fun k => ⟨Fin.succAbove_ne _ _, (γ k).2.2, ha k,
          congrArg (fun l => (γ (k + 1)).1.1.2.succAbove l)
            (Prod.ext_iff.1 (hγ k).2.2).2.symm⟩⟩
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
        ((linkLogParam_eq_sum hε F hc).symm.trans (h m _ _ hc hij))
      rw [← ht k, ← ha k])
    m (fun k => (((γ k).1, (γ k).2.2), l k)) fun k => by
      have h₁ := hγ.1 k
      rw [finRotate_apply] at h₁
      rw [h₁, ← hl (k + 1), ← hl' k]
  rw [linkLogParam_eq_sum hε F hγ, ← hs, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => by rw [← hl k]) ?_
  rw [← Equiv.sum_comp (Equiv.addRight 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ := hγ.1 k
  rw [finRotate_apply] at h₁
  rw [h₁, ← hl' k]
  rfl

end Gluing

/-- **Strong flattenings of a labelled 3-cycle** are the strong flattenings of its ordered gluing by
flattenings of the cross-ratios of the points to which the labels send `z`. -/
theorem isStrongFlattening_iff (K : LabelledCycle) (z : ℙ ℂ (Fin 2 → ℂ))
    (F : Fin K.numTet → Flattening) :
    K.IsStrongFlattening z F ↔
      (∀ t, ∃ h : Function.Injective (K.idealVertex z t),
        (F t).z = PreBloch.shape (K.idealVertex z t) h) ∧
      FlattenedBloch.IsStrongFlattening K.toOrderedGluing K.sign F := by
  have find : ∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j →
      ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 2 = i ∧ π 3 = j := by decide
  have find' : ∀ i j : Fin 4, i ≠ j → ∃ π : Equiv.Perm (Fin 4), π 2 = i ∧ π 3 = j := by decide
  have hpair : ∀ π : Equiv.Perm (Fin 4), edgePair (π 0) (π 1) = edgePair (π 2) (π 3) := by decide
  have hsign : ∀ π : Equiv.Perm (Fin 4), OrderedGluing.cornerSign 1 (π 0) (π 2) (π 3) =
      Equiv.Perm.sign π ∧ OrderedGluing.fourth (π 0) (π 2) (π 3) = π 1 := by decide
  have hterm : ∀ (t : Fin K.numTet) (π : Equiv.Perm (Fin 4)),
      (K.sign t * Equiv.Perm.sign π) • K.sign t • (F t).edgeParam (π 0) (π 1) =
        OrderedGluing.cornerSign (K.sign t) (π 0) (π 2) (π 3) • K.sign t •
          (F t).edgeParam (π 0) (OrderedGluing.fourth (π 0) (π 2) (π 3)) := fun t π => by
    rw [(hsign π).2, ← (hsign π).1, OrderedGluing.cornerSign, OrderedGluing.cornerSign, one_mul]
  constructor
  · intro h
    have hl : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4),
        K.IsLinkCurve γ a → linkLogParam K.toOrderedGluing K.sign F γ a = 0 := fun m γ a hγ =>
      linkLogParam_eq_zero K.isOrientation F (fun m γ a hγ hij => by
        have key : ∀ k, ∃ π : Equiv.Perm (Fin 4), π 0 = a k ∧ π 2 = (γ k).2.1 ∧ π 3 = (γ k).2.2 :=
          fun k => by
            obtain ⟨hi, l, hl, -⟩ := hγ.2 k
            exact find _ _ _ hi (hl ▸ Fin.succAbove_ne _ _) (hij k)
        choose π h0 h2 h3 using key
        have e : (fun k => ((γ k).1, π k 2, π k 3)) = γ :=
          funext fun k => Prod.ext rfl (Prod.ext (h2 k) (h3 k))
        have h' := h.star_eq_zero (fun k => (γ k).1) π (by rwa [e, funext h0])
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h'
        rw [hterm, h0, h2, h3]) hγ
    refine ⟨h.shape_eq, K.isOrientation, h.edge_eq_zero, hl, fun m γ hγ hij => ?_⟩
    choose π h2 h3 using fun k => find' _ _ (hij k)
    have e : (fun k => ((γ k).1, π k 2, π k 3)) = γ :=
      funext fun k => Prod.ext rfl (Prod.ext (h2 k) (h3 k))
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (h.parity_eq_zero (fun k => (γ k).1) π (by rwa [e]))
    rw [Flattening.edgeParity, Flattening.edgeParity, hpair, h2, h3]
  · rintro ⟨hz, -, hed, hl, hp⟩
    refine ⟨hz, fun {m} t π h => ?_, hed, fun {m} t π h => ?_⟩
    · cases m with
      | zero => exact Finset.sum_of_isEmpty _
      | succ m =>
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
          (hp m _ h fun k => (π k).injective.ne (by decide))
        rw [Flattening.edgeParity, Flattening.edgeParity, hpair]
    · cases m with
      | zero => exact Finset.sum_of_isEmpty _
      | succ m => exact Eq.trans (Finset.sum_congr rfl fun k _ => hterm _ _) (hl m _ _ h)

end FurtherNotions.LabelledCycle

end
