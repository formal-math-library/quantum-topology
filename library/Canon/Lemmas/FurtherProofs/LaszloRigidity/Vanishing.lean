/-
Holomorphic vector fields that vanish at the ends of many projective lines are zero.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineEnds

/-!
# Vector fields that vanish at the ends of lines

Let a holomorphic vector field on a connected complex manifold vanish on a set `A`, with the same
divergence at all its points.  If the tangent spaces at the general points of `A` are spanned by the
directions of standard lines with ends in `A` and of families in `A`, then the field is zero.

## Main result

* `LaszloRigidity.eq_zero_of_standardLines`
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {J : M → E → E} {X : M → E}
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (hX : IsHolomorphicField I J X)

include hJ hX

/-- The zeros of order one are the zeros. -/
theorem hasZeroOfOrder_one_iff {x : M} : HasZeroOfOrder I J X 1 x ↔ X x = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← leadingTerm_zero hX (hasZeroOfOrder_zero (hJ x) X) Fin.elim0,
      leadingTerm_eq_zero_of_lt hX h one_pos]
  · obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ x)
    refine ⟨N, z, hz, hx, fun j hj => ?_⟩
    obtain rfl : j = 0 := by lia
    ext v a
    rw [iteratedFDeriv_zero_apply, fieldIn, z.left_inv hx, h]
    exact map_zero _

/-- The zeros of a given order are a closed set. -/
theorem isClosed_setOf_hasZeroOfOrder (l : ℕ) : IsClosed {x | HasZeroOfOrder I J X l x} := by
  refine isClosed_iff_frequently.2 fun x hfr => ?_
  obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ x)
  refine ⟨N, z, hz, hx, fun j hj => ?_⟩
  by_contra hne
  have h1 : ContinuousAt (fun y => iteratedFDeriv ℂ j (fieldIn I z X) (z y)) x :=
    (((hX.analyticAt hz hx).contDiffAt (n := ω)).iteratedFDeriv_right (m := 1)
      (by simp)).continuousAt.comp (z.continuousAt hx)
  obtain ⟨y, hy, hy', hy''⟩ := (hfr.and_eventually
    ((h1.eventually_ne hne).and (z.open_source.eventually_mem hx))).exists
  exact hy' (HasZeroOfOrder.iteratedFDeriv_eq_zero hy hX hz hy'' hj)

/-- **Fields that vanish at the ends of lines.** -/
theorem eq_zero_of_standardLines [PreconnectedSpace M] {A G : Set M} (hA : A.Nonempty)
    (hGA : G ⊆ A) (hAG : A ⊆ closure G) (h0 : ∀ x ∈ A, X x = 0)
    (hdiv : ∀ x ∈ A, ∀ y ∈ A, divergence I J X x = divergence I J X y) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hspan : ∀ x ∈ G, ∃ (F : V → M) (a : V), F a = x ∧ MDifferentiableAt 𝓘(ℝ, V) I F a ∧
      (∀ᶠ b in 𝓝 a, F b ∈ A) ∧ ∀ f : M → ℂ, (∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J f y) →
        (∀ m m', IsStandardLine I J m m' → m 0 = x → m' 0 ∈ A →
          dComplex I f x (velocity I m 0) = 0) →
            (∀ w, dComplex I f x (mfderiv 𝓘(ℝ, V) I F a w) = 0) → dComplex I f x = 0) : X = 0 := by
  have key : ∀ l, ∀ x ∈ A, HasZeroOfOrder I J X (l + 1) x := fun l => by
    induction l with
    | zero => exact fun x hx => (hasZeroOfOrder_one_iff hJ hX).2 (h0 x hx)
    | succ l ih =>
      refine fun x hx => closure_minimal (fun x hx => ?_)
        (isClosed_setOf_hasZeroOfOrder hJ hX (l + 2)) (hAG hx)
      obtain ⟨F, a, rfl, hF, hFA, hsp⟩ := hspan x hx
      cases l with
      | zero =>
        have h1 : ∀ m m', IsStandardLine I J m m' → m 0 = F a → m' 0 ∈ A → ∀ v : Fin 1 → E,
            v 0 = velocity I m 0 → leadingTerm I J X 1 (F a) v = 0 := fun m m' hm h3 h4 v hv => by
          have h5 : m 0 ∈ A := by
            rw [h3]
            exact hGA hx
          have h6 := hm.eq_zero_of_divergence_eq hJ hX (ih _ h5) (ih _ h4) (hdiv _ h5 _ h4)
          obtain ⟨N, z, hz0, hz⟩ := exists_chart (hJ (m 0))
          rw [← h3]
          exact leadingTerm_eq_zero_of_family hX (hm.left.mdifferentiableAt hz hz0)
            (.of_forall fun b => (hasZeroOfOrder_one_iff hJ hX).2 (h6 b)) (w := (1 : ℂ)) hv
        refine (ih _ (hGA hx)).succ hX (σ := Sum.elim (fun p : {p : (ℂ → M) × (ℂ → M) //
          IsStandardLine I J p.1 p.2 ∧ p.1 0 = F a ∧ p.2 0 ∈ A} => velocity I p.1.1 0)
            fun w => (mfderiv 𝓘(ℝ, V) I F a w : E)) (fun f hf h2 => hsp f hf
              (fun m m' hm h3 h4 => h2 (Sum.inl ⟨(m, m'), hm, h3, h4⟩))
                fun w => h2 (Sum.inr w)) fun y => ?_
        rcases hy : y 0 with p | w
        · exact h1 _ _ p.2.1 p.2.2.1 p.2.2.2 _ (by rw [hy]; rfl)
        · exact leadingTerm_eq_zero_of_family hX hF (hFA.mono fun b hb => ih _ hb) (w := w)
            (by rw [hy]; rfl)
      | succ l =>
        refine hasZeroOfOrder_succ hJ hX (ih _ (hGA hx)) (ι := {p : (ℂ → M) × (ℂ → M) //
          IsStandardLine I J p.1 p.2 ∧ p.1 0 = F a ∧ p.2 0 ∈ A}) (m := fun p => p.1.1)
            (m' := fun p => p.1.2) (fun p => p.2.1) (fun p => p.2.2.1) (fun p => ih _ p.2.2.2) hF
              rfl (hFA.mono fun b hb => ih _ hb) fun f hf h1 h2 => hsp f hf
                (fun m m' hm h3 h4 => h1 ⟨(m, m'), hm, h3, h4⟩) h2
  obtain ⟨x, hx⟩ := hA
  exact funext (eq_zero_of_hasZeroOfOrder hX hJ (m := x) fun l =>
    hasZeroOfOrder_of_le (key l x hx) l.le_succ)

end LaszloRigidity
