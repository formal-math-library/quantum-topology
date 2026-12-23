/-
The Khovanov chains of a diagram as the sum of the chains of its two smoothings at a crossing.
-/
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.Resolution

/-!
# The chains of a diagram and of its two smoothings at a crossing

Let `c` be a crossing of the diagram `D`, and let `D.resolve c false` and `D.resolve c true` be
the diagrams with the `0`-smoothing and the `1`-smoothing at `c`.  The chains of `D` of height
`i + 1` and degree `j` are the direct sum of the chains of the first diagram of height `i + 1` and
degree `j` and of the chains of the second diagram of height `i` and degree `j - 1`, through the
inclusions `KhovanovB.resolveIncl`.  When `c` is the last crossing, the Khovanov differential of
`D` sends the sum of the images of `a` and `b` to the sum of the images of the differential of
`a` and of the sum of the differential of `b` with the image of `a` under the component of the
differential that changes `c`: the chains of `D` are the flattening of the map from the chains of
the first diagram to those of the second.

## Main definitions and results

* `KhovanovB.resolveSumEquiv`: the direct sum decomposition.
* `KhovanovB.resolveConnecting`: the component of the differential that changes `c`.
* `KhovanovB.differential_resolveIncl_add`: the differential in terms of the decomposition.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] {D : PD} (c : D.Crossing)

/-- The inclusion of the chains of the diagram with the `0`-smoothing at `c` keeps the height and
the degree. -/
theorem resolveIncl_false_mem {y : EnhancedState (D.resolve c false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D.resolve c false) i j) :
    resolveIncl R D c false y ∈ bracketPiece R D i j := by
  have h := (resolveIncl_mem_bracketPiece_iff R y i j).2 hy
  rwa [if_neg Bool.false_ne_true, add_zero, add_zero] at h

/-- The inclusion of the chains of the diagram with the `1`-smoothing at `c` raises the height
and the degree by one. -/
theorem resolveIncl_true_mem {y : EnhancedState (D.resolve c true) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D.resolve c true) i (j - 1)) :
    resolveIncl R D c true y ∈ bracketPiece R D (i + 1) j := by
  have h := (resolveIncl_mem_bracketPiece_iff R y i (j - 1)).2 hy
  rwa [if_pos rfl, sub_add_cancel] at h

/-- The values of a chain of `D` of height `i` and degree `j` at the enhanced states with the
`0`-smoothing at `c` form a chain of the smoothed diagram of the same height and degree. -/
theorem comp_lift_false_mem {g : EnhancedState D → R} {i j : ℤ} (hg : g ∈ bracketPiece R D i j) :
    (fun t : EnhancedState (D.resolve c false) => g t.lift) ∈
      bracketPiece R (D.resolve c false) i j := by
  intro t ht
  obtain ⟨h1, h2⟩ := hg t.lift ht
  rw [t.height_lift, if_neg Bool.false_ne_true, add_zero] at h1
  rw [t.qDegree_lift, if_neg Bool.false_ne_true, add_zero] at h2
  exact ⟨h1, h2⟩

/-- The values of a chain of `D` of height `i + 1` and degree `j` at the enhanced states with the
`1`-smoothing at `c` form a chain of the smoothed diagram of height `i` and degree `j - 1`. -/
theorem comp_lift_true_mem {g : EnhancedState D → R} {i j : ℤ}
    (hg : g ∈ bracketPiece R D (i + 1) j) :
    (fun t : EnhancedState (D.resolve c true) => g t.lift) ∈
      bracketPiece R (D.resolve c true) i (j - 1) := by
  intro t ht
  obtain ⟨h1, h2⟩ := hg t.lift ht
  rw [t.height_lift, if_pos rfl] at h1
  rw [t.qDegree_lift, if_pos rfl] at h2
  exact ⟨add_right_cancel h1, eq_sub_of_add_eq h2⟩

/-- The chains of `D` of height `i + 1` and degree `j` are the direct sum of the chains of height
`i + 1` and degree `j` of the diagram with the `0`-smoothing at `c` and of the chains of height
`i` and degree `j - 1` of the diagram with the `1`-smoothing at `c`: the pair `(a, b)` goes to
the sum of the images of `a` and `b` under `KhovanovB.resolveIncl`. -/
noncomputable def resolveSumEquiv (i j : ℤ) :
    (↥(bracketPiece R (D.resolve c false) (i + 1) j) ×
        ↥(bracketPiece R (D.resolve c true) i (j - 1))) ≃ₗ[R] ↥(bracketPiece R D (i + 1) j) where
  toFun p := ⟨resolveIncl R D c false p.1.1 + resolveIncl R D c true p.2.1,
    Submodule.add_mem _ (resolveIncl_false_mem R c p.1.2) (resolveIncl_true_mem R c p.2.2)⟩
  invFun g := (⟨fun t => g.1 t.lift, comp_lift_false_mem R c g.2⟩,
    ⟨fun t => g.1 t.lift, comp_lift_true_mem R c g.2⟩)
  map_add' p q := Subtype.ext (by
    show resolveIncl R D c false (p.1.1 + q.1.1) + resolveIncl R D c true (p.2.1 + q.2.1) =
      resolveIncl R D c false p.1.1 + resolveIncl R D c true p.2.1 +
        (resolveIncl R D c false q.1.1 + resolveIncl R D c true q.2.1)
    rw [map_add, map_add]
    abel)
  map_smul' r p := Subtype.ext (by
    show resolveIncl R D c false (r • p.1.1) + resolveIncl R D c true (r • p.2.1) =
      r • (resolveIncl R D c false p.1.1 + resolveIncl R D c true p.2.1)
    rw [map_smul, map_smul, smul_add])
  left_inv p := by
    refine Prod.ext (Subtype.ext (funext fun t => ?_)) (Subtype.ext (funext fun t => ?_))
    · show resolveIncl R D c false p.1.1 t.lift + resolveIncl R D c true p.2.1 t.lift = p.1.1 t
      rw [resolveIncl_apply_lift, resolveIncl_apply_of_ne R _ (by
        rw [t.lift_state_self]
        exact Bool.false_ne_true), add_zero]
    · show resolveIncl R D c false p.1.1 t.lift + resolveIncl R D c true p.2.1 t.lift = p.2.1 t
      rw [resolveIncl_apply_lift, resolveIncl_apply_of_ne R _ (by
        rw [t.lift_state_self]
        exact fun h => Bool.noConfusion h), zero_add]
  right_inv g := Subtype.ext (funext fun S => by
    show resolveIncl R D c false (fun t => g.1 t.lift) S +
      resolveIncl R D c true (fun t => g.1 t.lift) S = g.1 S
    cases hS : S.state c
    · rw [resolveIncl_apply, if_pos hS, S.lift_restrict hS, resolveIncl_apply_of_ne R _ (by
        rw [hS]
        exact Bool.false_ne_true), add_zero]
    · rw [resolveIncl_apply_of_ne R _ (by
        rw [hS]
        exact fun h => Bool.noConfusion h), resolveIncl_apply R _ S, if_pos hS, S.lift_restrict hS,
        zero_add])

/-- The component of the Khovanov differential of `D` that changes the crossing `c`, from the
chains of the diagram with the `0`-smoothing at `c` to the chains of the diagram with the
`1`-smoothing at `c`: the values of the differential of the image of a chain at the enhanced
states with the `1`-smoothing at `c`. -/
noncomputable def resolveConnecting :
    (EnhancedState (D.resolve c false) → R) →ₗ[R] (EnhancedState (D.resolve c true) → R) where
  toFun a := fun t => differential R D (resolveIncl R D c false a) t.lift
  map_add' a b := funext fun t => by
    show differential R D (resolveIncl R D c false (a + b)) t.lift =
      differential R D (resolveIncl R D c false a) t.lift +
        differential R D (resolveIncl R D c false b) t.lift
    rw [map_add, map_add]
    rfl
  map_smul' r a := funext fun t => by
    show differential R D (resolveIncl R D c false (r • a)) t.lift =
      r • differential R D (resolveIncl R D c false a) t.lift
    rw [map_smul, map_smul]
    rfl

/-- **The chains of a diagram are the flattening of the map between the chains of its two
smoothings at the last crossing.**  Let `c` be the last crossing of the planar diagram `D`.  The
Khovanov differential of `D` sends the sum of the images of a chain `a` of the diagram with the
`0`-smoothing at `c` and of a chain `b` of the diagram with the `1`-smoothing at `c` to the sum
of the images of the differential of `a` and of the sum of the image of `a` under
`KhovanovB.resolveConnecting` with the differential of `b`. -/
theorem differential_resolveIncl_add (hD : D.IsPlanar) (hc : ∀ k, k ≤ c)
    (a : EnhancedState (D.resolve c false) → R) (b : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c false a + resolveIncl R D c true b) =
      resolveIncl R D c false (differential R (D.resolve c false) a) +
        resolveIncl R D c true (resolveConnecting R c a + differential R (D.resolve c true) b) := by
  have hMS : IsMergeSplit D := isMergeSplit_of_isPlanar hD
  funext S
  show differential R D (resolveIncl R D c false a + resolveIncl R D c true b) S =
    resolveIncl R D c false (differential R (D.resolve c false) a) S +
      resolveIncl R D c true (fun t => differential R D (resolveIncl R D c false a) t.lift +
        differential R (D.resolve c true) b t) S
  rw [map_add, Pi.add_apply, differential_resolveIncl_true_of_last R hMS hc b]
  cases hS : S.state c
  · have hne : S.state c ≠ true := by
      rw [hS]
      exact Bool.false_ne_true
    have h1 : resolveIncl R D c true (differential R (D.resolve c true) b) S = 0 :=
      resolveIncl_apply_of_ne R _ hne
    have h2 : resolveIncl R D c true (fun t =>
        differential R D (resolveIncl R D c false a) t.lift +
          differential R (D.resolve c true) b t) S = 0 :=
      resolveIncl_apply_of_ne R _ hne
    rw [h1, h2, add_zero, add_zero, differential_resolveIncl_apply R hMS 1
      (fun k => if_neg fun h => Bool.false_ne_true h.1) a hS, Int.cast_one, one_mul]
  · have hne : S.state c ≠ false := by
      rw [hS]
      exact fun h => Bool.noConfusion h
    have h1 : resolveIncl R D c false (differential R (D.resolve c false) a) S = 0 :=
      resolveIncl_apply_of_ne R _ hne
    rw [h1, zero_add, resolveIncl_apply R (differential R (D.resolve c true) b) S, if_pos hS,
      resolveIncl_apply R (fun t => differential R D (resolveIncl R D c false a) t.lift +
        differential R (D.resolve c true) b t) S, if_pos hS, S.lift_restrict hS]

end KhovanovB
