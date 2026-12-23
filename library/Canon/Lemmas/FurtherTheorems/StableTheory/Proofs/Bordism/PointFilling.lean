/-
Finite sets of points with signs and labels bound if the signs cancel at every label.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Bordism.Witnesses.SignedCount

/-!
# Labelled points with signs

A closed oriented manifold of dimension zero is a finite set of points with signs.  A map of it to
another space gives labels to the points.  If the sum of the signs of the points with any given
label is zero, the map is bordant to that of the empty manifold: positive points are matched with
negative points with the same label.

## Main definitions and results

* `FurtherTheorems.StableTheory.signedPoints`: the manifold of a finite set with signs.
* `FurtherTheorems.StableTheory.isBordantMap_emptyMap_points`: the bordism.
-/

open scoped Manifold ContDiff
open Set Function BordismB ClosedOrientedManifold

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The closed oriented manifold of dimension zero of a finite set with signs. -/
def signedPoints (ι : Type) [Finite ι] (ε : ι → ℤˣ) : ClosedOrientedManifold 0 :=
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ι := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold (𝓡 0) ∞ ι := IsManifold.of_discreteTopology _
  { carrier := ι
    orientation :=
      { toFun := fun i => if ε i = 1 then (Manifold.Orientation.euclidean 0).toFun 0 else
          (-Manifold.Orientation.euclidean 0).toFun 0
        locally_const := fun i => by
          rw [nhds_discrete, Filter.eventually_pure]
          exact ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), fun _ =>
            Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
            DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
              (M := EuclideanSpace ℝ (Fin 0))
              (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))) _⟩ } }

/-- The points have the given signs. -/
theorem pointSign_signedPoints (ι : Type) [Finite ι] (ε : ι → ℤˣ) (i : (signedPoints ι ε).carrier) :
    pointSign (signedPoints ι ε) i = ((ε i : ℤˣ) : ℤ) := by
  rcases Int.units_eq_one_or (ε i) with h | h
  · rw [h]
    refine if_pos ?_
    exact if_pos h
  · rw [h]
    refine if_neg fun h1 => Module.Ray.ne_neg_self ((Manifold.Orientation.euclidean 0).toFun 0) ?_
    refine (h1.symm.trans ?_)
    exact if_neg (by rw [h]; decide)

/-- If the signs cancel at every label, positive and negative points are matched by a bijection
which keeps the labels. -/
theorem exists_matching {ι Z : Type} [Fintype ι] [DecidableEq Z] (ε : ι → ℤˣ) (u : ι → Z)
    (h : ∀ i, ∑ j, (if u j = u i then ((ε j : ℤˣ) : ℤ) else 0) = 0) :
    ∃ e : {i // ε i = 1} ≃ {i // ¬ ε i = 1}, ∀ i, u (e i) = u i := by
  classical
  have hcard : ∀ z, Nat.card {i : {i // ε i = 1} // u i = z} =
      Nat.card {i : {i // ¬ ε i = 1} // u i = z} := fun z => by
    by_cases hz : ∃ i, u i = z
    · obtain ⟨i, rfl⟩ := hz
      have h1 : ∀ j, (if u j = u i then ((ε j : ℤˣ) : ℤ) else 0) =
          (if ε j = 1 ∧ u j = u i then 1 else 0) - (if ¬ ε j = 1 ∧ u j = u i then 1 else 0) :=
        fun j => by
          rcases Int.units_eq_one_or (ε j) with hj | hj <;> by_cases hu : u j = u i <;>
            simp [hj, hu]
      have h2 := h i
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, sub_eq_zero,
        Finset.sum_boole, Finset.sum_boole, Nat.cast_inj, ← Fintype.card_subtype,
        ← Fintype.card_subtype] at h2
      rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun i => ε i = 1)
        fun j => u j = u i), Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun i => ¬ ε i = 1) fun j => u j = u i), Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      exact h2
    · push Not at hz
      have h1 : IsEmpty {i : {i // ε i = 1} // u i = z} := ⟨fun i => hz _ i.2⟩
      have h2 : IsEmpty {i : {i // ¬ ε i = 1} // u i = z} := ⟨fun i => hz _ i.2⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  let e : {i // ε i = 1} ≃ {i // ¬ ε i = 1} :=
    (Equiv.sigmaFiberEquiv fun i : {i // ε i = 1} => u i).symm.trans
      ((Equiv.sigmaCongrRight fun z => (Finite.card_eq.1 (hcard z)).some).trans
        (Equiv.sigmaFiberEquiv fun i : {i // ¬ ε i = 1} => u i))
  exact ⟨e, fun i => ((Finite.card_eq.1 (hcard (u i))).some ⟨i, rfl⟩).2⟩

/-- **Labelled points bound if the signs cancel at every label.** -/
theorem isBordantMap_emptyMap_points {ι Z : Type} [Fintype ι] [DecidableEq Z] [TopologicalSpace Z]
    (ε : ι → ℤˣ) (u : C((signedPoints ι ε).carrier, Z))
    (h : ∀ i : ι, ∑ j : ι, (if u j = u i then ((ε j : ℤˣ) : ℤ) else 0) = 0) :
    IsBordantMap (emptyMap Z 0) u := by
  obtain ⟨e, he⟩ := exists_matching ε (fun i : ι => u i) h
  let ep : {i // ε i = 1} ≃ Fin (Nat.card {i // ε i = 1}) := Finite.equivFin _
  let P := positivePoints (Nat.card {i // ε i = 1})
  let v : C(P.carrier, Z) := ⟨fun i => u (ep.symm i).1, continuous_of_discreteTopology
    (α := Fin (Nat.card {i // ε i = 1}))⟩
  let E : ι ≃ Fin (Nat.card {i // ε i = 1}) ⊕ Fin (Nat.card {i // ε i = 1}) :=
    (Equiv.sumCompl fun i => ε i = 1).symm.trans
      ((Equiv.sumCongr ep (e.symm.trans ep)).trans (Equiv.sumComm _ _))
  have hp : ∀ i (hi : ε i = 1), E i = Sum.inr (ep ⟨i, hi⟩) := fun i hi => by
    show ((Equiv.sumCongr ep (e.symm.trans ep)).trans (Equiv.sumComm _ _))
      ((Equiv.sumCompl fun i => ε i = 1).symm i) = _
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i => ε i = 1) hi]
    rfl
  have hn : ∀ i (hi : ¬ ε i = 1), E i = Sum.inl (ep (e.symm ⟨i, hi⟩)) := fun i hi => by
    show ((Equiv.sumCongr ep (e.symm.trans ep)).trans (Equiv.sumComm _ _))
      ((Equiv.sumCompl fun i => ε i = 1).symm i) = _
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i => ε i = 1) hi]
    rfl
  have hE : ∀ i : ι, pointSign (P.reverse.sum P) (E i) = pointSign (signedPoints ι ε) i := by
    intro i
    refine Eq.trans ?_ (pointSign_signedPoints ι ε i).symm
    by_cases hi : ε i = 1
    · rw [hi]
      exact (congrArg (pointSign (P.reverse.sum P)) (hp i hi)).trans
        (pointSign_positivePoints _ (ep ⟨i, hi⟩))
    · rw [(Int.units_eq_one_or (ε i)).resolve_left hi]
      exact (congrArg (pointSign (P.reverse.sum P)) (hn i hi)).trans
        ((pointSign_neg P (ep (e.symm ⟨i, hi⟩))).trans
          (congrArg Neg.neg (pointSign_positivePoints _ (ep (e.symm ⟨i, hi⟩)))))
  have h1 := IsBordantMap.of_diffeo (diffeomorphOfEquiv (M := signedPoints ι ε)
    (N := P.reverse.sum P) E) (fun i => preservesAt_of_pointSign_eq (hE i))
    (sumMap (M := P.reverse) (N := P) v v)
  have h2 : (sumMap (M := P.reverse) (N := P) v v).comp ⟨diffeomorphOfEquiv (M := signedPoints ι ε)
      (N := P.reverse.sum P) E, (diffeomorphOfEquiv (M := signedPoints ι ε)
      (N := P.reverse.sum P) E).continuous⟩ = u := by
    ext i
    show Sum.elim v v (E i) = u i
    by_cases hi : ε i = 1
    · rw [hp i hi]
      show u (ep.symm (ep ⟨i, hi⟩)).1 = _
      rw [ep.symm_apply_apply]
    · rw [hn i hi]
      show u (ep.symm (ep (e.symm ⟨i, hi⟩))).1 = _
      rw [ep.symm_apply_apply]
      exact (he _).symm.trans (by rw [e.apply_symm_apply])
  rw [h2] at h1
  exact (h1.trans (IsBordantMap.reverse_sum_self v)).symm

end FurtherTheorems.StableTheory
