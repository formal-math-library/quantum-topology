import Canon.Lemmas.FreeFermion.RealBundlePhases
import Canon.Lemmas.FreeFermion.ComplexBundlePhases

/-!
# Relative groups of bundles as relative phases

For a closed invariant subspace of a compact Hausdorff space the relative phases of class AI and
of class A are the relative groups `KR` and `K`.

## Main results

* `FreeFermion.RealPhases.nonempty_relEquiv`, `FreeFermion.ComplexPhases.nonempty_relEquiv`.
-/

namespace FreeFermion

open KTheory

/-- An isomorphism carrying one kernel to another restricts to the kernels. -/
def kerCongr {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (e : A ≃+ B) (f : A →+ C) (g : B →+ D) (h : ∀ a, f a = 0 ↔ g (e a) = 0) :
    f.ker ≃+ g.ker where
  toFun a := ⟨e a, (h a).1 a.2⟩
  invFun b := ⟨e.symm b, (h _).2 (by rw [e.apply_symm_apply]; exact b.2)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply _)
  right_inv b := Subtype.ext (e.apply_symm_apply _)
  map_add' a b := Subtype.ext (map_add e _ _)

/-- Whether a pullback vanishes does not depend on how the action on the source is written. -/
theorem map_eq_zero_congr {G : Symm} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {τ : G.ι → C(X, X)} {τ' τ'' : G.ι → C(X', X')} {Y : Set X} {Y' : Set X'} (e : τ' = τ'')
    (f : C(X', X)) (hf : Data.IsMap τ' Y' τ Y f) (hf' : Data.IsMap τ'' Y' τ Y f)
    (z : Phases G τ Y) : Phases.map f hf z = 0 ↔ Phases.map f hf' z = 0 := by
  subst e
  rfl

/-- **Relative phases of class AI are relative `KR`.** -/
theorem RealPhases.nonempty_relEquiv (X : RealSpace) [CompactSpace X.carrier] [T2Space X.carrier]
    {Y : Set X.carrier} (hY : IsClosed Y) (hYc : Set.MapsTo X.conj Y Y) :
    Nonempty (Phases (timeSymm 1) (act X) Y ≃+ relativeKR X Y hYc) := by
  have : CompactSpace (X.collapse Y hYc).carrier := inferInstanceAs (CompactSpace (Collapse _ _))
  have : T2Space (X.collapse Y hYc).carrier := t2Space_collapse hY
  have : CompactSpace RealSpace.point.carrier := inferInstanceAs (CompactSpace PUnit)
  have : T2Space RealSpace.point.carrier := inferInstanceAs (T2Space PUnit)
  have hz := Relative.momAct_collapsePoint (G := timeSymm 1) X hYc
  refine ⟨(Relative.momCollapseEquiv X hY hYc).symm.trans
    ((Relative.pointedEquiv hz).trans
      (kerCongr (phasesEquiv (X.collapse Y hYc)) (Relative.restrictHom hz)
        (KR.pullback (X := X.collapse Y hYc) (W := RealSpace.point)
          (collapseBase X.carrier Y) fun _ => rfl) fun z => ?_))⟩
  refine (map_eq_zero_congr (momAct_point (timeSymm 1)).symm _ _
    (isMap_act (X := X.collapse Y hYc) (W := RealSpace.point) (collapseBase X.carrier Y)
      fun _ => rfl) z).trans ?_
  exact ((phasesEquiv RealSpace.point).map_eq_zero_iff.symm.trans
    (Eq.congr_left (phasesEquiv_map (X := X.collapse Y hYc) (W := RealSpace.point)
      (collapseBase X.carrier Y) (fun _ => rfl) z).symm))

/-- **Relative phases of class A are relative `K`.** -/
theorem ComplexPhases.nonempty_relEquiv (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {Y : Set X} (hY : IsClosed Y) :
    Nonempty (Phases noSymm (act X) Y ≃+ relativeK X Y) := by
  have : T2Space (Collapse X Y) := t2Space_collapse hY
  have hz : ∀ i, act (Collapse X Y) i (collapsePoint Y) = collapsePoint Y := fun i => i.elim
  refine ⟨(Relative.collapseEquiv (τ := act X) (τZ := act (Collapse X Y)) hY
    (fun i => i.elim) fun i => i.elim).symm.trans
    ((Relative.pointedEquiv hz).trans
      (kerCongr (phasesEquiv (Collapse X Y)) (Relative.restrictHom hz)
        (complexKPullback (collapseBase X Y)) fun z => ?_))⟩
  refine (map_eq_zero_congr (momAct_point noSymm).symm _ _
    (isMap_act (collapseBase X Y)) z).trans ?_
  exact ((phasesEquiv PUnit.{1}).map_eq_zero_iff.symm.trans
    (Eq.congr_left (phasesEquiv_map (collapseBase X Y) z).symm))

end FreeFermion
