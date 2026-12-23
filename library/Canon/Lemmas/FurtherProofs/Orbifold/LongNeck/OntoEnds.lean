/-
Solutions on a four-orbifold which lose a trajectory on one end, and surjective linearisations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OntoNecks
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds

/-!
# Solutions which lose a trajectory on one end

Solutions on a four-orbifold with cylindrical ends may lose a trajectory on one end, and nothing
else.  Then the orbifold and the cylinder over this end are the halves of longer and longer necks,
and the linearised problem is onto if it is onto at the limit and at the trajectory.

## Main results

* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.eventually_surjective_of_outgoing`,
  `FurtherProofs.Orbifold.Family.IsCylindricalAfter.eventually_surjective_of_incoming`: outgoing
  and incoming ends.
-/

open scoped Topology
open Set Filter Function MeasureTheory
open FurtherProofs.PropertyP (FormSpace lateTime)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsCylindricalAfter W 0)

/-- The linearised problem without conditions, for other parameters. -/
private theorem surjective_of_comp (W : F.Ends N ε) {Λ' : Type*} [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] (e : Λ' ≃L[ℝ] Λ) {m : Λ'} {A : M → FormSpace} (hA : F.theory.IsField A)
    (h : Surjective (((P.comp e.contDiff).problem fun _ _ => ((), ())).linearization (m, A))) :
    Surjective ((P.problem fun _ _ => ()).linearization (e m, A)) := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨L, hL⟩ := P.exists_isLinearization (z := (e m, A))
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) hA (F.imaginaryForms.isEmbedded hC)
  let f : Unit ≃L[ℝ] Unit × Unit := (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm
  change Surjective (((P.problem fun _ _ => ()).change e f).linearization (m, A)) at h
  rw [(hL.change e f (z := (m, A))).linearization_eq] at h
  rw [hL.linearization_eq]
  intro y
  obtain ⟨x, hx⟩ := h (((ContinuousLinearEquiv.refl ℝ _).prodCongr f) y)
  exact ⟨_, ((ContinuousLinearEquiv.refl ℝ _).prodCongr f).injective hx⟩

omit [T2Space M] [Finite κ] [FiniteDimensional ℝ Λ] in
include hP in
/-- The cylinder as a half of the neck at the end `k`, without conditions. -/
theorem Family.IsCylindricalAfter.isHalfProblem_cylinder (k : κ) {Λ' Φ : Type*}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (π : Λ' →L[ℝ] Λ) {r : ℝ} (hr : 0 < r) {π' : Λ' →L[ℝ] Unit} {c : Λ' → (M → FormSpace) → Φ}
    {ϖ : Φ →L[ℝ] Unit} :
    (W.endNeck k hr).swap.IsHalfProblem ((P.comp π.contDiff).problem c)
      (((N k).family Unit).problem fun _ _ => ()) π' ϖ := by
  have h := QuaternionBundle.Ends.isHalfProblem_swap_endNeck k hP π hr (π' := π') (ϖ := .id ℝ ℝ)
    (S := (N k).term) (a := 0) one_pos (fun _ _ => rfl) (c' := fun _ A => InstantonKnot.clock 0 1
      (fun t => (N k).term.function fun y => WithLp.toLp 2 fun i : Fin 3 =>
        A (ε k * (t + 1), y) i.succ) - 0) fun _ => rfl
  exact ⟨h.isIdentification, h.metric_eq, h.term_eq, fun _ _ _ _ _ _ => rfl⟩

variable (hN : ∀ k, (N k).IsMorse)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {ι : Type}
  {l : Ultrafilter ι} {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hr' : Tendsto r l atTop)
  {z : ι → Λ × (M → FormSpace)} {z' : Λ × (M → FormSpace)}
  (hz : ∀ i, (P.problem fun _ _ => ()).IsSolution (z i))
  (hl : Tendsto (fun i => (z i).1) l (𝓝 z'.1)) (hz' : (P.problem fun _ _ => ()).IsSolution z')
  (h' : Surjective ((P.problem fun _ _ => ()).linearization z')) {k : κ}
  {A : ι → ℝ × (N k).Slice → FormSpace} {B : ℝ × (N k).Slice → FormSpace}
  (hA : ∀ i, (W.endNeck k (hr i)).HasHalves F (N k).bundle.cylinder (z i).2 (z i).2 (A i))
  (hB : (((N k).family Unit).problem fun _ _ => ()).IsSolution ((), B))
  (h'' : Surjective ((((N k).family Unit).problem fun _ _ => ()).linearization ((), B)))
include hP hN hM hr' hz hl hz' h' hA hB h''

/-- **Solutions which lose a trajectory on an outgoing end**, and nothing else: the linearised
problem is onto if it is onto at the limit and at the trajectory. -/
theorem Family.IsCylindricalAfter.eventually_surjective_of_outgoing (hk : ε k = 1)
    {u : ∀ j, (Sum.elim (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j) j).CriticalClass}
    {v : ∀ j, (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) j).CriticalClass}
    (hb : (W.split k hk).IsCalmLimit l r (fun i => (z i).2) z'.2 u
      (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k}))
    (hb' : ((N k).laterCylinder 4).IsCalmLimit l r A B v fun p => lateTime (2 + -ε k * p.1))
    (huv : u (.inl 0) = v (.inl 0)) :
    ∀ᶠ i in l, Surjective ((P.problem fun _ _ => ()).linearization (z i)) := by
  choose W₁ hW₁ using fun i => (W.joinsEnds_endNeck k (hr i) hk).exists_hasOuterEnds
  have hs : LongNeck.IsStretching l (fun i => W.endNeck k (hr i)) (W.split k hk)
      ((N k).laterCylinder 4) W₁ P ((N k).family Unit)
      (fun _ => P.comp (ContinuousLinearMap.fst ℝ Λ Unit).contDiff) (fun _ _ => ()) (fun _ _ => ())
      fun _ _ _ => ((), ()) :=
    { tendsto := hr'
      joinsEnds := fun i => W.joinsEnds_endNeck k (hr i) hk
      hasOuterEnds := hW₁
      isGluedProblem := fun i =>
        { left := QuaternionBundle.Ends.isHalfProblem_endNeck k hP _ (hr i) (fun _ _ => rfl)
            fun _ _ _ _ _ _ => rfl
          right := hP.isHalfProblem_cylinder k _ (hr i) }
      isCylindrical_left := hP.isCylindrical.split hk
      isCylindrical_right := (N k).isCylindrical_laterCylinder 4
      isCondition_left := F.theory.isCondition_of_subsingleton _
      isCondition_right := (N k).bundle.cylinder.theory.isCondition_of_subsingleton _
      isCondition := fun _ => F.theory.isCondition_of_subsingleton _ }
  have h1 := hs.eventually_surjective_linearization (fun _ => hN k) (fun j => hN j) (fun _ => hN k)
    hM (fun U hU => ((N k).isShift_laterCylinder 4).exists_time_pos (N k).exists_time_pos U
      (isClopenOnStrata hU)) (z := fun i => (((z i).1, ()), (z i).2)) (z' := z') (z'' := ((), B))
    (fun i => ⟨(hz i).1, (hz i).2, rfl⟩) (hl.prodMk_nhds tendsto_const_nhds) hA hb hb'
    (fun j => by rwa [Subsingleton.elim j 0]) hz' hB h' h''
  exact h1.mono fun i hi => surjective_of_comp W (.prodUnique ℝ Λ Unit) (m := ((z i).1, ()))
    (hz i).isField hi

/-- **Solutions which lose a trajectory on an incoming end**, and nothing else. -/
theorem Family.IsCylindricalAfter.eventually_surjective_of_incoming (hk : ε k = -1)
    {u : ∀ j, (Sum.elim (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j) j).CriticalClass}
    {v : ∀ j, (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) j).CriticalClass}
    (hb : (W.split k hk).IsCalmLimit l r (fun i => (z i).2) z'.2 u
      (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k}))
    (hb' : ((N k).laterCylinder (-4)).swap.IsCalmLimit l r A B v
      fun p => lateTime (2 + -ε k * p.1))
    (huv : u (.inl 0) = v (.inl 0)) :
    ∀ᶠ i in l, Surjective ((P.problem fun _ _ => ()).linearization (z i)) := by
  choose W₁ hW₁ using fun i => (W.joinsEnds_swap_endNeck k (hr i) hk).exists_hasOuterEnds
  have hs : LongNeck.IsStretching l (fun i => (W.endNeck k (hr i)).swap)
      ((N k).laterCylinder (-4)).swap (W.split k hk) W₁ ((N k).family Unit) P
      (fun _ => P.comp (ContinuousLinearMap.snd ℝ Unit Λ).contDiff) (fun _ _ => ()) (fun _ _ => ())
      fun _ _ _ => ((), ()) :=
    { tendsto := hr'
      joinsEnds := fun i => W.joinsEnds_swap_endNeck k (hr i) hk
      hasOuterEnds := hW₁
      isGluedProblem := fun i =>
        { left := hP.isHalfProblem_cylinder k _ (hr i)
          right :=
            have h := QuaternionBundle.Ends.isHalfProblem_endNeck k hP (.snd ℝ Unit Λ) (hr i)
              (C := fun _ _ => ()) (ϖ := .snd ℝ Unit Unit) (c := fun _ _ => ((), ()))
              (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
            ⟨h.1, h.2, h.3, h.4⟩ }
      isCylindrical_left := ((N k).isCylindrical_laterCylinder (-4)).swap
      isCylindrical_right := hP.isCylindrical.split hk
      isCondition_left := (N k).bundle.cylinder.theory.isCondition_of_subsingleton _
      isCondition_right := F.theory.isCondition_of_subsingleton _
      isCondition := fun _ => F.theory.isCondition_of_subsingleton _ }
  have h1 := hs.eventually_surjective_linearization (fun _ => hN k) (fun _ => hN k) (fun j => hN j)
    (fun U hU => ((N k).isShift_laterCylinder (-4)).exists_time_pos (N k).exists_time_pos U
      (isClopenOnStrata hU)) hM (z := fun i => (((), (z i).1), (z i).2)) (z' := ((), B)) (z'' := z')
    (fun i => ⟨(hz i).1, (hz i).2, rfl⟩) (tendsto_const_nhds.prodMk_nhds hl) (fun i => (hA i).swap)
    hb' hb (fun j => by rw [Subsingleton.elim j 0, huv]) hB hz' h'' h'
  exact h1.mono fun i hi => surjective_of_comp W (.uniqueProd ℝ Λ Unit) (m := ((), (z i).1))
    (hz i).isField hi

end FurtherProofs.Orbifold
