/-
Numbers of monopoles on four-manifolds with isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Orientations

/-!
# Numbers of corresponding monopoles

Families of perturbed Seiberg-Witten equations over two four-manifolds with isomorphic spin-c
structures correspond to each other.  If one of them is regular, then so is the other one, and the
numbers of monopoles agree up to a sign.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.isRegularOver`: regular families.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.Carries.fieldOperator_carry`: the linearised
  equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.number_eq`: the numbers of monopoles.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Transport

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M']
  [SigmaCompactSpace M'] [T2Space M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {S : SpincBundle T} {F : S'.Transport S} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
  {W' : S'.Ends N ε} {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P' : S'.Family Λ} {P : S.Family Λ}
  {U : Set Λ} {k : ℤ}

/-- **Regular families** correspond to each other. -/
theorem IsFlat.isRegularOver (h : F.IsFlat W' W η) (hP : P.IsOver W) (h0 : F.Carries P' P)
    (hr : P'.IsRegularOver W' (fun _ _ => ()) U k) : P.IsRegularOver W (fun _ _ => ()) U k := by
  let e := h0.transfer.isomorphism
  refine ⟨⟨⟨hP.isCylindrical, hr.hasRegularEnds.isRegular, fun t U hU ⟨x, hx⟩ => ?_,
    S.theory.isCondition_of_contDiff contDiff_const⟩, fun l v x hv hvx hx hA k => ?_⟩, hr.isOpen,
    hr.isCompact_closure, fun x => e.isRegularTo (hr.isRegularTo x) fun z hz =>
      ⟨(h.carry_mem_withLimits_iff hz.1.isField.1).2 hz.2.1, hz.2.2⟩, fun x z hz => ?_⟩
  · have h1 : Continuous F.map := continuousOn_univ.1 (F.isGlobalIso.source_eq ▸ F.map.continuousOn)
    obtain ⟨y, rfl⟩ := F.equiv.surjective x
    obtain ⟨y, hy, ht⟩ := hr.hasRegularEnds.exists_lt_time (max t 0) _ (hU.preimage h1) ⟨y, hx⟩
    obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq ((le_max_right t 0).trans_lt ht)
    have h2 := (W'.mem_source_map k p).1 hp
    refine ⟨_, hy, ((le_max_left t 0).trans_lt ht).trans_eq ?_⟩
    rw [h.map_eq k p h2]
    exact (W'.isEndSystem.apply_map k p hp).trans
      (W.isEndSystem.apply_map k p ((W.mem_source_map k p).2 h2)).symm
  · have h1 (k : κ) := (N k).gaugeField_mem_allowed_iff (h.mem_gaugeGroup k) (x := x k)
    exact (h1 k).1 (hr.hasRegularEnds.keepsAllowed l _ _ ((e.isSolution_iff l v).2 hv)
      ((h.isAsymptotic_carry_iff (fun k => (hx k).smooth) fun _ => rfl).2 hvx)
      (fun k => (hx k).gaugeField (N k).isTame (N k).field_ne_zero
        (SeibergWitten.contMDiff_direction (N k).isLocalFrameOn (N k).field (N k).contMDiff_field
          (N k).field_ne_zero) (h.mem_gaugeGroup k)) (fun k hk => (h1 k).2 (hA k hk)) k)
  · exact hr.notMem_frontier x (e.pairs z) ⟨(e.isSolution_iff z.1 z.2).2 hz.1,
      (h.carry_mem_withLimits_iff hz.1.isField.1).2 hz.2.1, (e.hasDimension_iff hz.1).2 hz.2.2⟩

/-- **The linearised equations** at corresponding pairs. -/
theorem Carries.fieldOperator_carry (h : F.Carries P' P) {u : M → PairSpace}
    (hu : S.theory.IsField u) (l : Λ) (J : S.pairs.jets) :
    (P'.problem fun _ _ => ()).fieldOperator (l, F.carry u) (h.transfer.isomorphism.jets J) =
      h.transfer.isomorphism.values l ((P.problem fun _ _ => ()).fieldOperator (l, u) J) :=
  h.transfer.fieldOperator_pairs (fun _ _ => rfl) hu J

/-- **The numbers of monopoles** of corresponding families agree up to the sign by which the
orientations differ. -/
theorem IsFlat.number_eq [FiniteDimensional ℝ Λ] (h : F.IsFlat W' W η) (h0 : F.Carries P' P)
    {x : ∀ k, (N k).CriticalClass} {o : P.Signs (withLimits W.toEnd x)}
    {o' : P'.Signs (withLimits W'.toEnd x)} (ho : o'.IsInvariant) {s : ℤ}
    (hs : h0.transfer.isomorphism.IsTurned o o' s) :
    (P'.problem fun _ _ => ()).number {z | z.2 ∈ withLimits W'.toEnd x ∧ z.1 ∈ U} o'.sgn =
      s * (P.problem fun _ _ => ()).number {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} o.sgn :=
  hs.number_eq (fun _ hz => ⟨hz.1, hz.2.1⟩) (fun _ hz => ⟨hz.1, hz.2.1⟩)
    (fun _ hz => and_congr_left' (h.carry_mem_withLimits_iff hz.isField.1))
    fun _ hz _ hw => ho.sgn_eq (S'.theory.isCondition_of_contDiff contDiff_const) ⟨hz.1, hz.2.1⟩
      ⟨hw.1, hw.2.1⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Transport
