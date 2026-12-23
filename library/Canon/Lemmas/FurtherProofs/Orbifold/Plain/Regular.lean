/-
Regular families over four-manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Families

/-!
# Regular families over manifolds and orbifolds

If an orbifold of dimension four with a bundle is a manifold with a bundle, then families of
equations which are regular over the manifold are regular over the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isCylindrical_family`
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isRegularOver_family`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsPlain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M 4} {S : InstantonKnot.MetricFrame I M 4} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} (h : F.toMetricBundle.IsPlain G.toMetricBundle)
  {κ : Type*} {N : κ → SliceDatum J} {N₀ : κ → InstantonKnot.SliceDatum J} {ε : κ → ℝ}
  {W₀ : G.Ends N₀ ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : InstantonKnot.Family G Λ}

attribute [local instance] plainSpace

theorem isAdapted_family {W : F.Ends N ε} (hW : W.IsPlain W₀) (hP : P.IsAdapted W₀) :
    (h.family P).IsAdapted W := by
  obtain rfl : (fun k => plainSlice (N₀ k)) = N := funext hW.slice_eq
  obtain ⟨R, hR⟩ := hP
  refine ⟨R, fun k A hA t y ht => ?_⟩
  have h1 : (W.endAt k).map = (W₀.endAt k).map := eq_of_heq (hW.map_heq k)
  refine (congrArg (fun e : OpenPartialHomeomorph (ℝ × (N₀ k).Slice) M =>
    P.fixedTerm.toFun A (e (t, y))) h1).trans ((hR k A (h.isConnection_iff.1 hA) t y ht).trans ?_)
  have h2 : (W.toEnd k).slice A t = (W₀.toEnd k).slice A t := funext fun y => congrArg
    (fun e : OpenPartialHomeomorph (ℝ × (N₀ k).Slice) M =>
      (WithLp.toLp 2 fun i => A (e (t, y)) i.succ : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) h1
  refine congrArg (fun a : (N₀ k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
    InstantonKnot.liftForm (a y)) ?_
  exact (congrArg (N₀ k).term.toFun h2.symm).trans
    (isPlain_plainSlice.ofTerm_toFun (N₀ k).term ((W.toEnd k).slice A t)).symm

variable (hN : ∀ k, plainSlice (N₀ k) = N k)

theorem isCylindrical_family (hP : P.IsCylindrical W₀) :
    (h.family P).IsCylindrical (h.ends W₀ hN) where
  isStraight _ _ := .one
  isAdapted := h.isAdapted_family (h.isPlain_ends W₀ hN) hP.isAdapted
  exists_isLocalOver := hP.exists_isLocalOver

/-- **Regular families** over the manifold are regular over the orbifold. -/
theorem isRegularOver_family (hP1 : ∀ l, P.metric l = 1) {k : ℤ}
    (hP : P.IsRegularOver W₀ (fun _ _ => ()) univ k) :
    (h.family P).IsRegularOver (h.ends W₀ hN) (fun _ _ => ()) univ k := by
  have hW := h.isPlain_ends W₀ hN
  exact
    { isCylindrical := h.isCylindrical_family hN hP.isCylindrical
      isCondition := ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => (), contDiff_const, fun _ _ _ _ => rfl⟩,
        ∅, isCompact_empty, fun _ _ _ _ hε => ⟨1, one_pos, fun _ _ _ _ _ => by simpa using hε⟩⟩
      isOpen := isOpen_univ
      isCompact_closure := hP.isCompact_closure
      isRegularTo := fun x => by
        rw [hW.withLimits_eq h]
        exact (h.isPlain_family hP1).isRegularTo h (hP.isRegularTo _)
      isRegularTo_neg := fun x => by
        rw [hW.withLimits_eq h]
        exact (h.isPlain_family hP1).isRegularTo h (hP.isRegularTo_neg _)
      notMem_frontier := fun x z _ => by simp }

end FurtherProofs.Orbifold.MetricBundle.IsPlain
