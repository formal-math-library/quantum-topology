/-
Knots with diffeomorphic 0-traces from a chain of ring maps between dotted links.
-/
import Canon.Lemmas.Kirby.DualHandles.Framing
import Canon.Lemmas.Kirby.DualHandles.Meridians
import Canon.Lemmas.Kirby.SmoothZeroTrace.Unique
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Knots with the same 0-trace

Related dotted links, with a meridian in one and a pair of parallel meridians in the other, give
two knots with diffeomorphic 0-traces: the component that goes to the first meridian of the pair,
provided that the one that goes to the second does not link it, and the component to which the
single meridian goes.

## Main results

* `Kirby.DualHandles.exists_diffeomorphic_zeroTraces_of_meridians`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ}

/-- A 0-trace of a knot of space with a given direction is one of the knot. -/
theorem isSmoothZeroTrace_toSphere_of_reorient {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {s : Bool}
    (h : IsSmoothZeroTrace (K.reorient fun _ => s).toSphere W o) :
    IsSmoothZeroTrace K.toSphere W o := by
  cases s
  · rwa [show (K.reorient fun _ => false) = K from Knot.Link.ext fun _ _ => rfl] at h
  · have e : (K.reorient fun _ => true).toSphere.reverse = K.toSphere :=
      Knot.Link.ext fun i t => by
        show Knot.stereoInv (K i (Knot.Link.flip true (Knot.Link.flip true t))) = _
        rw [Knot.Link.flip_flip]
        rfl
    exact e ▸ h.reverse

/-- **Knots with diffeomorphic 0-traces from a chain.**  For related dotted links with a meridian
`a` in `L` and parallel meridians `f 0`, `f 1` in `L'`, the component `f 0` of `L` and the
component `a` of `L'` have orientation-preservingly diffeomorphic 0-traces, when `f 1` does not
link `f 0` in `L`. -/
theorem exists_diffeomorphic_zeroTraces_of_meridians
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : IsRingRelated L L') (hL : IsDotted L) (hL' : IsDotted L') {a : Fin n}
    {f : Fin 2 ↪ Fin n} {s s' : Bool} {θ θ' : ℝ} {y : ℂ} {y' : Fin 2 → ℂ}
    (ha : IsMeridian L a s θ y) (hf : ∀ j, IsMeridian L' (f j) s' θ' (y' j))
    (hne : y' 0 ≠ y' 1) (hd : ‖y' 1 - y' 0‖ ≤ 1)
    (hfar : ∀ j t, 3 / 5 ≤ ‖zPart (ringSphere (L (f j).succ t))‖)
    (hfar' : ∀ t, 3 / 5 ≤ ‖zPart (ringSphere (L' a.succ t))‖)
    (hlk : L.linkingNumber (f 0).succ (f 1).succ = 0) :
    ∃ (W W' : Type) (_ : TopologicalSpace W) (_ : TopologicalSpace W')
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : ChartedSpace (EuclideanHalfSpace 4) W')
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : IsManifold (𝓡∂ 4) ∞ W')
      (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W'),
      IsSmoothZeroTrace (L.component (f 0).succ).toSphere W o ∧
        IsSmoothZeroTrace (L'.component a.succ).toSphere W' o' ∧ o.Diffeomorphic o' := by
  obtain ⟨Φ, K, K', T, T', hΦ, hT, hT', hpair, hK'⟩ :=
    exists_spread_tubes h hL hL' ha hf hne hd hfar hfar'
  set M := L.sublink (f.trans (Fin.succEmb n)) with hM
  have hlkT : (T.corePair 0).sphereLinkingNumber 0 1 = 0 := by
    rw [hpair.sphereLinkingNumber_eq 0 1,
      show (M.reorient fun _ => s').toSphere = M.toSphere.reorient fun _ => s' from
        Knot.Link.ext fun _ _ => rfl,
      Knot.Link.sphereLinkingNumber_reorient_of_eq _ (i := (0 : Fin 2)) (j := 1) rfl,
      Knot.Link.sphereLinkingNumber_toSphere,
      ← hlk]
    simp [Knot.Link.linkingNumber, hM, Knot.Link.sublink]
  obtain ⟨W, W', i₁, i₂, i₃, i₄, i₅, i₆, o, o', ho, ho', hdiff⟩ :=
    hΦ.exists_diffeomorphic_zeroTraces T T' hT hT' hlkT
      (hΦ.sphereLinkingNumber_dual_eq_zero T T' hT hT' hlkT)
  refine ⟨W, W', i₁, i₂, i₃, i₄, i₅, i₆, o, o',
    isSmoothZeroTrace_toSphere_of_reorient (s := s') ?_,
    isSmoothZeroTrace_toSphere_of_reorient (ho'.of_isotopicB hK'), hdiff⟩
  refine ho.of_isotopicB ?_
  have e : (T.corePair 0).component 0 = K := Knot.Link.ext fun j t => by
    rw [Subsingleton.elim j 0]
    show T 0 (t, ((0 : ℕ) : ℂ)) = K 0 t
    rw [Nat.cast_zero]
    exact T.core' 0 t
  rw [← e]
  exact hpair.component 0

end Kirby.DualHandles

end
