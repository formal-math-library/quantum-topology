/-
Good official data make the slices of marked bundles regular.
-/
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Regular slices of marked bundles

The trajectories of good official data can be counted modulo two over the orbifold.

## Main results

* `isRegular`: critical connections are non-degenerate.
* `surjective_sliceDeriv`: the linearised equation is onto along the trajectories.
* `isRegularModTwo`: the slice of a marked bundle.
-/

open scoped Manifold ContDiff NNReal Quaternion
open InstantonWeb
open FurtherProofs.InstantonKnot (pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Good

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {K U w : Set M} {A : BifoldAtlas 3 I M K} {g : BifoldMetric A}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {π : InstantonWeb.Perturbation A U w}
  {c : MarkedConnection A U w} {S : SliceTerm (quaternionBundle g ho hA c.isConnection)}
  (hS : IsTermOf g ho hA π c.spin c.isConnection S) {k : ℤ} (hg : IsGoodUpTo g π k)

include hS hg

/-- **Critical connections** are non-degenerate for good data. -/
theorem isRegular : S.IsRegular := by
  intro b hb u hu
  have h1 := isConnection_add_ofForm g ho hA c.isConnection hb.1
  have h2 : c.form + ofForm g hA c.bundle b ∈ criticalForms g π c.spin := by
    rw [← isCritical_toForm_iff g ho hA c.isConnection hS h1,
      toForm_add_ofForm_sub g ho hA c.isConnection hb.1]
    exact hb
  refine (isNondegenerate_iff g ho hA c.isConnection hS h1).1
    (Supplements.isGoodOver hg ⟨c.bundle, _, h1, c.spin, c.isMarking⟩ h2).1 u fun p => ?_
  have h {b' : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb' : b' = b)
      (hs : (quaternionBundle g ho hA c.isConnection).forms.IsSmooth b') :
      ((quaternionBundle g ho hA c.isConnection).hessian hs u p).1 +
        WithLp.toLp 2 (0, S.deriv b' (fun y => (u y).1.snd) p) = 0 := by
    subst hb'
    exact congrArg (fun v : SmoothSection _ => (v p).1) hu
  exact h (toForm_add_ofForm_sub g ho hA c.isConnection hb.1) _

/-- **The linearised equation along a trajectory** is onto up to the index up to which the
perturbation is good. -/
theorem surjective_sliceDeriv [Nonempty (Bifold A)] [SecondCountableTopology (Bifold A)]
    {X Y : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {b : ℝ → Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y b)
    (hb : (quaternionBundle g ho hA c.isConnection).cylinder.IsConnection (pathForm b))
    (hb' : ∃ K, ∀ p, ‖pathForm b p‖ ≤ K) {C : ℝ≥0}
    (hC : (quaternionBundle g ho hA c.isConnection).cylinder.imaginaryForms.IsEmbedded C)
    (hk : (S.line.sliceDeriv hb hb' hC 0).toLinearMap.index ≤ k) :
    Function.Surjective (S.line.sliceDeriv hb hb' hC 0) := by
  have hcrit {b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : S.IsCritical b) :
      c.form + ofForm g hA c.bundle b ∈ criticalForms g π c.spin := by
    rw [← isCritical_toForm_iff g ho hA c.isConnection hS
      (isConnection_add_ofForm g ho hA c.isConnection hb.1),
      toForm_add_ofForm_sub g ho hA c.isConnection hb.1]
    exact hb
  have hX := (h.exists_orderSize_left_le (by simp)).1
  have hY := (h.exists_orderSize_right_le (by simp)).1
  let α : MarkedConnection A U w :=
    ⟨c.bundle, _, isConnection_add_ofForm g ho hA c.isConnection hX.1, c.spin, c.isMarking⟩
  have h1 := isFlowLine_of_isTrajectory g ho hA c.isConnection hS h
  have h2 := realises_of_isTrajectory g ho hA c.isConnection hS h (isRegular hS hg) hb hb' hC
  have h3 := h.isFredholm_sliceDeriv (by simp) (isRegular hS hg) hb hb' hC
  exact (isRegular_iff_surjective h2 h3).1
    ((Supplements.isGoodOver hg α (hcrit hX)).2 _ (hcrit hY) _ h1 _ hk
      (hasIndex_of_realises h2 h3))

end Good

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {K U w : Set M}

local instance : BorelSpace M := ⟨rfl⟩

variable {a : FloerData (𝓡 3) K U w} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas U w}
  {S : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions}

/-- **Good official data** make the slice of a marked bundle regular. -/
theorem isRegularModTwo
    (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)
    (hS' : S.IsSmoothTerm)
    (hd : ∃ 𝓣 : Set (SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions),
      𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧ SliceTerm.Detects 𝓣)
    (hc : ∀ s : S.CriticalClass,
      ∃ S' : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions, S'.IsSmoothTerm ∧
        ((markedSlice a.metric a.isOriented hA c).datum S).IsClock S' s) :
    ((markedSlice a.metric a.isOriented hA c).datum S).IsRegularModTwo :=
  have hM : ConnectedSpace (Bifold a.atlas) := inferInstanceAs (ConnectedSpace M)
  have : ConnectedSpace ((markedSlice a.metric a.isOriented hA c).datum S).Slice := hM
  have : SecondCountableTopology (Bifold a.atlas) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hr : S.IsRegular := isRegular (M := M) (c := c) hS a.isGood
  { connectedSpace := hM
    isSmoothTerm := hS'
    isRegular := hr
    isRegularTo := SliceDatum.isRegularTo (by simp) hr fun h hb hb' _ hC hk =>
      surjective_sliceDeriv (M := M) (c := c) hS a.isGood h hb hb' hC (hk.trans one_le_two)
    exists_detects := hd
    exists_isClock := hc }

end FurtherProofs.Orbifold.Official
