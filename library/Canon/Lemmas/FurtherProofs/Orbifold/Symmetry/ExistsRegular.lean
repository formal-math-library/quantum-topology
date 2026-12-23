/-
Regular data over closed three-orbifolds with automorphisms as symmetries.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Good
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Kept
import Canon.Geometry.Manifold.ChernSimons.Connection

/-!
# Regular data with symmetries

Let the flat connections on a bundle over a closed three-orbifold be irreducible over a region.
Perturbations by twin traces, whose second loops lie in the region, make the critical connections
and the trajectories regular.  All automorphisms which are gauge transformations over the region are
symmetries of these perturbations.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_isFreeSymmetry_of_isTerm`: more perturbations.
* `FurtherProofs.Orbifold.SliceDatum.exists_isFreeSymmetry`: the perturbation.
* `FurtherProofs.Orbifold.SliceDatum.exists_isSymmetryGroup`: groups of symmetries.
-/

open scoped Manifold Quaternion NNReal
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace SliceDatum

/-- The constant of the Sobolev embedding does not matter for the linearised equation. -/
private theorem sliceDeriv_eq {N : SliceDatum (𝓡 3)} {A : ℝ × N.Slice → PropertyP.FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C C' : ℝ≥0}
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C)
    (hC' : N.bundle.cylinder.imaginaryForms.IsEmbedded C') :
    N.perturbation.sliceDeriv hA hb hC 0 = N.perturbation.sliceDeriv hA hb hC' 0 :=
  ContinuousLinearMap.ext <| MetricBundle.jets_induction (isClosed_eq (by fun_prop) (by fun_prop))
    fun J w _ hJ => Lp.ext <| by
      filter_upwards [N.perturbation.toForm_sliceDeriv hA hb hC hJ,
        N.perturbation.toForm_sliceDeriv hA hb hC' hJ] with x h h'
      exact InstantonKnot.toForm.injective (h.trans h'.symm)

/-- The automorphisms which are gauge transformations over a set form a group of symmetries if each
of them is a symmetry. -/
theorem isSymmetryGroup_innerOver {N : SliceDatum (𝓡 3)} {O : Set N.Slice}
    (h : ∀ {U b} (h : N.bundle.IsTurn N.bundle U b), U ∈ N.bundle.innerOver O →
      N.IsFreeSymmetry h) : N.IsSymmetryGroup (N.bundle.innerOver O) :=
  ⟨fun _ hU => hU.1, fun _ ⟨v, hv, hU⟩ => ⟨N.bundle.innerAutomorphisms_le ⟨v, hv, hU⟩, v,
    fun x _ => ⟨hv.1.isSmoothAt x, hv.2 x, hU x⟩⟩, h⟩

variable (N : SliceDatum (𝓡 3)) [ConnectedSpace N.Slice]
  (hN : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) {R O : Set N.Slice} (hR : IsOpen R)
  (hR' : IsPreconnected R) (hR0 : R.Nonempty)
include hN hR hR' hR0

omit hN in
/-- **Regular data** exist with the critical connections of a non-degenerate perturbation by twin
traces, if these connections are irreducible over the region of the second loops.  All automorphisms
are symmetries that are gauge transformations over the region. -/
theorem exists_isFreeSymmetry_of_isTerm {U₀ : Opens (RegularPart (𝓡 3) N.Slice)}
    (hU₀ : RegularPart.IsFull U₀) {o : Manifold.Orientation (𝓡 3) U₀} {e : OrientedFrame o}
    (V : N.bundle.Trivialization e) {π₀ : List (ℝ × TwinData {y : U₀ | y.1.1 ∈ R})}
    {S₀ : SliceTerm N.bundle}
    (hS₀ : (⟨N.bundle, V, 1, isSign_one⟩ : TwinBundle N.frame e R).IsTerm π₀ S₀)
    (hr : S₀.IsRegular) (hirr : ∀ a, S₀.IsCritical a → N.bundle.IsIrreducibleOver R a) :
    ∃ S : SliceTerm N.bundle, let N' : SliceDatum (𝓡 3) := { N with term := S }
      S.IsSmoothTerm ∧ S.IsRegular ∧
        (∀ x, N'.perturbation.problem.IsRegularTo {z | z.2 ∈ N'.cylinder.withLimits x} 2) ∧
        (∀ {U b} (h : N.bundle.IsTurn N.bundle U b), U ∈ N.bundle.innerOver R →
          N'.IsFreeSymmetry h) ∧ ∀ a, S.IsCritical a ↔ S₀.IsCritical a := by
  let Y : TwinBundle N.frame e R := ⟨N.bundle, V, 1, isSign_one⟩
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC (F : QuaternionBundle N.frame) := F.cylinder.imaginaryForms.isEmbedded hC₀
  obtain ⟨π, -, h1⟩ := TwinBundle.exists_isGood_of_isRegular (Y := fun _ : Unit => Y) (N := 0)
    hU₀ hR hR' hR0 (by simpa using one_pos) (S₀ := fun _ => S₀) (fun _ => hS₀) (fun _ => hr)
    (fun _ => hirr) hC 2
  obtain ⟨S, hS⟩ := Y.exists_isTerm π
  obtain ⟨hSr, h0, hg⟩ := h1 () S hS
  let N' : SliceDatum (𝓡 3) := { N with term := S }
  have : ConnectedSpace N'.Slice := ‹_›
  have hr' : N'.term.IsRegular := hSr
  exact ⟨S, hS.isSmoothTerm, hSr, isRegularTo (N := N') (k := 2) (by simp) hr'
    fun h hb hb' _ hC' hk => h.isInstanton.surjective_sliceDeriv hr' hb' hC'
      (hg _ ⟨h.isInstanton, hb', by rwa [sliceDeriv_eq hb hb' hC' (hC _)] at hk⟩),
    fun h hU => ⟨hS.keeps h hU, fun hB he =>
      h.isInner_of_isGaugeEquivalent hR hR0 hU hB.1 (hirr _ ((h0 _).1 hB)) he⟩, h0⟩

/-- **Regular data** exist for which all automorphisms are symmetries that are gauge transformations
over a region, if the flat connections are irreducible over the region.  If these are non-degenerate
then they stay the critical connections. -/
theorem exists_isFreeSymmetry
    (hirr : ∀ a, (0 : SliceTerm N.bundle).IsCritical a → N.bundle.IsIrreducibleOver R a) :
    ∃ S : SliceTerm N.bundle, let N' : SliceDatum (𝓡 3) := { N with term := S }
      S.IsSmoothTerm ∧ S.IsRegular ∧
        (∀ x, N'.perturbation.problem.IsRegularTo {z | z.2 ∈ N'.cylinder.withLimits x} 2) ∧
        (∀ {U b} (h : N.bundle.IsTurn N.bundle U b), U ∈ N.bundle.innerOver R →
          N'.IsFreeSymmetry h) ∧
        ((0 : SliceTerm N.bundle).IsRegular →
          ∀ a, S.IsCritical a ↔ (0 : SliceTerm N.bundle).IsCritical a) := by
  obtain ⟨U₀, o, e, hU₀, hY⟩ := exists_trivialization hN fun _ : Unit => N.bundle
  let Y : TwinBundle N.frame e R := ⟨N.bundle, (hY ()).some, 1, isSign_one⟩
  -- a perturbation by twin traces, which keeps the critical connections if it may
  obtain ⟨π, S₀, hS₀, hr, hirr₀, h0⟩ : ∃ π S₀, Y.IsTerm π S₀ ∧ S₀.IsRegular ∧
      (∀ a, S₀.IsCritical a → N.bundle.IsIrreducibleOver R a) ∧
        ((0 : SliceTerm N.bundle).IsRegular → S₀ = 0) := by
    by_cases h0 : (0 : SliceTerm N.bundle).IsRegular
    · exact ⟨[], 0, ⟨SliceTerm.isSmoothTerm_ofField .zero, fun _ => rfl⟩, h0, hirr, fun _ => rfl⟩
    · obtain ⟨π, -, h1⟩ := TwinBundle.exists_isRegular (Y := fun _ : Unit => Y) hU₀ hR hR' hR0
        (fun _ => hirr) one_pos 0
      obtain ⟨S₀, hS₀⟩ := Y.exists_isTerm π
      exact ⟨π, S₀, hS₀, (h1 () S₀ hS₀).1, (h1 () S₀ hS₀).2, fun h => (h0 h).elim⟩
  obtain ⟨S, hS, hSr, h1, h2, h3⟩ :=
    N.exists_isFreeSymmetry_of_isTerm hR hR' hR0 hU₀ _ hS₀ hr hirr₀
  exact ⟨S, hS, hSr, h1, h2, fun h => h0 h ▸ h3⟩

/-- **Regular data** exist with all automorphisms as symmetries that are gauge transformations over
the set `O`, if the flat connections are irreducible over a region in `O`. -/
theorem exists_isSymmetryGroup (hRO : R ⊆ O)
    (hirr : ∀ a, (0 : SliceTerm N.bundle).IsCritical a → N.bundle.IsIrreducibleOver R a) :
    ∃ S : SliceTerm N.bundle, let N' : SliceDatum (𝓡 3) := { N with term := S }
      S.IsSmoothTerm ∧ S.IsRegular ∧
        (∀ x, N'.perturbation.problem.IsRegularTo {z | z.2 ∈ N'.cylinder.withLimits x} 2) ∧
          N'.IsSymmetryGroup (N.bundle.innerOver O) := by
  obtain ⟨S, h1, h2, h3, h4, -⟩ := N.exists_isFreeSymmetry hN hR hR' hR0 hirr
  exact ⟨S, h1, h2, h3, isSymmetryGroup_innerOver fun h ⟨hU, v, hv⟩ =>
    h4 h ⟨hU, v, fun x hx => hv x (hRO hx)⟩⟩

end SliceDatum

end FurtherProofs.Orbifold
