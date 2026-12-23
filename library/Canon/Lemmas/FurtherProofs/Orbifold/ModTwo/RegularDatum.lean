/-
Data on orbifolds with ends whose solutions modulo automorphisms are counted.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedData
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Regular data which commute with automorphisms

A metric and a perturbation on a four-dimensional orbifold with ends commute with the automorphisms
of the bundle whose slices are symmetries.  If the solutions of dimension zero are regular then they
are counted modulo these automorphisms.

## Main definition

* `FurtherProofs.Orbifold.ModTwoSlice.IsRegularDatum P W G C`

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.IsRegularDatum.exists_isIn`: data with **a given late term**
  and the same term at connections.
* `FurtherProofs.Orbifold.ModTwoSlice.orbitNumber_eq_of_forall_isConnection`: they have the same
  numbers of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {κ : Type} {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (fun k => (N k).datum) ε} {C : Set M}

/-- The family `P` consists of one metric and perturbation, which commutes with the automorphisms
whose slices are in `G`.  On all bundles which are the same near `C` the solutions of dimension zero
are regular. -/
structure IsRegularDatum (P : Family F Unit) (W : F.Ends (fun k => (N k).datum) ε)
    (G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (C : Set M) : Prop where
  isCylindrical : P.IsCylindrical W
  exists_mem : ∃ R, (P.metric (), P.term ()) ∈ W.slicedData R
  mem_commutingData : (P.metric (), P.term ()) ∈ F.commutingData (W.symmetries G)
  isRegularBelow : P.IsRegularBelow W C univ 0

/-- **Data with a given late term** and the same term at connections. -/
theorem IsRegularDatum.exists_isIn {P : Family F Unit} (hP : IsRegularDatum P W G C) :
    ∃ R₀, ∀ R ≥ R₀, ∀ {Q : Perturbation F}, (∀ x ∈ Q.support, R ≤ W.time x) →
      Q.IsLocalOver W.time → (∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun (R + 1)) →
      Q.IsWithin C → ∃ P' : Family F Unit,
        P'.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)) ∧
          P'.IsRegularBelow W C univ 0 ∧ P'.metric () = P.metric () ∧
            ∀ A, F.IsConnection A → P'.term () A = P.term () A := by
  obtain ⟨R₁, hR₁⟩ := hP.exists_mem
  obtain ⟨R₂, hR₂⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max R₁ (R₂ + 1), fun R hR Q hQR hQl hQ hQC => ?_⟩
  have h0 {x : M} (hx : R ≤ W.time x) : ∀ᶠ y in 𝓝 x, ∀ l, (P.metric l).toFun y = 1 := by
    filter_upwards [P.isCompact_core.isClosed.isOpen_compl.mem_nhds fun h =>
      ((hR₂ (mem_image_of_mem _ h)).trans_lt (by linarith [(max_le_iff.1 hR).2])).not_ge hx]
      with y hy l using P.metric_eq_one l hy
  obtain ⟨P', h1, h2, -, h3⟩ :=
    hP.isCylindrical.exists_isOver_support_subset h0 hQR hQl hQ
  refine ⟨P', ⟨h1, fun l => ⟨?_, fun U hU b h A hA x => ?_⟩⟩,
    hP.isRegularBelow.congr (h3 C hP.isRegularBelow.isWithin hQC) h2, h2 ()⟩
  · rw [(h2 l).1]
    exact QuaternionBundle.Ends.mem_slicedData_congr
      (QuaternionBundle.Ends.slicedData_mono ((le_max_left _ _).trans hR) hR₁) (h2 l).2
  · show P'.term l _ x = InstantonKnot.formMap 1 _ (P'.term l A x)
    rw [(h2 l).2 _ (h.isConnection_carry.2 hA), (h2 l).2 A hA]
    exact hP.mem_commutingData U hU b h A hA x

omit [T2Space M] in
/-- **Data with the same terms at connections** have the same numbers of solutions. -/
theorem orbitNumber_eq_of_forall_isConnection {P P' : Family F Unit}
    (h : P'.metric () = P.metric ()) (h' : ∀ A, F.IsConnection A → P'.term () A = P.term () A)
    (𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (K : Set (Unit × (M → FormSpace))) :
    F.orbitNumber 𝒰 (P'.problem fun _ _ => ()) K 1 =
      F.orbitNumber 𝒰 (P.problem fun _ _ => ()) K 1 := by
  have h1 : ((P.problem fun _ _ => ()).coarsen (F.AreSymmetric 𝒰)).Coincides
      ((P'.problem fun _ _ => ()).coarsen (F.AreSymmetric 𝒰)) :=
    ⟨funext fun _ => h, rfl,
      fun _ hA hw => h' _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩
  exact h1.number_eq 1

end FurtherProofs.Orbifold.ModTwoSlice
