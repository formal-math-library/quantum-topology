/-
Regular data on four-orbifolds whose ends begin at other times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.StratumExtension
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.ExistsDatum
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitComparison
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ShiftedEnds

/-!
# Regular data for later ends and other closed sets

The ends of a four-dimensional orbifold may begin later: then the numbers of solutions stay the
same, and regular data for the later ends are regular.  Two regular data have homotopic numbers of
solutions, also if they are regular for different closed sets.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.orbitNumber_late`: the numbers for later ends.
* `FurtherProofs.Orbifold.ModTwoSlice.IsRegularDatum.of_late`: **regular data for later ends.**
* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_of_isRegularDatum`: **two regular
  data.**
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Regular families** are regular for larger closed sets. -/
theorem Family.IsRegularBelow.of_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {W : F.Ends N ε} {C C' : Set M} {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} {K : Set Λ} {k : ℤ} (h : P.IsRegularBelow W C K k)
    (hC : C ⊆ C') (hC' : IsClosed C') (hP : P.IsWithin C') : P.IsRegularBelow W C' K k where
  isClosed := hC'
  mem x hx := hC (h.mem x hx)
  isWithin := hP
  isRegularTo {T' F'} hF' x := by
    have h1 : (((hF'.mono hC).carryFamily h.isClosed h.isWithin).problem fun _ _ => ()).Coincides
        ((hF'.carryFamily hC' hP).problem fun _ _ => ()) := by
      refine Family.coincides fun l => ⟨rfl, fun A hA => ?_⟩
      obtain ⟨B, hB, hBA⟩ := hF'.exists_eqOn hC' hA
      exact (hF'.term_carryFamily hC' hP hB hA hBA l).trans
        ((hF'.mono hC).term_carryFamily h.isClosed h.isWithin hB hA (hBA.mono hC) l).symm
    exact h1.isRegularTo_iff.2 (h.isRegularTo (hF'.mono hC) x)

namespace ModTwoSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {κ : Type} {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ} {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Ends (fun k => (N k).datum) ε} {C C' : Set M}
  {P P' : Family F Unit} {r : ℝ} {hr : 0 ≤ r}

omit [T2Space M] in
/-- The numbers of solutions do not depend on the start of the ends. -/
theorem orbitNumber_late [Finite κ] (s : ∀ k, (N k).datum.Orbit (G k)) :
    F.orbitNumber ((W.late hr).symmetries G) (P.problem fun _ _ => ())
        {z | z.2 ∈ (W.late hr).withOrbits G s} 1 =
      F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1 := by
  have h1 := W.isShift_late hr
  have h2 : (W.late hr).withOrbits G s = W.withOrbits G s :=
    Set.ext fun A => exists_congr fun x => and_congr_right' (by rw [h1.withLimits_eq])
  rw [h1.symmetries_eq, h2]

/-- **Regular data for later ends** are regular. -/
theorem IsRegularDatum.of_late [Finite κ] (h : IsRegularDatum P (W.late hr) G C)
    (hW : ∀ x, 0 < W.time x → x ∈ C) {R : ℝ} (hR : 0 < R) (hP1 : P.metric () = 1)
    (hPl : (W.late hr).IsLate (P.term ()) R) (hPs : (W.late hr).IsSlicewise G (P.term ())) :
    IsRegularDatum P W G C where
  isCylindrical := h.isCylindrical.of_late
  exists_mem := ⟨R + r, QuaternionBundle.Ends.mem_slicedData_of_isLate
    (hPs.of_late.isLate fun _ _ hA hx => hPl.eq_zero hA (sub_lt_iff_lt_add.2 hx))
      (fun x _ => by rw [hP1]; rfl) le_rfl (by linarith)⟩
  mem_commutingData := (W.isShift_late hr).symmetries_eq G ▸ h.mem_commutingData
  isRegularBelow :=
    have h1 := h.isRegularBelow
    h1.of_late h1.isClosed subset_rfl hW h1.isWithin

/-- **Regular data** are regular for larger closed sets, if their majorants are cut off. -/
private theorem IsRegularDatum.exists_of_subset (h : IsRegularDatum P W G C) (hC : C ⊆ C')
    (hC' : IsClosed C') : ∃ P' : Family F Unit, IsRegularDatum P' W G C' ∧
      P'.metric () = P.metric () ∧ ∀ A, F.IsConnection A → P'.term () A = P.term () A := by
  have h0 := h.isRegularBelow
  obtain ⟨P', h1, h2, h3, h4⟩ := h0.isWithin.exists_forall_isWithin (W := W) h0.isClosed
  obtain ⟨R, hR⟩ := h.exists_mem
  refine ⟨P', ⟨h3 h.isCylindrical, ⟨R, ?_⟩, fun U hU b h' A hA x => ?_,
    (h0.congr (h4 C subset_rfl) fun l => ⟨congrFun h1 l, h2 l⟩).of_subset hC hC' (h4 C' hC)⟩,
      congrFun h1 (), h2 ()⟩
  · rw [h1]
    exact QuaternionBundle.Ends.mem_slicedData_congr hR (h2 ())
  · show P'.term () _ x = InstantonKnot.formMap 1 _ (P'.term () A x)
    rw [h2 () _ (h'.isConnection_carry.2 hA), h2 () A hA]
    exact h.mem_commutingData U hU b h' A hA x

/-- **Two regular data**, also for different closed sets, have homotopic numbers of solutions. -/
theorem exists_orbitBoundary_eq_of_isRegularDatum [Fintype κ] [SigmaCompactSpace M] {ν : ℕ}
    (hM : HasIndexStep ν I M) (hν : 1 < ν) (hS : IsSharp I M)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U)
    (hI : ∀ x : M, ¬IsClopenOnStrata I {x}) (hI' : ∀ x : M, HasSignChart 4 I x)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hC' : ∀ U, IsClopenOnStrata I U → (U ∩ C').Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : IsRegularDatum P W G C) (hP' : IsRegularDatum P' W G C') :
    ∃ f, ∀ s, (F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) +
        F.orbitNumber (W.symmetries G) (P'.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1 =
      orbitBoundary G ε f s := by
  have hCC := hP.isRegularBelow.isClosed.union hP'.isRegularBelow.isClosed
  obtain ⟨P₁, h1, h2, h3⟩ := hP.exists_of_subset subset_union_left hCC
  obtain ⟨P₁', h1', h2', h3'⟩ := hP'.exists_of_subset subset_union_right hCC
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq hM hν hS hW (fun x hx =>
    W.isEndSystem.hasOuterExtension_of_mem (fun U hU hxU => hx.elim (fun hx => hC U hU ⟨x, hxU, hx⟩)
      fun hx => hC' U hU ⟨x, hxU, hx⟩) fun k => (W.endAt k).isIdentification)
    hI (fun x _ => hI' x) hG hN h1 h1'
  refine ⟨f, fun s => ?_⟩
  rw [← hf s, orbitNumber_eq_of_forall_isConnection h2 h3,
    orbitNumber_eq_of_forall_isConnection h2' h3']

end ModTwoSlice

end FurtherProofs.Orbifold
