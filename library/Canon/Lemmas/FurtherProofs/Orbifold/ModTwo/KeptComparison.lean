/-
Comparison modulo two of data over an orbifold which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Coincidence
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Ample
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detecting
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Limits

/-!
# Comparison of kept data modulo two

Two regular data on a four-orbifold with ends, which automorphisms keep, are joined by a path of
such data.  So their numbers of solutions modulo two differ by the boundary of a function which the
automorphisms keep.

## Main definition

* `FurtherProofs.Orbifold.ModTwoSlice.IsKeptDatum P W h`: regular data which automorphisms keep.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_boundary_eq_of_isKeptDatum`: **the comparison**.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} {N : κ → ModTwoSlice}
  {ε : κ → ℝ} {W : F.Ends (fun k => (N k).datum) ε} {Γ : Type*} {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : Γ → M → FormSpace} {h : ∀ g, F.IsTurn F (U g) (b g)}

/-- The family `P` consists of one metric and perturbation which the automorphisms keep.  It has
unique continuation from the ends, and the solutions of dimension zero are regular. -/
structure IsKeptDatum (P : Family F Unit) (W : F.Ends (fun k => (N k).datum) ε)
    (h : ∀ g, F.IsTurn F (U g) (b g)) : Prop where
  isCylindrical : P.IsCylindrical W
  exists_mem : ∃ R, (P.metric (), P.term ()) ∈ W.continuationData R
  keeps (g : Γ) : (h g).Keeps (P.term ())
  isRegularTo (x : ∀ k, (N k).Generator) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0

variable [Fintype κ] [T2Space M] [SigmaCompactSpace M] {u : ∀ k, (N k).datum.Symmetries Γ} {R : ℝ}

/-- **Two kept data are homotopic**: the difference of their numbers of solutions is the boundary of
a function which the automorphisms keep. -/
theorem exists_boundary_eq_of_isKeptDatum {ν : ℕ} (hM : HasIndexStep ν I M) (hν : 1 < ν)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hU : W.IsSymmetry U (fun g k => (u k).isTurn g) R)
    (hu : ∀ k, (u k).Detects) {P P' : Family F Unit} (hP : IsKeptDatum P W h)
    (hP' : IsKeptDatum P' W h) :
    ∃ f : EndFunction N, (∀ g x, f (fun k => (u k).perm g (x k)) = f x) ∧
      ((fun x => (P.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x}) +
        fun x => (P'.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x}) =
          EndFunction.boundary ε f := by
  -- one late term for both data
  have key {P : Family F Unit} (hP : IsKeptDatum P W h) : ∃ R₀, ∀ R' ≥ R₀, ∀ {Q : Perturbation F},
      (∀ x ∈ Q.support, R' ≤ W.time x) → Q.IsLocalOver W.time →
      (∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun (R' + 1)) → ∃ P' : Family F Unit,
        P'.IsRegularIn W Q (W.continuationData R' ∩ QuaternionBundle.keptData h) 0 ∧
          ∀ x, (P'.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} =
            (P.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} := by
    obtain ⟨R₁, hR₁⟩ := hP.exists_mem
    obtain ⟨R₂, hR₂⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨max R₁ (R₂ + 1), fun R' hR' Q hQR hQl hQ => ?_⟩
    obtain ⟨P', h1, h2⟩ := hP.isCylindrical.exists_isOver (fun x hx =>
      (hR₂ (mem_image_of_mem _ hx)).trans_lt (by linarith [(max_le_iff.1 hR').2])) hQR hQl hQ
    have h3 : (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
      ⟨funext fun l => (h2 l).1, rfl,
        fun l hA hw => (h2 l).2 _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩
    refine ⟨P', ⟨⟨h1, fun l => ⟨?_, fun g A hA x => ?_⟩⟩, fun x =>
      h3.isRegularTo_iff.2 (hP.isRegularTo x)⟩, fun x => congrArg Int.cast (h3.number_eq 1)⟩
    · rw [(h2 l).1]
      exact QuaternionBundle.Ends.mem_continuationData_congr
        (QuaternionBundle.Ends.continuationData_mono ((le_max_left _ _).trans hR') hR₁) (h2 l).2
    · show P'.term l _ x = InstantonKnot.formMap 1 _ (P'.term l A x)
      rw [(h2 l).2 _ ((h g).isConnection_carry.2 hA), (h2 l).2 A hA]
      exact hP.keeps g A hA x
  obtain ⟨R₁, h1⟩ := key hP
  obtain ⟨R₂, h2⟩ := key hP'
  obtain ⟨R', hR, hR₁, hR₂⟩ : ∃ R', R < R' ∧ R₁ ≤ R' ∧ R₂ ≤ R' :=
    ⟨max (R + 1) (max R₁ R₂), by simp, by simp, by simp⟩
  have hR0 : 0 < R' := hU.nonneg.trans_lt hR
  obtain ⟨Q, hQR, hQl, hQ, hQ', hQw, -⟩ := W.exists_isLate_isSmoothTerm hR0
  obtain ⟨p, hp, hp'⟩ := h1 R' hR₁ hQR hQl hQ'
  obtain ⟨q, hq, hq'⟩ := h2 R' hR₂ hQR hQl hQ'
  have hQk (g : Γ) : (h g).Keeps Q.toFun := hU.keeps_of_isWeightedTerm h
    (fun A x hx => Q.eq_zero fun h => (hQR x h).not_gt (hx.trans_lt hR)) fun k => by
      obtain ⟨φ, hφ⟩ := hQw k
      exact ⟨_, φ, .inr ((u k).isFreeSymmetry g).keeps, hφ⟩
  have hU' : W.IsSymmetry U (fun g k => (u k).isTurn g) R' :=
    ⟨hR0.le, fun g k p hp => hU.apply_map g k (hR.trans hp), hU.isFreeSymmetry⟩
  have hW' (U : Set M) (hU : IsClopen U) := hW U (isClopenOnStrata hU)
  have h3 := hU'.isAmple QuaternionBundle.Ends.isContinuationClass_continuationData
    (QuaternionBundle.Ends.isPathClosed_continuationData hW' hQ) hQk hW' (fun k => (N k).isRegular)
    hu
  obtain ⟨f, hf, h4⟩ := exists_parity_add_eq hM hν hW h3 hq hp
  refine ⟨fun x => (f.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x},
    fun g x => hU.parity_perm h g (fun l => (hf.mem l).2 g) x, funext fun x => ?_⟩
  rw [← h4 x, hp', hq']
  rfl

end FurtherProofs.Orbifold.ModTwoSlice
