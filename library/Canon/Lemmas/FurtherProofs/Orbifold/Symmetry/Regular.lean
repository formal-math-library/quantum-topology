/-
Regular data on orbifolds with ends which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Ample

/-!
# Regular data which automorphisms keep

Let automorphisms of the bundle over a four-dimensional orbifold with ends be free symmetries of the
slices far out.  Perturbations of the ends which commute with them make the solutions regular up to
dimension one.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry.exists_isRegularTo`: **regular data**
  with terms that begin late on the ends.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {R R' : ℝ} {Γ : Type*} {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : Γ → M → FormSpace} {u : Γ → ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : Γ → ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hu : ∀ g k, (N k).bundle.IsTurn (N k).bundle (u g k) (c g k)}

/-- **Regular data which automorphisms keep.**  The terms may begin as late on the ends as one
likes. -/
theorem exists_isRegularTo [∀ k, PreconnectedSpace (N k).Slice] (hW : W.IsSymmetry U hu R)
    (h : ∀ g, F.IsTurn F (U g) (b g))
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧
      (∀ S ∈ 𝓣, ∀ g, (hu g k).Keeps S.toFun) ∧ ∀ a, (N k).bundle.IsConnection a →
        (∀ ψ, (N k).bundle.IsTest ψ → (N k).bundle.covForm a ψ = 0 → ψ = 0) →
        (∀ g, (N k).bundle.IsGaugeEquivalent ((hu g k).carry a) a → (hu g k).IsInner) →
          SliceTerm.DetectsAt 𝓣 a) (hR : R < R') :
    ∃ P : Family F Unit, P.metric () = 1 ∧ P.IsWithin {x | R' ≤ W.time x} ∧
      P.IsSlicedAfter W 0 R' ∧ P.IsCylindrical W ∧
        (∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) ∧
          ∀ g, (h g).Keeps (P.term ()) := by
  have hR0 : 0 < R' := hW.nonneg.trans_lt hR
  have hR1 : R' ≤ R' + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨Q, hQR, hQl, hQ, hQ', hQw, -⟩ := W.exists_isLate_isSmoothTerm hR0
  choose 𝓣 h𝓣 hk hd using h𝓣
  obtain ⟨D, hD⟩ := W.exists_isDetecting h𝓣 (R' + 1)
  have h1 : (Q.family Unit).IsUniversallyRegular D W univ :=
    Family.isUniversallyRegular_of_isFreeSymmetry (hR0.le.trans hR1)
      (fun l _ => slicedData_subset hM (slicedData_mono hR1
        ((Q.family_term l).symm ▸ mem_slicedData_of_isLate hQ (fun _ _ => rfl) le_rfl hR0)))
      (fun x hx => absurd hx (Set.notMem_empty x)) hQ' hM hN (fun k _ g => hW.isFreeSymmetry g k) hD
      hk fun k _ => hd k
  obtain ⟨P, w, hP, h0, hPw, hPs, hPc, hr⟩ := exists_isRegularTo_late hM hN hR0 hQR hQl hQ hQ' hD
    fun z hz x hx L hL => h1 _ (fun _ => contDiff_const) z hz trivial one_ne_zero x hx L hL
  refine ⟨P, h0, hPw, hPs, hPc, hr, fun g A hA x => ?_⟩
  have h2 : (h g).Keeps Q.toFun := hW.keeps_of_isWeightedTerm h
    (fun A x hx => Q.eq_zero fun h => (hQR x h).not_gt (hx.trans_lt hR)) fun k =>
      (hQw k).elim fun φ hφ => ⟨_, φ, .inr (hW.isFreeSymmetry g k).keeps, hφ⟩
  rw [hP, hP, Pi.add_apply, Pi.add_apply, map_add, h2 A hA x,
    hW.keeps_perturbation_of_isDetecting h (hR.le.trans hR1) hD hk w g A hA x]

end FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry
