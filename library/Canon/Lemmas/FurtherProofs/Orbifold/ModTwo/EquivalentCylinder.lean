/-
The numbers of solutions on bundles which are equivalent to a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.CarriedDatum
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitCylinder

/-!
# Bundles which are equivalent to a cylinder

The numbers of solutions on a cylinder, modulo automorphisms, are the unit matrix up to a boundary.
So are the numbers of solutions on a bundle which is equivalent to a cylinder.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_one_of_isEquivalence`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {N : ModTwoSlice} {N' : Fin 1 ⊕ Fin 1 → ModTwoSlice}
  {G : ∀ e, Subgroup ((N' e).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {W : N.datum.bundle.cylinder.Ends (fun e => (N' e).datum) (Sum.elim (fun _ => -1) fun _ => 1)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {V : F.Ends (fun e => (N' e).datum) (Sum.elim (fun _ => -1) fun _ => 1)}
  {j : OpenPartialHomeomorph M (ℝ × N.datum.Slice)} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M} {R : ℝ}

open Classical in
/-- **The numbers of solutions on a bundle which is equivalent to a cylinder** are the unit matrix,
up to a boundary. -/
theorem exists_orbitBoundary_eq_one_of_isEquivalence (hN : ∀ e, N' e = N)
    (hW : W.IsReindexed N.datum.cylinder (.refl _)) (hG : ∀ e, (N' e).datum.IsSymmetryGroup (G e))
    (hG' : G (.inl 0) ≍ G (.inr 0)) (hGd : (N' (.inl 0)).datum.IsDetected (G (.inl 0)))
    {P : Family F Unit} (hP : IsRegularDatum P V G univ)
    (e : F.IsEquivalence N.datum.bundle.cylinder j U K) (hj : ∀ k t y,
      0 < Sum.elim (fun _ => -1) (fun _ => 1) k * t →
        j ((V.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hK : ∀ x ∈ K, V.time x ≤ 0) (hR : 0 < R) (hPR : P.IsWithin {x | R ≤ V.time x})
    (hP1 : P.metric () = 1) (hPl : V.IsLate (P.term ()) R) :
    ∃ f, ∀ s, (F.orbitNumber (V.symmetries G) (P.problem fun _ _ => ())
          {z | z.2 ∈ V.withOrbits G s} 1 : ZMod 2) + (if s (.inl 0) ≍ s (.inr 0) then 1 else 0) =
      orbitBoundary G (Sum.elim (fun _ => -1) fun _ => 1) f s := by
  have hC₀ : IsClosed {x | R ≤ V.time x} :=
    isClosed_le continuous_const V.isEndSystem.contMDiff.continuous
  have hKC : ∀ x ∈ j '' K, j.symm x ∉ {x | R ≤ V.time x} := by
    rintro _ ⟨x, hx, rfl⟩ h
    rw [e.symm_apply_apply] at h
    exact (hR.trans_le h).not_ge (hK x hx)
  have hj' (k t y) (ht : 0 < Sum.elim (fun _ => -1) (fun _ => (1 : ℝ)) k * t) :
      j.symm ((W.endAt k).map (t, y)) = (V.endAt k).map (t, y) := by
    rw [← hj k t y ht, e.symm_apply_apply]
  have hK' : ∀ x ∈ j '' K, W.time x ≤ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_max_right _ _).trans_eq
      ((e.max_time_eq hj le_rfl le_rfl x).trans (max_eq_left (hK x hx)))
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq_one hN hW hG hG' hGd
    (hP.carry hPR e.symm hC₀ hKC hj' hK' hR hP1 hPl)
  refine ⟨f, fun s => ?_⟩
  rw [← hf s, Family.orbitNumber_carry (fun k => (hG k).innerAutomorphisms_le) e.symm hj' hKC hC₀
    hPR (fun x => hP1 ▸ Matrix.PosDef.one) hP.mem_commutingData]

end FurtherProofs.Orbifold.ModTwoSlice
