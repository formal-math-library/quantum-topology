/-
Types VII and VIII: the curves of the two fibres of genus one as knots of the Berge list.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Arithmetic
import Canon.Lemmas.FloerLinks.Greene.Fibre.Knot
import Canon.Lemmas.FloerLinks.Greene.Fibre.ReadingsLines

/-!
# The curves of the fibres of genus one

A primitive class `v` of a fibre of genus one and a class `w` which completes it to a basis give a
knot on the surface of the splitting, primitive on both sides.  Its push-off into the second side
links it `θ v v` times and a loop with the class `w` there links it `θ w v` times, for the Seifert
pairing `θ` of the fibre, whose determinant is the product of the two signs of the arms.

## Main results

* `FloerLinks.Greene.Fibre.exists_isSurfaceKnot`: the knot of `(v, w)`.
* `FloerLinks.Greene.Fibre.exists_fibre_family`: both determinants.
-/

open Set Metric Function Manifold3 Manifold3.TunnelOne
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene.Fibre

attribute [local instance] Knot.SphereTunnel.fact_finrank

open Knot.SphereTunnel (S3)

/-- An arm as a curve of a side. -/
theorem exists_armCurve {H : Set S3} (hH : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ H)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (hm : ∀ t, γ t ∈ Surface.standard 2) : ∃ A : C(ℝ, H), ∀ t, (A t : S3) = exteriorMap (γ t) :=
  ⟨⟨fun t => ⟨exteriorMap (γ t), hH _ (hm t)⟩, (continuous_iff_continuousAt.2 fun t =>
    (isLocalDiffeomorphAt_exteriorMap (smoothHandlebody_subset_exteriorDomain
      (le_of_eq (hm t)))).contMDiffAt.continuousAt.comp hγ.continuousAt).subtype_mk _⟩,
    fun _ => rfl⟩

/-- **The knot of a basis of the fibre**: primitive on both sides of the splitting, with surface
slope `± θ v v` and a loop of the second side completing it which links it `θ w v` times. -/
theorem exists_isSurfaceKnot {sa sb : ℤ} (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    {v w : ℤ × ℤ} (hvw : v.1 * w.2 - v.2 * w.1 = 1) :
    ∃ k : Knot.Link (𝓡 3) S3 1, IsSurfaceKnot sideTwo sideOne k
      (seifertPairing (-sa) (-sb) 0 (-sb) v v).natAbs
      (seifertPairing (-sa) (-sb) 0 (-sb) w v) := by
  obtain ⟨k, hk, hp2, hp1, hs2, hs1, hwind⟩ := exists_knot_classes ha hb hvw
  have h1 : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ sideOne :=
    fun q hq => (exteriorMap_mem_inter hq).1
  have h2 : ∀ q ∈ Surface.standard 2, exteriorMap q ∈ sideTwo :=
    fun q hq => (exteriorMap_mem_inter hq).2
  have hca : Continuous (armA (sa : ℝ)) :=
    (contDiff_liftedCircle _ _ _ _ (by norm_num)).continuous
  have hcb : Continuous (armB (sb : ℝ)) :=
    (contDiff_liftedCircle _ _ _ _ (by norm_num)).continuous
  obtain ⟨A₁, hA₁⟩ := exists_armCurve h1 hca (armA_mem (sq_cast_eq_one ha).1)
  obtain ⟨B₁, hB₁⟩ := exists_armCurve h1 hcb (armB_mem (sq_cast_eq_one hb).1)
  obtain ⟨A₂, hA₂⟩ := exists_armCurve h2 hca (armA_mem (sq_cast_eq_one ha).1)
  obtain ⟨B₂, hB₂⟩ := exists_armCurve h2 hcb (armB_mem (sq_cast_eq_one hb).1)
  -- the windings on the knot of the dual maps and of the two directions
  let n : ℤ × ℤ → Fin 2 → ℤ := fun u => ![-u.2, u.1 + u.2]
  let b : Fin 2 → ℤ := ![-(sa * v.1), -(sa * v.1) - sb * v.2]
  have hn : ∀ i, HasWinding (fun t => dualPhase i ⟨k 0 t, (hk t).2⟩) (n v i) := fun i => by
    obtain ⟨wa, wb⟩ := hasWinding_dualPhase_arms ha hb A₂ B₂ hA₂ hB₂ i
    have h := hwind sideTwo h2 (dualPhase i) A₂ B₂ hA₂ hB₂ wa wb fun t => (hk t).2
    have e : v.1 * ![0, 1] i + v.2 * ![-1, 1] i = n v i := by
      fin_cases i <;> simp [n]
    rwa [e] at h
  have hpole : ∀ t, k 0 t ≠ Knot.spherePole := fun t => ne_spherePole_of_mem_sides (hk t).1
  have hlink : ∀ i, HasLinking k (lineCircle (lineSlope i) 0) (b i) := fun i => by
    refine hasLinking_lineCircle (lineSlope_ne_zero i) hpole
      (fun t => notMem_carrier_of_mem_sideOne i (hk t).1) ?_
    obtain ⟨wa, wb⟩ := hasWinding_lineReading_arms ha hb A₁ B₁ hA₁ hB₁ i
    have h := hwind sideOne h1 (lineReading i) A₁ B₁ hA₁ hB₁ wa wb fun t => (hk t).1
    have e : v.1 * -sa + v.2 * ![0, -sb] i = b i := by
      fin_cases i <;> simp [b] <;> ring
    rwa [e] at h
  refine ⟨k, isSmoothHeegaardSplitting_sides.symm, fun t => ?_, hp2, hp1, hs2, hs1,
    fun U hU hUs => ⟨n v 0 * b 0 + n v 1 * b 1, ?_, ?_⟩, ?_⟩
  · rw [← isSmoothHeegaardSplitting_sides.symm.inter_eq_frontier_fst]
    exact ⟨(hk t).2, (hk t).1⟩
  · congr 1
    simp [n, b, seifertPairing]
    ring
  · exact hasLinking_pushOff isSmoothHeegaardSplitting_sides.symm hpole hU hUs dualPhase
      (fun i => lineCircle (lineSlope i)) (fun i t => lineCircle_mem_sideTwo i t)
      (fun i t => lineCircle_notMem_sideOne i t)
      (fun i => lineCircle_ne_spherePole (lineSlope_ne_zero i)) hasWinding_dualPhase_lineCircle
      (fun t => (hk t).2) hn hlink
  -- the loop in the open second side
  · have : PathConnectedSpace openSideTwo :=
      isPathConnected_iff_pathConnectedSpace.1 isPathConnected_openSideTwo
    let c : Fin 2 → C(ℝ, openSideTwo) := fun i =>
      ⟨fun t => ⟨lineCircle (lineSlope i) 0 t,
        mem_openSideTwo_iff.2 ⟨lineCircle_mem_sideTwo i t, lineCircle_notMem_sideOne i t⟩⟩,
        ((lineCircle (lineSlope i)).contMDiff 0).continuous.subtype_mk _⟩
    obtain ⟨δ, hδp, hδ⟩ := exists_loop_combination c
      (fun i => Subtype.ext (by simpa [c] using (lineCircle (lineSlope i)).periodic 0 0)) (n w)
    have hoff : ∀ y : openSideTwo, (y : S3) ∉ k.carrier := fun y hy => by
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
      rw [Subsingleton.elim i 0] at ht
      exact (mem_openSideTwo_iff.1 y.2).2 (ht ▸ (hk t).1)
    refine ⟨⟨fun t => (δ t : S3), by fun_prop⟩, congrArg Subtype.val hδp,
      fun t => ⟨openSideTwo_subset (δ t).2, hoff (δ t)⟩,
      ⟨dualPhase 0, dualPhase 1, n v 0, n w 0, n v 1, n w 1, ?_, fun κ hκ => ?_,
        fun δ' hδ' => ?_⟩, ?_⟩
    · left
      simp [n]
      linear_combination hvw
    · have e : ∀ t, κ t = ⟨k 0 t, (hk t).2⟩ := fun t => Subtype.ext (hκ t)
      simp only [e]
      exact ⟨hn 0, hn 1⟩
    · have e : ∀ t, δ' t = ⟨δ t, openSideTwo_subset (δ t).2⟩ := fun t => Subtype.ext (hδ' t)
      have key : ∀ i, HasWinding (fun t => dualPhase i ⟨δ t, openSideTwo_subset (δ t).2⟩)
          (n w i) := fun i => by
        have h := hδ ((dualPhase i).comp ⟨Set.inclusion openSideTwo_subset,
          continuous_inclusion openSideTwo_subset⟩) (fun l => if i = l then 1 else 0)
          fun l => hasWinding_dualPhase_lineCircle i l
        have e : n w 0 * (if i = 0 then 1 else 0) + n w 1 * (if i = 1 then 1 else 0) = n w i := by
          fin_cases i <;> simp
        rwa [e] at h
      simp only [e]
      exact ⟨key 0, key 1⟩
    · intro U hU Θ hΘ γ hγ
      have h := hδ (Θ.comp ⟨fun y => ⟨y, hoff y⟩, by fun_prop⟩) b fun i =>
        hlink i U hU Θ hΘ (fun t => ⟨c i t, hoff (c i t)⟩) fun _ => rfl
      have e : ∀ t, γ t = ⟨δ t, hoff (δ t)⟩ := fun t => Subtype.ext (hγ t)
      have ew : n w 0 * b 0 + n w 1 * b 1 = seifertPairing (-sa) (-sb) 0 (-sb) w v := by
        simp [n, b, seifertPairing]
        ring
      rw [ew] at h
      simp only [e]
      exact h

/-- **The two families.**  For either determinant `e` a fibre with a Seifert matrix of
determinant `e` realises every basis `(v, w)` by a knot on the surface. -/
theorem exists_fibre_family (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∃ A B C D : ℤ, (B - C) ^ 2 = 1 ∧ A * D - B * C = e ∧
      ∀ (v w : ℤ × ℤ) (p : ℕ), v.1 * w.2 - v.2 * w.1 = 1 →
        (seifertPairing A B C D v v).natAbs = p →
          ∃ k : Knot.Link (𝓡 3) S3 1,
            IsSurfaceKnot sideTwo sideOne k p (seifertPairing A B C D w v) := by
  refine ⟨-1, -e, 0, -e, ?_, by ring, fun v w p hvw hp => hp ▸ ?_⟩
  · rcases he with rfl | rfl <;> norm_num
  · exact exists_isSurfaceKnot (sa := 1) (.inl rfl) he hvw

end FloerLinks.Greene.Fibre

end
