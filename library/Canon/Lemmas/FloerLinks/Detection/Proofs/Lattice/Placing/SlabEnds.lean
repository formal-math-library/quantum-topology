/-
Lemmas only: an extended map where the ends of its lines see a slab-like map.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CollarMotion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.MiddleMeet

/-!
# Ends of lines in middle slabs

Below the rounding an extended map has at a point the angle of the given map at the end of a line
of the field.  Where that end is in a compact set on which the given map is slab-like and the value
is near one, the line keeps the coordinate of a middle slab, so near the point the extended map
turns at a steady rate along that axis and is constant across it.

## Main results

* `FloerLinks.Lattice.exists_eventually_eq_exp`
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex}

/-- The turning of an angle at a steady rate along an axis has norm one. -/
theorem unitValue_exp (s : ℝ) :
    unitValue (Complex.exp ((s : ℂ) * Complex.I)) = Complex.exp ((s : ℂ) * Complex.I) :=
  unitValue_eq_self (Complex.norm_exp_ofReal_mul_I s)

/-- **Where the end of its line sees a slab-like map near one, an extended map is slab-like.** -/
theorem exists_eventually_eq_exp (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hL : L.HasThirdPlanes) {g : Space → ℂ} {W K : Set Space}
    (hg : IsSlabLike N g W) (hgc : Continuous g) (hK : IsCompact K) (hKW : K ⊆ W)
    (hgK : ∀ p ∈ K, g p ≠ 0) {g₂ : Space → ℂ} {r : Space → ℝ × ℝ × ℝ}
    (hr : ContinuousOn r (openRegion N L.sheets c₀))
    (hend : ∀ y ∈ openRegion N L.sheets c₀,
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
        ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
          (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
            ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
          ∀ z, latticeCoords N z = γ τ → g₂ y = unitValue (g z)) :
    ∃ δ > 0, ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ 15 / 16 →
      (∃ p ∈ K, latticeCoords N p = r y) → ‖g₂ y - 1‖ < δ →
        ∃ q, y ∈ middleSlab N q ∧ ∃ a t : ℝ, a ≠ 0 ∧
          ∀ᶠ z in 𝓝 y, spaceValue N κ L.sheets z ≤ 15 / 16 →
            g₂ z = Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I) := by
  set U := openRegion N L.sheets c₀
  -- the open set where the given map is linear in a middle slab
  set O := ⋃ (q : Plane) (a : ℝ) (t : ℝ) (_ : a ≠ 0), interior (middleSlab N q ∩
    {z | g z = Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I)}) with hO
  have hOopen : IsOpen O := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_interior
  have hzero : ∀ p ∈ K, unitValue (g p) = 1 → p ∈ O := fun p hp h1 => by
    obtain ⟨q, hq, a, ha, hev⟩ := hg p (hKW hp) h1
    exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨p (axisIndex q), mem_iUnion.2 ⟨ha,
      mem_interior_iff_mem_nhds.2 (inter_mem ((isOpen_middleSlab N q).mem_nhds hq) hev)⟩⟩⟩⟩
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ p ∈ K, ‖unitValue (g p) - 1‖ < δ → p ∈ O := by
    rcases (K \ O).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun p hp _ => sdiff_eq_empty.1 h0 hp⟩
    have hcont : ContinuousOn (fun p => ‖unitValue (g p) - 1‖) (K \ O) := by
      refine ((ContinuousOn.mul ?_ hgc.continuousOn).sub continuousOn_const).norm
      exact Complex.continuous_ofReal.comp_continuousOn
        (hgc.norm.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.2 (hgK p hp.1))
    obtain ⟨p₀, hp₀, hmin⟩ := (hK.diff hOopen).exists_isMinOn hne hcont
    refine ⟨‖unitValue (g p₀) - 1‖, norm_pos_iff.2 (sub_ne_zero.2 fun h1 =>
      hp₀.2 (hzero p₀ hp₀.1 h1)), fun p hp hlt => ?_⟩
    by_contra hn
    exact (isMinOn_iff.1 hmin p ⟨hp, hn⟩).not_gt hlt
  refine ⟨δ, hδ, fun y hyU hyv ⟨p, hpK, hpr⟩ hyδ => ?_⟩
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  -- a line of the field keeps the coordinate of a middle slab
  have hkeep : ∀ (q : Plane) (z : Space), z ∈ U → spaceValue N κ L.sheets z ≤ 15 / 16 →
      (z ∈ middleSlab N q ∨ T.symm (r z) ∈ middleSlab N q) →
        z (axisIndex q) = T.symm (r z) (axisIndex q) ∧ g₂ z = unitValue (g (T.symm (r z))) := by
    intro q z hzU hzv hslab
    obtain ⟨τ, γ, hτ, hγ0, hγe, hγ, hval⟩ := hend z hzU hzv
    refine ⟨?_, hval _ (by rw [hγe, ← hT, T.apply_symm_apply])⟩
    have hco : ∀ (w : Space), w ∈ middleSlab N q → ∃ n : ℤ, n % 3 = 1 ∧
        pointCoord q (T w) ∈ Ioo (n : ℝ) (n + 1) := fun w ⟨n, hn, hw⟩ => by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hw
      refine ⟨n, hn, ?_⟩
      rw [hT, pointCoord_latticeCoords]
      exact ⟨by linarith, by linarith⟩
    have key : pointCoord q (T z) = pointCoord q (r z) := by
      have hcurve := fun u hu => (hγ u hu).2.imp fun k hk => hk.2
      rcases hslab with hs | hs
      · obtain ⟨n, hn, hm⟩ := hco z hs
        have e := pointCoord_eq_of_middle_curve hL hcurve hn (left_mem_Icc.2 hτ)
          (by rw [hγ0, ← hT]; exact hm) τ (right_mem_Icc.2 hτ)
        rw [hγe, hγ0, ← hT] at e
        exact e.symm
      · obtain ⟨n, hn, hm⟩ := hco _ hs
        rw [T.apply_symm_apply] at hm
        have e := pointCoord_eq_of_middle_curve hL hcurve hn (right_mem_Icc.2 hτ)
          (by rw [hγe]; exact hm) 0 (left_mem_Icc.2 hτ)
        rwa [hγe, hγ0, ← hT] at e
    rw [← T.apply_symm_apply (r z), hT, pointCoord_latticeCoords, pointCoord_latticeCoords] at key
    exact mul_right_cancel₀ (Nat.cast_ne_zero.2 hN.ne') key
  have hpy : p = T.symm (r y) := by rw [← hpr, ← hT, T.symm_apply_apply]
  have hpO : p ∈ O := hδK p hpK (by
    obtain ⟨τ, γ, -, -, hγe, -, hval⟩ := hend y hyU hyv
    rwa [← hval p (by rw [hγe, hpr])])
  simp only [O, mem_iUnion] at hpO
  obtain ⟨q, a, t, ha, hpI⟩ := hpO
  have hps : p ∈ middleSlab N q := (interior_subset hpI).1
  obtain ⟨hq, -⟩ := hkeep q y hyU hyv (.inr (hpy ▸ hps))
  have hys : y ∈ middleSlab N q := by
    obtain ⟨n, hn, hlt⟩ := hps
    exact ⟨n, hn, by rwa [hq, ← hpy]⟩
  refine ⟨q, hys, a, t, ha, ?_⟩
  have hc : ContinuousAt (fun z => T.symm (r z)) y :=
    T.symm.continuous.continuousAt.comp (hr.continuousAt ((isOpen_openRegion hac).mem_nhds hyU))
  filter_upwards [(isOpen_openRegion hac).mem_nhds hyU, (isOpen_middleSlab N q).mem_nhds hys,
    hc.preimage_mem_nhds (isOpen_interior.mem_nhds (hpy ▸ hpI))] with z hzU hzs hzI hzv
  obtain ⟨hzq, hzg⟩ := hkeep q z hzU hzv (.inl hzs)
  rw [hzg, (interior_subset (show T.symm (r z) ∈ interior _ from hzI)).2, unitValue_exp, hzq]

end FloerLinks.Lattice

end
