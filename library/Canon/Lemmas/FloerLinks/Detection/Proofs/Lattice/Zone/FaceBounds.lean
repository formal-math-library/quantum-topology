/-
Lemmas only: uniform bounds on the faces of a region with a placed sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceBoxSides
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.NearFaces
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform bounds on the faces

As there are finitely many squares, the map at a point of a small rounding is uniformly close to
its values at the near points of the near faces, and a face value close to one has zeros and both
sides of them close by.  Every open cover of the faces has a radius of Lebesgue.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.exists_faceModulus`
* `FloerLinks.Lattice.IsPlacedSheet.exists_faceSides`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A closed square is compact. -/
theorem isCompact_carrier (s : Square) : IsCompact s.carrier :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : Vertex → ℝ × ℝ × ℝ → ℂ}

/-- **The map near a face is that of the face**, uniformly. -/
theorem IsPlacedSheet.exists_faceModulus (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsPlacedSheet N κ L c₀ P φ e g)
    (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ρ < 1 / 4 ∧ ∀ y ∈ openRegion N L.sheets c₀, ∀ (s : L.squares) us,
      IsNearFace N L c₀ ρ y s us → ∀ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ ρ →
        ‖G ((s : Square).cubeOn us) z - g y‖ < ε := by
  classical
  -- the vertices of the squares
  let V : Set Vertex := ⋃ (o : Octant) (q : Plane) (_ : q ∈ planes),
    (fun v => octantFace v o q) ⁻¹' L.sheets
  have hV : V.Finite := finite_iUnion fun o => planes.finite_toSet.biUnion fun q _ =>
    (Finset.finite_toSet L.squares).preimage fun a _ b _ eab => by
      obtain ⟨_, _, _⟩ := o
      cases q <;> simp [octantFace, Square.ext_iff, Vertex.ext_iff] at eab ⊢ <;> omega
  have hnear : ∀ x : Vertex × Octant, ∃ ρ > 0, SameRegion L.sheets c₀ (octantCube x.1 x.2) →
      ∀ y ∈ openRegion N L.sheets c₀, ∀ a b, SameSector L.sheets x.1 x.2 a →
        SameSector L.sheets x.1 x.2 b → latticeCoords N y ∈ closedCube (octantCube x.1 a) →
        ∀ z ∈ closedCube (octantCube x.1 b), ‖z - latticeCoords N y‖ ≤ ρ →
          ‖G (octantCube x.1 b) z - g y‖ < ε := by
    intro x
    by_cases hx : SameRegion L.sheets c₀ (octantCube x.1 x.2)
    swap
    · exact ⟨1, one_pos, fun h' => absurd h' hx⟩
    obtain ⟨Gs, hGs, he, -⟩ := h.sector x.1 x.2 hx
    set S := ⋃ o : Octant, closedCube (octantCube x.1 o)
    have hS : IsCompact S := isCompact_iUnion fun o => isCompact_closedCube _
    have hu : UniformContinuousOn (fun z => Gs (latticeSpace N z)) S :=
      hS.uniformContinuousOn_of_continuous (hGs.comp contDiff_latticeSpace).continuous.continuousOn
    obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    refine ⟨d / 2, half_pos hd, fun _ y hy a b ha hb hya z hz hzy => ?_⟩
    have hbc : SameRegion L.sheets c₀ (octantCube x.1 b) := hx.trans hb.sameRegion
    have hsame : ∀ o', SameSector L.sheets x.1 b o' ↔ SameSector L.sheets x.1 x.2 o' := fun o' =>
      ⟨hb.trans, hb.symm.trans⟩
    have hbox : sectorBox N L.sheets x.1 b = sectorBox N L.sheets x.1 x.2 := by
      simp only [sectorBox, hsame]
    have he' : EqOn Gs g (sectorBox N L.sheets x.1 b ∩ openRegion N L.sheets c₀) := hbox.symm ▸ he
    have hy' : latticeSpace N (latticeCoords N y) = y := by
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      ext i
      fin_cases i <;> simp [latticeSpace, latticeCoords, hN']
    rw [((hG _ hbc).eq_sector hN hac rfl hbc hGs he' hz).1,
      ← he ⟨mem_biUnion ha (by
        rw [← hy']
        exact (latticeSpace_mem_octantBox_iff hN).2 hya), hy⟩, ← dist_eq_norm]
    have := hdist z (mem_iUnion.2 ⟨b, hz⟩) (latticeCoords N y) (mem_iUnion.2 ⟨a, hya⟩)
      (by rw [dist_eq_norm]; linarith)
    simpa [hy'] using this
  choose ρ hρ hmod using hnear
  set T := hV.toFinset ×ˢ (Finset.univ : Finset Octant)
  obtain ⟨d, hd, hdT, hd4⟩ : ∃ d > 0, (∀ x ∈ T, d ≤ ρ x) ∧ d < 1 / 4 := by
    have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), (∀ x ∈ T, d ≤ ρ x) ∧ d < 1 / 4 :=
      ((Finset.eventually_all T).2 fun x _ =>
        (eventually_le_nhds (hρ x)).filter_mono nhdsWithin_le_nhds).and
        ((eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨d, hd, hd'⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨d, hd, hd'⟩
  refine ⟨d, hd, hd4, fun y hy s us hs z hz hzy => ?_⟩
  set v := vertexNear N y
  obtain ⟨b, hb, hbu⟩ := exists_octantFace_of_close (v := v) hz (fun q => by
    have h₁ : |pointCoord q z - pointCoord q (latticeCoords N y)| ≤ d := by
      rw [show pointCoord q z - pointCoord q (latticeCoords N y) =
        pointCoord q (z - latticeCoords N y) by cases q <;> rfl]
      exact (abs_pointCoord_le q _).trans hzy
    calc |pointCoord q z - normalCoord q v|
        ≤ |pointCoord q z - pointCoord q (latticeCoords N y)| +
          |pointCoord q (latticeCoords N y) - normalCoord q v| := abs_sub_le _ _ _
      _ < 1 := by
        have := abs_sub_nearestVertex (latticeCoords N y) q
        simp only [v, vertexNear]
        linarith) us
  have ecube := cubeOn_eq_octantCube hb hbu
  have hsec := hs.2.1
  rw [ecube, cubeOf, inSector_iff hac] at hsec
  have hmem : (v, octantOf N y) ∈ T := by
    simp only [T, Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_univ, and_true]
    exact mem_iUnion₂.2 ⟨b, (s : Square).plane, mem_iUnion.2 ⟨mem_planes _,
      show octantFace v b (s : Square).plane ∈ L.sheets from hb.symm ▸ hs.1.1⟩⟩
  have hreg : SameRegion L.sheets c₀ (octantCube v (octantOf N y)) := by
    have h₁ := hs.1.2
    rw [ecube] at h₁
    exact h₁.trans hsec.symm.sameRegion
  rw [ecube]
  exact hmod (v, octantOf N y) hreg y hy (octantOf N y) b .refl hsec
    (mem_closedCube_cubeOf N y) z (ecube ▸ mem_closedCube_of_mem_carrier hz us)
    (hzy.trans (hdT _ hmem))

/-- **A value close to one has zeros and both sides close by.** -/
theorem IsPlacedSheet.exists_faceSides (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsPlacedSheet N κ L c₀ P φ e g)
    (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ μ > 0, ∀ (s : L.squares) us, L.IsFaceOf c₀ s us → ∀ z ∈ (s : Square).carrier,
      ‖G ((s : Square).cubeOn us) z - 1‖ < μ →
        (∃ z₀ ∈ (s : Square).carrier, ‖z₀ - z‖ ≤ ρ ∧ G ((s : Square).cubeOn us) z₀ = 1) ∧
        ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ w ∈ (s : Square).carrier, ‖w - z‖ ≤ ρ ∧
          0 < σ * (G ((s : Square).cubeOn us) w).im := by
  have key : ∀ x : L.squares × Bool, ∃ μ > 0, L.IsFaceOf c₀ x.1 x.2 →
      ∀ z ∈ (x.1 : Square).carrier, ‖G ((x.1 : Square).cubeOn x.2) z - 1‖ < μ →
        (∃ z₀ ∈ (x.1 : Square).carrier, ‖z₀ - z‖ ≤ ρ ∧ G ((x.1 : Square).cubeOn x.2) z₀ = 1) ∧
        ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ w ∈ (x.1 : Square).carrier, ‖w - z‖ ≤ ρ ∧
          0 < σ * (G ((x.1 : Square).cubeOn x.2) w).im := by
    rintro ⟨s, us⟩
    by_cases hs : L.IsFaceOf c₀ s us
    swap
    · exact ⟨1, one_pos, fun h' => absurd h' hs⟩
    set f := G ((s : Square).cubeOn us) with hf
    have hfc : Continuous f := (hG _ hs.2).contDiff.continuous
    set Z := {z₀ ∈ (s : Square).carrier | f z₀ = 1}
    set O := ⋃ z₀ ∈ Z, Metric.ball z₀ (ρ / 2)
    have hO : IsOpen O := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hK : IsCompact ((s : Square).carrier \ O) := (isCompact_carrier _).diff hO
    obtain ⟨μ, hμ, hμK⟩ : ∃ μ > 0, ∀ z ∈ (s : Square).carrier \ O, μ ≤ ‖f z - 1‖ := by
      rcases ((s : Square).carrier \ O).eq_empty_or_nonempty with e0 | hne
      · exact ⟨1, one_pos, fun z hz => absurd hz (by simp [e0])⟩
      obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
        (f := fun z => ‖f z - 1‖) (hfc.sub continuous_const).norm.continuousOn
      refine ⟨‖f z₀ - 1‖, norm_pos_iff.2 (sub_ne_zero.2 fun e1 => hz₀.2 ?_), fun z hz => hmin hz⟩
      exact mem_iUnion₂.2 ⟨z₀, ⟨hz₀.1, e1⟩, Metric.mem_ball_self (half_pos hρ)⟩
    refine ⟨μ, hμ, fun _ z hz hlt => ?_⟩
    obtain ⟨z₀, hz₀, hball⟩ : ∃ z₀ ∈ Z, z ∈ Metric.ball z₀ (ρ / 2) := by
      by_contra hno
      exact absurd hlt (not_lt.2 (hμK z ⟨hz, fun hzO => hno (by simpa [O] using hzO)⟩))
    rw [Metric.mem_ball, dist_eq_norm'] at hball
    refine ⟨⟨z₀, hz₀.1, by linarith, hz₀.2⟩, fun σ hσ => ?_⟩
    obtain ⟨r, n, -, -, hline, -⟩ := h.exists_zeroBox hN hac hs (hG _ hs.2) hz₀.1 hz₀.2
    obtain ⟨w, hw, hwσ, hwall⟩ :=
      hline σ hσ _ (Metric.closedBall_mem_nhds z₀ (half_pos hρ))
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact ⟨w, hwall s hz₀.1, by linarith [norm_sub_le_norm_sub_add_norm_sub w z₀ z], hwσ⟩
  choose μ hμ hprop using key
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ x, m ≤ μ x := by
    have hev : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ x, m ≤ μ x :=
      eventually_all.2 fun x => (eventually_le_nhds (hμ x)).filter_mono nhdsWithin_le_nhds
    obtain ⟨m, hm, hm'⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨m, hm, hm'⟩
  exact ⟨m, hm, fun s us hs z hz hlt => hprop (s, us) hs z hz (hlt.trans_le (hm' _))⟩

end FloerLinks.Lattice

end
