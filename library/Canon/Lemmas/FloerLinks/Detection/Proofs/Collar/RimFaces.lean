/-
Lemmas only: the signs of an extended parallel sheet on the closed faces.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.RimSigns
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimShape
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetClose

/-!
# The faces of the rim of an extended parallel sheet

A carried map with the sign `a` on the level where a face of that sign has some weight, and with
the other sign where none has any, extends over the collar with the sign `a` on the closed faces
of that sign and the other sign on the other faces farther than half the overlap from them, if it
is carried along the field from levels high enough.  If the sheet never takes the value minus one,
no extension does.

## Main results

* `FloerLinks.Lattice.exists_rimFaces`
-/

noncomputable section

open Set Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- **The signs on the closed faces.**  One margin `m` serves all layouts and overlaps up to a
sixteenth; for each carried map extensions from levels high enough have the signs of a rim in the
faces of the sign `-a` within half the overlap of those of sign `a`. -/
theorem exists_rimFaces : ∃ m : ℝ, 0 < m ∧
    ∀ {N : ℕ} {κ a : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
      {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ},
      0 < N → L.IsRegular → κ ≤ 1 / 16 → IsCarriedSheet N κ L c₀ P φ e g →
      (∀ y ∈ frontier (roundedPart N κ L.sheets c₀), ∀ v o, IsNear v (latticeCoords N y) →
        octantCube v o ∈ cubesAt (latticeCoords N y) →
          (∀ f ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v f.1 f.2 = a →
            m ≤ faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) →
              3 / 4 * ‖g y‖ < a * (g y).im) ∧
          ((∀ f ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v f.1 f.2 = a →
              faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) = 0) →
            a * (g y).im < -(3 / 4 * ‖g y‖))) →
      ∃ b₀ < (15 / 16 : ℝ), ∀ (b : ℝ) (g' : Space → ℂ), b₀ ≤ b →
        (∀ y ∈ openRegion N L.sheets c₀,
          sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
            ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧
              (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
                ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
              b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
              ∀ z, latticeCoords N z = γ τ → g' y = unitValue (g z)) →
        ((∀ y ∈ openRegion N L.sheets c₀, g' y ≠ -1) ∧
          ∀ v o (G : Space → ℂ), SameRegion L.sheets c₀ (octantCube v o) → Continuous G →
            EqOn G g' (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) →
              ∀ y ∈ sectorBox N L.sheets v o, G y ≠ -1) →
        (∀ y ∈ openRegion N L.sheets c₀, g' y ≠ -1) ∧
        (∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g' G → ∀ y ∈ sectorBox N L.sheets v o₀, G y ≠ -1) ∧
        (∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g' G → ∀ f ∈ sectorFaces L.sheets v o₀,
            faceUnit L.sheets L.neg v f.1 f.2 = a → ∀ y ∈ faceBox N v f.1 f.2,
              3 / 4 ≤ a * (G y).im) ∧
        ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g' G → ∀ f ∈ sectorFaces L.sheets v o₀,
            faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ y ∈ faceBox N v f.1 f.2,
              (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
                (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
                  ∀ z ∈ faceBox N v h.1 h.2,
                    ∃ q, κ / 2 < |y (axisIndex q) - z (axisIndex q)| * N) →
                a * (G y).im ≤ -(3 / 4) := by
  obtain ⟨m, hm, hsigns⟩ := exists_rimSigns
  refine ⟨m, hm, fun {N κ a L c₀ P φ e g} hN hreg hκ₁ hg hlev => ?_⟩
  have hκ := hg.model.pos
  have hR : ∀ s : Square, s ∉ L.sheets →
      (s.cubeOn true ∈ {c | SameRegion L.sheets c₀ c} ↔
        s.cubeOn false ∈ {c | SameRegion L.sheets c₀ c}) := fun s hs =>
    ⟨fun h => Relation.ReflTransGen.tail h ⟨s, hs, true, rfl, rfl⟩,
      fun h => Relation.ReflTransGen.tail h ⟨s, hs, false, rfl, rfl⟩⟩
  have hopen : ∀ {q}, q ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} →
      latticeSpace N q ∈ openRegion N L.sheets c₀ := fun {q} hq => by
    rwa [openRegion_eq hreg.acute, mem_preimage, latticeCoords_latticeSpace hN]
  obtain ⟨b₀, hb₀, hfaces⟩ := hsigns (g := fun q => g (latticeSpace N q)) (neg := L.neg)
    (κ := κ) (a := a) hreg.acute L.squares.finite_toSet hR hκ hκ₁
    (hg.contDiff.continuous.comp contDiff_latticeSpace.continuous) fun q hq hv v o hn ho => by
    have hq' : latticeCoords N (latticeSpace N q) = q := latticeCoords_latticeSpace hN q
    have hy : latticeSpace N q ∈ frontier (roundedPart N κ L.sheets c₀) := by
      rw [mem_frontier_roundedPart_iff hN hreg.acute hκ (hκ₁.trans (by norm_num)),
        mem_roundedPart_iff_cellValue hreg.acute hκ (hκ₁.trans (by norm_num)), hq']
      exact ⟨⟨hq, hv.ge⟩, by rw [← hq'] at hv; exact hv⟩
    have := hlev _ hy v o (hq'.symm ▸ hn) (hq'.symm ▸ ho)
    rwa [hq'] at this
  refine ⟨b₀, hb₀, fun b g' hb hcurve hne => ?_⟩
  refine ⟨hne.1, fun v o ho G hG => hne.2 v o G ho hG.1.continuous hG.2, ?_⟩
  have key : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g' G → ∀ f ∈ sectorFaces L.sheets v o₀,
        ∀ y ∈ faceBox N v f.1 f.2,
          (faceUnit L.sheets L.neg v f.1 f.2 = a → 3 / 4 ≤ a * (G y).im) ∧
          ((∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
            (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
              ∀ z ∈ faceBox N v h.1 h.2,
                ∃ q, κ / 2 < |y (axisIndex q) - z (axisIndex q)| * N) →
            a * (G y).im ≤ -(3 / 4)) := by
    intro v o₀ ho G hG f hf y hy
    obtain ⟨hfo, hfe⟩ := mem_sectorFaces.1 hf
    have h := hfaces b hb (fun x => g' (latticeSpace N x)) (fun x hx hle => by
      obtain ⟨τ, γ, hτ, hγ₀, hγ, hlo, hhi, hval⟩ := hcurve _ (hopen hx) (by
        rw [← latticeCoords_latticeSpace hN x] at hle
        exact hle)
      exact ⟨τ, γ, hτ, hγ₀.trans (latticeCoords_latticeSpace hN x), hγ, hlo, hhi,
        hval _ (latticeCoords_latticeSpace hN _)⟩)
      v o₀ (fun x => G (latticeSpace N x)) ho
      (hG.1.continuous.comp contDiff_latticeSpace.continuous)
      (fun x hx => hG.2 ⟨by rw [sectorBox_eq, mem_preimage, latticeCoords_latticeSpace hN]
                            exact hx.1, hopen hx.2⟩)
      f.1 f.2 (latticeCoords N y) hfo hfe (mem_octantBox_iff.1 hy.1)
      (by rw [pointCoord_latticeCoords, hy.2])
    simp only [latticeSpace_latticeCoords hN] at h
    refine ⟨h.1, fun h58 hfar => h.2 (fun r => by rw [pointCoord_latticeCoords]; exact h58 r)
      fun i hi hia z hz hzp => ?_⟩
    obtain ⟨q, hq⟩ := hfar i hi hia (latticeSpace N z)
      ⟨mem_octantBox_iff.2 (by rwa [latticeCoords_latticeSpace hN]),
        by rw [← pointCoord_latticeCoords, latticeCoords_latticeSpace hN, hzp]⟩
    refine ⟨q, hq.trans_eq ?_⟩
    rw [← latticeCoords_latticeSpace hN z, pointCoord_latticeCoords, pointCoord_latticeCoords,
      latticeCoords_latticeSpace hN, ← sub_mul, abs_mul, Nat.abs_cast]
  exact ⟨fun v o ho G hG f hf hfa y hy => le_trans (by norm_num)
      ((key v o ho G hG f hf y hy).1 hfa),
    fun v o ho G hG f hf _ y hy h58 hfar =>
      ((key v o ho G hG f hf y hy).2 h58 hfar).trans (by norm_num)⟩

end FloerLinks.Lattice

end
