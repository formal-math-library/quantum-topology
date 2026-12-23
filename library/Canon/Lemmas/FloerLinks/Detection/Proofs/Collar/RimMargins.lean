/-
Lemmas only: a parallel sheet of a twin whose extensions have an opposite rim with margins.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Assembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimAscent
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimFaces
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimGraph
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimSheet

/-!
# Parallel sheets with the margins of an opposite rim

A modelled piece with straight sectors off the multiples of three has a twin whose parallel sheet
meets the frontier beyond a balance as extreme as wished.  Carried from levels high enough, its
extensions over the collar have on the closed faces all that placing needs to give an opposite rim.

## Main results

* `FloerLinks.Lattice.IsModel.exists_rimMargins`
-/

noncomputable section

open Set Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open FloerLinks.Detection.Collar (collarSheet)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- **Parallel sheets with margins.**  For every balance close enough to the extreme and every
height some twin has a parallel sheet that meets the frontier beyond that balance, and whose
extensions from levels high enough are nowhere minus one and have the signs, the graph and the
ascent of an opposite rim with margins. -/
theorem IsModel.exists_rimMargins (hN : 0 < N) (hreg : L.IsRegular) (h : IsModel N κ L c₀ P e)
    (hκ : κ ≤ 1 / 16) (hfill : P.filled = ∅)
    (hstraight : ∀ v C, ¬(3 : ℤ) ∣ normalCoord C v → ∀ o A B, A ≠ B → A ≠ C → B ≠ C →
      IsPlanarAt L.sheets L.neg v o A B C) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    ∃ c < (1 : ℝ), ∀ c', c ≤ c' → c' < 1 → ∀ b : Piece SphereThree → ℝ, (∀ Q, 0 < b Q) →
    ∃ P₂ η e₂ g, IsTwin P P₂ ∧ η ∈ Ioo 0 (b P₂) ∧
      IsCarriedSheet N κ L c₀ P₂ (collarSheet P₂ a η) e₂ g ∧ EqOn e₂ e P.edge ∧
      (∀ y ∈ frontier (roundedPart N κ L.sheets c₀), g y = 1 →
        a * signBalance N κ L y < -c') ∧
      ∃ b₀ < (15 / 16 : ℝ), ∀ (b' : ℝ) (g₂ : Space → ℂ), b₀ ≤ b' → 7 / 8 < b' → b' < 15 / 16 →
        (∃ (r : Space → ℝ × ℝ × ℝ) (d : ℝ), ContDiffOn ℝ ∞ r (openRegion N L.sheets c₀) ∧
          (∀ y ∈ openRegion N L.sheets c₀,
            sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ b' →
              cellValue L.sheets κ (r y) = d) ∧
          ∀ y ∈ openRegion N L.sheets c₀,
          sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
            ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
              (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
                ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
              b' ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
              ∀ z, latticeCoords N z = γ τ → g₂ y = unitValue (g z)) →
        ((∀ x ∈ P₂.side, collarSheet P₂ a η x ≠ -1) →
          (∀ y ∈ openRegion N L.sheets c₀, g₂ y ≠ -1) ∧
          ∀ v o (G : Space → ℂ), SameRegion L.sheets c₀ (octantCube v o) → Continuous G →
            EqOn G g₂ (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) →
              ∀ y ∈ sectorBox N L.sheets v o, G y ≠ -1) →
        (∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g₂ G → ∀ y ∈ sectorBox N L.sheets v o₀, G y ≠ -1) ∧
        (∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g₂ G → ∀ f ∈ sectorFaces L.sheets v o₀,
            faceUnit L.sheets L.neg v f.1 f.2 = a → ∀ y ∈ faceBox N v f.1 f.2,
              3 / 4 ≤ a * (G y).im) ∧
        (∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g₂ G → ∀ f ∈ sectorFaces L.sheets v o₀,
            faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ y ∈ faceBox N v f.1 f.2,
              (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
                (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
                  ∀ z ∈ faceBox N v h.1 h.2,
                    ∃ q, κ / 2 < |y (axisIndex q) - z (axisIndex q)| * N) →
                a * (G y).im ≤ -(3 / 4)) ∧
        (∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g₂ G → ∀ f ∈ sectorFaces L.sheets v o₀,
            faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ r s : Plane, r ≠ f.2 → s ≠ f.2 → r ≠ s →
              ¬(3 : ℤ) ∣ normalCoord r v →
              ∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a → h.2 ≠ r →
                h.1.side r = f.1.side r → (h.2 = s ∨ (h.2 = f.2 ∧ h.1.side s ≠ f.1.side s)) →
                ∀ y ∈ faceBox N v f.1 f.2,
                  |y (axisIndex r) * N - normalCoord r v| ∈ Icc (1 / 8 : ℝ) (3 / 16) →
                  |y (axisIndex s) * N - normalCoord s v| ≤ 1 / 4 → |(G y).im| ≤ 1 / 2 →
                    a * fderiv ℝ (fun z => (G z).im) y
                      (EuclideanSpace.single (axisIndex s) (sideSgn (f.1.side s))) < 0) ∧
        ∃ W : Space → ℝ, ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
          IsSectorExtension N L c₀ v o₀ g₂ G → ∃ W₀, IsSectorExtension N L c₀ v o₀ W W₀ ∧
            ∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = -a →
              ∀ y ∈ faceBox N v f.1 f.2,
                (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
                -(3 / 4) ≤ a * (G y).im →
                (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
                  y ∉ faceBox N v h.1 h.2) →
                ∃ u : Space, u (axisIndex f.2) = 0 ∧
                  (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
                    0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
                  0 < fderiv ℝ W₀ y u ∧
                  (|(G y).im| ≤ 3 / 4 → 0 < a * fderiv ℝ (fun z => (G z).im) y u) := by
  obtain ⟨c, hc, hascent⟩ := exists_rimAscent ha
  obtain ⟨m, hm, hfaces⟩ := exists_rimFaces
  refine ⟨c, hc, fun c' hcc' hc' b hb => ?_⟩
  obtain ⟨δ, hδ, hsheet⟩ := h.exists_rimSheet hN hreg hfill ha hm hc'
  obtain ⟨Λ, hascent⟩ := hascent δ hδ
  obtain ⟨P₂, η, e₂, g, htw, hη, hg, he₂, hlevel⟩ := hsheet Λ b hb
  obtain ⟨b₁, hb₁, hsigns⟩ := hfaces hN hreg hκ hg fun y hy => (hlevel y hy).2
  obtain ⟨b₂, hb₂, hgraph⟩ := hg.exists_rimGraph hN hreg hκ ha
    (fun y hy v o hv ho => ((hlevel y hy).2 v o hv ho).2) hstraight
  obtain ⟨b₃, hb₃, hrise⟩ := hascent hN hreg hκ hg fun y hy him => by
    obtain ⟨h₁, h₂, h₃⟩ := (hlevel y hy).1 him
    exact ⟨h₁, h₂.trans_le (neg_le_neg hcc'), h₃⟩
  refine ⟨P₂, η, e₂, g, htw, hη, hg, he₂,
    fun y hy h1 => ((hlevel y hy).1 (by rw [h1]; norm_num)).2.1,
    max b₁ (max b₂ b₃), max_lt hb₁ (max_lt hb₂ hb₃), fun b' g₂ hb' h78 h15 hcurve hne => ?_⟩
  simp only [max_le_iff] at hb'
  have hlines := hcurve
  obtain ⟨r, d, -, -, hr⟩ := hlines
  obtain ⟨-, hne', hsame, hopp⟩ := hsigns b' g₂ hb'.1 (fun y hy hle => by
      obtain ⟨τ, γ, hτ, hγ₀, -, hrest⟩ := hr y hy hle
      exact ⟨τ, γ, hτ, hγ₀, hrest⟩)
    (hne fun x _ => collarSheet_ne_neg_one x)
  refine ⟨hne', hsame, hopp, fun v o₀ ho G hG f hf hfa r s hr' hs hrs hv _ _ _ _ _ _ y hy hyr hys
    him => hgraph b' g₂ hb'.2.1 h78 h15.le hcurve v o₀ ho G hG f hf hfa r s hr' hs hrs hv y hy hyr
      (hys.trans (by norm_num)) him, hrise b' g₂ hb'.2.2 h78 h15 hcurve hopp⟩

end FloerLinks.Lattice

end
