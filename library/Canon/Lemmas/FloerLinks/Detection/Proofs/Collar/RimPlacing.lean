/-
Lemmas only: placing an extended parallel sheet keeps its rim.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimPlaced
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.LineStraighten
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Placed

/-!
# Placing keeps an opposite rim

An extended sheet that is straight where both signs meet is turned by a small angle and straightened
in small tubes.  If it has the facts of an opposite rim with margins, the placed sheet so obtained
has an opposite rim.

## Main results

* `FloerLinks.Lattice.exists_placed_hasOppositeRim`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ ψ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **Placing keeps the rim.**  An extended sheet with the facts of an opposite rim with margins,
small and straight where both signs meet, gives a placed sheet with an opposite rim. -/
theorem exists_placed_hasOppositeRim (hN : 0 < N) (hreg : L.IsRegular) (hfill : P.filled = ∅)
    (h : IsExtendedSheet N κ L c₀ P ψ e g)
    (hsmall : ∃ ν : ℝ, 0 < ν ∧ ∀ κ' ∈ Ioc 0 ν,
      ∃ (e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (Φ : ℝ → SphereThree → ℂ),
        IsModel N κ' L c₀ P e' ∧ P.IsSheetPath Φ ∧ Φ 0 = φ ∧
          ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
          ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e' x → g y = Φ 1 x)
    (hst : IsStraightAtMixed N L c₀ g) {a δ : ℝ} (ha : a = 1 ∨ a = -1)
    (hne : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ y ∈ sectorBox N L.sheets v o₀, G y ≠ -1)
    (hsame : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
        faceUnit L.sheets L.neg v f.1 f.2 = a → ∀ y ∈ faceBox N v f.1 f.2,
          3 / 4 ≤ a * (G y).im)
    (hopp : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
        faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ y ∈ faceBox N v f.1 f.2,
          (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
            (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
              ∀ z ∈ faceBox N v h.1 h.2, ∃ q, δ < |y (axisIndex q) - z (axisIndex q)| * N) →
            a * (G y).im ≤ -(3 / 4))
    (hgraph : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
        faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ r s : Plane, r ≠ f.2 → s ≠ f.2 → r ≠ s →
          ¬(3 : ℤ) ∣ normalCoord r v →
          ∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a → h.2 ≠ r →
            h.1.side r = f.1.side r → (h.2 = s ∨ (h.2 = f.2 ∧ h.1.side s ≠ f.1.side s)) →
            ∀ y ∈ faceBox N v f.1 f.2,
              |y (axisIndex r) * N - normalCoord r v| ∈ Icc (1 / 8 : ℝ) (3 / 16) →
              |y (axisIndex s) * N - normalCoord s v| ≤ 1 / 4 → |(G y).im| ≤ 1 / 2 →
                a * fderiv ℝ (fun z => (G z).im) y
                  (EuclideanSpace.single (axisIndex s) (sideSgn (f.1.side s))) < 0)
    (hascent : ∃ W : Space → ℝ, ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∃ W₀, IsSectorExtension N L c₀ v o₀ W W₀ ∧
        ∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = -a →
          ∀ y ∈ faceBox N v f.1 f.2,
            (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) → -(3 / 4) ≤ a * (G y).im →
            (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
              y ∉ faceBox N v h.1 h.2) →
            ∃ u : Space, u (axisIndex f.2) = 0 ∧
              (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
                0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
              0 < fderiv ℝ W₀ y u ∧
              (|(G y).im| ≤ 3 / 4 → 0 < a * fderiv ℝ (fun z => (G z).im) y u)) :
    ∃ g', IsPlacedSheet N κ L c₀ P φ e g' ∧ HasOppositeRim N a δ L c₀ g' := by
  have hac := hreg.acute
  obtain ⟨s, hs, hT⟩ := exists_transversal_of_extended hN hac hfill h hsmall hst
    (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨G, hG⟩ := hT.exists_isSectorMaps
  obtain ⟨F, K, ν, hF⟩ := hG.exists_lineStraightening hN hac hT.straight
    (show (0 : ℝ) < 1 / 32 by norm_num)
  refine ⟨_, hT.isPlacedSheet_glued hN hreg hfill hG hF, ?_⟩
  choose! G₀ hG₀ hG₀e hG₀n _ _ using h.sector
  refine hasOppositeRim_of_near hN hac ha hne hsame hopp hgraph hascent
    (isRimNear_of_straightened (G₀ := G₀) (G := G) (G' := fun v o => F v o 1) hN hac hs
      (fun v o hc => ⟨hG₀ v o hc, hG₀e v o hc⟩) hG₀n
      (fun v o hc => ⟨hG.contDiff v o hc, hG.eqOn v o hc⟩) (fun v o hc => ⟨?_, fun z hz => ?_⟩)
      fun v o hc => ?_)
  · exact (hF.contDiff v o hc).comp (contDiff_const.prodMk contDiff_id)
  · show F v o 1 z = gluedStraightening N F 1 z
    rw [hF.glued_eq hc hz 1, Real.smoothTransition.one_of_one_le le_rfl]
  · obtain ⟨c, hc0, htube⟩ := hF.tube v o hc
    refine ⟨c, hc0, fun z hz => (htube z hz).imp_right ?_⟩
    rintro ⟨r, y, h1, hy, hz₁, hz₂, hcr, hint, hq⟩
    exact ⟨r, y, hy, h1, hint, hz₁, hz₂, hcr,
      fun q => ⟨(hq q).1.trans (by norm_num), (hq q).2⟩⟩

end FloerLinks.Lattice

end
