/-
Lemmas only: gauged cuts of two rigid triangles at a neck, with their signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.CornerCutPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.LatePieces

/-!
# The cuts of two triangles at a neck

Two rigid triangles in joined chart families have, as near as wished, good sections that vanish
late and gauges joined at the neck, in which the orientations of the empty borders multiply to the
product of the signs of the two triangles.

## Main results

* `FloerTheory.RectangleSigns.exists_cut_pieces`: the cuts.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (TriangleOrientation IsOverTriangle triangleOperator
  triangleSections triangleTargets triangleForms)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Ta Tb Tc Td : Set X}
  {Pab Pbc Pac Pcd Pad : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation Pab Ta Tb} {obc : CoherentOrientation Pbc Tb Tc}
  {oac : CoherentOrientation Pac Ta Tc} {oac' : CoherentOrientation Pac Ta Tc}
  {ocd : CoherentOrientation Pcd Tc Td} {oad : CoherentOrientation Pad Ta Td}
  {Jab Jbc Jac Jcd Jad : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Kabc Kacd : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {H₁ : Set ↥(Ta ∩ Tb)} {H₂ : Set ↥(Ta ∩ Tc)}
  (o₁ : TriangleOrientation oab obc oac Jab Jbc Jac Kabc H₁)
  (o₂ : TriangleOrientation oac' ocd oad Jac Jcd Jad Kacd H₂)
  {x : ↥(Ta ∩ Tb)} {y : ↥(Tb ∩ Tc)} {w : ↥(Ta ∩ Tc)} {z : ↥(Tc ∩ Td)} {v : ↥(Ta ∩ Td)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {K₁ K₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ₁ : FloerAnalysis.TriangleClass Ta Tb Tc (x : X) y w}
  {ψ₂ : FloerAnalysis.TriangleClass Ta Tc Td (w : X) z v}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Q₁ Q₂ : PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ)}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **Cuts of two rigid triangles at a neck**: near the pieces, late, gauged and joined at the neck,
framed by the empty borders with orientations that multiply to the product of the signs. -/
theorem exists_cut_pieces
    (h : IsJoinedPair Ta Tb Tc Td (x : X) y w z v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hsgn : IsTriangleSignSystem s sgn) (hF : F.ExtendsLocally)
    (hk₁ : K₁ ∈ Kabc) (hk₂ : K₂ ∈ Kacd)
    (hK₁ : IsTamedTriangleFamily Ta Tb Tc K₁) (hK₂ : IsTamedTriangleFamily Ta Tc Td K₂)
    (hS₁ : IsTriangleSetting Ta Tb Tc (x : X) y w Jab Jbc Jac K₁)
    (hS₂ : IsTriangleSetting Ta Tc Td (w : X) z v Jac Jcd Jad K₂)
    (ho₁ : ∀ r b, o₁.sign ψ₁ K₁ r b = triangleOrientationSign sgn F.abc (x : X) y w K₁ r b)
    (ho₂ : ∀ r b, o₂.sign ψ₂ K₂ r b = triangleOrientationSign sgn F.acd (w : X) z v K₂ r b)
    (hu₁ : u₁ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K₁ ψ₁)
    (hu₂ : u₂ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K₂ ψ₂)
    (hQ₁ : IsRigidPiece o₁ K₁ ψ₁ u₁ Φ₁ ρ r Q₁) (hQ₂ : IsRigidPiece o₂ K₂ ψ₂ u₂ Φ₂ ρ r Q₂)
    (hr : r < ρ) {m : ℝ} (hm : 0 < m) :
    ∃ (η₁ η₂ : PuncturedSections d isSpaced_zero p) (N S : ℝ) (k₁ k₂ : ℤ)
      (G₁ G₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      1 ≤ N ∧ R < N ∧ R + 1 ≤ S ∧
      (rep η₁ ∈ triangleSections d ∧ rep η₂ ∈ triangleSections d) ∧
      (∀ q, ‖rep η₁ q‖ ≤ r / 2 ∧ ‖rep η₂ q‖ ≤ r / 2) ∧
      (∀ q : ℝ × ℝ, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η₁ q = 0 ∧ rep η₂ q = 0) ∧
      ‖η₁ - Q₁.sol‖ ≤ m ∧ ‖η₂ - Q₂.sol‖ ≤ m ∧
      IsOverTriangle (triangleRep Φ₁ K₁ (rep η₁)) K₁ ψ₁ ∧
      IsOverTriangle (triangleRep Φ₂ K₂ (rep η₂)) K₂ ψ₂ ∧
      IsTriangleGauge F.abc (scaledTriangleRep (triangleRep Φ₁ K₁ (rep η₁)) K₁ 0) (x : X) y w k₁
        G₁ ∧
      IsTriangleGauge (F.acd.turnFirst k₁) (scaledTriangleRep (triangleRep Φ₂ K₂ (rep η₂)) K₂ 0)
        (w : X) z v k₂ G₂ ∧
      IsJoinedBeyond S (rep η₁) (rep η₂) ∧ IsJoinedBeyond S G₁ G₂ ∧
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ₁ K₁ (rep η₁)) K₁)
        (triangleSections d) (triangleTargets d) (triangleForms d) ∧
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ₂ K₂ (rep η₂)) K₂)
        (triangleSections d) (triangleTargets d) (triangleForms d) ∧
      triangleOrientationSign sgn F.abc (x : X) y w K₁ (triangleRep Φ₁ K₁ (rep η₁)) (noBorder d) *
          triangleOrientationSign sgn (F.acd.turnFirst k₁) (w : X) z v K₂
            (triangleRep Φ₂ K₂ (rep η₂)) (noBorder d) =
        o₁.triangleSign K₁ ψ₁ u₁ * o₂.triangleSign K₂ ψ₂ u₂ := by
  obtain ⟨hW₁, hψ₁, -⟩ := id hu₁
  obtain ⟨hW₂, hψ₂, -⟩ := id hu₂
  obtain ⟨N₁, hN₁⟩ := exists_cut_triangle_piece o₁ hk₁ hp hp' hS₁ h.fst hr hW₁ hψ₁ hQ₁ hm
  obtain ⟨N₂, hN₂⟩ := exists_cut_triangle_piece o₂ hk₂ hp hp' hS₂ h.snd hr hW₂ hψ₂ hQ₂ hm
  set N : ℝ := max (max N₁ N₂) (max 1 (R + 1))
  have hN1 : 1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNR : R < N := (lt_add_one R).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨η₁, hη₁, hle₁, hz₁, hd₁, -, -, hr₁, hb₁, hs₁⟩ :=
    hN₁ N ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨η₂, hη₂, hle₂, hz₂, hd₂, -, -, hr₂, hb₂, hs₂⟩ :=
    hN₂ N ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨k₁, k₂, G₁, G₂, S, hRS, hG₁, hG₂, hfS, hGS, hsame⟩ :=
    exists_gauged_pieces (F := F) h hsgn hF hK₁.settled hK₂.settled
      (hS₁.coeff _ _ _ _ _ _ h.fst).choose_spec (hS₂.coeff _ _ _ _ _ _ h.snd).choose_spec hr₁ hr₂
      hN1 hNR fun q _ hq => ⟨hz₁ q hq, hz₂ q hq⟩
  refine ⟨η₁, η₂, N, S, k₁, k₂, G₁, G₂, hN1, hNR, hRS, ⟨hη₁, hη₂⟩, fun q => ⟨hle₁ q, hle₂ q⟩,
    fun q hq => ⟨hz₁ q hq, hz₂ q hq⟩, hd₁, hd₂, hr₁, hr₂, hG₁, hG₂, hfS, hGS, hb₁, hb₂, ?_⟩
  rw [hsame _ hb₂, ← ho₁, ← ho₂, hs₁, hs₂]

end FloerTheory.RectangleSigns

end
