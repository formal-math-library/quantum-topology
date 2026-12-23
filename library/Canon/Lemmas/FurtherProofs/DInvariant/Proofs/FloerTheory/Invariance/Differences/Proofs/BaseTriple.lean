import Canon.Lemmas.FloerApplications.Signs.Triangle.Corners
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.BlockMatching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.TamedBridge

/-!
# The first triple of a move

With one basepoint, any systems for tamed paths of the diagram of a move and of its small pair
are, up to the ratio one on every class, the first two of three systems that carry a system for
triangles at all tamed paths.  So the middle system of such a triple may be taken to have a given
top cycle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Differences.exists_baseTriple`: the triple.
* `FurtherProofs.DInvariant.FloerTheory.Differences.exists_baseTriple_of_data`: the middle system
  given on the paths of data. -/

open Set Function HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Orientation FarFloer.ContactIndependence

open FarFloer.Signs (IsTamedTriangleFamily)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Differences

/-- **The first triple of a move, with given middle system.** -/
theorem exists_baseTriple {D : PointedDiagram} (hk : D.k = 1)
    {c : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c)
    (hbc : CurveFamily.Crosses D.upper c) (hx : CurveFamily.Crosses D.lower c)
    (hno : ∀ i j k, range (D.lower i) ∩ range (D.upper j) ∩ range (c k) = ∅)
    (hspan : ∀ i, ∃ m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩) =
        ∑ k, m k * Circle.degree
          (u.comp ⟨D.upper k, (D.upper_isSmoothEmbedding k).isEmbedding.continuous⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ D.upper)) (torus (range ∘ c))
        (y : SymmetricProductSpace D.Surface D.d) y'))
    (oab : TamedOrientations D)
    (obc : TamedOrientations (withCircles (isDiagramFamily_upper D) hc hbc)) :
    ∃ (o₀ : TamedOrientations D)
      (obc₀ : TamedOrientations (withCircles (isDiagramFamily_upper D) hc hbc))
      (q₀ : TamedOrientations (withCircles (isDiagramFamily_lower D) hc hx)),
      (∀ ⦃x y : D.Generator⦄ (φ : Degeneration.Cls D.lower D.upper x y),
        HasSignRatio oab o₀ φ 1) ∧
      (∀ ⦃x y : (withCircles (isDiagramFamily_upper D) hc hbc).Generator⦄
        (φ : Degeneration.Cls D.upper c x y), HasSignRatio obc obc₀ φ 1) ∧
      ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) Jab →
        IsTamedPath (torus (range ∘ D.upper)) (torus (range ∘ c)) Jbc →
        IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ c)) Jac →
        ∃ G, Nonempty (TriangleOrientation o₀ obc₀ q₀ Jab Jbc Jac
          {K | IsTamedTriangleFamily (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (torus (range ∘ c)) K} G) := by
  let Qbc := withCircles (isDiagramFamily_upper D) hc hbc
  let Qac := withCircles (isDiagramFamily_lower D) hc hx
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have := NeZero.mk D.d_pos.ne'
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk.le
  have hsmooth : ∀ {Q : PointedDiagram} (k : Fin Q.d),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => Q.lower k (Circle.exp θ) := fun k =>
    (PointedDiagram.lower_isSmoothEmbedding _ k).contMDiff.comp contMDiff_circleExp
  have hb := fun k : Fin D.d => hsmooth (Q := Qbc) k
  have hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) := fun k =>
    (hc.isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  obtain ⟨Oab, Obc, Oac, hO⟩ := FarFloer.Signs.hasTamedTriangleSystems D.Surface D.d D.lower
    D.upper c D.d_pos hno D.isCurveFamily_lower D.isCurveFamily_upper Qac.isCurveFamily_upper
    D.crosses hbc hx hsmooth hb hcs
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.genus_add_k_sub_one
    have := D.d_pos
    omega
  obtain ⟨o₀, obc₀, q₀, h₁, h₂, h⟩ := FarFloer.Signs.exists_system_forall_of_blocks
    D.isCurveFamily_lower D.isCurveFamily_upper Qac.isCurveFamily_upper D.crosses hbc hx hsmooth
    hb hcs (p := D.w)
    (fun i => ⟨D.w_notMem i, fun h => h.elim (fun h' => D.w_notMem i (Or.inr h')) (hc.w_notMem i)⟩)
    (FarFloer.Signs.joined_corners D.isOfType hd
      D.isCurveFamily_upper Qac.isCurveFamily_upper hspan hjoined)
    (fun _ h => h) (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath D) (fun _ _ _ => rfl)
    (fun _ h => h) (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath Qbc) (fun _ _ _ => rfl)
    (fun z hz => (D.upper_component z hz).exists) (o₀ab := Oab) (o₀bc := Obc) Oac oab obc
  refine ⟨o₀, obc₀, q₀, fun x y φ => ?_, fun x y φ => ?_, fun Jab Jbc Jac ha hb' hc' => ?_⟩
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    exact h₁ φ F hF fun i j => congrArg (fun k => F (D.w k)) (Subsingleton.elim i j)
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    exact h₂ φ F hF fun i j => congrArg (fun k => F (D.w k)) (Subsingleton.elim i j)
  · obtain ⟨G, ⟨O⟩⟩ := hO Jab Jbc Jac ha hb' hc'
    exact ⟨G, h _ _ _ _ _ O⟩

/-- **The first triple of a move, the middle system given on the paths of data.**  The middle
system of the triple has the signs of the given one over every class at those paths. -/
theorem exists_baseTriple_of_data {D : PointedDiagram} (hk : D.k = 1)
    {c : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c)
    (hbc : CurveFamily.Crosses D.upper c) (hx : CurveFamily.Crosses D.lower c)
    (hno : ∀ i j k, range (D.lower i) ∩ range (D.upper j) ∩ range (c k) = ∅)
    (hspan : ∀ i, ∃ m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩) =
        ∑ k, m k * Circle.degree
          (u.comp ⟨D.upper k, (D.upper_isSmoothEmbedding k).isEmbedding.continuous⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ D.upper)) (torus (range ∘ c))
        (y : SymmetricProductSpace D.Surface D.d) y'))
    (oab : TamedOrientations D)
    {A : AnalyticData (withCircles (isDiagramFamily_upper D) hc hbc)}
    (obc : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.upper)) (torus (range ∘ c))) :
    ∃ (o₀ : TamedOrientations D)
      (obc₀ : TamedOrientations (withCircles (isDiagramFamily_upper D) hc hbc))
      (q₀ : TamedOrientations (withCircles (isDiagramFamily_lower D) hc hx)),
      (∀ ⦃x y : D.Generator⦄ (φ : Degeneration.Cls D.lower D.upper x y),
        HasSignRatio oab o₀ φ 1) ∧
      (∀ ⦃P⦄, A.IsPath P → ∀ ⦃x y : (withCircles (isDiagramFamily_upper D) hc hbc).Generator⦄
        (φ : Degeneration.Cls D.upper c x y) (O), obc₀.diskSign P φ O = obc.diskSign P φ O) ∧
      ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) Jab →
        IsTamedPath (torus (range ∘ D.upper)) (torus (range ∘ c)) Jbc →
        IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ c)) Jac →
        ∃ G, Nonempty (TriangleOrientation o₀ obc₀ q₀ Jab Jbc Jac
          {K | IsTamedTriangleFamily (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (torus (range ∘ c)) K} G) := by
  obtain ⟨ext, hext⟩ := exists_tamedExtension (A := A) obc
  obtain ⟨o₀, obc₀, q₀, h₁, h₂, h⟩ := exists_baseTriple hk hc hbc hx hno hspan hjoined oab ext
  refine ⟨o₀, obc₀, q₀, h₁, fun P hP x y φ O => ?_, h⟩
  rw [FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h₂ φ) P O, Units.val_one, one_mul]
  exact FarFloer.Signs.diskSign_eq_of_sign_eq (o := obc) (o' := ext) hP
    (FarFloer.Signs.isTamedPath_of_isPath hP) (fun r b hr hb => hext φ P r b hP hr hb) O

end FurtherProofs.DInvariant.FloerTheory.Differences

end
