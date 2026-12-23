/-
The balls of the duals are determined by their pictures and their spheres.
-/
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevId
import Canon.Lemmas.DefectTQFT.Gray.Cells.Transfer
import Canon.Lemmas.DefectTQFT.Gray.Realise.PresentationIndependence
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightCells
import Canon.Lemmas.DefectTQFT.Gray.Cells.TurnedBall

/-!
# Uniqueness of the balls of the duals

On one sphere all arches over a 2-morphism are one morphism of defect bordisms, and so are all
valleys and all straightening balls of a 1-morphism. The transfers between the spheres of
presentations form a system of isomorphisms and carry the balls of the one to those of the other.

## Main results

* `FurtherTheory.DualBalls.toHom_comp_eq_of_isBall`: a transfer carries balls to balls.
* `FurtherTheory.DualBalls.exists_transitions`: the system of the transfers.
* `FurtherTheory.DualBalls.evBall_determined`, `coevBall_determined`,
  `triangulatorBall_determined`: the balls of a presentation are the only ones on their spheres and
  go to those of every other presentation under transfers.
-/

open Set CategoryTheory DefectTQFT

noncomputable section

namespace FurtherTheory.DualBalls

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- A transfer carries a ball to any ball with the same picture, when the picture does not see
the margins. -/
theorem toHom_comp_eq_of_isBall {X Y : FoldedSequence f g} {M N : DefectObj D}
    {V : DefectBordism (DefectObj.empty D) M} {W : DefectBordism (DefectObj.empty D) N}
    {ψ : M.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y) fun q => [cubeOutward q]}
    {χ : N.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y) fun q => [cubeOutward q]}
    {t : M ⟶ N}
    (ht : IsSphereTransfer (sphereMark FoldedLabel.glyph X Y) (fun x => (ψ.toHomeomorph x).1)
      (fun x => (χ.toHomeomorph x).1) t)
    {μ : (Fin 3 → ℝ) → Mark D.Label} (hV : V.IsBall μ ![1, 1, 1] ψ)
    (hW : W.IsBall μ ![1, 1, 1] χ) (hbent : IsBentPicture μ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1})
    (hbd : EqOn μ (sphereMark FoldedLabel.glyph X Y) cubeBoundary) {η : ℝ} (h0 : 0 < η)
    (hη : η ≤ 1 / 4) (hμ : ∀ r, μ (fun i => marginClamp η (r i)) = μ r) :
    V.toHom ≫ t = W.toHom := by
  obtain ⟨F, hF, hFη⟩ := exists_marginFrame h0 hη
  have hf := ht.isFrameNormal
    (hV.isFrameNormal FoldedLabel.isLineOrTurn_glyph hbent hbd h0 hη hμ hF hFη fun _ => 0)
  have hg := hW.isFrameNormal FoldedLabel.isLineOrTurn_glyph hbent hbd h0 hη hμ hF hFη fun _ => 0
  refine IsFramedNormal.unique ⟨F, hf⟩ ⟨F, hg⟩ (fun r => ?_)
    (fun r hr => absurd (mem_univ r) hr) fun x => isEmpty_empty.elim x
  rw [← hμ, ← hμ r]
  refine congrArg μ (funext fun i => ?_)
  simp only [boxClamp, marginClamp, Pi.zero_apply, Pi.one_apply]
  grind

variable (P : DualPresentation A)

/-- The ball of the evaluation of a presentation is the only arch on its sphere, and an
isomorphism of spheres carries it to that of any other presentation. -/
theorem evBall_determined (X : FoldedSequence f g) :
    (∀ W : DefectBordism (DefectObj.empty D)
        (P.sphere (X.comp (FoldedSequence.dagger X)) .nil),
      W.IsBall (evMark X) ![1, 1, 1] (P.sphereChart (X.comp (FoldedSequence.dagger X)) .nil) →
        W.toHom = (P.evBall X).toHom) ∧
      ∀ (P' : DualPresentation A)
        (t : P.sphere (X.comp (FoldedSequence.dagger X)) .nil ⟶
          P'.sphere (X.comp (FoldedSequence.dagger X)) .nil),
        P.toPresentation.IsTransfer P'.toPresentation _ _ t →
          (P.evBall X).toHom ≫ t = (P'.evBall X).toHom := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  have h0 : 0 < min (1 / 8) (ξ / 2) := lt_min (by norm_num) (half_pos hξ)
  have hη : min (1 / 8) (ξ / 2) ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hμ := evMark_marginClamp X (hX _ (by linarith [min_le_right (1 / 8 : ℝ) (ξ / 2)]))
    (le_min (by norm_num) (half_pos hξ).le) (min_le_left _ _)
  refine ⟨fun W hW => (Category.comp_id _).symm.trans (toHom_comp_eq_of_isBall (.refl _ _) hW
    (P.evBall_isBall X) (isBentPicture_evMark X) (eqOn_evMark X) h0 hη hμ), fun P' t ht => ?_⟩
  exact toHom_comp_eq_of_isBall ht (P.evBall_isBall X) (P'.evBall_isBall X)
    (isBentPicture_evMark X) (eqOn_evMark X) h0 hη hμ

/-- The ball of the coevaluation of a presentation is the only valley on its sphere, and an
isomorphism of spheres carries it to that of any other presentation. -/
theorem coevBall_determined (X : FoldedSequence f g) :
    (∀ W : DefectBordism (DefectObj.empty D)
        (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X)),
      W.IsBall (coevMark X) ![1, 1, 1]
          (P.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X)) →
        W.toHom = (P.coevBall X).toHom) ∧
      ∀ (P' : DualPresentation A)
        (t : P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X) ⟶
          P'.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X)),
        P.toPresentation.IsTransfer P'.toPresentation _ _ t →
          (P.coevBall X).toHom ≫ t = (P'.coevBall X).toHom := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  have h0 : 0 < min (1 / 8) (ξ / 2) := lt_min (by norm_num) (half_pos hξ)
  have hη : min (1 / 8) (ξ / 2) ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hμ := coevMark_marginClamp X (hX _ (by linarith [min_le_right (1 / 8 : ℝ) (ξ / 2)]))
    (le_min (by norm_num) (half_pos hξ).le) (min_le_left _ _)
  refine ⟨fun W hW => (Category.comp_id _).symm.trans (toHom_comp_eq_of_isBall (.refl _ _) hW
    (P.coevBall_isBall X) (isBentPicture_coevMark X) (eqOn_coevMark X) h0 hη hμ), fun P' t ht => ?_⟩
  exact toHom_comp_eq_of_isBall ht (P.coevBall_isBall X) (P'.coevBall_isBall X)
    (isBentPicture_coevMark X) (eqOn_coevMark X) h0 hη hμ

/-- The straightening ball of a presentation is the only one on its sphere, and an isomorphism of
spheres carries it to that of any other presentation. -/
theorem triangulatorBall_determined (f : SurfaceWord A.data a b) :
    (∀ W : DefectBordism (DefectObj.empty D)
        (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f)),
      W.IsStraighteningBall f
          (P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)) →
        W.toHom = (P.triangulatorBall f).toHom) ∧
      ∀ (P' : DualPresentation A)
        (t : P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f) ⟶
          P'.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f)),
        P.toPresentation.IsTransfer P'.toPresentation _ _ t →
          (P.triangulatorBall f).toHom ≫ t = (P'.triangulatorBall f).toHom := by
  obtain ⟨θ, hθ, hθ', hd⟩ := exists_isDiagramMap_zorro_straight f
  refine ⟨fun W hW => ?_, fun P' t ht => ?_⟩
  · have hs : productMark FoldedLabel.glyph (FoldedSequence.straight f) =
        fun q => f.drawing (q 0) :=
      funext fun q => FoldedSequence.drawing_straight f _ _
    have hm : ∀ p ∈ cubeBoundary, (f.drawing (turnFace false θ p 0)).stratum =
        (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f)
          p).stratum := fun p _ => by
      have hz := hd.keeps.stratum_eq ![p 0, p 1, 0] (mem_univ _)
      simp only [sphereMark]
      by_cases h2 : p 2 = 0
      · rw [if_neg (by rw [h2]; norm_num), if_pos h2]
        rw [hs] at hz
        simpa [turnFace, h2, prismMap, productMark] using hz
      · rw [show turnFace false θ p = p by simp [turnFace, h2], if_neg h2]
        split_ifs
        · rw [FoldedSequence.drawing_straight]
        · rw [SurfaceWord.id_comp]
        · rw [SurfaceWord.comp_id]
    rw [DefectBordism.IsStraighteningBall, hs] at hW
    have h' := P.triangulatorBall_isBall f
    rw [DefectBordism.IsStraighteningBall, hs] at h'
    exact IsPicturedHom.unique
      ⟨W, rfl, DefectBordism.isPictured_of_straightening f hW hθ hθ' hd.outside hm fun _ => 0⟩
      ⟨_, rfl, DefectBordism.isPictured_of_straightening f h' hθ hθ' hd.outside hm fun _ => 0⟩
  · have hZ := ((FoldedSequence.zorro f).isRegularPicture FoldedLabel.glyph
      FoldedLabel.isLineOrTurn_glyph).isTame
    obtain ⟨φ, φ', hs⟩ := (P.isProductCell_triangulatorBall f hθ hθ' hd).comp_transfer ht
    exact DualPresentation.IsCell.eq_of_straight f hd hZ (isTame_productMark_straight f)
      (hs.isCell hZ (isTame_productMark_straight f)) (P'.isCell_triangulatorBall f hθ hθ' hd hZ)

variable (A) in
/-- The transfers between the spheres of the presentations with duals of one reading: there is
one isomorphism for every two, the identity for one and the same, and they compose. -/
theorem exists_transitions :
    ∃ t : ∀ (P P' : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y : FoldedSequence f g), P.sphere X Y ≅ P'.sphere X Y,
      (∀ (P P' : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y : FoldedSequence f g),
        P.toPresentation.IsTransfer P'.toPresentation X Y (t P P' X Y).hom) ∧
      (∀ (P : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y : FoldedSequence f g), (t P P X Y).hom = 𝟙 (P.sphere X Y)) ∧
      ∀ (P P' P'' : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y : FoldedSequence f g),
        (t P P' X Y).hom ≫ (t P' P'' X Y).hom = (t P P'' X Y).hom := by
  choose e he using fun P P' : DualPresentation A =>
    P.toPresentation.exists_transferIso P'.toPresentation FoldedLabel.isLineOrFold_glyph
  refine ⟨e, he, fun P _ _ _ _ X Y => ?_, fun P P' P'' _ _ _ _ X Y => ?_⟩
  · obtain ⟨δ, S, μ, ρ, hn, hb⟩ :=
      exists_isNormal_id_sphere FoldedLabel.isLineOrTurn_glyph X Y (P.sphereChart X Y)
    exact IsSphereTransfer.unique (he P P X Y) (.refl _ _) hn hb
  · obtain ⟨δ, S, μ, ρ, hn, hb⟩ :=
      exists_isNormal_id_sphere FoldedLabel.isLineOrTurn_glyph X Y (P.sphereChart X Y)
    exact IsSphereTransfer.unique
      (IsSphereTransfer.trans (he P P' X Y) (he P' P'' X Y)) (he P P'' X Y) hn hb

end FurtherTheory.DualBalls

end
