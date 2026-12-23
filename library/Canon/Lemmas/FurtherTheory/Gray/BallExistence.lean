/-
Balls of the operations exist between all spheres.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations

/-!
# Existence of balls between arbitrary spheres

Between any spheres with charts on the right pictures there are balls of the identities, the three
compositions and the crossings and, for diagrams with folds, of the duals. So every choice of
spheres is that of a presentation.

## Main results

* `FurtherTheory.BallExistence.product`, `FurtherTheory.BallExistence.vcomp`,
  `FurtherTheory.BallExistence.hcomp`, `FurtherTheory.BallExistence.box`,
  `FurtherTheory.BallExistence.crossing`: the balls of the operations.
* `FurtherTheory.BallExistence.arch`, `FurtherTheory.BallExistence.valley`,
  `FurtherTheory.BallExistence.straightening`: the balls of the duals.
* `FurtherTheory.BallExistence.exists_dualPresentation`: presentations with given spheres.
-/

noncomputable section

open Set DefectTQFT

namespace FurtherTheory.BallExistence

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b c : A.data.D3}
  {S S' N : DefectObj D}

section Operations

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold)

include hglyph

/-- The cube over a 2-morphism is a ball on every sphere between the 2-morphism and itself. -/
theorem product {f g : SurfaceWord A.data a b} {X : StepSequence G f g}
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X) fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (DefectObj.empty D) S, W.IsBall (productMark glyph X) ![1, 1, 1] ψ := by
  obtain ⟨δ, hF⟩ := exists_isBallFrame_idBall hglyph.isLineOrTurn X
  have hreg := (X.isRegularPicture glyph hglyph.isLineOrTurn).mono (S := boxWithHoles ![1, 1, 1] [])
    (subset_univ _)
  obtain ⟨W, hW⟩ := exists_pictured_ball hglyph ψ hF.toIsCollarFrame hreg.isBent
    (isSemilinear_productMark glyph X)
    (fun p _ => hasLocalModel_of_product hglyph X (R := Homeomorph.refl _)
      ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩
      (.of_forall fun _ => rfl)) fun _ => 0
  exact ⟨W, isBall_of_isPictured hF _ hreg.isTame hW⟩

/-- Any three spheres are joined by a ball of vertical composition. -/
theorem vcomp {f g : SurfaceWord A.data a b} {X Y V : StepSequence G f g}
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q])
    (ψ' : S'.complex.PictureIso cubeBoundary (sphereMark glyph Y V) fun q => [cubeOutward q])
    (χ : N.complex.PictureIso cubeBoundary (sphereMark glyph X V) fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (S.tensor S') N,
      W.IsBallWithHoles (vcompMark glyph X Y V) ![1, 1, 2] χ ψ 0 ψ' (Pi.single 2 1) := by
  obtain ⟨F, δ, hF⟩ := exists_isBallFrame_vcomp hglyph.isLineOrTurn X Y V
  have hreg := isRegularPicture_vcompMark glyph hglyph.isLineOrTurn X Y V ![1, 1, 2]
  obtain ⟨W, hW⟩ := exists_pictured_ballWithHoles hglyph χ ψ ψ' hF.toIsCollarFrame (o := 0)
    (o' := Pi.single 2 1) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> simp; norm_num) ⟨2, .inl (by simp)⟩
    (fun p hp _ => (vcompMark_holePlace glyph X Y V hp).1)
    (fun p hp _ => (vcompMark_holePlace glyph X Y V hp).2) hreg.isBent
    (isSemilinear_vcompMark glyph X Y V) fun p hp => hasLocalModel_vcompMark glyph hglyph X Y V hp
  exact ⟨W, isBallWithHoles_of_isPictured hF _ _ _ _ _ hreg.isTame hW⟩

/-- Any three spheres are joined by a ball of horizontal composition. -/
theorem hcomp {f g h : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    {Y Y' : StepSequence G g h}
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    (ψ' : S'.complex.PictureIso cubeBoundary (sphereMark glyph Y Y') fun q => [cubeOutward q])
    (χ : N.complex.PictureIso cubeBoundary (sphereMark glyph (X.comp Y) (X'.comp Y'))
      fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (S.tensor S') N,
      W.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
        ![1, 2, 1] χ ψ (Pi.single 1 1) ψ' 0 := by
  obtain ⟨F, δ, hF⟩ := exists_isBallFrame_hcomp hglyph.isLineOrTurn X X' Y Y'
  have hreg := isRegularPicture_hcompMark glyph hglyph.isLineOrTurn X X' Y Y' ![1, 2, 1]
  obtain ⟨W, hW⟩ := exists_pictured_ballWithHoles hglyph χ ψ ψ' hF.toIsCollarFrame
    (o := Pi.single 1 1) (o' := 0) (fun i => by fin_cases i <;> simp; norm_num)
    (fun i => by fin_cases i <;> norm_num) ⟨1, .inr (by simp)⟩
    (fun p hp _ => (hcompMark_holePlace glyph X X' Y Y' hp).1)
    (fun p hp _ => (hcompMark_holePlace glyph X X' Y Y' hp).2) hreg.isBent
    (isSemilinear_hcompMark glyph X X' Y Y') fun p hp =>
      hasLocalModel_hcompMark glyph hglyph X X' Y Y' hp
  exact ⟨W, isBallWithHoles_of_isPictured hF _ _ _ _ _ hreg.isTame hW⟩

/-- Any three spheres are joined by a ball of the Gray product. -/
theorem box {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    (ψ' : S'.complex.PictureIso cubeBoundary (sphereMark glyph Y Y') fun q => [cubeOutward q])
    (χ : N.complex.PictureIso cubeBoundary (sphereMark glyph (X.box Y) (X'.box Y'))
      fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (S.tensor S') N,
      W.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] χ ψ
        (Pi.single 0 1 + Pi.single 1 1) ψ' 0 := by
  obtain ⟨F, δ, hF⟩ := exists_isBallFrame_box hglyph.isLineOrTurn X X' Y Y'
  have hreg := isRegularPicture_boxMark glyph hglyph.isLineOrTurn X X' Y Y' ![2, 2, 1]
  obtain ⟨W, hW⟩ := exists_pictured_ballWithHoles hglyph χ ψ ψ' hF.toIsCollarFrame
    (o := Pi.single 0 1 + Pi.single 1 1) (o' := 0)
    (fun i => by fin_cases i <;> simp <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    ⟨1, .inr (by simp)⟩
    (fun p hp _ => (boxMark_holePlace glyph X X' Y Y' hp).1)
    (fun p hp _ => (boxMark_holePlace glyph X X' Y Y' hp).2) hreg.isBent
    (isSemilinear_boxMark glyph X X' Y Y') fun p hp =>
      hasLocalModel_boxMark glyph hglyph X X' Y Y' hp
  exact ⟨W, isBallWithHoles_of_isPictured hF _ _ _ _ _ hreg.isTame hW⟩

/-- The cube of a crossing is a ball on every sphere between the two orders. -/
theorem crossing {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    {X : StepSequence G f f'} {Y : StepSequence G g g'}
    (ψ : S.complex.PictureIso cubeBoundary
      (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))))
      fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (DefectObj.empty D) S, W.IsBall (crossingMark glyph X Y) ![2, 2, 1] ψ := by
  obtain ⟨F, δ, ν, hF⟩ := exists_isBallFrame_crossing hglyph.isLineOrTurn X Y
  have hreg := isRegularPicture_crossingMark glyph hglyph.isLineOrTurn X Y
    (boxWithHoles ![2, 2, 1] [])
  obtain ⟨W, hW⟩ := exists_pictured_ball hglyph ψ hF.toIsCollarFrame hreg.isBent
    (isSemilinear_crossingMark glyph X Y)
    (fun p _ => hasLocalModel_crossingMark glyph hglyph X Y p) fun _ => 0
  exact ⟨W, isBall_of_isPictured hF _ hreg.isTame hW⟩

end Operations

section Duals

variable {f g : SurfaceWord A.data a b}

theorem boxWithHoles_one :
    boxWithHoles ![1, 1, 1] [] = {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
  ext q
  simp [boxWithHoles, Fin.forall_fin_succ]

/-- The arch over a 2-morphism is a ball on every sphere from the 2-morphism followed by its
dagger to the identity. -/
theorem arch {X : FoldedSequence f g}
    (ψ : S.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil)
      fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (DefectObj.empty D) S, W.IsBall (evMark X) ![1, 1, 1] ψ := by
  obtain ⟨δ, hF⟩ := exists_isBallFrame_evBall X
  have hbent : IsBentPicture (evMark X) (boxWithHoles ![1, 1, 1] []) :=
    boxWithHoles_one ▸ isBentPicture_evMark X
  obtain ⟨W, hW⟩ := exists_pictured_ball FoldedLabel.isLineOrFold_glyph ψ hF.toIsCollarFrame hbent
    (isSemilinear_evMark X) (fun p _ => hasLocalModel_evMark X p) fun _ => 0
  exact ⟨W, isBall_of_isPictured hF _ hbent.isTame hW⟩

/-- The valley over a 2-morphism is a ball on every sphere from the identity to the dagger of the
2-morphism followed by the 2-morphism. -/
theorem valley {X : FoldedSequence f g}
    (ψ : S.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
      fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (DefectObj.empty D) S, W.IsBall (coevMark X) ![1, 1, 1] ψ := by
  obtain ⟨δ, hF⟩ := exists_isBallFrame_coevBall X
  have hbent : IsBentPicture (coevMark X) (boxWithHoles ![1, 1, 1] []) :=
    boxWithHoles_one ▸ isBentPicture_coevMark X
  obtain ⟨W, hW⟩ := exists_pictured_ball FoldedLabel.isLineOrFold_glyph ψ hF.toIsCollarFrame hbent
    (isSemilinear_coevMark X) (fun p _ => hasLocalModel_coevMark X p) fun _ => 0
  exact ⟨W, isBall_of_isPictured hF _ hbent.isTame hW⟩

/-- There is a straightening ball of a 1-morphism on every sphere from its Z to the straight
surfaces. -/
theorem straightening
    (ψ : S.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
      fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (DefectObj.empty D) S, W.IsStraighteningBall f ψ := by
  obtain ⟨F, δ, ν, hF, hfix⟩ := exists_isCollarFrame_straightening f
  have hreg := ((FoldedSequence.straight f).isRegularPicture FoldedLabel.glyph
    FoldedLabel.isLineOrTurn_glyph).mono (S := boxWithHoles ![1, 1, 1] []) (subset_univ _)
  obtain ⟨W, hW⟩ := exists_pictured_ball FoldedLabel.isLineOrFold_glyph ψ hF hreg.isBent
    (isSemilinear_productMark _ _)
    (fun p _ => hasLocalModel_of_product FoldedLabel.isLineOrFold_glyph (FoldedSequence.straight f)
      (R := Homeomorph.refl _)
      ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩
      (.of_forall fun _ => rfl))
    fun _ => 0
  exact ⟨W, isStraighteningBall_of_isPictured hF hfix _ hreg.isTame hW⟩

/-- Every choice of spheres is that of a presentation with duals. -/
theorem exists_dualPresentation (C : SphereChoice (FoldedLabel.glyph (A := A))) :
    ∃ P : DualPresentation A, P.toSphereChoice = C := by
  have h : (FoldedLabel.glyph (A := A)).IsLineOrFold := FoldedLabel.isLineOrFold_glyph
  choose i hi using fun {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g) =>
    product h (C.sphereChart X X)
  choose v hv using fun {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (X Y V : FoldedSequence f g) => vcomp h (C.sphereChart X Y) (C.sphereChart Y V)
      (C.sphereChart X V)
  choose l hl using fun {a b : A.data.D3} {f g h' : SurfaceWord A.data a b}
    (X X' : FoldedSequence f g) (Y Y' : FoldedSequence g h') => hcomp h (C.sphereChart X X')
      (C.sphereChart Y Y') (C.sphereChart (X.comp Y) (X'.comp Y'))
  choose x hx using fun {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X X' : FoldedSequence f f') (Y Y' : FoldedSequence g g') =>
      box h (C.sphereChart X X') (C.sphereChart Y Y') (C.sphereChart (X.box Y) (X'.box Y'))
  choose k hk using fun {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X : FoldedSequence f f') (Y : FoldedSequence g g') =>
      crossing h (X := X) (Y := Y) (C.sphereChart _ _)
  choose e he using fun {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g) =>
    arch (X := X) (C.sphereChart _ _)
  choose d hd using fun {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g) =>
    valley (X := X) (C.sphereChart _ _)
  choose t ht using fun {a b : A.data.D3} (f : SurfaceWord A.data a b) =>
    straightening (f := f) (C.sphereChart _ _)
  exact ⟨{ toSphereChoice := C
           idBall := i, idBall_isBall := hi
           vcomp := v, vcomp_isBall := hv
           hcomp := l, hcomp_isBall := hl
           box := x, box_isBall := hx
           crossing := k, crossing_isBall := hk
           evBall := e, evBall_isBall := he
           coevBall := d, coevBall_isBall := hd
           triangulatorBall := t, triangulatorBall_isBall := ht }, rfl⟩

end Duals

end FurtherTheory.BallExistence

end
