/-
Transfers between spheres carry the balls of the duals to one another.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.DualBalls
import Canon.Lemmas.FurtherTheory.Gray.BallExistence

/-!
# Balls of the duals between arbitrary spheres

Arches, valleys and straightening balls may be drawn on any sphere with a chart on the right
picture. Such a sphere is that of a presentation, so a transfer between two of them carries the
balls of the one to those of the other.

## Main results

* `FurtherTheory.BallTransfer.exists_sphereChoice`: a presentation with a given sphere.
* `FurtherTheory.BallTransfer.arch`, `FurtherTheory.BallTransfer.valley`,
  `FurtherTheory.BallTransfer.straightening`: the balls of the duals.
-/

noncomputable section

open Set CategoryTheory DefectTQFT

namespace FurtherTheory.BallTransfer

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}

/-- A family can be given any value at one place. -/
theorem exists_section_eq {I : Type*} {β : I → Type*} (F : ∀ i, β i) (i : I) (x : β i) :
    ∃ F' : ∀ i, β i, F' i = x := by
  classical
  exact ⟨Function.update F i x, Function.update_self ..⟩

/-- Every sphere between two sequences is the one of some choice of spheres. -/
theorem exists_sphereChoice {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    {X X' : FoldedSequence f g}
    (s : Σ S : DefectObj D, S.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X X')
      fun q => [cubeOutward q]) :
    ∃ P : DualPresentation A, (⟨P.sphere X X', P.sphereChart X X'⟩ : Σ S : DefectObj D,
      S.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X X') fun q => [cubeOutward q]) =
        s := by
  obtain ⟨P₀⟩ := nonempty_dualPresentation A
  obtain ⟨F, hF⟩ := exists_section_eq
    (β := fun p : Σ (a b : A.data.D3) (f g : SurfaceWord A.data a b),
      FoldedSequence f g × FoldedSequence f g => Σ S : DefectObj D, S.complex.PictureIso cubeBoundary
        (sphereMark FoldedLabel.glyph p.2.2.2.2.1 p.2.2.2.2.2) fun q => [cubeOutward q])
    (fun p => ⟨P₀.sphere p.2.2.2.2.1 p.2.2.2.2.2, P₀.sphereChart p.2.2.2.2.1 p.2.2.2.2.2⟩)
    ⟨a, b, f, g, X, X'⟩ s
  obtain ⟨P, hP⟩ := BallExistence.exists_dualPresentation (A := A)
    { sphere := fun {a b f g} X X' => (F ⟨a, b, f, g, X, X'⟩).1
      sphereChart := fun {a b f g} X X' => (F ⟨a, b, f, g, X, X'⟩).2 }
  have key : ∀ C : SphereChoice (FoldedLabel.glyph (A := A)), P.toSphereChoice = C →
      (⟨P.sphere X X', P.sphereChart X X'⟩ : Σ S : DefectObj D,
        S.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X X')
          fun q => [cubeOutward q]) = ⟨C.sphere X X', C.sphereChart X X'⟩ := by
    rintro _ rfl
    rfl
  exact ⟨P, (key _ hP).trans hF⟩

/-- A transfer carries every straightening ball of a 1-morphism to every other one. -/
theorem straightening {S S' : DefectObj D} {a b : A.data.D3} {f : SurfaceWord A.data a b}
    {ψ : S.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
      fun q => [cubeOutward q]}
    {ψ' : S'.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
      fun q => [cubeOutward q]}
    {W : DefectBordism (DefectObj.empty D) S} {W' : DefectBordism (DefectObj.empty D) S'}
    (hW : W.IsStraighteningBall f ψ) (hW' : W'.IsStraighteningBall f ψ') {t : S ⟶ S'}
    (ht : IsSphereTransfer
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
      (fun x => (ψ.toHomeomorph x).1) (fun x => (ψ'.toHomeomorph x).1) t) :
    W.toHom ≫ t = W'.toHom := by
  obtain ⟨P, hP⟩ := exists_sphereChoice ⟨S, ψ⟩
  obtain ⟨P', hP'⟩ := exists_sphereChoice ⟨S', ψ'⟩
  cases hP
  cases hP'
  rw [(DualBalls.triangulatorBall_determined P f).1 W hW,
    (DualBalls.triangulatorBall_determined P' f).1 W' hW']
  exact (DualBalls.triangulatorBall_determined P f).2 P' t ht

/-- A transfer carries every arch over a 2-morphism to every other one. -/
theorem arch {S S' : DefectObj D} {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    {X : FoldedSequence f g}
    {ψ : S.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil)
      fun q => [cubeOutward q]}
    {ψ' : S'.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil)
      fun q => [cubeOutward q]}
    {W : DefectBordism (DefectObj.empty D) S} {W' : DefectBordism (DefectObj.empty D) S'}
    (hW : W.IsBall (evMark X) ![1, 1, 1] ψ) (hW' : W'.IsBall (evMark X) ![1, 1, 1] ψ') {t : S ⟶ S'}
    (ht : IsSphereTransfer
      (sphereMark FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil)
      (fun x => (ψ.toHomeomorph x).1) (fun x => (ψ'.toHomeomorph x).1) t) :
    W.toHom ≫ t = W'.toHom := by
  obtain ⟨P, hP⟩ := exists_sphereChoice ⟨S, ψ⟩
  obtain ⟨P', hP'⟩ := exists_sphereChoice ⟨S', ψ'⟩
  cases hP
  cases hP'
  rw [(DualBalls.evBall_determined P X).1 W hW, (DualBalls.evBall_determined P' X).1 W' hW']
  exact (DualBalls.evBall_determined P X).2 P' t ht

/-- A transfer carries every valley over a 2-morphism to every other one. -/
theorem valley {S S' : DefectObj D} {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    {X : FoldedSequence f g}
    {ψ : S.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
      fun q => [cubeOutward q]}
    {ψ' : S'.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
      fun q => [cubeOutward q]}
    {W : DefectBordism (DefectObj.empty D) S} {W' : DefectBordism (DefectObj.empty D) S'}
    (hW : W.IsBall (coevMark X) ![1, 1, 1] ψ) (hW' : W'.IsBall (coevMark X) ![1, 1, 1] ψ')
    {t : S ⟶ S'}
    (ht : IsSphereTransfer
      (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
      (fun x => (ψ.toHomeomorph x).1) (fun x => (ψ'.toHomeomorph x).1) t) :
    W.toHom ≫ t = W'.toHom := by
  obtain ⟨P, hP⟩ := exists_sphereChoice ⟨S, ψ⟩
  obtain ⟨P', hP'⟩ := exists_sphereChoice ⟨S', ψ'⟩
  cases hP
  cases hP'
  rw [(DualBalls.coevBall_determined P X).1 W hW, (DualBalls.coevBall_determined P' X).1 W' hW']
  exact (DualBalls.coevBall_determined P X).2 P' t ht

end FurtherTheory.BallTransfer

end
