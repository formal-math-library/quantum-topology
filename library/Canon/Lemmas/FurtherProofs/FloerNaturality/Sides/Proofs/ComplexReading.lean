/-
The Floer complexes of a based manifold, read in a theory of bends.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.UniqueComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.SpinLabels

/-!
# Floer complexes in a theory of bends

A diagram in a based manifold, whose surface is read on a based surface, has a pair of handlebodies
there, with the Chern class of a `Spin^c` structure. The Floer complexes of the vertices are read in
a theory of bends when they are subobjects of the objects of these pairs, and the naturality maps
are those of the theory: maps on one surface are identities, diffeomorphisms act by their
restrictions, and stabilisations are bends.

## Main definitions

* `FurtherProofs.FloerNaturality.IsDiagramPair`: the pair of handlebodies of a diagram.
* `FurtherProofs.FloerNaturality.ComplexReading`: the complexes, read in a theory of bends.
-/

noncomputable section

open CategoryTheory Set Metric Canon HeegaardFloer FloerAnalysis Bruschlinsky
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {F : BasedSurface}

/-- The pair `P` of handlebodies with the boundary `F` is that of the diagram `D`, whose surface is
read on `F` by `d`: the circles of `D` are complete systems, and its generators with the structure
`s` have the label of `P`. -/
structure IsDiagramPair (s : X.SpinClass) (D : AnalyticDiagram X.orientation)
    (d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (P : BodyPair F) : Prop where
  isReadOn : F.IsReadOn D.basepoint d
  lower : P.lower.IsReadBy d D.lower
  upper : P.upper.IsReadBy d D.upper
  exists_label : ∃ κ, P.label = chernLabel P.lower P.upper κ ∧ ∀ x ∈ D.spinGenerators s,
    HasLabel (pullback (d.toHomeomorph : C(D.Surface, F)) κ) D.lower D.upper D.basepoint x.1

/-- The Floer complexes of the vertices of a based manifold, read in a model of a theory of
bends. -/
structure ComplexReading (f : Flavour) (s : X.SpinClass)
    (M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))) where
  /-- The complex of a vertex in the object of its pair. -/
  hom {g : ℕ} {n : FloerVertex X f s} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {P : BodyPair (M.surface g)} (h : IsDiagramPair s n.diagram d P) : vertexComplex n ⟶ M.obj P
  mono_hom {g : ℕ} {n : FloerVertex X f s} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {P : BodyPair (M.surface g)} (h : IsDiagramPair s n.diagram d P) : Mono (hom h)
  /-- Diffeomorphisms of the surface. -/
  hom_map {g : ℕ} {n : FloerVertex X f s} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {P P' : BodyPair (M.surface g)} (e : Diffeo (M.surface g) (M.surface g))
    (h : IsDiagramPair s n.diagram d P) (hP : BodyPair.move e P = P')
    (h' : IsDiagramPair s n.diagram (d.trans e.toDiffeomorph) P') :
    hom h ≫ (M.map e hP).hom = hom h'
  /-- Naturality maps on one surface. -/
  surface_hom {g : ℕ} {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsSurfaceMap n n' φ) (h₀ : _) {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : BodyPair (M.surface g)}
    (h : IsDiagramPair s n.diagram d P) (h' : IsDiagramPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫ hom h' = hom h
  /-- Vertices that are carried along. -/
  push_hom {g : ℕ} {n : FloerVertex X f s} {δ : BasedDiffeomorphism X X}
    (hδ : δ.PushesForward s s) {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {P : BodyPair (M.surface g)} (h : IsDiagramPair s n.diagram d P)
    (h' : IsDiagramPair s (n.push δ hδ).diagram d P) : (pushComplex n hδ).hom ≫ hom h' = hom h
  /-- Stabilisations. -/
  stabilisation_hom {g : ℕ} {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path}
    {ε : Ioo (0 : ℝ) (1 / 4)} {J' : n'.diagram.StructurePath}
    {h : K.ConnectedSum ε ≃ₜ n'.diagram.Surface} (hp : K.IsPlacedBy ε n'.diagram J' h)
    (hg : n'.diagram.genus = n.diagram.genus + 1) (hs : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hK : K.IsGeneralPosition s) (hlong : IsLongNeck K ε s J')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' K ε J' φ) (h₀ : _)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface (g + 1)} {P : BodyPair (M.surface g)}
    (hd : IsDiagramPair s n.diagram d P)
    (hd' : IsDiagramPair s n'.diagram d'
      (BodyPair.bend (M.cut g) (M.dual g) (BodyPair.move (M.base g) P)))
    (hlower : (M.cut g).curve.range = d' '' (h '' (K.newPart ε '' range K.lowerCircle)))
    (hupper : (M.dual g).curve.range = d' '' (h '' (K.newPart ε '' range K.upperCircle)))
    (hold : ∀ x ∉ K.chart.symm '' closedBall 0 1,
      M.base g (d x) = (M.cut g).cap.toFun (d' (h (K.oldPart ε x)))) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫ hom hd' =
      hom hd ≫ (M.bendIso P).hom

end FurtherProofs.FloerNaturality

end
