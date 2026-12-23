/-
The conjugation involutions of one diagram for all structures.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.VertexFlips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.SpinSummands
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateModelReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# Conjugation on one diagram

A diagram of a rational homology sphere with one path is a vertex for all `Spin^c` structures. Its
complexes are read in that of its pair of handlebodies. There all conjugation involutions are the
flip of the pair, which may be read on the faces of a lens in another manifold.

## Main definitions

* `FurtherProofs.FloerNaturality.CommonDiagram.hom`: the complex of a structure in that of the
  pair;
* `FurtherProofs.FloerNaturality.CommonDiagram.IsConjugation`: all conjugation involutions.

## Main results

* `FurtherProofs.FloerNaturality.CommonDiagram.isConjugation_of_isFlip`: flips.
-/

noncomputable section

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open StatementNotions
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {f : Flavour} {F : BasedSurface} {P : BodyPair F}

namespace CommonDiagram

variable (E : CommonDiagram X f P)

/-- The vertex for one structure. -/
abbrev vertex (s : X.SpinClass) : FloerVertex X f s :=
  vertexOf E.inclusion_basepoint E.isAdmissible E.mem_genericPaths s

/-- The complex of a structure in that of the pair. -/
def hom (s : X.SpinClass) : vertexComplex (E.vertex s) ⟶ (pairModel f).objAll P :=
  (pairReading f s).homAll (n := E.vertex s) (E.isDiagramPair s)

/-- The endomorphism `κ` of the complex of the pair is the conjugation involution on the complexes
of all structures. -/
def IsConjugation (κ : (pairModel f).objAll P ⟶ (pairModel f).objAll P) : Prop :=
  ∀ {s t : X.SpinClass} {ι : (E.vertex s).Chains →ₗ[ZMod 2] (E.vertex t).Chains},
    IsConjugationInvolution (E.vertex s) (E.vertex t) ι → ∀ h₀, VariableComplex.homMk
      (C := vertexComplex (E.vertex s)) (C' := vertexComplex (E.vertex t)) ι h₀ ≫ E.hom t =
        E.hom s ≫ κ

variable {F' D : BasedSurface} {σ : F' → F} {O : Set F} {u : F → D} {v : F' → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
  {p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point} {U : Body D} {c : ℝ}

/-- **Flips are conjugation involutions.** -/
theorem isConjugation_of_isFlip (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (hpos : ∀ {s : X.SpinClass} (n : FloerVertex X f s), 0 < n.diagram.genus)
    (hF : HasFaces σ O u v p q p' q' U) {X₀ : BasedThreeManifold}
    {S₀ : SideFunctor X₀ (VariableComplex.{0, 0} (ZMod 2))}
    {R₀ : SideReading S₀ (pairModel f).toBendTheory} {V₀ : BasedSide X₀} {L₀ : R₀.Lens V₀}
    {θ₀ : Diffeo F (R₀.surface V₀)} {θ₀' : Diffeo F' (R₀.surface (otherSide V₀))}
    {Θ₀ : Diffeo D (R₀.surface L₀.side)} (hL₀ : L₀.IsFaced c σ O u v p q p' q' U θ₀ θ₀' Θ₀)
    {s₀ : Diffeo F.reverse F'} (hs₀ : ∀ x, σ (s₀ x) = x) (hPO : Body.IsIn O P.lower)
    (hPO' : Body.IsIn O P.upper) {κ : (pairModel f).objAll P ⟶ (pairModel f).objAll P}
    (hκ : IsFlip σ O u v p q p' q' U (pairSurgeryModel f) ((pairMirrors f).all s₀ rfl) κ) :
    E.IsConjugation κ := by
  intro s t ι hι h₀
  have hne : ∀ {s : X.SpinClass} (n : FloerVertex X f s), (n.diagram.spinGenerators s).Nonempty :=
    fun n => SpinClass.spinGenerators_nonempty _ hY (hpos n) _
  obtain ⟨hT, hB⟩ := (pairModel f).toBendTheory.commutes_and_birthsAgree fun P =>
    residuallyFinite_pairObj f _
  have H : HasSurfaceSystem f t := ⟨hpos, fun {n _ _ _} => IsSurfaceMap.areHomotopic (hpos n)⟩
  obtain ⟨d', hd', h'⟩ := (E.isDiagramPair s).exists_conjugate (s' := t) hY
    ((E.isDiagramPair s).isTorsion hY (hne (E.vertex s)))
  exact hF.homMk_comp_of_isFaced (N := pairSurgeryModel f) (n := E.vertex s) (m := E.vertex t)
    hι.1 (towersAgree_pairModel f) hT hB
    (isSimpleOffParallels_complexSteps isSimpleOffLower_complexSteps H) hne hY hL₀ hs₀
    (E.isDiagramPair t) (E.isDiagramPair s) rfl hPO hPO' hd' h'
    (homAll_mirror (n := E.vertex s) hι.1 s₀ rfl (E.isDiagramPair s) (h'.map s₀)
      fun x => congrArg s₀ (hd' x)).symm hκ hι h₀

end CommonDiagram

end FurtherProofs.FloerNaturality

end
