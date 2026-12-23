import Canon.Lemmas.Links2.Proofs.FramedLink.Stack
import Canon.Lemmas.Links2.Proofs.Skein.FlatLink
import Canon.Lemmas.Links2.Proofs.Skein.VerticalFraming

/-!
# Flat lifts of curves and the vertical framing

The flat lift of a simple closed curve, or of a simple diagram, of a surface `F` places it at height
`1/2` in `F × (0, 1)`, with a vertical vector along it.  The change of height from `(0, 1)` to the
line takes it to height zero in `F × ℝ`.  Thickened to bands there, it is the curve with its
official vertical framing `Skein.FramedLink.IsVerticalFramingOf`.

## Main results

* `Published2.Links.FlatLift.isotopicB_iff_of_thickensOverLine`: the flat lift of a curve.
* `Published2.Links.FlatLift.isotopicB_iff_of_thickensOverLine_simpleDiagram`: that of a diagram.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FlatLift

open _root_.Skein _root_.Skein.OtherBridge FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- Curves at the middle height with the vertical unit vector along them: a thickening over the line
is isotopic exactly to what is isotopic to the curves at height zero with their vertical framing. -/
theorem isotopicB_iff_of_flatBand
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    (c : Fin L.numComponents → Canon.SimpleClosedCurve I F)
    (hL : ∀ i t, L.band i t = (c i).flatBand t)
    {K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)} (hK : ThickensOverLine K L)
    (U : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) :
    K.IsotopicB U ↔ ∃ U' : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ),
      U'.IsVerticalFramingOf ((⋃ i, (c i).range) ×ˢ {0}) ∧ U'.IsotopicB U := by
  set V := L.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I)) with hV
  have hint : IsInterior V := exists_thickens_iff.1 ⟨K, hK⟩
  obtain ⟨d, hd, hdk⟩ := FlatLink.exists_mfderiv_lineHeight Canon.middleHeight
  have hvec : ∀ j t, framingVec V j t = ((0, d) : E × ℝ) := fun j t => by
    have h := congrArg (fun v : TangentBundle (I.prod 𝓘(ℝ)) (F × ℝ) => (v.2 : E × ℝ))
      (congrArg (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) fromThickening) (hL j t))
    refine h.trans ?_
    show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id lineHeight) (c j t, Canon.middleHeight)
      (((0 : E), (1 : ℝ)) : E × ℝ) = _
    rw [mfderiv_prodMap mdifferentiableAt_id (contMDiff_lineHeight.mdifferentiableAt (by simp)),
      mfderiv_id]
    exact Prod.ext rfl ((hdk 1).trans (mul_one d))
  have himg : V.image = (⋃ i, (c i).range) ×ˢ {0} := by
    have h0 : lineHeight Canon.middleHeight = 0 := by
      simp only [lineHeight, Canon.middleHeight]
      norm_num
    have hproj : ∀ (i : Fin L.numComponents) t, (V.band i t).proj = (c i t, 0) := fun i t =>
      (congrArg (fun v : TangentBundle (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval) =>
        fromThickening v.proj) (hL i t)).trans
        (show fromThickening (c i t, Canon.middleHeight) = (c i t, 0) from Prod.ext rfl h0)
    ext ⟨x, s⟩
    simp only [Canon.FramedLink.mem_image, mem_prod, mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨i, t, h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hproj i t).symm.trans h)
      exact ⟨⟨i, t, h1⟩, h2.symm⟩
    · rintro ⟨⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, hproj i t⟩
  have key := fun U' => Skein.linkClass_eq_of_isVerticalFramingOf (U := U') hint hd.ne' hvec
  obtain ⟨U₀, hU₀⟩ := Skein.exists_isVerticalFramingOf hint hd.ne' hvec
  rw [himg] at hU₀ key
  have hclass := hK.linkClass_eq
  constructor
  · intro h
    exact ⟨U₀, hU₀, Quotient.exact ((key U₀ hU₀).symm.trans (hclass.trans (Quotient.sound h)))⟩
  · rintro ⟨U', hU', h⟩
    exact Quotient.exact (hclass.symm.trans ((key U' hU').trans (Quotient.sound h)))

/-- **The flat lift of a simple closed curve is the curve with its vertical framing.**  If `K`
thickens over the line the flat lift of a simple closed curve, then a framed link of `F × ℝ` is
isotopic to `K` exactly when it is isotopic to the curve at height zero with its vertical
framing. -/
theorem isotopicB_iff_of_thickensOverLine (γ : Canon.SimpleClosedCurve I F)
    {K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)} (hK : ThickensOverLine K γ.flatLift)
    (U : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) :
    K.IsotopicB U ↔ ∃ U' : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ),
      U'.IsVerticalFramingOf (γ.range ×ˢ {0}) ∧ U'.IsotopicB U := by
  have h := isotopicB_iff_of_flatBand (fun _ => γ) (fun _ _ => rfl) hK U
  rwa [show ⋃ _ : Fin γ.flatLift.numComponents, γ.range = γ.range from iUnion_const (ι := Fin 1) _]
    at h

/-- **The flat lift of a simple diagram is the diagram with its vertical framing.**  If `K` thickens
over the line the flat lift of a simple diagram, then a framed link of `F × ℝ` is isotopic to `K`
exactly when it is isotopic to the curves of the diagram at height zero with their vertical
framing. -/
theorem isotopicB_iff_of_thickensOverLine_simpleDiagram (D : Canon.SimpleDiagram I F)
    {K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)} (hK : ThickensOverLine K D.flatLift)
    (U : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) :
    K.IsotopicB U ↔ ∃ U' : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ),
      U'.IsVerticalFramingOf (D.support ×ˢ {0}) ∧ U'.IsotopicB U :=
  isotopicB_iff_of_flatBand (L := D.flatLift) D.component (fun _ _ => rfl) hK U

end Published2.Links.FlatLift

end
