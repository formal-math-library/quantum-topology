/-
The class of a system of curves in the two skein algebras of a surface.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Lemmas.Links2.Proofs.Skein.AlgebraWithBoundary
import Canon.Lemmas.Skein.CurveClassPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Skein.FlatLift

/-!
# Curves of a surface in its skein algebra

In the proofs a system of disjoint simple closed curves of an oriented surface `F` is put at height
`1/2` in `F × (0, 1)`, with a vertical vector along it, even where it runs along the boundary.
Officially it is first pushed into the interior, and then the annuli of vertical segments over it
are taken in `F × ℝ`.  The isomorphism of the two skein algebras takes the one class to the other.

## Main results

* `Published2.Links.SkeinBoundary.algebraEquiv_curves`: the class of a system of disjoint curves.
* `Published2.Links.SkeinBoundary.algebraEquiv_skein`: the class of a curve.
* `Published2.Links.SkeinBoundary.algebraEquiv_diagram`: the class of a simple diagram.
-/

noncomputable section

open Function Set Real
open scoped Manifold ContDiff

namespace Published2.Links.SkeinBoundary

open Skein Skein.OtherBridge LinkClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {n : ℕ} (c : Fin n → Canon.SimpleClosedCurve I F)
  (hc : Pairwise fun i j => Disjoint (c i).range (c j).range)

/-- Disjoint simple closed curves, run with period `2π`, form a link of the surface. -/
def curvesLink : Knot.Link I F n where
  toFun i t := c i ((2 * π)⁻¹ * t)
  contMDiff' i := (c i).contMDiff_toFun.comp (contDiff_const.mul contDiff_id).contMDiff
  periodic' i t := by
    beta_reduce
    rw [mul_add, inv_mul_cancel₀ (by positivity)]
    exact (c i).periodic _
  mfderiv_ne_zero' i t h := by
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (2 * π)⁻¹ * t) t
        ((2 * π)⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).const_mul (2 * π)⁻¹).hasMFDerivAt
    have hi := ((c i).contMDiff_toFun.mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ, ℝ) I (c i).toFun ((2 * π)⁻¹ * t)).hasMFDerivAt.comp t hd
    have h1 : mfderiv 𝓘(ℝ, ℝ) I (c i).toFun ((2 * π)⁻¹ * t) ((2 * π)⁻¹ • (1 : ℝ)) = 0 :=
      congrArg (fun L : ℝ →L[ℝ] E => L 1) (hi.mfderiv.symm.trans h)
    exact (c i).immersion _ ((smul_eq_zero.1 ((map_smul _ _ _).symm.trans h1)).resolve_left
      (by positivity))
  injective' i j s t h := by
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hc hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
    obtain ⟨k, hk⟩ := (c i).injective_mod _ _ h
    refine ⟨rfl, -k, ?_⟩
    field_simp at hk
    push_cast
    linear_combination -hk

/-- Its points are those of the curves. -/
theorem carrier_curvesLink : (curvesLink c hc).carrier = ⋃ i, (c i).range :=
  iUnion_congr fun i =>
    (mul_left_surjective₀ (by positivity : (2 * π)⁻¹ ≠ 0)).range_comp (c i).toFun

/-- The system of curves as a framed link of `F × (0, 1)`: at height `1/2`, with a vertical vector
along it. -/
def flatLink : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval) where
  numComponents := n
  band i := (c i).flatBand
  isFramedLinkBand := Canon.isFramedLinkBand_flatBand c hc

omit [T2Space F] in
/-- It lies in the interior if the curves do. -/
theorem isInterior_flatLink (hi : ∀ i t, I.IsInteriorPoint (c i t)) :
    IsInterior (flatLink c hc) := by
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, t, rfl⟩, rfl⟩
  show (c i t, Canon.middleHeight) ∈ (I.prod 𝓘(ℝ)).interior (F × Canon.openUnitInterval)
  rw [ModelWithCorners.interior_prod]
  exact ⟨hi i t, BoundarylessManifold.isInteriorPoint⟩

variable [FiniteDimensional ℝ E]

/-- Carried to `F × ℝ` and thickened along its vectors, a system of curves in the interior is the
union of the vertical segments over it. -/
theorem thickeningClass_flatLink (hi : ∀ i t, I.IsInteriorPoint (c i t)) :
    thickeningClass (flatLink c hc) = Quotient.mk _
      (FramedLink.ofSet (I.prod 𝓘(ℝ)) ((⋃ i, (c i).range) ×ˢ Icc (-1 : ℝ) 1)) := by
  have himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (c i).toFun t ≠ 0 := fun i t h0 =>
    (c i).immersion t (by rw [h0]; rfl)
  set v : Fin n → ℝ × ℝ → F × ℝ := fun i => verticalBand (c i).toFun (fun _ => 0) 1
  have hv : IsBandFamily (I.prod 𝓘(ℝ)) v :=
    isBandFamily_verticalBand_const (m := fun _ => 0) (fun _ => one_pos)
      (fun i => (c i).contMDiff_toFun) (fun i => (c i).periodic) himm
      (fun i => (c i).injective_mod)
      (fun i j hij ⟨t, t', h⟩ => (disjoint_left.1 (hc hij) ⟨t, rfl⟩ ⟨t', h.symm⟩).elim) hi
  have hs : bandSet v = (⋃ i, (c i).range) ×ˢ Icc (-1 : ℝ) 1 := by
    refine (bandSet_verticalBand_const_const (fun i => (c i).toFun) 0 one_pos).trans ?_
    rw [zero_sub, zero_add]
    rfl
  set a : ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) lineHeight Canon.middleHeight (1 : ℝ)
  have hline : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) lineHeight Canon.middleHeight :=
    contMDiff_lineHeight.mdifferentiableAt (by simp)
  have hfr : ∀ x : F, mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (fromThickening : F × Canon.openUnitInterval → F × ℝ) (x, Canon.middleHeight)
      (((0 : E), (1 : ℝ)) : E × ℝ) = (((0 : E), a) : E × ℝ) := by
    intro x
    show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id lineHeight) (x, Canon.middleHeight)
      (((0 : E), (1 : ℝ)) : E × ℝ) = _
    rw [mfderiv_prodMap mdifferentiableAt_id hline, mfderiv_id]
    rfl
  have ha : a ≠ 0 := fun h => one_ne_zero (α := ℝ) ((isOrientationPreserving_lineHeight
    Canon.middleHeight).bijective.1 (h.trans (map_zero _).symm))
  have hb : IsGermOf ((flatLink c hc).map contMDiff_fromThickening fromThickening_injective
      (injective_mfderiv_fromThickening (I := I))) (thinBand a v) := by
    refine ⟨IsBandGerm.thinBand hv.isBandGerm ha, fun i t => (tangentMap_core_eq_iff _ i t _).2
      ⟨?_, ?_⟩⟩
    · show (c i t, (0 : ℝ) + 1 * (0 + a * 0)) = (c i t, lineHeight Canon.middleHeight)
      simp [lineHeight, Canon.middleHeight]
      norm_num
    · show mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (thinBand a v i) (t, 0) ((0 : ℝ), (1 : ℝ)) =
        mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) fromThickening (c i t, Canon.middleHeight)
          (((0 : E), (1 : ℝ)) : E × ℝ)
      rw [hfr]
      have heq : thinBand a v i = fun p : ℝ × ℝ => (c i p.1, a * p.2) :=
        funext fun p => by simp [thinBand, v, widthAffine]
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => c i p.1) (t, 0) :=
        ((c i).contMDiff_toFun.comp contDiff_fst.contMDiff).mdifferentiableAt (by simp)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => a * p.2) (t, 0)
          (a • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
        (hasFDerivAt_snd.const_mul a).hasMFDerivAt
      have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => c i p.1) (t, 0)
          ((0 : ℝ), (1 : ℝ)) = 0 := by
        have := ((c i).contMDiff_toFun.mdifferentiableAt (by simp) :
          MDifferentiableAt 𝓘(ℝ, ℝ) I (c i).toFun t).hasMFDerivAt.comp ((t, 0) : ℝ × ℝ)
            (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))).hasMFDerivAt
        rw [show (fun p : ℝ × ℝ => c i p.1) = (c i).toFun ∘ Prod.fst from rfl, this.mfderiv]
        exact (mfderiv 𝓘(ℝ, ℝ) I (c i).toFun t).map_zero
      rw [heq, mfderiv_prodMk h1 h2.mdifferentiableAt, h2.mfderiv]
      exact Prod.ext h3 ((smul_eq_mul ..).trans (mul_one a))
  rw [thickeningClass, linkClass_eq_germClass hb]
  exact (germClass_thinBand_of_ne_zero hv.isBandGerm ha).trans (germClass_eq_of_isBandFamily hv _
    ((FramedLink.coe_ofSet ⟨n, v, hv, hs.symm⟩).trans hs.symm))

omit [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E] in
/-- For times between `0` and `1` the maps of an inward push are injective immersions. -/
theorem injective_push {C : Set F} {Φ : ℝ → F → F} (h : IsInwardPush I C Φ) (s : ℝ) :
    Injective (Φ (smoothTransition s)) ∧
      ∀ x, Injective (mfderiv I I (Φ (smoothTransition s)) x) :=
  let h1 := h.2.2.1 _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  ⟨h1.1, h1.2.1⟩

/-- In the skein algebra of the proofs a system of curves is equal to one in the interior, the image
under an inward push. -/
theorem exists_isIsotopic_flatLink : ∃ (Φ : ℝ → F → F) (c' : Fin n → Canon.SimpleClosedCurve I F)
    (hc' : Pairwise fun i j => Disjoint (c' i).range (c' j).range),
    IsInwardPush I (curvesLink c hc).carrier Φ ∧
      (⋃ i, (c' i).range) = Φ 1 '' (curvesLink c hc).carrier ∧
        (flatLink c hc).IsIsotopic (flatLink c' hc') := by
  obtain ⟨Φ, hΦ⟩ := exists_isInwardPush_link (curvesLink c hc)
  let d : Fin n → ℝ → Canon.SimpleClosedCurve I F := fun i s =>
    (c i).map (hΦ.contMDiff_apply (smoothTransition s)) (injective_push hΦ s).1
      (injective_push hΦ s).2
  have hd : ∀ s, Pairwise fun i j => Disjoint (d i s).range (d j s).range := fun s i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    exact disjoint_left.1 (hc hij) ⟨t, rfl⟩ ⟨t', (injective_push hΦ s).1 h⟩
  have hf := Canon.isSmoothFamily_flatBand d (fun i => hΦ.1.comp
    ((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
      ((c i).contMDiff_toFun.comp contMDiff_snd))) hd
  refine ⟨Φ, fun i => d i 1, hd 1, hΦ, ?_, .trans _ (hf.member 0) _
    (Canon.FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_) hf.isIsotopic⟩
  · rw [carrier_curvesLink, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [Canon.SimpleClosedCurve.range_map, smoothTransition.one]
  · refine funext fun t => congrArg (fun x : F => (equivTangentBundleProd I F 𝓘(ℝ)
      Canon.openUnitInterval).symm (⟨x, 0⟩, ⟨Canon.middleHeight, (1 : ℝ)⟩)) ?_
    show Φ (smoothTransition 0) (c i t) = c i t
    rw [smoothTransition.zero, hΦ.2.1]

variable [SecondCountableTopology F] (o : Manifold.Orientation I F) (hF : Module.finrank ℝ E = 2)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The classes of systems of curves agree.**  The isomorphism of the skein algebras takes a
system of disjoint simple closed curves of the surface, which may meet the boundary, to its official
class. -/
theorem algebraEquiv_curves :
    algebraEquiv o hF R A (Canon.SkeinAlgebra.mk o.toOther R A (flatLink c hc)) =
      curveClass o R A (⋃ i, (c i).range) := by
  obtain ⟨Φ, c', hc', hΦ, h, hiso⟩ := exists_isIsotopic_flatLink c hc
  have hi : ∀ i t, I.IsInteriorPoint (c' i t) := fun i t => by
    obtain ⟨x, hx, e⟩ := h.subset (mem_iUnion.2 ⟨i, t, rfl⟩)
    exact e ▸ hΦ.isInteriorPoint_one hx
  rw [Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso, ← carrier_curvesLink c hc,
    curveClass_eq_mk_ofSet_image o R A _ hΦ, ← h]
  exact algebraEquiv_mk o hF R A (isInterior_flatLink c' hc' hi)
    (thickeningClass_flatLink c' hc' hi)

/-- The isomorphism takes a simple closed curve of the surface to its official class. -/
theorem algebraEquiv_skein (γ : Canon.SimpleClosedCurve I F) :
    algebraEquiv o hF R A (γ.skein o.toOther R A) = curveClass o R A γ.range :=
  (algebraEquiv_curves (fun _ : Fin 1 => γ) (fun i j h => absurd (Subsingleton.elim i j) h)
    o hF R A).trans (by rw [iUnion_const])

/-- The isomorphism takes a simple diagram of the surface to its official class. -/
theorem algebraEquiv_diagram (D : Canon.SimpleDiagram I F) :
    algebraEquiv o hF R A (Canon.SkeinAlgebra.mk o.toOther R A D.flatLift) =
      curveClass o R A D.support :=
  algebraEquiv_curves D.component D.disjoint o hF R A

end Published2.Links.SkeinBoundary
