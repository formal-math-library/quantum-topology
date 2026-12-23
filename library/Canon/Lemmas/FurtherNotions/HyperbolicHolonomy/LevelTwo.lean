/-
The level two hyperbolic structure of the plane without two points.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Deck
import Canon.Lemmas.Hyperbolic.ConvexCore
import Canon.Lemmas.Hyperbolic.SphereThreePlane
import Canon.Lemmas.Teichmuller.Penner.IdealArea
import Canon.Lemmas.TopManifold.Boundary
import Canon.Teichmuller.FiniteArea
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sphere with three punctures

The plane without the points `0` and `1` is the quotient of the hyperbolic plane by the group of
level two, which is the group of values of its holonomy.

## Main results

* `FurtherNotions.isFiniteAreaUniformization_levelTwoProj`
* `FurtherNotions.exists_levelTwo`
-/

open scoped MatrixGroups UpperHalfPlane
open Topology FareySet.Modular Hyperbolic.Pleated Surface.PointPush

namespace FurtherNotions

/-- An open subset of the plane has no boundary. -/
theorem boundary_opens_eq_empty (U : TopologicalSpace.Opens ℂ) : TopManifold.boundary 2 U = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart fun x =>
    ⟨(U.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- The universal covering of the plane without two points by the upper half-plane, with values in
its interior as a surface. -/
noncomputable def levelTwoProj : C(ℍ, ↥(TopManifold.boundary 2 twicePuncturedPlane)ᶜ) :=
  ⟨fun z => ⟨planeProj z, by rw [boundary_opens_eq_empty]; simp⟩, by fun_prop⟩

/-- The plane without two points is the quotient by the group of level two. -/
theorem isUniformization_planeProj :
    Teichmuller.IsUniformization (sanov.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))
      planeProj := by
  obtain ⟨hd, hq, hl, hf⟩ := Hyperbolic.PlaneConvexity.isUniformization_sphereProj
  exact ⟨hd, spherePlaneHomeo.isQuotientMap.comp hq, spherePlaneHomeo.isLocalHomeomorph.comp hl,
    fun z w => spherePlaneHomeo.injective.eq_iff.trans (hf z w)⟩

/-- The two tiles of the group of level two are ideal triangles, of finite area. -/
theorem hyperbolicArea_sphereTile_lt_top (i : Fin 2) :
    Teichmuller.hyperbolicArea (sphereTile i) < ⊤ := by
  let M : SL(2, ℝ) := ⟨!![1, (i : ℕ) - 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  refine (MeasureTheory.measure_mono fun z hz => ?_).trans_lt
    ((MeasureTheory.measure_preimage_smul (μ := MeasureTheory.volume) M
      Teichmuller.standardTriangle).trans_lt Teichmuller.volume_standardTriangle_lt_top)
  have hM : ((M • z : ℍ) : ℂ) = z + ((i : ℕ) - 1 : ℝ) := by
    rw [Teichmuller.sl2_smul_coe]
    simp [M]
  have hre : (M • z).re = z.re + (i : ℕ) - 1 := by
    rw [← UpperHalfPlane.coe_re, hM]
    simp
    ring
  have him : (M • z).im = z.im := by
    rw [← UpperHalfPlane.coe_im, hM]
    simp
  obtain ⟨h0, h1, h2⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, him]
    linarith

/-- The covering carries a complete hyperbolic metric of finite area. -/
theorem isFiniteAreaUniformization_levelTwoProj :
    Teichmuller.IsFiniteAreaUniformization levelTwoProj := by
  let e : twicePuncturedPlane ≃ₜ ↥(TopManifold.boundary 2 twicePuncturedPlane)ᶜ :=
    (Homeomorph.Set.univ _).symm.trans
      (Homeomorph.setCongr (by rw [boundary_opens_eq_empty, Set.compl_empty]))
  have he : (levelTwoProj : ℍ → _) = e ∘ planeProj := rfl
  obtain ⟨hd, hq, hl, hf⟩ := isUniformization_planeProj
  rw [he]
  refine ⟨⟨_, hd, e.isQuotientMap.comp hq, e.isLocalHomeomorph.comp hl, fun z w =>
    e.injective.eq_iff.trans (hf z w)⟩, ⋃ i, sphereTile i, Set.eq_univ_of_forall fun x => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := (e.surjective.comp hq.surjective) x
    obtain ⟨γ, i, h⟩ := exists_smul_mem_sphereTile z
    exact ⟨γ • z, Set.mem_iUnion_of_mem i h,
      congrArg (fun y => e (spherePlaneHomeo y)) (sphereProjFun_smul γ z)⟩
  · exact (MeasureTheory.measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => hyperbolicArea_sphereTile_lt_top i)

/-- **The level two structure.**  The group of the plane without two points has a holonomy with
values the matrices of the group of level two. -/
theorem exists_levelTwo (z₀ : ℍ) :
    ∃ ρ₀ : FundamentalGroup twicePuncturedPlane (planeProj z₀) →* PSL(2, ℝ),
      (∀ (M : SL(2, ℝ)) (c : Path (M • z₀) z₀) (l : Path (planeProj z₀) (planeProj z₀)),
        (∀ z, levelTwoProj (M • z) = levelTwoProj z) → (∀ t, l t = levelTwoProj (c t)) →
          ρ₀ (FundamentalGroup.fromPath
            (.mk (((Path.refl _).trans l).trans (Path.refl _).symm))) = M) ∧
      ∀ y, y ∈ ρ₀.range ↔ ∃ g ∈ sanov,
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : SL(2, ℝ)) : PSL(2, ℝ)) = y := by
  obtain ⟨ψ, -, hr, hψ⟩ := exists_deckHom isUniformization_planeProj z₀
  refine ⟨ψ, fun M c l hM hl => ?_, fun y => ?_⟩
  · rw [← hψ M c l (fun z => congrArg Subtype.val (hM z)) hl]
    refine congrArg (fun γ => ψ (FundamentalGroup.fromPath γ)) ?_
    rw [Path.Homotopic.Quotient.eq]
    exact (Path.Homotopic.hcomp (Path.Homotopic.refl_trans l) (.refl _)).trans
      (by rw [Path.refl_symm]; exact Path.Homotopic.trans_refl l)
  · rw [hr]
    exact ⟨fun ⟨_, ⟨g, hg, h⟩, hy⟩ => ⟨g, hg, h ▸ hy⟩, fun ⟨g, hg, hy⟩ => ⟨_, ⟨g, hg, rfl⟩, hy⟩⟩

end FurtherNotions
