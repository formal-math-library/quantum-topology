/-
The half translation of the torus and the images of the seam under quarter turns.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Components
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.HalfShift
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.SliceTurns

/-!
# The half translation along the image of the seam

A quarter turn carries the circle `x₀ = 0` of the torus with two marked points to the circle
`x₁ = 0`, which the half translation turns by a half.  It is isotopic to a map that is the identity
near this circle, and so it is glued from a diffeomorphism of the cut torus and respects the
components.

## Main results

* `BordismB.MarkedSurface.Glueing.isMarkedDiffeo_of_collapse`: diffeomorphisms of a cut surface.
* `LevelVacua.exists_isGluedMorphism_halfShift`: the half translation is glued.
* `LevelVacua.cutComponent_halfShiftHom`: it respects the components.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks FarTopology.PlumbedTorus
open Manifold (FlatTorus)
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff Topology Real

namespace BordismB.MarkedSurface.Glueing

/-- **A diffeomorphism of the cut surface** that lies under one of marked glued surfaces and is the
identity near the two points of the glueing is one of marked surfaces. -/
theorem isMarkedDiffeo_of_collapse {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} (G : S.Glueing p q c S')
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (ho : S.surface.orientation.Preserves S.surface.orientation f)
    (hp : ⇑f =ᶠ[𝓝 (p : S.surface.carrier)] id) (hq : ⇑f =ᶠ[𝓝 (q : S.surface.carrier)] id)
    (h : Morphism.MarkedDiffeo S' S')
    (hc : ∀ y ∉ Set.range G.seam, G.collapse (h.1 y) = f (G.collapse y)) :
    Morphism.IsMarkedDiffeo S S f := by
  classical
  have hmem : ∀ {x}, x ∈ S.points → (x = p ∨ x = q) ∨ ∃ y : S'.points, G.collapse y = x :=
    fun {x} hx => by
      by_cases h1 : (⟨x, hx⟩ : S.points) = p
      · exact Or.inl (Or.inl (congrArg Subtype.val h1))
      by_cases h2 : (⟨x, hx⟩ : S.points) = q
      · exact Or.inl (Or.inr (congrArg Subtype.val h2))
      exact Or.inr (G.existsUnique_collapse_eq _ h1 h2).exists
  have hmaps : Set.MapsTo f (S.points : Set S.surface.carrier) S.points := fun x hx => by
    rcases hmem hx with (rfl | rfl) | ⟨y, rfl⟩
    · exact hp.self_of_nhds.symm ▸ hx
    · exact hq.self_of_nhds.symm ▸ hx
    · rw [← hc y ((G.mem_points_iff y).1 y.2).1]
      exact ((G.mem_points_iff _).1 ((h.2.apply_mem_points_iff _).2 y.2)).2
  refine ⟨ho, ((S.points.finite_toSet.injOn_iff_bijOn_of_mapsTo hmaps).1
    f.injective.injOn).image_eq, fun x hx => ?_⟩
  rcases hmem x.2 with hpq | ⟨y, hy⟩
  · let S₀ : MarkedSurface := { S with
      points := S.points.filter fun x => x = p ∨ x = q
      ray := fun x => S.ray ⟨x.1, (Finset.mem_filter.1 x.2).1⟩ }
    have h0 : f x = x := by
      rcases hpq with h1 | h1 <;> rw [h1]
      exacts [hp.self_of_nhds, hq.self_of_nhds]
    refine (Morphism.isMarkedDiffeo_of_eventuallyEq_id S₀ f ho fun z hz => ?_).2.2
      ⟨x.1, Finset.mem_filter.2 ⟨x.2, hpq⟩⟩ (Finset.mem_filter.2 ⟨hx, h0.symm ▸ hpq⟩)
    rcases (Finset.mem_filter.1 hz).2 with rfl | rfl
    exacts [hp, hq]
  · obtain ⟨x, hx'⟩ := x
    obtain rfl : G.collapse y = x := hy
    obtain ⟨hy', hr⟩ := h.2.ray_eq y
    have hs := ((G.mem_points_iff y).1 y.2).1
    obtain ⟨D, hD, hDr⟩ := G.ray_eq y ⟨_, hx'⟩ rfl
    obtain ⟨D', hD', hDr'⟩ := G.ray_eq ⟨h.1 y, hy'⟩ ⟨_, hx⟩ (hc y hs)
    have hev : (fun z => G.collapse (h.1 z)) =ᶠ[𝓝 y.1] fun z => f (G.collapse z) :=
      Filter.eventually_of_mem (G.isClosed_range_seam.isOpen_compl.mem_nhds hs) hc
    have key (v) : D' (mfderiv (𝓡 2) (𝓡 2) h.1 y v) =
        mfderiv (𝓡 2) (𝓡 2) f (G.collapse y) (D v) := by
      rw [hD, hD']
      exact (mfderiv_comp_apply (x := y.1) ((G.contMDiffAt_collapse
        ((G.mem_points_iff _).1 hy').1).mdifferentiableAt (by simp))
          (h.1.mdifferentiable (by simp) _) v).symm.trans
            ((DFunLike.congr_fun hev.mfderiv_eq v).trans
              (mfderiv_comp_apply (x := y.1) (f.mdifferentiable (by simp) _)
                ((G.contMDiffAt_collapse hs).mdifferentiableAt (by simp)) v))
    rw [← hDr, ← hDr', hr]
    generalize S'.ray y = r
    induction r using Module.Ray.ind with
    | h v hv =>
      simp only [Module.Ray.map_apply]
      congr 1
      exact key v

end BordismB.MarkedSurface.Glueing

namespace LevelVacua

/-- The cosine of a full turn has period one. -/
theorem cos_two_pi_mul_fract (t : ℝ) :
    Real.cos (2 * π * Int.fract t) = Real.cos (2 * π * t) := by
  rw [Int.fract, mul_sub, mul_comm (2 * π) (⌊t⌋ : ℝ), Real.cos_sub_int_mul_two_pi]

/-- The part of a turn that takes back a half turn of the circle `x₀ = 0`: near this circle it is
`-1 / 2`, and near the circle `x₀ = 1 / 2` it is zero. -/
def middleAngle (t : ℝ) : ℝ :=
  (Real.smoothTransition (-2 * Real.cos (2 * π * t)) - 1) / 2

/-- It is smooth. -/
theorem contDiff_middleAngle : ContDiff ℝ ∞ middleAngle :=
  ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id)))).sub contDiff_const).div_const _

/-- It has period one. -/
theorem middleAngle_fract (t : ℝ) : middleAngle (Int.fract t) = middleAngle t := by
  rw [middleAngle, cos_two_pi_mul_fract, middleAngle]

/-- It vanishes near the circle `x₀ = 1 / 2`. -/
theorem middleAngle_eq_zero {t : ℝ} (h : Real.cos (2 * π * t) < -(1 / 2)) :
    middleAngle t = 0 := by
  rw [middleAngle, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The angle at each height by which the sphere is turned: a half turn near the equator and none
near the poles. -/
def equatorAngle (x : ℝ) : ℝ :=
  π * Real.smoothTransition (2 - 4 * x ^ 2)

/-- The angle is smooth. -/
theorem contDiff_equatorAngle : ContDiff ℝ ∞ equatorAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))))

attribute [local instance] FarTopology.RoundSphere.fact_finrank

/-- The half turn of the sphere about its axis, away from the poles. -/
def equatorTurn : Diffeomorph (𝓡 2) (𝓡 2) FarTopology.PoleSphere.UnitSphere
    FarTopology.PoleSphere.UnitSphere ∞ where
  toFun := rotate equatorAngle
  invFun := rotate fun x => -equatorAngle x
  left_inv := rotate_rotate equatorAngle _ fun _ => rfl
  right_inv := rotate_rotate _ equatorAngle fun _ => (neg_neg _).symm
  contMDiff_toFun := contMDiff_rotate contDiff_equatorAngle
  contMDiff_invFun := contMDiff_rotate contDiff_equatorAngle.neg

/-- Near the poles nothing is turned. -/
theorem equatorTurn_eventuallyEq {p : FarTopology.PoleSphere.UnitSphere} (h : 9 / 10 < |p.1 2|) :
    ⇑equatorTurn =ᶠ[𝓝 p] id := by
  have hopen : IsOpen {x : FarTopology.PoleSphere.UnitSphere | (9 / 10 : ℝ) < |x.1 2|} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [hopen.mem_nhds h] with x hx
  have h0 : equatorAngle (x.1 2) = 0 := by
    rw [equatorAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [← sq_abs]
    nlinarith [show (9 / 10 : ℝ) < |x.1 2| from hx]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change rotateVec equatorAngle x.1 i = x.1 i
  fin_cases i <;> simp [rotateVec, h0]

/-- The turn preserves the orientation of the sphere. -/
theorem preserves_equatorTurn :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) equatorTurn := by
  have : PreconnectedSpace FarTopology.PoleSphere.UnitSphere :=
    FarTopology.RoundSphere.preconnectedSpace_sphere
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph (Manifold.sphereOrientation 2)
    (Manifold.sphereOrientation 2) equatorTurn with h | h
  · exact h
  · exact (((Manifold.Orientation.preservesAt_id _ north).congr_of_eventuallyEq
      (equatorTurn_eventuallyEq (by norm_num [north])).symm).not_neg (h north)).elim

/-- The half translation along the seam, corrected near it, lies over the turn of the sphere. -/
theorem collapse_sliceTurn_middleAngle (y : FlatTorus 2) :
    collapse (sliceTurn middleAngle 1 (FlatTorus.addDiffeo (FlatTorus.proj !₂[0, 1 / 2]) y)) =
      equatorTurn (collapse y) := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective y
  rw [FlatTorus.addDiffeo_apply, ← FlatTorus.proj_add, sliceTurn_proj middleAngle_fract,
    collapse_proj, collapse_proj]
  refine (sphPt_eq_of_sub_eq_intCast (by simp) 0 ?_).trans (rotate_sphPt equatorAngle _ _).symm
  have h : 2 - 4 * Real.cos (π * Int.fract (z 0)) ^ 2 = -2 * Real.cos (2 * π * z 0) := by
    rw [← cos_two_pi_mul_fract, show 2 * π * Int.fract (z 0) = 2 * (π * Int.fract (z 0)) by ring,
      Real.cos_two_mul]
    ring
  simp [equatorAngle, h, middleAngle]
  field_simp
  ring

/-- **The half translation along the seam is glued** from the turn of the sphere, if the marked
points of the torus are near the circle `x₀ = 1 / 2`. -/
theorem exists_isGluedMorphism_addDiffeo
    {X : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2))} {Y : Finset (FlatTorus 2)}
    {r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))}
    (G : (markedPoleSphere 0 X r).Glueing (northPoint 0 X r) (southPoint 0 X r) poleGlueingMap
      (markedTorusWith Y r')) (hG : ∀ y, G.collapse y = collapse y)
    (hY : ∀ y ∈ Y, Real.cos (2 * π * FlatTorus.lift y 0) < -(1 / 2))
    (g : Morphism.MarkedDiffeo (markedTorusWith Y r') (markedTorusWith Y r'))
    (hg : ∀ y : FlatTorus 2, g.1 y = FlatTorus.addDiffeo (FlatTorus.proj !₂[0, 1 / 2]) y) :
    ∃ f, G.IsGluedMorphism G ⟨Quot.mk _ f, 0⟩ ⟨Quot.mk _ g, 0⟩ := by
  have hopen : IsOpen {y : FlatTorus 2 | Real.cos (2 * π * FlatTorus.lift y 0) < -(1 / 2)} :=
    isOpen_lt (contMDiff_slice (w := fun t => Real.cos (2 * π * t)) (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)) cos_two_pi_mul_fract).continuous continuous_const
  let k (r : ℝ) : Morphism.MarkedDiffeo (markedTorusWith Y r') (markedTorusWith Y r') :=
    ⟨sliceDiffeo contDiff_middleAngle middleAngle_fract r,
      Morphism.isMarkedDiffeo_of_eventuallyEq_id _ _ (preserves_sliceDiffeo _ _ r)
        fun p hp => Filter.eventually_of_mem (hopen.mem_nhds (hY p hp)) fun y hy =>
          sliceTurn_eq_self (by rw [middleAngle_eq_zero hy, mul_zero])⟩
  have hk : Morphism.Isotopic (g.trans (k 1)) g := by
    refine Morphism.Isotopic.symm ⟨fun r => g.trans (k r), ?_, ?_, rfl⟩
    · exact (contMDiff_sliceTurn contDiff_middleAngle middleAngle_fract).comp
        (contMDiff_fst.prodMk (g.1.contMDiff.comp contMDiff_snd))
    · exact Subtype.ext (Diffeomorph.ext fun y =>
        sliceTurn_eq_self (w := middleAngle) (r := 0) (y := g.1 y) (zero_mul _))
  have hc (y : FlatTorus 2) : G.collapse ((g.trans (k 1)).1 y) = equatorTurn (G.collapse y) :=
    (hG _).trans ((congrArg (fun x => collapse (sliceTurn middleAngle 1 x)) (hg y)).trans
      ((collapse_sliceTurn_middleAngle y).trans (congrArg equatorTurn (hG y).symm)))
  have hn : ⇑equatorTurn =ᶠ[𝓝 north] id := equatorTurn_eventuallyEq (by norm_num [north])
  have hs : ⇑equatorTurn =ᶠ[𝓝 south] id := equatorTurn_eventuallyEq (by norm_num [south])
  have hf : Morphism.IsMarkedDiffeo (markedPoleSphere 0 X r) (markedPoleSphere 0 X r)
      equatorTurn :=
    G.isMarkedDiffeo_of_collapse (f := equatorTurn) (fun p => preserves_equatorTurn p) hn hs
      (g.trans (k 1)) fun y _ => hc y
  exact ⟨⟨equatorTurn, hf⟩, rfl, _, g.trans (k 1), rfl, Quot.sound hk, hn.self_of_nhds,
    hs.self_of_nhds, fun y _ => hc y⟩

/-- A quarter turn exchanges the coordinates, up to signs. -/
theorem latticeMap_inv_of_quarterTurn {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A = quarterTurn ∨ A = quarterTurn⁻¹) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ z, FlatTorus.latticeMap (A⁻¹).1 z = !₂[e * z 1, -e * z 0] := by
  rcases hA with rfl | rfl
  · have h : (quarterTurn⁻¹).1 = !![0, 1; -1, 0] :=
      (Matrix.SpecialLinearGroup.coe_inv _).trans (by simp [quarterTurn, Matrix.adjugate_fin_two])
    refine ⟨1, Or.inl rfl, fun z => PiLp.ext fun i => ?_⟩
    rw [FlatTorus.latticeMap_apply, h]
    fin_cases i <;> simp [Fin.sum_univ_two]
  · refine ⟨-1, Or.inr rfl, fun z => PiLp.ext fun i => ?_⟩
    rw [FlatTorus.latticeMap_apply, inv_inv]
    fin_cases i <;> simp [quarterTurn, Fin.sum_univ_two]

/-- **The half translation is glued** along the image of the seam under a quarter turn. -/
theorem exists_isGluedMorphism_halfShift {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A = quarterTurn ∨ A = quarterTurn⁻¹) (h) :
    ∃ (f : Morphism.MarkedDiffeo (turnedCut A {1 / 4, 3 / 4} h).source
        (turnedCut A {1 / 4, 3 / 4} h).source)
      (g : Morphism.MarkedDiffeo (turnedCut A {1 / 4, 3 / 4} h).target
        (turnedCut A {1 / 4, 3 / 4} h).target),
      (∀ x, g.1 ((turnedCut A {1 / 4, 3 / 4} h).diffeo.1 x) =
        (turnedCut A {1 / 4, 3 / 4} h).diffeo.1 (halfShift.1 x)) ∧
      (turnedCut A {1 / 4, 3 / 4} h).glueing.IsGluedMorphism
        (turnedCut A {1 / 4, 3 / 4} h).glueing ⟨Quot.mk _ f, 0⟩ ⟨Quot.mk _ g, 0⟩ := by
  classical
  obtain ⟨e, he, hL⟩ := latticeMap_inv_of_quarterTurn hA
  let D := turnedCut A {1 / 4, 3 / 4} h
  let g : Morphism.MarkedDiffeo D.target D.target :=
    ⟨(D.diffeo.1.symm.trans halfShift.1).trans D.diffeo.1,
      (D.diffeo.2.symm.trans halfShift.2).trans D.diffeo.2⟩
  have hg (x) : g.1 (D.diffeo.1 x) = D.diffeo.1 (halfShift.1 x) :=
    congrArg (fun y => D.diffeo.1 (halfShift.1 y)) (D.diffeo.1.symm_apply_apply x)
  let Y : Finset (FlatTorus 2) := ({1 / 4, 3 / 4} : Finset ℝ).image fun t =>
    FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj !₂[t, 1 / 2])
  have hY (y) (hy : y ∈ Y) : Real.cos (2 * π * FlatTorus.lift y 0) < -(1 / 2) := by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
    rw [FlatTorus.matrixDiffeo_proj, lift_proj_apply, cos_two_pi_mul_fract, hL]
    have h : 2 * π * (e * (1 / 2)) = e * π := by ring
    have h' : Real.cos (e * π) = -1 := by rcases he with rfl | rfl <;> simp
    exact (congrArg Real.cos h).trans_lt (h'.trans_lt (by norm_num))
  have hg' (y : FlatTorus 2) : g.1 y = FlatTorus.addDiffeo (FlatTorus.proj !₂[0, 1 / 2]) y := by
    obtain ⟨x, rfl⟩ := (FlatTorus.matrixDiffeo A⁻¹).surjective y
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
    refine (hg _).trans ?_
    change FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj !₂[1 / 2, 0] + FlatTorus.proj z) =
      FlatTorus.proj !₂[0, 1 / 2] + FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj z)
    rw [← FlatTorus.proj_add, FlatTorus.matrixDiffeo_proj, FlatTorus.matrixDiffeo_proj,
      ← FlatTorus.proj_add, FlatTorus.proj_eq_proj_iff, hL, hL]
    rcases he with rfl | rfl
    · refine fun i => ⟨![0, 1] i, ?_⟩
      fin_cases i <;> simp
      ring
    · refine fun i => ⟨![0, 0] i, ?_⟩
      fin_cases i <;> simp
  obtain ⟨f, hf⟩ := exists_isGluedMorphism_addDiffeo (X := Y.image collapse)
    (r := fun x => Module.Ray.map (collapseFrame (Function.invFunOn collapse (Set.range seam)ᶜ x))
      (turnedRay A⁻¹ (Function.invFunOn collapse (Set.range seam)ᶜ x)))
    (r' := turnedRay A⁻¹) D.glueing (fun _ => rfl) hY g hg'
  exact ⟨f, g, hg, hf⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- The half translation respects the components along the images of the seam. -/
theorem cutComponent_halfShiftHom {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A = quarterTurn ∨ A = quarterTurn⁻¹) (hM) {f g : ℝ → Λ} (h₁ : g (1 / 4) = f (3 / 4))
    (h₂ : g (3 / 4) = f (1 / 4)) {ν : Λ} {z : V.obj (circleLabeled {1 / 4, 3 / 4} f)}
    (hz : cutComponent V (turnedCut A {1 / 4, 3 / 4} hM) (circleLabeled {1 / 4, 3 / 4} f).label ν
      z = 0) :
    cutComponent V (turnedCut A {1 / 4, 3 / 4} hM) (circleLabeled {1 / 4, 3 / 4} g).label ν
      (V.map (halfShiftHom f g h₁ h₂) z) = 0 := by
  obtain ⟨a, b, hab, hg⟩ := exists_isGluedMorphism_halfShift hA hM
  exact cutComponent_map_eq_zero _ hab hg (halfShiftHom f g h₁ h₂) rfl hz

end LevelVacua

end
