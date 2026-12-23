/-
The half turn of the torus with one hole.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn.Descent
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twists

/-!
# The half turn of the torus

The torus with one hole is the sphere with three holes, with the last two glued.  The half twist
of these two holes, after the full turn of a collar of the first of them, respects the gluing.
Its image is a homeomorphism of the torus which fixes the hole, and in the torus without a hole it
is isotopic to the point reflection.

## Main results

* `FurtherTheory.SMoveTorus.halfTurn`: the homeomorphism of the torus.
* `FurtherTheory.SMoveTorus.isDiscHomeo_halfTurn`: it respects the hole.
* `FurtherTheory.SMoveTorus.exists_isotopy_halfTurn`: the isotopy.
-/

open Set Function Metric Topology Filter AlgebraicTopology
open scoped Manifold unitInterval ComplexConjugate
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-! ### Families of homeomorphisms of the torus -/

/-- The inverses of a continuous family of homeomorphisms of a compact space form one. -/
theorem continuous_symm_family {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : I → X ≃ₜ X} (hF : Continuous fun p : I × X => F p.1 p.2) :
    Continuous fun p : I × X => (F p.1).symm p.2 := by
  let e : I × X ≃ I × X :=
    { toFun := fun p => (p.1, F p.1 p.2)
      invFun := fun p => (p.1, (F p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hc : Continuous e := continuous_fst.prodMk hF
  exact continuous_snd.comp hc.homeoOfEquivCompactToT2.symm.continuous

/-- The stage `t` of the straightening. -/
def straightenStage (t : ℝ) (q : Manifold.FlatTorus 2) : Manifold.FlatTorus 2 :=
  torusPoint (holeMotion t (centredLift q))

/-- The straightening is continuous in time and space. -/
theorem continuous_straightenStage :
    Continuous fun p : I × Manifold.FlatTorus 2 => straightenStage p.1 p.2 := by
  have h : Continuous fun p : ℂ × I => torusPoint (holeMotion p.2 p.1) :=
    continuous_torusPoint.comp (isSupportedFamily_holeMotion.1.continuous.comp
      (f := fun p : ℂ × I => ((p.2 : ℝ), p.1)) (by fun_prop))
  let f : C(ℂ, C(I, Manifold.FlatTorus 2)) := ContinuousMap.curry ⟨_, h⟩
  have hc : Continuous fun q : Manifold.FlatTorus 2 => f (centredLift q) :=
    continuous_of_square f.continuous fun y h₁ h₂ => ContinuousMap.ext fun t =>
      straightenTorus_torusPoint (fun z hz => isSupportedFamily_holeMotion.eq_of_notMem t hz) h₁ h₂
  exact (ContinuousEval.continuous_eval (F := C(I, Manifold.FlatTorus 2))).comp
    ((hc.comp continuous_snd).prodMk continuous_fst)

/-- Every stage of the straightening is bijective. -/
theorem bijective_straightenStage (t : ℝ) : Bijective (straightenStage t) := by
  have hmem : ∀ y ∈ centredSquare, holeMotion t y ∈ centredSquare := fun y hy => by
    by_cases h : y ∈ holeSquare
    · exact mem_centredSquare_of_mem_holeSquare (isSupportedFamily_holeMotion.mapsTo t h)
    · rwa [isSupportedFamily_holeMotion.eq_of_notMem t h]
  refine ⟨fun q q' h => ?_, fun q => ?_⟩
  · have := (isSupportedFamily_holeMotion.bijective t).1 (injOn_torusPoint
      (hmem _ (centredLift_mem q)) (hmem _ (centredLift_mem q')) h)
    rw [← torusPoint_centredLift q, this, torusPoint_centredLift]
  · obtain ⟨y, hy⟩ := (isSupportedFamily_holeMotion.bijective t).2 (centredLift q)
    have hy' : y ∈ centredSquare := by
      by_cases h : y ∈ holeSquare
      · exact mem_centredSquare_of_mem_holeSquare h
      · rw [isSupportedFamily_holeMotion.eq_of_notMem t h] at hy
        exact hy ▸ centredLift_mem q
    exact ⟨torusPoint y, by
      rw [straightenStage, centredLift_torusPoint hy', hy, torusPoint_centredLift]⟩

/-- The straightening is joined to the identity. -/
theorem exists_straightenFamily : ∃ E : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2,
    (Continuous fun p : I × Manifold.FlatTorus 2 => E p.1 p.2) ∧ (∀ q, E 0 q = q) ∧
      E 1 = straightenHomeo := by
  have hc : ∀ t : I, Continuous (Equiv.ofBijective _ (bijective_straightenStage t)) := fun t =>
    continuous_straightenStage.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun t => (hc t).homeoOfEquivCompactToT2, continuous_straightenStage, fun q => ?_,
    Homeomorph.ext fun q => (straightenHomeo_apply q).symm⟩
  show torusPoint (holeMotion 0 (centredLift q)) = q
  rw [isSupportedFamily_holeMotion.2.1, torusPoint_centredLift]

/-! ### The point reflection -/

/-- The point reflection about `3` goes to the inversion of the band. -/
theorem bandMap_six_sub (z : ℂ) : bandMap (6 - z) = (bandMap z)⁻¹ := by
  simp only [bandMap, inv_div]
  rw [show 6 - z - ((3 - limitOffset : ℝ) : ℂ) = -(z - ((3 + limitOffset : ℝ) : ℂ)) by
      push_cast; ring,
    show 6 - z - ((3 + limitOffset : ℝ) : ℂ) = -(z - ((3 - limitOffset : ℝ) : ℂ)) by
      push_cast; ring, neg_div_neg_eq]

/-- The inversion of the band goes to the point reflection of the torus. -/
theorem bandPoint_inv (w : ℂ) : bandPoint w⁻¹ = -bandPoint w := by
  have h : ∀ a b : ℝ, proj (pt (-a) (-b)) = -proj (pt a b) := fun a b => by
    funext i
    fin_cases i <;> exact AddCircle.coe_neg 1
  rw [bandPoint, bandPoint, ← h, proj_eq_proj_iff, Fin.forall_fin_two]
  simp only [pt_apply_zero, pt_apply_one, norm_inv, Real.log_inv, Complex.arg_inv]
  refine ⟨⟨0, by ring⟩, ?_⟩
  split_ifs with hw
  · refine ⟨-1, ?_⟩
    rw [hw]
    have := Real.pi_ne_zero
    field_simp
    norm_num
  · exact ⟨0, by ring⟩

/-- At the end the motion of the sphere is the point reflection, up to the straightening. -/
theorem sphereTorus_sphereMove_one {x : OnePoint ℂ} :
    sphereTorus (sphereMove 1 x) = straightenHomeo (-straightenHomeo.symm (sphereTorus x)) := by
  have e : sphereBand (sphereMove 1 x) = (sphereBand x)⁻¹ := by
    induction x using OnePoint.rec with
    | infty => simp [sphereBand]
    | coe z =>
      rw [sphereMove_coe, sphereBand_coe, sphereBand_coe, Icc.coe_one, holeMove_one,
        ← bandMap_six_sub]
      congr 1
      ring
  rw [sphereTorus, sphereTorus, e, bandPoint_inv, ← straightenHomeo_apply, ← straightenHomeo_apply,
    Homeomorph.symm_apply_apply]

/-! ### The half turn -/

/-- The motion of the torus, chosen once. -/
def torusMove : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  exists_torusMove.choose

/-- The motion of the torus is continuous in time and space. -/
theorem continuous_torusMove :
    Continuous fun p : I × Manifold.FlatTorus 2 => torusMove p.1 p.2 :=
  exists_torusMove.choose_spec.1

/-- The motion of the torus comes from the motion of the sphere. -/
theorem torusMove_sphereTorus (t : I) {x : OnePoint ℂ} (hx : x ∈ twoHoled) :
    torusMove t (sphereTorus x) = sphereTorus (sphereMove t x) :=
  exists_torusMove.choose_spec.2 t x hx

/-- At its end the motion of the torus is the point reflection, conjugated by the straightening. -/
theorem torusMove_one (q : Manifold.FlatTorus 2) :
    torusMove 1 q = straightenHomeo (-straightenHomeo.symm q) := by
  obtain ⟨x, hx, rfl⟩ := surjOn_sphereTorus (mem_univ q)
  rw [torusMove_sphereTorus 1 hx, sphereTorus_sphereMove_one]

/-- **The half turn of the torus**: the half twist of the glued holes after a full turn of the
first. -/
def halfTurn : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  torusMove 0

/-- On the sphere with the glued holes the half turn is the half twist about `3`, after the full
turn of a collar of the first hole: the motion of the torus starts there, not at the identity. -/
theorem halfTurn_sphereTorus {z : ℂ} (hz : (z : OnePoint ℂ) ∈ twoHoled) :
    halfTurn (sphereTorus (z : OnePoint ℂ)) = sphereTorus ((Surface.Planar.halfTwist
      (Surface.Planar.turn (-1) (2 * Real.pi) (1 / 2) (3 / 5) (z - 3)) + 3 : ℂ) : OnePoint ℂ) := by
  rw [halfTurn, torusMove_sphereTorus 0 hz, sphereMove_coe, Icc.coe_zero, holeMove_zero]

/-- The half turn is not the identity: it carries `3 + i` to `3 - i`. -/
theorem halfTurn_ne_refl : halfTurn ≠ Homeomorph.refl _ := fun h => by
  have hre (z : ℂ) {c : ℝ} (hc : c ≤ |z.re|) : c ≤ ‖z‖ := hc.trans (Complex.abs_re_le_norm z)
  have hmem (z : ℂ) (hz : z.re = 3) : 1 ≤ ‖z - 2‖ ∧ (z : OnePoint ℂ) ∈ twoHoled := by
    have h₂ : 1 ≤ ‖z - 2‖ := hre _ (by norm_num [hz])
    have h₄ : 1 ≤ ‖z - 4‖ := hre _ (by norm_num [hz])
    exact ⟨h₂, coe_mem_twoHoled.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨h₁, h₁'⟩ := hmem (Complex.I + 3) (by simp)
  obtain ⟨h₂, h₂'⟩ := hmem (-Complex.I + 3) (by simp)
  have hturn (a : ℂ) (θ : ℝ) (ha : 3 / 5 ≤ |(Complex.I - a).re|) :
      Surface.Planar.turn a θ (1 / 2) (3 / 5) Complex.I = Complex.I :=
    Surface.Planar.turn_of_ge (by norm_num) (hre _ ha)
  have hI : holeMove 0 Complex.I = -Complex.I := by
    rw [holeMove_apply, hturn 1 _ (by norm_num), hturn (-1) _ (by norm_num),
      spin_pi_of_le _ (by norm_num)]
  have key := torusMove_sphereTorus 0 h₁'
  rw [sphereMove_coe, add_sub_cancel_right, Icc.coe_zero, hI, ← halfTurn, h] at key
  rcases (sphereTorus_eq_iff h₁' h₂').1 key with h | ⟨z, hz, h, -⟩ | ⟨z, hz, h, -⟩
  · have := congrArg Complex.im (OnePoint.coe_injective h)
    norm_num at this
  · rw [← OnePoint.coe_injective h] at hz
    linarith
  · rw [← OnePoint.coe_injective h] at hz
    linarith

/-- The point reflection of the torus preserves orientation. -/
theorem preserves_neg :
    (Manifold.FlatTorus.orientation 2).HomeomorphPreserves (Manifold.FlatTorus.orientation 2)
      (Homeomorph.neg (Manifold.FlatTorus 2)) := by
  have h := (preserves_matrix turnMatrix).trans_of_isInteriorPoint (preserves_matrix turnMatrix)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have e : turn.trans turn = Homeomorph.neg (Manifold.FlatTorus 2) := Homeomorph.ext fun q => by
    show turn (turn q) = -q
    rw [turn_apply, turn_apply, coordPoint_zero, coordPoint_one]
    funext i
    fin_cases i <;> rfl
  exact e ▸ h

/-- **In the torus without a hole the half turn is isotopic to the point reflection.** -/
theorem exists_isotopy_halfTurn : ∃ M : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2,
    (Continuous fun p : I × Manifold.FlatTorus 2 => M p.1 p.2) ∧ M 0 = halfTurn ∧
      M 1 = Homeomorph.neg _ ∧ ∀ t, (Manifold.FlatTorus.orientation 2).HomeomorphPreserves
        (Manifold.FlatTorus.orientation 2) (M t) := by
  obtain ⟨E, hE, hE0, hE1⟩ := exists_straightenFamily
  have hE' := continuous_symm_family hE
  let M : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 := fun t =>
    (((E (unitInterval.symm t)).symm.trans (Homeomorph.neg _)).trans
      (E (unitInterval.symm t))).trans ((torusMove 1).symm.trans (torusMove t))
  have hM : ∀ t q, M t q = torusMove t ((torusMove 1).symm
      (E (unitInterval.symm t) (-(E (unitInterval.symm t)).symm q))) := fun _ _ => rfl
  have hc : Continuous fun p : I × Manifold.FlatTorus 2 => M p.1 p.2 := by
    have hs : Continuous fun p : I × Manifold.FlatTorus 2 => unitInterval.symm p.1 :=
      unitInterval.continuous_symm.comp continuous_fst
    exact continuous_torusMove.comp (continuous_fst.prodMk ((torusMove 1).symm.continuous.comp
      (hE.comp (hs.prodMk (hE'.comp (hs.prodMk continuous_snd)).neg))))
  have h0 : M 0 = halfTurn := Homeomorph.ext fun q => by
    rw [hM, unitInterval.symm_zero, hE1, ← torusMove_one, Homeomorph.symm_apply_apply]
    rfl
  have h1 : M 1 = Homeomorph.neg _ := Homeomorph.ext fun q => by
    have hs : ∀ q, (E 0).symm q = q := fun q => (E 0).injective (by rw [hE0 q]; simp)
    rw [hM, unitInterval.symm_one, hE0, hs, Homeomorph.apply_symm_apply]
    rfl
  refine ⟨M, hc, h0, h1, fun t => ?_⟩
  have h := Surface.homeomorphPreserves_of_isotopy (o := Manifold.FlatTorus.orientation 2)
    (F := fun t : I => (Homeomorph.neg _).trans (M (unitInterval.symm t)))
    (hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd.neg))
    (Homeomorph.ext fun q => by
      show M (unitInterval.symm 0) (-q) = q
      rw [unitInterval.symm_zero, h1]
      exact neg_neg q)
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) (unitInterval.symm t)
  rw [unitInterval.symm_symm] at h
  have h2 := preserves_neg.trans_of_isInteriorPoint h
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have e : (Homeomorph.neg _).trans ((Homeomorph.neg _).trans (M t)) = M t :=
    Homeomorph.ext fun q => congrArg (M t) (neg_neg q)
  rwa [e] at h2

/-- Away from the glued holes the motion starts at the identity. -/
theorem sphereMove_zero_of_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    sphereMove 0 (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
  have h3 : 2 ≤ ‖z - 3‖ := by
    have h := norm_sub_norm_le (3 : ℂ) z
    rw [Complex.norm_ofNat, norm_sub_rev] at h
    linarith
  have h1 : 3 / 5 ≤ ‖z - 3 - -1‖ := by
    have h := norm_sub_norm_le (z - 3) (-1)
    rw [norm_neg, norm_one] at h
    linarith
  rw [sphereMove_coe, Icc.coe_zero, holeMove_zero, Surface.Planar.turn_of_ge (by norm_num) h1,
    Surface.Planar.halfTwist_outer h3, sub_add_cancel]

/-- The half turn respects the hole. -/
theorem isDiscHomeo_halfTurn :
    IsDiscHomeo (_root_.Equiv.refl oneHoled.index) halfTurn := by
  obtain ⟨M, -, h0, -, h⟩ := exists_isotopy_halfTurn
  refine ⟨h0 ▸ h 0, fun _ w hw => ?_⟩
  have hw' := mem_closedBall_zero_iff.1 hw
  have hw2 : ‖w / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have e : holeDisc w = sphereTorus ((w / 2 : ℂ) : OnePoint ℂ) := by
    rw [sphereTorus_of_norm_le hw2, mul_div_cancel₀ w two_ne_zero]
  show halfTurn (holeDisc w) = holeDisc w
  rw [e, halfTurn, torusMove_sphereTorus 0 (mem_twoHoled_of_norm_le hw2),
    sphereMove_zero_of_le (by linarith)]

end FurtherTheory.SMoveTorus

end
