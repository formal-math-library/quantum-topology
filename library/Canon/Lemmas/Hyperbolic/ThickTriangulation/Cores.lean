/-
The projection of the hyperboloid and tubes around the images of the axes.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Collapse
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Drilling
import Canon.Lemmas.Hyperbolic.ThickTriangulation.TubeChart
import Canon.Lemmas.Hyperbolic.ThickTriangulation.TubeFrames
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tubes around the cores

The hyperboloid of the sites is hyperbolic space and projects to the manifold with the orbits as
fibres. The wide tubes project to finitely many disjoint open solid tori, whose cores are the
image of the axes of the drilling.

## Main results

* `Hyperbolic.ThickTriangulation.ThickNet.pointMap`, `pointMap_eq_iff`: the projection.
* `Hyperbolic.ThickTriangulation.ThickNet.exists_core_tubes`: the solid tori.
-/

noncomputable section

open Complex Matrix MatrixGroups Set Topology

namespace Hyperbolic.ThickTriangulation.ThickNet

open Jorgensen SiteCells
open SiteCells.Sites.Action

variable {X : Type*} [TopologicalSpace X] {K : Scale} {S : CompleteStructure X}
  (Nt : ThickNet K S) (hΓ : S.Γ ≤ orientationPreserving) (hS : S.volume < ⊤)

/-- The hyperboloid of the sites is hyperbolic space. -/
def pointHomeomorph : (Nt.action hΓ hS).Point ≃ₜ UpperHalfSpace where
  toFun u := rayPoint u.vec u.vec_mem_future
  invFun q := ⟨ofPoint q, ofPoint_mem_future q, quad_ofPoint q⟩
  left_inv u := Point.vec_injective <| by
    show ofPoint _ = u.vec
    have h := smul_ofPoint_rayPoint u.vec_mem_future
    rwa [u.quad_vec, Real.sqrt_one, one_smul] at h
  right_inv q := rayPoint_smul_ofPoint one_pos q (ofPoint_mem_future q) (one_smul ℝ _).symm
  continuous_toFun := continuous_rayPoint.comp
    (Point.continuous_vec.subtype_mk fun u => u.vec_mem_future)
  continuous_invFun := continuous_induced_rng.2 continuous_ofPoint

/-- The projection of the hyperboloid to the manifold. -/
def pointMap (u : (Nt.action hΓ hS).Point) : X := S.proj (Nt.pointHomeomorph hΓ hS u)

/-- The projection is continuous. -/
theorem continuous_pointMap : Continuous (Nt.pointMap hΓ hS) :=
  S.proj_continuous.comp (Nt.pointHomeomorph hΓ hS).continuous

/-- The projection is open. -/
theorem isOpenMap_pointMap : IsOpenMap (Nt.pointMap hΓ hS) :=
  S.proj_isOpenMap.comp (Nt.pointHomeomorph hΓ hS).isOpenMap

/-- The projection is surjective. -/
theorem surjective_pointMap : Function.Surjective (Nt.pointMap hΓ hS) :=
  S.proj_surj.comp (Nt.pointHomeomorph hΓ hS).surjective

/-- The translates on the hyperboloid are those of hyperbolic space. -/
theorem pointHomeomorph_smul (g : S.Γ) (u : (Nt.action hΓ hS).Point) :
    Nt.pointHomeomorph hΓ hS (g • u) =
      (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Nt.pointHomeomorph hΓ hS u) := by
  refine rayPoint_smul_ofPoint one_pos _ (Point.vec_mem_future _) ?_
  rw [one_smul, Point.vec_smul]
  show S.linearAction hΓ g u.vec = _
  rw [S.linearAction_eq_smul_ofPoint hΓ g u.vec_mem_future, u.quad_vec, Real.sqrt_one, one_smul]
  rfl

/-- **The fibres are the orbits.** -/
theorem pointMap_eq_iff {u v : (Nt.action hΓ hS).Point} :
    Nt.pointMap hΓ hS u = Nt.pointMap hΓ hS v ↔ ∃ g : S.Γ, g • u = v := by
  rw [pointMap, pointMap, S.proj_eq_iff_exists_mem]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨g, hg⟩, (Nt.pointHomeomorph hΓ hS).injective
      ((Nt.pointHomeomorph_smul hΓ hS _ u).trans h)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, g.2, (Nt.pointHomeomorph_smul hΓ hS g u).symm⟩

/-- The axes are the points of the tubes at radius zero. -/
theorem mem_axis_iff (u : (Nt.action hΓ hS).Point) :
    u ∈ (Nt.drilling hΓ hS).axis ↔ ∃ P, IsTube S.matrixGroup K.E P ∧
      InTube S.matrixGroup K.E P (Nt.pointHomeomorph hΓ hS u) ∧
      radius (P • Nt.pointHomeomorph hΓ hS u) = 0 := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  show (u.vec ∈ tubeRegion S.matrixGroup K ∧ tubeBase S.matrixGroup K u.vec = u.vec) ↔ _
  constructor
  · rintro ⟨⟨hf, P, hP, hp⟩, hb⟩
    rw [tubeBase_eq hH hf hP hp] at hb
    obtain ⟨hbf, -, h0⟩ := ray_mem_tube hf hp (c := 0) ⟨le_rfl, zero_le_one⟩
    have h0 := h0 rfl
    simp only [zero_smul, add_zero, hb] at h0
    exact ⟨P, hP, hp, h0⟩
  · rintro ⟨P, hP, hp, h0⟩
    refine ⟨⟨u.vec_mem_future, P, hP, hp⟩, ?_⟩
    rw [tubeBase_eq hH u.vec_mem_future hP hp]
    exact by_contra fun h => radius_ne_zero_of_axisProj_ne u.vec_mem_future h h0

/-- The image of the axes is the image of the points of the tubes at radius zero. -/
theorem pointMap_image_axis :
    Nt.pointMap hΓ hS '' (Nt.drilling hΓ hS).axis =
      S.proj '' {q | ∃ P, IsTube S.matrixGroup K.E P ∧ InTube S.matrixGroup K.E P q ∧ radius (P • q) = 0} := by
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (Nt.mem_axis_iff hΓ hS u).1 hu, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(Nt.pointHomeomorph hΓ hS).symm q, (Nt.mem_axis_iff hΓ hS _).2 ?_, ?_⟩
    · rwa [Homeomorph.apply_symm_apply]
    · rw [pointMap, Homeomorph.apply_symm_apply]

/-- The universal covering of the solid torus. -/
def solidTorusCover (x : ℝ × ℂ) : Circle × ℂ := (Circle.exp (2 * Real.pi * x.1), x.2)

omit [TopologicalSpace X] in
/-- The covering of the solid torus is an open quotient map. -/
theorem solidTorusCover_spec :
    Continuous solidTorusCover ∧ IsOpenMap solidTorusCover ∧
      Function.Surjective solidTorusCover := by
  let e := (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).prodCongr (Homeomorph.refl ℂ)
  have h : solidTorusCover = Prod.map Circle.exp id ∘ e := rfl
  rw [h]
  exact ⟨(Circle.exp.continuous.prodMap continuous_id).comp e.continuous,
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id).comp e.isOpenMap,
    (Circle.exp_surjective.prodMap Function.surjective_id).comp e.surjective⟩

include Nt in
/-- **The tubes around the cores**: finitely many disjoint solid tori, open in the manifold, with
the image of the axes as cores. -/
theorem exists_core_tubes :
    ∃ (n : ℕ) (ν : Fin n × (Circle × ℂ) → X), IsOpenEmbedding ν ∧
      ν '' {x | x.2.2 = 0} = Nt.pointMap hΓ hS '' (Nt.drilling hΓ hS).axis := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  obtain ⟨hcont, hopen, hsurj⟩ := solidTorusCover_spec
  obtain ⟨T, hT, hcov, hinj⟩ := Nt.exists_tube_frames hΓ hS
  choose u hu hu1 hgen using fun P : T => exists_axial_generator hH (hT P P.2)
  set c : T → ℂ := fun P => Complex.log ((u P : ℂ) ^ 2)
  have hc : ∀ P, 0 < (c P).re := fun P => by
    rw [Complex.log_re, norm_pow]
    exact Real.log_pos (one_lt_pow₀ (hu1 P) two_ne_zero)
  have hexp : ∀ P (k : ℤ), ((u P : ℂ) ^ 2) ^ k = exp (k * c P) := fun P k => by
    rw [Complex.exp_int_mul, Complex.exp_log (pow_ne_zero 2 (u P).ne_zero)]
  have hR : ∀ P : T, 0 < tubeRadius S.matrixGroup K.E P := fun P =>
    (Real.sinh_pos_iff.2 four_pos).trans_le (hT P P.2)
  set F : T → ℝ × ℂ → UpperHalfSpace :=
    fun P => tubePoint P.1 (tubeRadius S.matrixGroup K.E P) (c P)
  have hper : ∀ P x (k : ℤ), S.proj (F P (x.1 + k, x.2)) = S.proj (F P x) := fun P x k => by
    refine (S.proj_eq_iff_exists_mem.2 ⟨moebius (P.1⁻¹ * diagHom (u P ^ k) * P.1),
      (mem_axialGroup.1 (zpow_mem (hu P) k) : _), ?_⟩).symm
    refine diagHom_smul_tubePoint ?_ x
    rw [← hexp, Units.val_zpow_eq_zpow_val, ← _root_.zpow_natCast, ← _root_.zpow_natCast,
      ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  set e : Fin T.card ≃ T := T.equivFin.symm
  set ν : Fin T.card × (Circle × ℂ) → X := fun x =>
    S.proj (F (e x.1) (Function.surjInv hsurj x.2)) with hν
  have key : ∀ i y, ν (i, solidTorusCover y) = S.proj (F (e i) y) := fun i y => by
    have h := Function.surjInv_eq hsurj (solidTorusCover y)
    show S.proj (F (e i) (Function.surjInv hsurj (solidTorusCover y))) = _
    generalize Function.surjInv hsurj (solidTorusCover y) = z at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hz : z = (y.1 + m, y.2) := Prod.ext
      (mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linear_combination hm)) h2
    rw [hz, hper]
  have himage : ∀ i (U : Set (Circle × ℂ)),
      (fun y => ν (i, y)) '' U = (S.proj ∘ F (e i)) '' (solidTorusCover ⁻¹' U) := fun i U => by
    conv_lhs => rw [← image_preimage_eq U hsurj]
    rw [image_image]
    exact image_congr fun y _ => key i y
  have hνcont : Continuous ν := continuous_prod_of_discrete_left.2 fun i =>
    (hopen.isQuotientMap hcont hsurj).continuous_iff.2
      ((S.proj_continuous.comp continuous_tubePoint).congr fun y => (key i y).symm)
  have hνopen : IsOpenMap ν := isOpenMap_prod_of_discrete_left.2 fun i U hU => by
    rw [himage]
    exact S.proj_isOpenMap.comp (isOpenMap_tubePoint (hR _) (hc _).ne') _ (hU.preimage hcont)
  have hνinj : Function.Injective ν := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨y, rfl⟩ := hsurj a
    obtain ⟨z, rfl⟩ := hsurj b
    rw [key, key, S.proj_eq_iff_exists_mem] at h
    obtain ⟨g, hg, hgz⟩ := h
    obtain ⟨A, hA, rfl⟩ := S.exists_matrix hΓ hg
    change A • F (e i) y = F (e j) z at hgz
    obtain ⟨hPQ, hax⟩ := hinj _ (e i).2 _ (e j).2 A hA (F (e i) y)
      (radius_tubePoint_lt (hR _) y) (by rw [hgz]; exact radius_tubePoint_lt (hR _) z)
    obtain rfl := e.injective (Subtype.ext hPQ)
    obtain ⟨v, hv, rfl⟩ := exists_mem_axialGroup_of_isAxial hH hA hax
    obtain ⟨k, hk⟩ := hgen _ v hv
    rw [hexp] at hk
    rw [show F (e i) y = tubePoint _ _ _ y from rfl, diagHom_smul_tubePoint hk] at hgz
    rw [← tubePoint_injective (hc _).ne' hgz]
    refine Prod.ext rfl (Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) rfl)
    push_cast
    ring
  refine ⟨T.card, ν, .of_continuous_injective_isOpenMap hνcont hνinj hνopen, ?_⟩
  rw [Nt.pointMap_image_axis]
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, a⟩, ha, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj a
    refine ⟨_, ⟨_, hT _ (e i).2, radius_tubePoint_lt (hR _) y, ?_⟩, (key i y).symm⟩
    rw [radius_tubePoint, show y.2 = 0 from ha]
    simp
  · rintro ⟨q, ⟨P, hP, hp, h0⟩, rfl⟩
    obtain ⟨Q, hQ, A, hA, hin, hr⟩ := hcov q P hP hp
    set i := e.symm ⟨Q, hQ⟩
    have he : e i = ⟨Q, hQ⟩ := e.apply_symm_apply _
    set y := tubeCoord Q (tubeRadius S.matrixGroup K.E Q) (c ⟨Q, hQ⟩) (A • q)
    have hy : F (e i) y = A • q := by
      rw [he]
      exact exists_tubePoint_eq (hc _).ne' hin
    have hy0 : y.2 = 0 := by
      have := radius_tubePoint (P := (e i).1) (R := tubeRadius S.matrixGroup K.E (e i).1) (c := c (e i)) y
      rw [show tubePoint _ _ _ y = F (e i) y from rfl, hy, he] at this
      rw [hr, h0, eq_comm, norm_eq_zero] at this
      have := congrArg (OpenPartialHomeomorph.univBall (0 : ℂ)
        (tubeRadius S.matrixGroup K.E Q)).symm this
      rwa [OpenPartialHomeomorph.left_inv _ (by simp),
        OpenPartialHomeomorph.univBall_symm_apply_center] at this
    refine ⟨(i, solidTorusCover y), hy0, ?_⟩
    rw [key, hy]
    exact S.proj_eq_iff_exists_mem.2 ⟨moebius A⁻¹, S.Γ.inv_mem hA |> fun h => by rwa [map_inv],
      inv_smul_smul A q⟩

end Hyperbolic.ThickTriangulation.ThickNet
