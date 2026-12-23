/-
The round 3-sphere and the round cylinder over it as bifolds with metrics.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.SphereModel
import Canon.Lemmas.Supplements.InstantonWeb.NoMarking

/-!
# The round sphere and cylinder

The two stereographic charts make the 3-sphere an oriented bifold without singular points, with
the round metric `4 (dx²) / (1 + |x|²)²`.  Their products with intervals of time make the cylinder
over the sphere a bifold with the product metric.  When the whole sphere is both marked and taken
out of the lift, no connection can be marked, so that the sphere carries data for instanton
homology without a critical point.  These serve the tests of cobordism maps.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter

namespace CylinderModel

open FlatModel SphereModel

attribute [local instance] fact_four

/-- The standard atlas of the 3-sphere. -/
abbrev sphereCharts : BifoldAtlas 3 (𝓡 3) Sphere3 ∅ := sphereAtlas standardSigns (by decide)

/-- The change between two of its charts. -/
def changeMap (b c : Bool) (x : Space3) : Space3 :=
  coords (standardSigns c) (signedPoint (standardSigns b) x)

/-- The round Gram matrix in a stereographic chart. -/
def roundGram (x : Space3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun _ => 4 / (‖x‖ ^ 2 + 1) ^ 2

/-- The matrix of the derivative of a stereographic chart into `ℝ⁴`. -/
def chartMatrix (b : Bool) (x : Space3) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun k μ => ((standardSigns b k : ℤ) : ℝ) * slope x k μ

/-- The coordinate vectors of a chart have the round inner products. -/
theorem chartMatrix_gram (b : Bool) (x : Space3) :
    (chartMatrix b x)ᵀ * chartMatrix b x = roundGram x := by
  ext μ ν
  simp only [Matrix.mul_apply, Matrix.transpose_apply, chartMatrix, Matrix.of_apply]
  have e : ∀ k, ((standardSigns b k : ℤ) : ℝ) * slope x k μ *
      (((standardSigns b k : ℤ) : ℝ) * slope x k ν) = slope x k μ * slope x k ν := fun k => by
    linear_combination SphereModel.slope x k μ * SphereModel.slope x k ν *
      SphereModel.sign_mul_self (standardSigns b) k
  simp only [e]
  have hx := norm_sq_space x
  have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 ≠ 0 := by positivity
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_four, SphereModel.slope, roundGram, Matrix.diagonal, hx] <;> field_simp <;> ring

/-- A map over the identity of the sphere carries the derivative of one chart to the other. -/
theorem chartMatrix_mul {b c : Bool} {ψ : Coord 3 → Coord 3} {U : Set (Coord 3)} (hU : IsOpen U)
    {r : Coord 3} (hr : r ∈ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (h : ∀ q ∈ U, signedPoint (standardSigns c) (ψ q) = signedPoint (standardSigns b) q) :
    chartMatrix c (ψ r) * jacobian ψ r = chartMatrix b r := by
  have hd : DifferentiableAt ℝ ψ r :=
    (hψ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
  set F : Bool → Space3 → Four := fun d y => (signedPoint (standardSigns d) y : Four) with hF
  have e : (fun q => F c (ψ q)) =ᶠ[𝓝 r] F b := by
    filter_upwards [hU.mem_nhds hr] with q hq
    rw [hF]
    exact congrArg (fun p : Sphere3 => (p : Four)) (h q hq)
  have hc : fderiv ℝ (F b) r = (fderiv ℝ (F c) (ψ r)).comp (fderiv ℝ ψ r) := by
    rw [← e.fderiv_eq]
    exact fderiv_comp r ((contDiff_signedPoint _).differentiable (by simp) _) hd
  ext k μ
  have hv : fderiv ℝ ψ r (EuclideanSpace.single μ 1) =
      ∑ ν, jacobian ψ r ν μ • EuclideanSpace.single ν (1 : ℝ) := by
    refine coord_ext fun l => ?_
    simp [jacobian, Pi.single_apply]
  have := congrArg (fun L : Space3 →L[ℝ] Four => L (EuclideanSpace.single μ 1) k) hc
  simp only [ContinuousLinearMap.comp_apply, hv, map_sum, map_smul, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hF, fderiv_signedPoint] at this
  simp only [Matrix.mul_apply, chartMatrix, Matrix.of_apply]
  rw [this]
  exact Finset.sum_congr rfl fun ν _ => mul_comm _ _

/-- The round metric of the 3-sphere. -/
def sphereMetric : BifoldMetric sphereCharts where
  gram _ x := roundGram x
  contDiffOn_gram _ μ ν := by
    simp only [roundGram, Matrix.diagonal_apply]
    split
    · exact (contDiff_const.div (((contDiff_id.norm_sq ℝ).add contDiff_const).pow 2)
        fun x => by positivity).contDiffOn
    · exact contDiffOn_const
  posDef_gram _ x _ := Matrix.PosDef.diagonal fun _ => by positivity
  gram_lift b c U ψ hl r hr := by
    have e := chartMatrix_mul (b := b) (c := c) hl.1 hr hl.2.2.2.1 fun q hq => hl.2.2.2.2 q hq
    rw [← chartMatrix_gram c, ← chartMatrix_gram b, ← e, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-- A unit time direction next to a matrix of space. -/
def blockOne (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun k => Fin.cons 0 (G k))

/-- Blocks multiply. -/
theorem blockOne_mul (G G' : Matrix (Fin 3) (Fin 3) ℝ) :
    blockOne G * blockOne G' = blockOne (G * G') := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Blocks transpose. -/
theorem blockOne_transpose (G : Matrix (Fin 3) (Fin 3) ℝ) : (blockOne G)ᵀ = blockOne Gᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blockOne]

/-- The determinant of a block. -/
theorem det_blockOne (G : Matrix (Fin 3) (Fin 3) ℝ) : (blockOne G).det = G.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have e : (blockOne G).submatrix Fin.succ (Fin.succAbove 0) = G := by
    ext i j
    simp [blockOne]
  rw [e]
  simp [blockOne]

/-- The rows of a chart point and its coordinate vectors. -/
def orientationMatrix (b : Bool) (x : Space3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (r c : Fin 4) => (Fin.cons (signedPoint (standardSigns b) x : Four)
    (fun μ => fderiv ℝ (fun y => (signedPoint (standardSigns b) y : Four)) x
      (EuclideanSpace.single μ 1)) : Fin 4 → Four) r c

/-- Both charts are positively oriented. -/
theorem det_orientationMatrix_pos (b : Bool) (x : Space3) : 0 < (orientationMatrix b x).det := by
  rw [orientationMatrix, det_signedPoint]
  refine mul_pos ?_ (by positivity)
  cases b <;> simp [standardSigns, Fin.prod_univ_four]

/-- The changes of charts of the sphere preserve orientation. -/
theorem isOriented_sphereCharts : sphereCharts.IsOriented := by
  intro b c U ψ hl r hr
  have e := chartMatrix_mul (b := b) (c := c) hl.1 hr hl.2.2.2.1 fun q hq => hl.2.2.2.2 q hq
  have h0 : signedPoint (standardSigns c) (ψ r) = signedPoint (standardSigns b) r :=
    hl.2.2.2.2 r hr
  have hM : orientationMatrix b r = blockOne (jacobian ψ r)ᵀ * orientationMatrix c (ψ r) := by
    ext i k
    cases i using Fin.cases with
    | zero => simp [orientationMatrix, blockOne, Matrix.mul_apply, Fin.sum_univ_succ, h0]
    | succ μ =>
      have := congrFun (congrFun e k) μ
      simp only [Matrix.mul_apply, chartMatrix, Matrix.of_apply] at this
      simp only [orientationMatrix, blockOne, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_succ (n := 3), Fin.cons_succ, Fin.cons_zero, fderiv_signedPoint,
        Matrix.transpose_apply, zero_mul, zero_add]
      rw [← this]
      exact Finset.sum_congr rfl fun ν _ => mul_comm _ _
  have hb := det_orientationMatrix_pos b r
  rw [hM, Matrix.det_mul, det_blockOne, Matrix.det_transpose] at hb
  exact pos_of_mul_pos_left hb (det_orientationMatrix_pos c (ψ r)).le

/-- With the whole sphere marked and taken out of the lift there is no marked connection. -/
theorem isEmpty_marked (A : BifoldAtlas 3 (𝓡 3) Sphere3 ∅) :
    IsEmpty (MarkedConnection A (univ : Set Sphere3) univ) :=
  Supplements.isEmpty_markedConnection A (m := signedPoint (standardSigns true) 0)
    ⟨trivial, id⟩ univ_mem

instance isEmpty_markedConnection :
    IsEmpty (MarkedConnection sphereCharts (univ : Set Sphere3) univ) :=
  isEmpty_marked _

/-- Data on the round sphere with no marked connection, hence no critical point. -/
def sphereData : FloerData (𝓡 3) (∅ : Set Sphere3) univ univ where
  atlas := sphereCharts
  isOriented := isOriented_sphereCharts
  convex_domain _ := convex_univ
  metric := sphereMetric
  perturbation := []
  isGood B _ _ _ _ c := (isEmpty_marked B).elim c

/-- The space part of a point of `ℝ⁴`, as a linear map. -/
def spaceProj : Coord 4 →L[ℝ] Coord 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun k => z k.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The space part is read off the last three coordinates. -/
theorem spaceProj_apply (z : Coord 4) (k : Fin 3) : spaceProj z k = z k.succ := rfl

/-- The point of `ℝ⁴` with time and place given. -/
def joinTime (t : ℝ) (x : Coord 3) : Coord 4 := WithLp.toLp 2 (Fin.cons t fun k => x k)

/-- Time and place as coordinates on `ℝ⁴`. -/
def splitTime : Coord 4 ≃ₜ ℝ × Coord 3 where
  toFun z := (z 0, spaceProj z)
  invFun p := joinTime p.1 p.2
  left_inv z := coord_ext fun k => by
    cases k using Fin.cases <;> simp [joinTime, spaceProj_apply]
  right_inv p := Prod.ext rfl (coord_ext fun _ => rfl)
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk spaceProj.continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    cases k using Fin.cases
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_snd

/-- Joining is smooth. -/
theorem contDiff_joinTime : ContDiff ℝ ∞ fun p : ℝ × Coord 3 => joinTime p.1 p.2 := by
  refine contDiff_euclidean.2 fun k => ?_
  cases k using Fin.cases
  · exact contDiff_fst
  · exact (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)).comp contDiff_snd

/-- Windows of time: all times, those before `0` and those after `1`. -/
def window : Option Bool → Set ℝ
  | none => univ
  | some false => Iio 0
  | some true => Ioi 1

/-- The windows are open. -/
theorem isOpen_window : ∀ o, IsOpen (window o)
  | none => isOpen_univ
  | some false => isOpen_Iio
  | some true => isOpen_Ioi

/-- The model of the line times the 3-sphere. -/
abbrev lineModel :
    ModelWithCorners ℝ (ℝ × EuclideanSpace ℝ (Fin 3))
      (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) :=
  𝓘(ℝ, ℝ).prod (𝓡 3)

/-- A chart of the cylinder over a chart of the sphere. -/
def cylinderChart (b : Bool) (z : Coord 4) : ℝ × Sphere3 :=
  (z 0, signedPoint (standardSigns b) (spaceProj z))

/-- The change between two charts of the cylinder. -/
def cylinderChange (b c : Bool) (z : Coord 4) : Coord 4 :=
  joinTime (z 0) (changeMap b c (spaceProj z))

/-- A chart of the cylinder is smooth. -/
theorem contMDiff_cylinderChart (b : Bool) :
    ContMDiff 𝓘(ℝ, Coord 4) lineModel ∞ (cylinderChart b) :=
  ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)).contMDiff).prodMk
    ((contMDiff_signedPoint _).comp spaceProj.contDiff.contMDiff)

/-- The derivative of a chart of the cylinder is bijective. -/
theorem bijective_mfderiv_cylinderChart (b : Bool) (z : Coord 4) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) lineModel (cylinderChart b) z) := by
  let G : ℝ × Sphere3 → Coord 4 := fun p => joinTime p.1 (coords (standardSigns b) p.2)
  have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, Coord 3) ∞ (fun p : Sphere3 => coords (standardSigns b) p)
      (signedPoint (standardSigns b) (spaceProj z)) :=
    ((contDiffOn_coords _).contDiffAt
      ((isOpen_half _).mem_nhds (signedPoint_mem_half _ _))).contMDiffAt.comp _
        (contMDiff_coe_sphere _)
  have hG : ContMDiffAt lineModel 𝓘(ℝ, Coord 4) ∞ G (cylinderChart b z) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × Coord 3))
      (f := fun p : ℝ × Sphere3 => (p.1, coords (standardSigns b) (p.2 : Four)))
      (g := fun p : ℝ × Coord 3 => joinTime p.1 p.2) (cylinderChart b z)
      contDiff_joinTime.contDiffAt.contMDiffAt ?_
    have h1 : ContMDiffAt lineModel 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Sphere3 => p.1) (cylinderChart b z) :=
      contMDiffAt_fst
    have h2 : ContMDiffAt lineModel (𝓡 3) ∞ (fun p : ℝ × Sphere3 => p.2) (cylinderChart b z) :=
      contMDiffAt_snd
    exact h1.prodMk_space (ContMDiffAt.comp (I' := 𝓡 3) (f := fun p : ℝ × Sphere3 => p.2)
      (g := fun p : Sphere3 => coords (standardSigns b) p) (cylinderChart b z) hc h2)
  have e : G ∘ cylinderChart b = id := funext fun y => by
    simp only [Function.comp_apply, G, cylinderChart, coords_signedPoint, id]
    exact splitTime.left_inv y
  have hid : (mfderiv lineModel 𝓘(ℝ, Coord 4) G (cylinderChart b z)).comp
      (mfderiv 𝓘(ℝ, Coord 4) lineModel (cylinderChart b) z) =
        ContinuousLinearMap.id ℝ (Coord 4) := by
    rw [← mfderiv_comp z (hG.mdifferentiableAt (by simp))
      ((contMDiff_cylinderChart b z).mdifferentiableAt (by simp)), e, mfderiv_id]
    rfl
  have inj : Function.Injective (mfderiv 𝓘(ℝ, Coord 4) lineModel (cylinderChart b) z) :=
    Function.LeftInverse.injective (g := mfderiv lineModel 𝓘(ℝ, Coord 4) G (cylinderChart b z))
      fun v => DFunLike.congr_fun hid v
  refine ⟨inj, ?_⟩
  let L : Coord 4 →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, Coord 4) lineModel (cylinderChart b) z
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 inj

variable (ax : Finset (Fin 4)) (hax : ∀ s ∈ signGroup ax, s = 1) (hcard : ax.card ≤ 4)

/-- The cylinder over the sphere as a bifold without singular points.  The axes `ax` have no
non-trivial even sign change. -/
def cylinderAtlas : BifoldAtlas 4 lineModel (ℝ × Sphere3) ∅ where
  Index := Bool × Option Bool
  axes _ := ax
  card_axes _ := hcard
  domain i := {z | z 0 ∈ window i.2 ∧ spaceProj z ∈ univ}
  isOpen_domain i := ((isOpen_window i.2).preimage (PiLp.continuous_apply 2 _ 0)).inter isOpen_univ
  stable_domain i s hs z hz := by
    rw [hax s hs, signAct_one]
    exact hz
  chart i := cylinderChart i.1
  continuousOn_chart i := (contMDiff_cylinderChart i.1).continuous.continuousOn
  isOpen_image i U hU _ := by
    have h : IsOpenMap (signedPoint (standardSigns i.1)) := fun V hV =>
      sphereCharts.isOpen_image i.1 V hV (subset_univ _)
    exact ((IsOpenMap.id.prodMap h).comp splitTime.isOpenMap) U hU
  chart_eq_iff i x _ y _ := by
    constructor
    · intro h
      refine ⟨1, ⟨fun _ _ => rfl, by simp⟩, ?_⟩
      have h1 : x 0 = y 0 := congrArg Prod.fst h
      have h2 : spaceProj x = spaceProj y := by
        rw [← coords_signedPoint (standardSigns i.1) (spaceProj x),
          ← coords_signedPoint (standardSigns i.1) (spaceProj y)]
        exact congrArg (fun p : ℝ × Sphere3 => coords (standardSigns i.1) p.2) h
      rw [signAct_one]
      exact splitTime.injective (Prod.ext h1.symm h2.symm)
    · rintro ⟨s, hs, rfl⟩
      rw [hax s hs, signAct_one]
  chart_mem_iff i x _ := iff_of_false id fun h => h fun s hs _ => hax s hs
  exists_chart p := by
    obtain ⟨b, x, -, hx⟩ := sphereCharts.exists_chart p.2
    exact ⟨(b, none), joinTime p.1 x, ⟨trivial, trivial⟩, Prod.ext rfl hx⟩
  contMDiffAt_chart i z _ _ := contMDiff_cylinderChart i.1 z
  bijective_mfderiv i z _ _ := bijective_mfderiv_cylinderChart i.1 z
  exists_lift i j x hx y hy h := by
    refine ⟨{r | r 0 ∈ window i.2 ∧ r 0 ∈ window j.2 ∧
        (signedPoint (standardSigns i.1) (spaceProj r) : Four) ∈ half (standardSigns j.1)},
      cylinderChange i.1 j.1, ?_, ⟨hx.1, ?_, ?_⟩, fun r hr => ⟨hr.1, trivial⟩, ?_,
      fun r hr => ⟨hr.2.1, trivial⟩, ?_, fun r hr => ?_⟩
    · exact ((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter
        (((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter
          ((isOpen_half _).preimage ((contDiff_signedPoint _).continuous.comp spaceProj.continuous)))
    · rw [show x 0 = y 0 from congrArg Prod.fst h]
      exact hy.1
    · rw [show signedPoint (standardSigns i.1) (spaceProj x) =
        signedPoint (standardSigns j.1) (spaceProj y) from congrArg Prod.snd h]
      exact signedPoint_mem_half _ _
    · refine (congrArg₂ joinTime (congrArg Prod.fst h) ?_).trans (splitTime.left_inv y)
      change changeMap i.1 j.1 (spaceProj x) = spaceProj y
      rw [changeMap, show signedPoint (standardSigns i.1) (spaceProj x) =
        signedPoint (standardSigns j.1) (spaceProj y) from congrArg Prod.snd h, coords_signedPoint]
    · refine contDiff_joinTime.comp_contDiffOn ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
        (E := fun _ : Fin 4 => ℝ)).contDiffOn.prodMk ?_)
      exact (contDiffOn_coords _).comp
        ((contDiff_signedPoint _).comp spaceProj.contDiff).contDiffOn fun r hr => hr.2.2
    · refine Prod.ext rfl ?_
      change signedPoint _ (spaceProj (joinTime (r 0) _)) = _
      rw [show spaceProj (joinTime (r 0) (changeMap i.1 j.1 (spaceProj r))) =
        changeMap i.1 j.1 (spaceProj r) from coord_ext fun _ => rfl]
      exact signedPoint_coords _ hr.2.2

/-- A change of cylinder charts is the product of the identity with a change of sphere charts. -/
theorem jacobian_cylinderChange (b c : Bool) {z : Coord 4}
    (h : DifferentiableAt ℝ (changeMap b c) (spaceProj z)) :
    jacobian (cylinderChange b c) z = blockOne (jacobian (changeMap b c) (spaceProj z)) := by
  have hs := h.comp z spaceProj.differentiableAt
  have hψ : DifferentiableAt ℝ (cylinderChange b c) z :=
    (contDiff_joinTime.differentiable (by simp) _).comp z
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)
        (i := (0 : Fin 4)) (n := ∞)).differentiable (by simp) z |>.prodMk hs)
  have comp : ∀ (ν : Fin 4) v, fderiv ℝ (cylinderChange b c) z v ν =
      fderiv ℝ (fun q => cylinderChange b c q ν) z v := fun ν v =>
    (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt.comp z
      hψ.hasFDerivAt).fderiv v).symm
  ext ν μ
  rw [jacobian, Matrix.of_apply, comp]
  cases ν using Fin.cases with
  | zero =>
    rw [show (fun q => cylinderChange b c q 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) from
      rfl, ContinuousLinearMap.fderiv]
    cases μ using Fin.cases <;> simp [blockOne]
  | succ k =>
    rw [show (fun q => cylinderChange b c q k.succ) =
      (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ (changeMap b c ∘ spaceProj) from rfl,
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z
        (h.hasFDerivAt.comp z spaceProj.hasFDerivAt)).fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    cases μ using Fin.cases with
    | zero =>
      rw [show spaceProj (EuclideanSpace.single 0 1) = 0 from coord_ext fun l => by
        simp [spaceProj_apply]]
      simp [blockOne]
    | succ m =>
      rw [show spaceProj (EuclideanSpace.single m.succ 1) = EuclideanSpace.single m (1 : ℝ) from
        coord_ext fun l => by simp [spaceProj_apply, Fin.succ_inj]]
      simp [blockOne, jacobian]

/-- The product of the line with the round sphere. -/
def cylinderMetric : BifoldMetric (cylinderAtlas ax hax hcard) where
  gram _ z := blockOne (roundGram (spaceProj z))
  contDiffOn_gram _ μ ν := by
    cases μ using Fin.cases <;> cases ν using Fin.cases <;>
      simp only [blockOne, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact ((sphereMetric.contDiffOn_gram true _ _).comp spaceProj.contDiff.contDiffOn
        fun _ _ => mem_univ _)
  posDef_gram _ z _ := by
    have e : blockOne (roundGram (spaceProj z)) =
        Matrix.diagonal (Fin.cons 1 fun _ => 4 / (‖spaceProj z‖ ^ 2 + 1) ^ 2) := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [blockOne, roundGram, Matrix.diagonal, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
          Fin.succ_inj]
    rw [e]
    refine Matrix.PosDef.diagonal fun i => ?_
    cases i using Fin.cases
    · simp
    · simp
      positivity
  gram_lift i j U ψ hl r hr := by
    obtain ⟨hU, hUd, -, hs, he⟩ := hl
    have eψ : ∀ q ∈ U, ψ q = cylinderChange i.1 j.1 q := fun q hq => by
      have h := he q hq
      have h1 : (ψ q) 0 = q 0 := congrArg Prod.fst h
      have h2 : signedPoint (standardSigns j.1) (spaceProj (ψ q)) =
        signedPoint (standardSigns i.1) (spaceProj q) := congrArg Prod.snd h
      refine (splitTime.left_inv (ψ q)).symm.trans ?_
      change joinTime (ψ q 0) (spaceProj (ψ q)) = _
      rw [h1, cylinderChange, changeMap, ← h2, coords_signedPoint]
    have hh : (signedPoint (standardSigns i.1) (spaceProj r) : Four) ∈
        half (standardSigns j.1) := by
      rw [← show signedPoint (standardSigns j.1) (spaceProj (ψ r)) =
        signedPoint (standardSigns i.1) (spaceProj r) from congrArg Prod.snd (he r hr)]
      exact signedPoint_mem_half _ _
    have hV : IsOpen ((fun x => (signedPoint (standardSigns i.1) x : Four)) ⁻¹'
        half (standardSigns j.1)) := (isOpen_half _).preimage (contDiff_signedPoint _).continuous
    have hc : ContDiffOn ℝ ∞ (changeMap i.1 j.1)
        ((fun x => (signedPoint (standardSigns i.1) x : Four)) ⁻¹' half (standardSigns j.1)) :=
      (contDiffOn_coords _).comp (contDiff_signedPoint _).contDiffOn fun _ h => h
    have hJ : jacobian ψ r = blockOne (jacobian (changeMap i.1 j.1) (spaceProj r)) := by
      rw [← jacobian_cylinderChange i.1 j.1
        ((hc.contDiffAt (hV.mem_nhds hh)).differentiableAt (by simp))]
      have e : ψ =ᶠ[𝓝 r] cylinderChange i.1 j.1 := by
        filter_upwards [hU.mem_nhds hr] with q hq using eψ q hq
      simp only [jacobian, e.fderiv_eq]
    have hp : spaceProj (ψ r) = changeMap i.1 j.1 (spaceProj r) := by
      rw [eψ r hr]
      exact coord_ext fun _ => rfl
    have key := sphereMetric.gram_lift i.1 j.1 _ (changeMap i.1 j.1)
      ⟨hV, subset_univ _, fun _ _ => mem_univ _, hc, fun q hq => signedPoint_coords _ hq⟩
      (spaceProj r) hh
    rw [hJ, blockOne_transpose, blockOne_mul, blockOne_mul, hp]
    exact congrArg blockOne key

/-! ### The middle of the round cylinder -/

/-- The axes of the model cylinder. -/
theorem signGroup_empty_eq : ∀ s ∈ signGroup (∅ : Finset (Fin 4)), s = 1 :=
  fun _ h => mem_signGroup_empty.1 h

/-- The sign of an arrangement of the four coordinates, zero for a repetition. -/
def arrangementSign (κ l r σ : Fin 4) : ℤ :=
  ((l : ℤ) - κ) * ((r : ℤ) - κ) * ((σ : ℤ) - κ) * ((r : ℤ) - l) * ((σ : ℤ) - l) * ((σ : ℤ) - r) / 12

/-- The integral determinant of an arrangement is its sign. -/
theorem det_arrangement_int (κ l r σ : Fin 4) :
    (Matrix.of fun a c : Fin 4 => if ![κ, l, r, σ] a = c then (1 : ℤ) else 0).det =
      arrangementSign κ l r σ := by
  have hz : ∀ i j : Fin 4, i ≠ j → ![κ, l, r, σ] i = ![κ, l, r, σ] j →
      (Matrix.of fun a c : Fin 4 => if ![κ, l, r, σ] a = c then (1 : ℤ) else 0).det = 0 :=
    fun i j hij e =>
      Matrix.det_zero_of_row_eq hij (funext fun c => by simp only [Matrix.of_apply, e])
  by_cases h₁ : κ = l
  · rw [hz 0 1 (by decide) h₁]; simp [arrangementSign, h₁]
  by_cases h₂ : κ = r
  · rw [hz 0 2 (by decide) h₂]; simp [arrangementSign, h₂]
  by_cases h₃ : κ = σ
  · rw [hz 0 3 (by decide) h₃]; simp [arrangementSign, h₃]
  by_cases h₄ : l = r
  · rw [hz 1 2 (by decide) h₄]; simp [arrangementSign, h₄]
  by_cases h₅ : l = σ
  · rw [hz 1 3 (by decide) h₅]; simp [arrangementSign, h₅]
  by_cases h₆ : r = σ
  · rw [hz 2 3 (by decide) h₆]; simp [arrangementSign, h₆]
  have hd : [κ, l, r, σ].Nodup := by simp [*]
  clear hz h₁ h₂ h₃ h₄ h₅ h₆
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three]
  revert κ l r σ
  decide +kernel

/-- The determinant in the star is the sign of the arrangement. -/
theorem det_arrangement (κ l r σ : Fin 4) :
    (Matrix.of fun a c : Fin 4 => if ![κ, l, r, σ] a = c then (1 : ℝ) else 0).det =
      (arrangementSign κ l r σ : ℝ) := by
  rw [← det_arrangement_int, Int.cast_det]
  congr 1
  ext a c
  simp only [Matrix.map_apply, Matrix.of_apply]
  split <;> simp

/-- The point in the middle of the round cylinder, over the origin of space. -/
abbrev midPoint : Coord 4 := joinTime (1 / 2) 0

/-- The chart at the middle. -/
abbrev midIndex : (cylinderAtlas ∅ signGroup_empty_eq (by simp)).Index := (true, none)

/-- The metric of the round cylinder. -/
abbrev roundCylinder : BifoldMetric (cylinderAtlas ∅ signGroup_empty_eq (by simp)) :=
  cylinderMetric ∅ signGroup_empty_eq (by simp)

/-- The form `c J dx₀ ∧ dx₁ + e J dx₂ ∧ dx₃`. -/
def planeForm (c e : ℝ) : FrameTwoForm (cylinderAtlas ∅ signGroup_empty_eq (by simp)) :=
  fun _ _ μ ν => ((if μ = 0 ∧ ν = 1 then c else 0) - (if μ = 1 ∧ ν = 0 then c else 0) +
    (if μ = 2 ∧ ν = 3 then e else 0) - (if μ = 3 ∧ ν = 2 then e else 0)) • generator

/-- The Gram matrix at the middle: time of length one, space scaled by two. -/
theorem gram_mid : roundCylinder.gram midIndex midPoint = Matrix.diagonal ![1, 4, 4, 4] := by
  change blockOne (roundGram (spaceProj (joinTime (1 / 2) 0))) = _
  rw [show spaceProj (joinTime (1 / 2) 0) = 0 from coord_ext fun _ => rfl]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockOne, roundGram, Matrix.diagonal, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
      Fin.succ_inj]
  all_goals (rename_i k l; fin_cases k <;> simp)

/-- The lengths squared of the space directions at the middle. -/
theorem mid_entries : (![1, 4, 4, 4] : Fin 4 → ℝ) 2 = 4 ∧ (![1, 4, 4, 4] : Fin 4 → ℝ) 3 = 4 :=
  ⟨rfl, rfl⟩

/-- The coordinates that a plane form tells apart. -/
theorem fin_four_ne : (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 1 ∧
    (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3 ∧
      (3 : Fin 4) ≠ 2 := by
  decide

end CylinderModel

end InstantonWeb

end
