/-
The half-infinite collar of a torus and constant diagonal connections of the plane.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.Instances.Icc
import Canon.Gauge.Connection
import Canon.Knot.Tube
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Models for collar coordinates at a boundary torus

* `Gauge.CollarModel.torusCollar`: the coordinates `((e^{2πix}, e^{2πiy}), r)` of `T² × [0, ∞)`.
* `Gauge.CollarModel.cubeCollar`, `Gauge.CollarModel.stretchCollar`: variants that are degenerate
  at the boundary, and periodic on the boundary only.
* `Gauge.CollarModel.torusIncl T`: the map that flattens `T² × [0, ∞)` onto the boundary torus of
  a tube, with the two circles on the meridian and the parallel.
* `Gauge.CollarModel.hasMFDerivAt_collarVal`: the differential of `(x, y, r) ↦ ((x, y), r)`.
* `Gauge.CollarModel.planeConnection a b`: the connection `2πi (a dx + b dy) diag (1, -1)`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set

noncomputable section

namespace Gauge.CollarModel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- The point of the half-line at distance `r`. -/
def halfPoint (r : Icc (0 : ℝ) 1) : EuclideanHalfSpace 1 :=
  (𝓡∂ 1).symm (EuclideanSpace.single (0 : Fin 1) (r : ℝ))

theorem halfPoint_val (r : Icc (0 : ℝ) 1) :
    (𝓡∂ 1) (halfPoint r) = EuclideanSpace.single (0 : Fin 1) (r : ℝ) :=
  (𝓡∂ 1).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; simpa using r.2.1)

/-- `r ↦ r • e₀`. -/
def ray : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) 1)

theorem ray_apply (r : ℝ) : ray r = EuclideanSpace.single (0 : Fin 1) r := by
  ext i
  fin_cases i
  simp [ray]

theorem contMDiff_halfPoint : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ halfPoint := by
  refine ((𝓡∂ 1).contMDiffOn_symm).comp_contMDiff ?_ fun r => ?_
  · refine (ray.contMDiff.comp contMDiff_subtypeVal_Icc).congr fun r => ?_
    simp [ray_apply]
  · rw [range_modelWithCornersEuclideanHalfSpace]
    simpa using r.2.1

/-- A linear map of the line that is non-zero somewhere is injective. -/
theorem injective_of_apply_ne_zero {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : EuclideanSpace ℝ (Fin 1) →L[ℝ] F) {v : EuclideanSpace ℝ (Fin 1)} (hv : f v ≠ 0) :
    Function.Injective f := by
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 (finrank_euclideanSpace_fin) x
  rw [map_smul, smul_eq_zero] at hx
  rcases hx with hc | h
  · rw [hc, zero_smul]
  · exact absurd h hv

theorem injective_mfderiv_halfPoint (r : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) halfPoint r) := by
  have hI : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 1) (halfPoint r) :=
    ((𝓡∂ 1).contMDiff (n := 1)).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) halfPoint r :=
    contMDiff_halfPoint.mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have he : ((𝓡∂ 1) : EuclideanHalfSpace 1 → _) ∘ halfPoint = ray ∘ Subtype.val := by
    funext x
    rw [Function.comp_apply, halfPoint_val, Function.comp_apply, ray_apply]
  have hr : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ray (r : ℝ) :=
    ray.differentiableAt.mdifferentiableAt
  have hd : Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r) :=
    injective_of_apply_ne_zero _ (v := (1 : TangentSpace (𝓡∂ 1) r))
      ((mfderiv_subtypeVal_Icc_one r).symm ▸ (one_ne_zero : (1 : ℝ) ≠ 0))
  have hray : Function.Injective ray := fun a b h => by
    simpa [ray_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
  have hc : Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      ((ray : ℝ → EuclideanSpace ℝ (Fin 1)) ∘ Subtype.val) r) := by
    rw [mfderiv_comp r hr hv, mfderiv_eq_fderiv, ray.fderiv]
    exact hray.comp hd
  rw [← he, mfderiv_comp r hI hh] at hc
  exact Function.Injective.of_comp hc

/-- `x ↦ e^{2πix}`. -/
def turn (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)

theorem contMDiff_turn : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ turn :=
  contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff)

theorem coe_turn (x : ℝ) : (turn x : ℂ) = Complex.exp (2 * Real.pi * x * Complex.I) := by
  simp [turn, Circle.coe_exp]

theorem turn_eq_iff (x y : ℝ) : turn x = turn y ↔ ∃ k : ℤ, x - y = k := by
  rw [turn, turn, Circle.exp_eq_exp]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [← h]; ring⟩
  have hp : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  exact mul_left_cancel₀ hp (by linear_combination h)

theorem injective_mfderiv_turn (x : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) turn x) := by
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * x) :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hl : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h : turn = Circle.exp ∘ fun y : ℝ => 2 * Real.pi * y := rfl
  rw [h, mfderiv_comp x he hl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hl.hasFDerivAt.fderiv]
  intro (a : ℝ) (b : ℝ) hab
  set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * x)
  have hD : D ≠ 0 := Manifold.mfderiv_circleExp_ne_zero _
  replace hab : D (a * (2 * Real.pi)) = D (b * (2 * Real.pi)) := hab
  by_contra hne
  refine hD (ContinuousLinearMap.ext_ring ?_)
  have h1 : ((a - b) * (2 * Real.pi)) • D (1 : ℝ) = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, sub_mul, map_sub]
    exact sub_eq_zero.2 hab
  exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero (sub_ne_zero.2 hne) Real.two_pi_pos.ne')

/-- The model with corners of `T² × [0, ∞)`. -/
abbrev torusModel := ((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)

/-- The coordinates `(x, y, r) ↦ ((e^{2πix}, e^{2πiy}), r)`. -/
def torusCollar (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) : (Circle × Circle) × EuclideanHalfSpace 1 :=
  ((turn p.1.1, turn p.1.2), halfPoint p.2)

theorem contMDiff_torusCollar :
    ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel ∞ torusCollar :=
  (((contMDiff_turn.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff).comp contMDiff_fst).prodMk
    ((contMDiff_turn.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff).comp contMDiff_fst)).prodMk
    (contMDiff_halfPoint.comp contMDiff_snd)

theorem injective_mfderiv_torusCollar (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel torusCollar p) := by
  have h0 : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : (ℝ × ℝ) × Icc (0 : ℝ) 1 → ℝ × ℝ) p
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))) := hasMFDerivAt_fst p
  have h2 := ((contMDiff_halfPoint p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_snd p : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : (ℝ × ℝ) × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p _)
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) p.1
      (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    hasFDerivAt_fst.hasMFDerivAt
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) p.1
      (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hasFDerivAt_snd.hasMFDerivAt
  have hx := ((contMDiff_turn p.1.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hf.comp p h0)
  have hy := ((contMDiff_turn p.1.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hs.comp p h0)
  have h := (hx.prodMk hy).prodMk h2
  rw [show mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel torusCollar p = _ from h.mfderiv]
  rintro ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩ hab
  obtain ⟨h12, h3⟩ := Prod.ext_iff.1 hab
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h12
  rw [show a₁ = b₁ from injective_mfderiv_turn _ h1, show a₂ = b₂ from injective_mfderiv_turn _ h2,
    show a₃ = b₃ from injective_mfderiv_halfPoint _ h3]

theorem halfPoint_eq_iff (r s : Icc (0 : ℝ) 1) : halfPoint r = halfPoint s ↔ r = s := by
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ rfl⟩
  have := congrArg (fun z : EuclideanHalfSpace 1 => ((𝓡∂ 1) z) 0) h
  simpa [halfPoint_val] using this

theorem boundary_halfLine :
    (𝓡∂ 1).boundary (EuclideanHalfSpace 1) = halfPoint '' {r | (r : ℝ) = 0} := by
  ext z
  show (𝓡∂ 1).IsBoundaryPoint z ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  constructor
  · intro (h : 0 = ((𝓡∂ 1) z) 0)
    refine ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, rfl, (𝓡∂ 1).injective ?_⟩
    rw [halfPoint_val]
    ext i
    fin_cases i
    exact h
  · rintro ⟨r, hr, rfl⟩
    show 0 = ((𝓡∂ 1) (halfPoint r)) 0
    simpa [halfPoint_val] using hr.symm

theorem boundary_torusCollar :
    torusModel.boundary ((Circle × Circle) × EuclideanHalfSpace 1) =
      torusCollar '' {p | (p.2 : ℝ) = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_halfLine]
  ext ⟨⟨a, b⟩, z⟩
  constructor
  · rintro ⟨-, r, hr, rfl⟩
    refine ⟨((Complex.arg a / (2 * Real.pi), Complex.arg b / (2 * Real.pi)), r), hr, ?_⟩
    simp [torusCollar, turn, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · rintro ⟨p, hp, h⟩
    exact ⟨mem_univ _, p.2, hp, congrArg Prod.snd h⟩

/-- The map of `T² × [0, ∞)` to the ambient manifold of a tube that puts the first circle on a
meridian and the second, backwards, on the parallel. It forgets the coordinate of `[0, ∞)`: the
collar is flattened onto the boundary torus, so this is no inclusion of the collar
(`not_injective_torusIncl`). -/
def torusIncl (T : Knot.Tube K) (z : (Circle × Circle) × EuclideanHalfSpace 1) : Y :=
  T 0 (-Complex.arg (z.1.2 : ℂ), (z.1.1 : ℂ))

/-- The flattened collar is not embedded: the coordinate of `[0, ∞)` is lost. -/
theorem not_injective_torusIncl (T : Knot.Tube K) : ¬ Function.Injective (torusIncl T) := fun h =>
  zero_ne_one (congrArg Subtype.val ((halfPoint_eq_iff 0 1).1
    (congrArg Prod.snd (@h ((1, 1), halfPoint 0) ((1, 1), halfPoint 1) rfl))))

theorem tube_add_int (T : Knot.Tube K) (t : ℝ) (w : ℂ) (k : ℤ) :
    T 0 (t + k * (2 * Real.pi), w) = T 0 (t, w) := by
  have h : Function.Periodic (fun s => T 0 (s, w)) (2 * Real.pi) := fun s => T.periodic 0 s w
  exact h.int_mul k t

/-- The derivative of a pair of maps to the line, as a map to the plane. -/
theorem hasMFDerivAt_prodMk_space {p : (ℝ × ℝ) × Icc (0 : ℝ) 1}
    {f g : (ℝ × ℝ) × Icc (0 : ℝ) 1 → ℝ} {f' g' : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ}
    (hf : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) f p f')
    (hg : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) g p g') :
    HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (fun q => (f q, g q)) p
      (f'.prod g') :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

/-- `r ↦ r ^ 3` of the unit interval. -/
def cubeInterval (r : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(r : ℝ) ^ 3, pow_nonneg r.2.1 3, pow_le_one₀ r.2.1 r.2.2⟩

theorem contMDiff_cubeInterval : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ cubeInterval :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨(continuous_subtype_val.pow 3).subtype_mk _,
      (contDiff_id.pow 3).contMDiff.comp contMDiff_subtypeVal_Icc⟩

theorem cubeInterval_eq_iff (r s : Icc (0 : ℝ) 1) : cubeInterval r = cubeInterval s ↔ r = s :=
  ⟨fun h => Subtype.ext ((pow_left_inj₀ r.2.1 s.2.1 three_ne_zero).1 (congrArg Subtype.val h)),
    fun h => h ▸ rfl⟩

theorem mfderiv_cubeInterval_zero :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) cubeInterval ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
  set r₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hv : ∀ r : Icc (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) r := fun r =>
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hi : Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (cubeInterval r₀)) :=
    injective_of_apply_ne_zero _ (v := (1 : TangentSpace (𝓡∂ 1) (cubeInterval r₀)))
      ((mfderiv_subtypeVal_Icc_one (cubeInterval r₀)).symm ▸ (one_ne_zero : (1 : ℝ) ≠ 0))
  have hd : HasDerivAt (fun x : ℝ => x ^ 3) 0 (r₀ : ℝ) := by
    simpa [r₀] using hasDerivAt_pow 3 (r₀ : ℝ)
  have h1 := mfderiv_comp r₀ (hv (cubeInterval r₀))
    (contMDiff_cubeInterval.mdifferentiableAt (by simp))
  rw [show (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ cubeInterval = (fun x : ℝ => x ^ 3) ∘ Subtype.val
    from rfl, mfderiv_comp r₀ hd.differentiableAt.mdifferentiableAt (hv r₀)] at h1
  ext v : 1
  refine hi ?_
  refine (congrFun (congrArg DFunLike.coe h1) v).symm.trans ?_
  simp [hd.hasFDerivAt.fderiv, mfderiv_eq_fderiv]
  rfl

/-- The coordinates with `r` replaced by `r ^ 3`, which are degenerate at the boundary. -/
def cubeCollar (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) : (Circle × Circle) × EuclideanHalfSpace 1 :=
  torusCollar (p.1, cubeInterval p.2)

theorem contMDiff_cubeCollar :
    ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel ∞ cubeCollar :=
  contMDiff_torusCollar.comp (contMDiff_fst.prodMk (contMDiff_cubeInterval.comp contMDiff_snd))

theorem not_injective_mfderiv_cubeCollar : ¬ Function.Injective
    (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel cubeCollar
      ((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩)) := by
  intro h
  set r₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set p₀ : (ℝ × ℝ) × Icc (0 : ℝ) 1 := ((0, 0), r₀)
  have h0 : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : (ℝ × ℝ) × Icc (0 : ℝ) 1 → ℝ × ℝ) p₀
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))) := hasMFDerivAt_fst p₀
  have h1 := (contMDiff_cubeInterval.mdifferentiableAt (by simp)).hasMFDerivAt.comp p₀
    (hasMFDerivAt_snd p₀ : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : (ℝ × ℝ) × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p₀ _)
  have h2 := (contMDiff_torusCollar.mdifferentiableAt (x := ((0, 0), cubeInterval r₀))
    (by simp)).hasMFDerivAt.comp p₀ (h0.prodMk h1)
  rw [show mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel cubeCollar p₀ = _ from h2.mfderiv] at h
  set D : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel torusCollar ((0, 0), cubeInterval r₀)
  set C : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ 1) (𝓡∂ 1) cubeInterval r₀
  have hC : C = 0 := mfderiv_cubeInterval_zero
  have e : D ((0, 0), C (EuclideanSpace.single 0 1)) = D ((0, 0), C 0) := by simp [hC]
  have h3 : ((0, EuclideanSpace.single 0 1) : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) = ((0, 0), 0) :=
    h e
  have h4 := congrArg (fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) => z.2 0) h3
  simp at h4

/-- The coordinates with `x` stretched by `1 + r / 2`, which are periodic on the boundary only. -/
def stretchCollar (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) : (Circle × Circle) × EuclideanHalfSpace 1 :=
  ((turn (p.1.1 * (1 + (p.2 : ℝ) / 2)), turn p.1.2), halfPoint p.2)

theorem contMDiff_stretchCollar :
    ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel ∞ stretchCollar :=
  ((contMDiff_turn.comp ((contDiff_fst.mul (contDiff_const.add
    (contDiff_snd.div_const 2)) : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * (1 + q.2 / 2)).contMDiff.comp
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)))).prodMk
    ((contMDiff_turn.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff).comp contMDiff_fst)).prodMk
    (contMDiff_halfPoint.comp contMDiff_snd)

theorem injective_mfderiv_stretchCollar (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel stretchCollar p) := by
  have h0 : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : (ℝ × ℝ) × Icc (0 : ℝ) 1 → ℝ × ℝ) p
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))) := hasMFDerivAt_fst p
  have hs : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : (ℝ × ℝ) × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))) := hasMFDerivAt_snd p
  have hfst : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) p.1
      (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    hasFDerivAt_fst.hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) p.1
      (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hasFDerivAt_snd.hasMFDerivAt
  have hu : HasFDerivAt (fun q : ℝ × ℝ => q.1 * (1 + q.2 / 2))
      ((1 + (p.2 : ℝ) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1.1 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p.1.1, (p.2 : ℝ)) := by
    refine (hasFDerivAt_fst.mul ((hasFDerivAt_const (1 : ℝ) _).add
      (hasFDerivAt_snd.mul_const (2 : ℝ)⁻¹))).congr_fderiv ?_
    ext <;> simp [div_eq_mul_inv]
  have hv := ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt (x := p.2)
    one_ne_zero).hasMFDerivAt.comp p hs
  have hx := ((contMDiff_turn (p.1.1 * (1 + (p.2 : ℝ) / 2))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p (hu.hasMFDerivAt.comp p (hasMFDerivAt_prodMk_space (hfst.comp p h0) hv))
  have hy := ((contMDiff_turn p.1.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hsnd.comp p h0)
  have h2 := ((contMDiff_halfPoint p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hs
  have h := (hx.prodMk hy).prodMk h2
  rw [show mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) torusModel stretchCollar p = _ from h.mfderiv]
  rintro ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩ hab
  obtain ⟨h12, h3⟩ := Prod.ext_iff.1 hab
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h12
  obtain rfl : a₂ = b₂ := injective_mfderiv_turn _ h2
  obtain rfl : a₃ = b₃ := injective_mfderiv_halfPoint _ h3
  have h4 : (1 + (p.2 : ℝ) / 2) * a₁ + p.1.1 / 2 * _ = (1 + (p.2 : ℝ) / 2) * b₁ + _ :=
    injective_mfderiv_turn _ h1
  rw [mul_left_cancel₀ (by linarith [p.2.2.1]) (add_right_cancel h4)]

theorem boundary_stretchCollar :
    torusModel.boundary ((Circle × Circle) × EuclideanHalfSpace 1) =
      stretchCollar '' {p | (p.2 : ℝ) = 0} := by
  rw [boundary_torusCollar]
  refine image_congr fun p hp => ?_
  simp [torusCollar, stretchCollar, show ((p.2 : ℝ)) = 0 from hp]

theorem boundary_cubeCollar :
    torusModel.boundary ((Circle × Circle) × EuclideanHalfSpace 1) =
      cubeCollar '' {p | (p.2 : ℝ) = 0} := by
  rw [boundary_torusCollar]
  refine image_congr fun p hp => ?_
  have : cubeInterval p.2 = p.2 := Subtype.ext (by simp [cubeInterval, show ((p.2 : ℝ)) = 0 from hp])
  simp [cubeCollar, this]

/-- `diag (1, -1)`. -/
def hMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]

/-- The linear one-form `2πi (a dx + b dy) H` of the plane. -/
def planeForm (a b : ℂ) : ℝ × ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 * Real.pi * Complex.I * a) • hMatrix) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((2 * Real.pi * Complex.I * b) • hMatrix)

/-- The constant connection `2πi (a dx + b dy) H` of the plane, for `SL(2, ℂ)`. -/
def planeConnection (a b : ℂ) :
    Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) where
  toFun _ := ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) (Matrix (Fin 2) (Fin 2) ℂ)
    (0 : Fin 1) (planeForm a b)
  smooth' := (Manifold.isSmoothForm_self_iff _).2 contDiff_const
  mem_lieAlgebra' x v := by
    rw [mem_lieAlgebra_mker_det_fin_two_iff]
    change (((v 0 : ℝ × ℝ).1) • ((2 * Real.pi * Complex.I * a) • hMatrix) +
      ((v 0 : ℝ × ℝ).2) • ((2 * Real.pi * Complex.I * b) • hMatrix)).trace = 0
    simp [hMatrix]

theorem planeConnection_apply (a b : ℂ) (x : ℝ × ℝ) (w : ℝ × ℝ) :
    planeConnection a b x ![w] =
      (2 * Real.pi * Complex.I * (a * w.1 + b * w.2)) • Matrix.diagonal ![(1 : ℂ), -1] := by
  change planeForm a b w = _
  change w.1 • ((2 * Real.pi * Complex.I * a) • hMatrix) +
    w.2 • ((2 * Real.pi * Complex.I * b) • hMatrix) = _
  simp only [hMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The embedding of the collar coordinates into `(ℝ × ℝ) × ℝ` has the evident differential on
vectors tangent to the slices, and does not kill the collar direction. -/
theorem hasMFDerivAt_collarVal (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    ∃ φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, (∃ e, φ e = 1) ∧
      HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
        (fun q : (ℝ × ℝ) × Icc (0 : ℝ) 1 => (q.1, (q.2 : ℝ))) p
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))).prod
          (φ.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1))))) := by
  refine ⟨mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2,
    ⟨_, mfderiv_subtypeVal_Icc_one p.2⟩, ?_⟩
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have := (hasMFDerivAt_fst p (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 1)).prodMk
    (hv.hasMFDerivAt.comp p (hasMFDerivAt_snd p))
  rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  exact this

end Gauge.CollarModel
