/-
Fields on the three-tori of the basic excision: normal to the tori and carried by the cut.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample
import Canon.Lemmas.TopologicalTheories.Excision.TorusFields

/-!
# Vertical fields on the excision of two three-tori into one

The field up the third angle with the speed of the collars is the positive normal of the two tori
of the pair.  The cut halves the third angle, so it carries this field to the one with half that
speed at twice the angle, which is the positive normal of the two new tori.  Turned over on one of
the two three-tori, the field is not.

## Main definitions

* `GaugeAnalysis.ExcisionDataExample.pairUp`, `torusUp`: the two fields.
* `GaugeAnalysis.ExcisionDataExample.pairDownOn`: the field turned over on one copy.

## Main results

* `GaugeAnalysis.ExcisionDataExample.isPositiveNormal_of_straight`: a criterion.
* `GaugeAnalysis.ExcisionDataExample.isPositiveNormal_pairUp`, `isPositiveNormal_torusUp`,
  `not_isPositiveNormal_pairDownOn`, `isCarriedField_pairUp`.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionDataExample

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision
open FarTopology.Excision.TorusModel FarTopology.Excision.TorusFields

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- The derivative of a change of the third coordinate. -/
theorem hasFDerivAt_heightMap {g : ℝ → ℝ} {q : Coord 3} {c : ℝ} (hg : HasDerivAt g c (q 2)) :
    HasFDerivAt (heightMap g) (ContinuousLinearMap.id ℝ (Coord 3) +
      (c - 1) • (EuclideanSpace.proj (2 : Fin 3) : Coord 3 →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) q := by
  have e : heightMap g =
      fun z => z + (g (z 2) - z 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext z
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [heightMap]
  have hp : HasFDerivAt (fun z : Coord 3 => z 2)
      (EuclideanSpace.proj (2 : Fin 3) : Coord 3 →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj (2 : Fin 3) : Coord 3 →L[ℝ] ℝ).hasFDerivAt
  have h := (hasFDerivAt_id (𝕜 := ℝ) q).add
    (((hg.comp_hasFDerivAt q hp).sub hp).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => coord_ext fun k => ?_)
  simp
  ring_nf

/-- The differential of a map after the covering depends on the point of the torus only. -/
theorem mfderiv_comp_cover {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : Torus → M}
    (hι : ContMDiff (𝓡 3) (𝓡 3) ∞ ι) (x v : Coord 3) :
    mfderiv (𝓡 3) (𝓡 3) (ι ∘ cover) x v =
      mfderiv (𝓡 3) (𝓡 3) ι (cover x) ((2 * Real.pi)⁻¹ • v : Coord 3) := by
  rw [mfderiv_comp x ((hι _).mdifferentiableAt (by simp))
    ((contMDiff_cover x).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) ι (cover x)) (mfderiv_cover x v)

/-- The third component of the differential of the angles and the height is the coordinate. -/
theorem snd_mfderiv_torusCoord (q v : Coord 3) :
    (mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q v).2 = v 2 := by
  have h := (hasMFDerivAt_snd (I := (𝓡 1).prod (𝓡 1)) (I' := 𝓘(ℝ, ℝ)) (torusCoord q)).comp q
    (((isLocalDiffeomorph_torusCoord q).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt)
  have h' := (EuclideanSpace.proj (2 : Fin 3) : Coord 3 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt (x := q)
  exact DFunLike.congr_fun (hasMFDerivAt_unique h h') v

/-- The height direction of the third coordinate is the height of the torus times the line. -/
theorem mfderiv_torusCoord_up (q : Coord 3) :
    mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = ((0, 0), (1 : ℝ)) := by
  have hk : ∀ k : Fin 3, HasMFDerivAt (𝓡 3) (𝓡 1) (fun z : Coord 3 => Circle.exp (z k)) q
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (q k)).comp (EuclideanSpace.proj k)) := fun k =>
    ((contMDiff_circleExp (q k)).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt.comp q
      (EuclideanSpace.proj k : Coord 3 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
  have h := ((hk 0).prodMk (hk 1)).prodMk
    (EuclideanSpace.proj (2 : Fin 3) : Coord 3 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt (x := q)
  refine (DFunLike.congr_fun h.mfderiv _).trans ?_
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (q 0) ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0) = 0
    rw [show (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Coord 3) 0 = 0 by simp]
    exact map_zero _
  · show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (q 1) ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1) = 0
    rw [show (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Coord 3) 1 = 0 by simp]
    exact map_zero _
  · show (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1
    simp

/-- A collar that is the covering after a change of the third coordinate runs up that coordinate,
and a vector along its tori has no third component. -/
theorem collar_directions {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : Torus → M}
    (hι : ContMDiff (𝓡 3) (𝓡 3) ∞ ι) {c : TorusLine → M} {a d : ℝ}
    (hc : c ∘ torusCoord = (ι ∘ cover) ∘ heightMap (heightAngle a d))
    (hcs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) {q x : Coord 3}
    (hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ι ∘ cover) x))
    (e : cover x = cover (heightMap (heightAngle a d) q)) :
    mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) c (torusCoord q) ((0, 0), (1 : ℝ)) =
        mfderiv (𝓡 3) (𝓡 3) (ι ∘ cover) x
          ((a / (1 + q 2 ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
      ∀ (v : Coord 3) (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        mfderiv (𝓡 3) (𝓡 3) (ι ∘ cover) x v =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) c (torusCoord q) (w, (0 : ℝ)) →
        v 2 = 0 := by
  have hd := hasFDerivAt_heightMap (hasDerivAt_heightAngle a d (q 2))
  have hr := ((((hι.comp contMDiff_cover) (heightMap (heightAngle a d) q)).mdifferentiableAt
    (by simp)).hasMFDerivAt).comp q hd.hasMFDerivAt
  have hl := ((hcs (torusCoord q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    ((isLocalDiffeomorph_torusCoord q).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← hc] at hr
  have key : ∀ u : Coord 3,
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) c (torusCoord q)
        (mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q u) =
      mfderiv (𝓡 3) (𝓡 3) (ι ∘ cover) x
        (u + ((a * (1 / (1 + q 2 ^ 2)) - 1) * u 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    intro u
    refine (DFunLike.congr_fun (hasMFDerivAt_unique hl hr) u).trans ?_
    show mfderiv (𝓡 3) (𝓡 3) (ι ∘ cover) (heightMap (heightAngle a d) q)
      (u + (a * (1 / (1 + q 2 ^ 2)) - 1) •
        (u 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : Coord 3) = _
    rw [mfderiv_comp_cover hι, ← e, ← mfderiv_comp_cover hι, smul_smul]
    rfl
  constructor
  · rw [← mfderiv_torusCoord_up q]
    refine (key _).trans (congrArg _ (show
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + ((a * (1 / (1 + q 2 ^ 2)) - 1) *
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Coord 3) 2) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Coord 3) =
        (a / (1 + q 2 ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from ?_))
    simp [sub_smul, div_eq_mul_inv]
  · intro v w hv
    obtain ⟨u, hu⟩ : ∃ u : Coord 3,
        mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q u = (w, (0 : ℝ)) :=
      ((isLocalDiffeomorph_torusCoord q).bijective_mfderiv (by simp)).2 (w, (0 : ℝ))
    have hu2 : u 2 = 0 := by rw [← snd_mfderiv_torusCoord q u, hu]
    rw [← hu, key, hu2, mul_zero, zero_smul] at hv
    rw [show v = u + 0 from hinj hv, add_zero]
    exact hu2

/-- A unit field that is the derivative in the height of the collars on their tori, and orthogonal
to these, is the positive normal. -/
theorem isPositiveNormal_of_straight {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M} {A : BifoldAtlas 3 (𝓡 3) M K}
    {g : BifoldMetric A} {c : Fin 2 → TorusLine → M} {ξ : OrbifoldField g}
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ k θ, A.chart i x = c k (θ, 0) →
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x (ξ.toFun i x) =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (c k) (θ, 0) ((0, 0), (1 : ℝ)) ∧
        ∀ (v : Coord 3) (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
          mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x v =
            mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (c k) (θ, 0) (w, (0 : ℝ)) →
          ∑ μ, ξ.flat i x μ * v μ = 0) :
    TorusExcision.IsAdapted.IsPositiveNormal c ξ := by
  intro i x hx k θ e v w t hv
  obtain ⟨h1, h2⟩ := h i x hx k θ e
  have h3 := h2 (v - t • ξ.toFun i x) w (by
    have h4 : ((w, (0 : ℝ)) : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) =
        (w, t) - t • (((0, 0), (1 : ℝ)) :
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) :=
      Prod.ext (show w = w - t • 0 by rw [smul_zero, sub_zero]) (by simp)
    refine ((map_sub _ _ _).trans ?_).trans (congrArg _ h4.symm)
    refine (congrArg₂ (· - ·) hv ((map_smul _ _ _).trans (congrArg (t • ·) h1))).trans ?_
    exact (((map_sub _ _ _).trans (congrArg₂ (· - ·) rfl (map_smul _ _ _))).symm))
  have h4 : ∑ μ, ξ.flat i x μ * ξ.toFun i x μ = 1 := by
    rw [← ξ.unit i x hx]
    simp only [OrbifoldField.flat, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have h5 : ∑ μ, ξ.flat i x μ * v μ = t := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm _ t, ← Finset.mul_sum, h4, mul_one, sub_eq_zero] at h3
    exact h3
  rw [h5]

/-- Every point of the torus times the line has angles. -/
theorem exists_torusCoord (p : TorusLine) : ∃ q : Coord 3, q 2 = p.2 ∧ torusCoord q = p :=
  ⟨pt (Complex.arg (p.1.1 : ℂ)) (Complex.arg (p.1.2 : ℂ)) p.2, rfl,
    Prod.ext (Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)) rfl⟩

/-- A collar of the pair in coordinates. -/
theorem collar_comp_torusCoord (k : Fin 2) :
    collar k ∘ torusCoord = (copy k ∘ cover) ∘ heightMap (heightAngle 2 0) :=
  funext fun q => by
    show copy k (TorusModel.mk _ _ _) = copy k (cover _)
    rw [cover_eq]
    simp [heightMap, torusCoord]

/-- A collar of the one torus in coordinates. -/
theorem collar'_comp_torusCoord (k : Fin 2) :
    collar' k ∘ torusCoord =
      (id ∘ cover) ∘ heightMap (heightAngle 1 (if k = 0 then 0 else Real.pi)) :=
  funext fun q => by
    show TorusModel.mk _ _ _ = cover _
    rw [cover_eq]
    simp [heightMap, torusCoord]

/-- Below height one the cosine of twice the arc tangent is positive. -/
theorem cos_two_arctan_pos {h : ℝ} (hh : |h| < 1) :
    Real.cos (2 * Real.arctan h) = 2 / (1 + h ^ 2) - 1 ∧ 0 < Real.cos (2 * Real.arctan h) := by
  have e : Real.cos (2 * Real.arctan h) = 2 / (1 + h ^ 2) - 1 := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    ring
  refine ⟨e, ?_⟩
  rw [e, sub_pos, lt_div_iff₀ (by positivity)]
  linarith [(sq_lt_one_iff_abs_lt_one h).2 hh]

/-- Half the speed of the collars at twice the angle. -/
def halfSpeed : Profile where
  toFun t := collarSpeed.toFun (2 * t) / 2
  contDiff := (collarSpeed.contDiff.comp (contDiff_const.mul contDiff_id)).div_const 2
  pos t := div_pos (collarSpeed.pos _) two_pos
  periodic t := by
    show collarSpeed.toFun (2 * (t + 2 * Real.pi)) / 2 = collarSpeed.toFun (2 * t) / 2
    rw [mul_add, show 2 * (2 * Real.pi) = ((2 : ℤ) : ℝ) * (2 * Real.pi) by norm_num,
      collarSpeed.periodic.int_mul]

/-- The field up the pair with the speed of its collars. -/
abbrev pairUp : OrbifoldField (heightMetric hasTurnLifts_pairAtlas collarSpeed) :=
  heightField hasTurnLifts_pairAtlas collarSpeed

/-- The field up the one torus with the speed of its collars. -/
abbrev torusUp : OrbifoldField (heightMetric hasTurnLifts_torusAtlas halfSpeed) :=
  heightField hasTurnLifts_torusAtlas halfSpeed

/-- The field up the pair, turned over on the copy `k`. -/
def pairDownOn (k : Fin 2) : OrbifoldField (heightMetric hasTurnLifts_pairAtlas collarSpeed) where
  toFun i x := (if i.1 = k then (-1 : ℝ) else 1) • pairUp.toFun i x
  contDiffOn_toFun i := (pairUp.contDiffOn_toFun i).const_smul _
  unit i x hx := by
    by_cases h : i.1 = k <;> simpa [h] using pairUp.unit i x hx
  fderiv_lift i j U ψ hl r hr := by
    rw [map_smul, pairUp.fderiv_lift i j U ψ hl r hr,
      (copy_injective_iff.1 (hl.2.2.2.2 r hr)).1]

/-- The field up the pair is the positive normal of its tori. -/
theorem isPositiveNormal_pairUp :
    TorusExcision.IsAdapted.IsPositiveNormal torusExample.collar pairUp := by
  refine isPositiveNormal_of_straight fun i x _ k θ e => ?_
  obtain ⟨q, hq, hθ⟩ := exists_torusCoord (θ, 0)
  rw [← hθ] at e ⊢
  have e' : copy i.1 (cover x) = copy k (cover (heightMap (heightAngle 2 0) q)) :=
    e.trans (congrFun (collar_comp_torusCoord k) q)
  obtain ⟨rfl, ec⟩ := copy_injective_iff.1 e'
  obtain ⟨h1, h2⟩ := collar_directions (contMDiff_copy i.1) (collar_comp_torusCoord i.1)
    (contMDiff_collar i.1) (bijective_mfderiv_copy_cover i.1 x).1 ec
  obtain ⟨m, hm⟩ := exists_turns ec.symm 2
  have hc : Real.cos (x 2) = Real.cos (2 * Real.arctan (q 2)) := by
    rw [hm, mul_comm (2 * Real.pi) (m : ℝ), Real.cos_add_int_mul_two_pi]
    simp [heightMap, heightAngle]
  obtain ⟨hv, hpos⟩ := cos_two_arctan_pos (h := q 2) (by simp [hq])
  refine ⟨?_, fun v w hvw => ?_⟩
  · show mfderiv (𝓡 3) (𝓡 3) (copy i.1 ∘ cover) x
      (collarSpeed.toFun (x 2) • EuclideanSpace.single 2 1) = _
    rw [collarSpeed_near (hc ▸ hpos.le), hc, hv, show (1 : ℝ) + (2 / (1 + q 2 ^ 2) - 1) =
      2 / (1 + q 2 ^ 2) by ring]
    exact h1.symm
  · simp [OrbifoldField.flat, heightMetric, heightField, Matrix.diagonal, h2 v w hvw]

/-- The field up the one torus is the positive normal of its tori. -/
theorem isPositiveNormal_torusUp :
    TorusExcision.IsAdapted.IsPositiveNormal torusExample.symm.collar torusUp := by
  refine isPositiveNormal_of_straight fun i x _ k θ e => ?_
  obtain ⟨q, hq, hθ⟩ := exists_torusCoord (θ, 0)
  rw [← hθ] at e ⊢
  set d : ℝ := if k = 0 then 0 else Real.pi with hd
  have e' : cover x = cover (heightMap (heightAngle 1 d) q) :=
    e.trans (congrFun (collar'_comp_torusCoord k) q)
  obtain ⟨h1, h2⟩ := collar_directions (ι := id) contMDiff_id (collar'_comp_torusCoord k)
    (contMDiff_collar' k) (bijective_mfderiv_cover x).1 e'
  obtain ⟨m, hm⟩ := exists_turns e'.symm 2
  obtain ⟨l, hl⟩ : ∃ l : ℤ, 2 * x 2 = 2 * Real.arctan (q 2) + l * (2 * Real.pi) := by
    by_cases hk : k = 0
    · exact ⟨2 * m, by rw [hm, hd, if_pos hk]; simp [heightMap, heightAngle]; ring⟩
    · exact ⟨2 * m + 1, by rw [hm, hd, if_neg hk]; simp [heightMap, heightAngle]; ring⟩
  have hc : Real.cos (2 * x 2) = Real.cos (2 * Real.arctan (q 2)) := by
    rw [hl, Real.cos_add_int_mul_two_pi]
  obtain ⟨hv, hpos⟩ := cos_two_arctan_pos (h := q 2) (by simp [hq])
  refine ⟨?_, fun v w hvw => ?_⟩
  · show mfderiv (𝓡 3) (𝓡 3) cover x
      ((collarSpeed.toFun (2 * x 2) / 2) • EuclideanSpace.single 2 1) = _
    rw [collarSpeed_near (hc ▸ hpos.le), hc, hv, show ((1 : ℝ) + (2 / (1 + q 2 ^ 2) - 1)) / 2 =
      1 / (1 + q 2 ^ 2) by ring]
    exact h1.symm
  · simp [OrbifoldField.flat, heightMetric, heightField, Matrix.diagonal, h2 v w hvw]

/-- Turned over on either copy, the field points down its torus. -/
theorem not_isPositiveNormal_pairDownOn (k : Fin 2) :
    ¬ TorusExcision.IsAdapted.IsPositiveNormal torusExample.collar (pairDownOn k) := by
  intro h
  have e : copy k (cover 0) = collar k (((1 : Circle), (1 : Circle)), 0) := by
    simp [collar, point, cover_eq, heightAngle]
  have ec : cover (0 : Coord 3) = cover (heightMap (heightAngle 2 0) 0) :=
    congrArg cover (coord_ext fun l => by fin_cases l <;> simp [heightMap, heightAngle])
  have h1 := (collar_directions (contMDiff_copy k) (collar_comp_torusCoord k)
    (contMDiff_collar k) (bijective_mfderiv_copy_cover k 0).1 ec).1
  rw [show torusCoord 0 = (((1 : Circle), (1 : Circle)), (0 : ℝ)) by simp [torusCoord]] at h1
  have h2 := h (k, 0) 0 (Metric.mem_ball_self one_pos) k _ e
    ((2 / (1 + (0 : Coord 3) 2 ^ 2)) • EuclideanSpace.single 2 1 : Coord 3) _ _ h1.symm
  simp [OrbifoldField.flat, pairDownOn, heightMetric, heightField, Matrix.diagonal,
    collarSpeed_near] at h2

/-- The cut halves the third angle and the velocities along it. -/
theorem cut_up (k : Fin 2) {x x' : Coord 3} (a : ℝ) (hT : copy k (cover x) ∉ torusExample.tori)
    (e : cover x' = cut (copy k (cover x))) :
    (∃ m : ℤ, 2 * x' 2 = x 2 + m * (2 * Real.pi)) ∧
      mfderiv (𝓡 3) (𝓡 3) cut (copy k (cover x))
          (mfderiv (𝓡 3) (𝓡 3) (copy k ∘ cover) x (a • EuclideanSpace.single 2 1)) =
        mfderiv (𝓡 3) (𝓡 3) cover x' ((a / 2) • EuclideanSpace.single 2 1) := by
  have hne : (angles (cover x)).2.2 ≠ 1 := fun h => hT ((mem_coreTori_collar_iff k _).2 h)
  have hu : Circle.exp (x 2) ≠ 1 := by simpa [cover_eq, angles_mk] using hne
  obtain ⟨ht0, ht1⟩ := turn_mem hu
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_turn (Circle.exp (x 2)))
  set d : ℝ := (if k = 0 then Real.pi else 0) + (m : ℝ) * Real.pi with hd
  have hloc : cut ∘ (copy k ∘ cover) =ᶠ[𝓝 x] cover ∘ heightMap fun t => t / 2 + d := by
    have hc : ContinuousAt (fun z : Coord 3 => z 2) x := by fun_prop
    filter_upwards [hc.eventually (Ioo_mem_nhds
      (show -(m : ℝ) * (2 * Real.pi) < x 2 by linarith)
      (show x 2 < 2 * Real.pi - m * (2 * Real.pi) by linarith))] with z hz
    show cut (copy k (cover z)) = cover _
    rw [cut_copy, cover_eq, cover_eq, angles_mk,
      show Circle.exp (z 2) = Circle.exp (z 2 + m * (2 * Real.pi)) from
        Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩,
      half_exp_pos k (by linarith [hz.1]) (by linarith [hz.2])]
    simp only [heightMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 2
    rw [hd]
    ring
  refine ⟨?_, ?_⟩
  · have e2 : Circle.exp (x' 2) = Circle.exp (x 2 / 2 + d) := by
      simpa [cover_eq, angles_mk, heightMap] using
        congrArg (fun y => (angles y).2.2) (e.trans hloc.eq_of_nhds)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 e2
    by_cases hk : k = 0
    · exact ⟨2 * l + 1 + m, by rw [hl, hd, if_pos hk]; push_cast; ring⟩
    · exact ⟨2 * l + m, by rw [hl, hd, if_neg hk]; push_cast; ring⟩
  · have hl := ((contMDiffAt_cut k hne).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((((contMDiff_copy k).comp contMDiff_cover) x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hr := ((contMDiff_cover _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (hasFDerivAt_heightMap (g := fun t => t / 2 + d) (q := x) (c := 1 / 2)
        (((hasDerivAt_id _).div_const 2).add_const d)).hasMFDerivAt
    refine (DFunLike.congr_fun (hl.mfderiv.symm.trans (hloc.mfderiv_eq.trans hr.mfderiv))
      (a • EuclideanSpace.single 2 1)).trans ?_
    refine (mfderiv_cover _ _).trans ((congrArg _ ?_).trans (mfderiv_cover _ _).symm)
    show (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      (1 / 2 - 1 : ℝ) • ((a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Coord 3) 2 •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : Coord 3) =
      (a / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    simp [smul_smul, ← add_smul]
    ring

/-- Cutting and regluing carries the field up the pair to the field up the one torus. -/
theorem isCarriedField_pairUp :
    TorusExcision.IsTransported.IsCarriedField torusExample.cut torusExample.tori pairUp torusUp := by
  intro i x _ j x' _ hT _ e
  obtain ⟨⟨m, hm⟩, hd⟩ := cut_up i.1 (collarSpeed.toFun (x 2)) hT e
  refine ⟨1, one_pos, hd.trans ?_⟩
  rw [one_smul]
  show _ = mfderiv (𝓡 3) (𝓡 3) cover x'
    ((collarSpeed.toFun (2 * x' 2) / 2) • EuclideanSpace.single 2 1)
  rw [hm, collarSpeed.periodic.int_mul m (x 2)]

end GaugeAnalysis.ExcisionDataExample

end
