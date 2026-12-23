import Canon.Lemmas.Links3.Hyperbolic.StraightSimplex
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Cone
import Canon.Published3.Hyperbolic.StraightSimplex

/-!
# Straight simplices in the upper half-space and in the hyperboloid

The proof of the proportionality of the Gromov norm and the volume straightens simplices in the
upper half-space model of hyperbolic 3-space. The official notions live in the hyperboloid model of
hyperbolic `n`-space. The isometry of the two models carries the ones to the others.

## Main definition

* `Published3.Links.StraightSimplices.toSheet`: the isometry from the upper half-space to the
  hyperboloid.

## Main results

In the namespace `Published3.Links.StraightSimplices`:

* `futureCone_eq`, `rayPoint_coe`: the future cone and the points on its rays.
* `toSheet_straightPoint`, `toSheet_comp_straightSimplex`: straight simplices.
* `toSheet_comp_straighten`: the straightening of a simplex.
* `toSheet_comp_cone`: geodesic cones.
* `isStraightConvex_iff`: convex sets.
-/

open Hyperbolic.UpperHalfSpace Manifold3.Straighten

noncomputable section

namespace Published3.Links.StraightSimplices

/-- The two forms of the Lorentz product have the same squares. -/
theorem lorentzForm_eq_lorentz (X : Fin 4 → ℝ) : Hyperboloid.lorentzForm 3 X = lorentz X X := by
  rw [Hyperbolic.lorentzForm_eq, lorentz_apply, Fin.sum_univ_three]
  change X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 - X 0 ^ 2 = _
  ring

/-- **The future cone** of the proof is the official one in dimension `3`. -/
theorem futureCone_eq : futureCone = Hyperbolic.futureCone 3 := by
  ext X
  exact and_congr_left' (by rw [lorentzForm_eq_lorentz])

/-- The vectors of the official future cone lie in the other one. -/
theorem coe_mem_futureCone (X : Hyperbolic.futureCone 3) : (X : Fin 4 → ℝ) ∈ futureCone := by
  rw [futureCone_eq]
  exact X.2

/-- The isometry from the upper half-space to the hyperboloid. -/
def toSheet : Hyperbolic.UpperHalfSpace ≃ₜ Hyperboloid.sheet 3 where
  toFun p := ⟨toHyperboloid p, by rw [lorentzForm_eq_lorentz, lorentz_toHyperboloid_self],
    toHyperboloid_zero_pos p⟩
  invFun x := rayPoint x
  left_inv := rayPoint_toHyperboloid
  right_inv x := by
    obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (by rw [← lorentzForm_eq_lorentz, x.2.1]) x.2.2
    exact Subtype.ext (by simp only [← hp, rayPoint_toHyperboloid])
  continuous_toFun := continuous_toHyperboloid.subtype_mk _
  continuous_invFun := continuousOn_rayPoint.comp_continuous continuous_subtype_val fun x =>
    coe_mem_futureCone ⟨x, Hyperbolic.sheet_subset_futureCone x.2⟩

/-- The isometry as a continuous map. -/
abbrev sheetMap : C(Hyperbolic.UpperHalfSpace, Hyperboloid.sheet 3) := toSheet

/-- **The point on a future ray** has the same coordinates in the two descriptions. -/
theorem rayPoint_coe (X : Hyperbolic.futureCone 3) :
    (Hyperbolic.rayPoint X).coe =
      !₂[(rayPoint X).z.re, (rayPoint X).z.im, (rayPoint X).t] := by
  rw [rayPoint_z (coe_mem_futureCone X), rayPoint_t (coe_mem_futureCone X),
    ← lorentzForm_eq_lorentz]
  ext i
  fin_cases i <;> exact inv_mul_eq_div _ _

/-- The central projection is the projection along the rays to the upper half-space, followed by the
identification of the models. -/
theorem toSheet_rayPoint (X : Hyperbolic.futureCone 3) :
    toSheet (rayPoint X) = Hyperbolic.centralProjection X := by
  refine Subtype.ext ?_
  change toHyperboloid (rayPoint X) = (√(-Hyperboloid.lorentzForm 3 X))⁻¹ • (X : Fin 4 → ℝ)
  rw [toHyperboloid_rayPoint (coe_mem_futureCone X), lorentzForm_eq_lorentz]

section Simplex

variable {k : ℕ}

/-- **Straight simplices, point by point.** -/
theorem toSheet_straightPoint (v : Fin (k + 1) → Hyperbolic.UpperHalfSpace)
    (w : stdSimplex ℝ (Fin (k + 1))) :
    toSheet (straightPoint v w) = Hyperbolic.straightSimplex (toSheet ∘ v) w :=
  toSheet_rayPoint ⟨_, Hyperbolic.sum_smul_mem_futureCone (toSheet ∘ v) w⟩

/-- The same for vertices with indices in any finite type `ι`, numbered by a map `e`. -/
theorem toSheet_straightPoint_map {ι : Type*} [Fintype ι] (e : Fin (k + 1) → ι)
    (v : ι → Hyperbolic.UpperHalfSpace) (w : stdSimplex ℝ (Fin (k + 1))) :
    toSheet (straightPoint v (stdSimplex.map e w)) =
      Hyperbolic.straightSimplex (toSheet ∘ v ∘ e) w := by
  rw [straightPoint_map, toSheet_straightPoint]

/-- **Straight simplices.** -/
theorem toSheet_comp_straightSimplex (v : Fin (k + 1) → Hyperbolic.UpperHalfSpace) :
    sheetMap.comp (straightSimplex v) = Hyperbolic.straightSimplex (toSheet ∘ v) :=
  ContinuousMap.ext (toSheet_straightPoint v)

/-- **The straightening of a simplex.** -/
theorem toSheet_comp_straighten (σ : C(stdSimplex ℝ (Fin (k + 1)), Hyperbolic.UpperHalfSpace)) :
    sheetMap.comp (straighten σ) = Hyperbolic.straighten (sheetMap.comp σ) :=
  toSheet_comp_straightSimplex _

/-- **Geodesic cones.** -/
theorem toSheet_comp_cone (b : Hyperbolic.UpperHalfSpace)
    (σ : C(stdSimplex ℝ (Fin (k + 1)), Hyperbolic.UpperHalfSpace)) :
    sheetMap.comp (cone b σ) = Hyperbolic.geodesicCone (toSheet b) (sheetMap.comp σ) := by
  refine ContinuousMap.ext fun t => ?_
  have h : SingularSubdivision.tailPoint t = FurtherNotions.WeightFiltration.opposite t := by
    by_cases h : t 0 = 1
    · rw [SingularSubdivision.tailPoint, dif_neg h.not_lt, FurtherNotions.WeightFiltration.opposite,
        dif_pos h]
    · rw [SingularSubdivision.tailPoint, dif_pos ((stdSimplex.le_one t 0).lt_of_ne h),
        FurtherNotions.WeightFiltration.opposite, dif_neg h]
  have hc : SingularSubdivision.convexCone (toHyperboloid b) (hyperboloidMap σ) t =
      FurtherNotions.WeightFiltration.coneMap (toSheet b : Fin 4 → ℝ)
        (ContinuousMap.comp ⟨(↑), continuous_subtype_val⟩ (sheetMap.comp σ)) t := by
    rw [SingularSubdivision.convexCone, FurtherNotions.WeightFiltration.coneMap, ContinuousMap.coe_mk,
      ContinuousMap.coe_mk, h]
    rfl
  change toSheet (rayPoint _) = _
  rw [hc]
  exact toSheet_rayPoint ⟨_, _⟩

end Simplex

/-- The cone on a convex subset of the hyperboloid is convex. -/
theorem convex_cone {n : ℕ} {C : Set (Hyperboloid.sheet n)} (hC : Hyperbolic.IsConvex C) :
    Convex ℝ {X : Fin (n + 1) → ℝ | ∃ x ∈ C, ∃ c : ℝ, 0 < c ∧ X = c • (x : Fin (n + 1) → ℝ)} := by
  rintro _ ⟨x, hx, c, hc, rfl⟩ _ ⟨y, hy, d, hd, rfl⟩ a b ha hb hab
  have hs : 0 < a * c + b * d := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simp [hab, hd]
    · positivity
  let t : stdSimplex ℝ (Fin 2) := ⟨![a * c / (a * c + b * d), b * d / (a * c + b * d)], fun i => by
    fin_cases i <;> simp <;> positivity, by
      rw [Fin.sum_univ_two]
      simp
      field_simp⟩
  obtain ⟨e, he, h⟩ := Hyperbolic.exists_sum_eq_smul ![x, y] t
  refine ⟨_, hC x hx y hy ⟨t, rfl⟩, _, mul_pos hs he, ?_⟩
  rw [mul_smul]
  refine Eq.trans ?_ (congrArg _ h)
  rw [Fin.sum_univ_two, smul_add]
  simp only [smul_smul]
  have h0 : (a * c + b * d) * t 0 = a * c := mul_div_cancel₀ _ hs.ne'
  have h1 : (a * c + b * d) * t 1 = b * d := mul_div_cancel₀ _ hs.ne'
  rw [h0, h1]
  rfl

/-- **Convex sets.** -/
theorem isStraightConvex_iff (C : Set Hyperbolic.UpperHalfSpace) :
    IsStraightConvex C ↔ Hyperbolic.IsConvex (toSheet '' C) := by
  constructor
  · rintro hC _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨w, rfl⟩
    refine ⟨straightPoint ![x, y] w, hC _ (fun i => by fin_cases i <;> assumption) w, ?_⟩
    rw [toSheet_straightPoint]
    congr 2
    funext i
    fin_cases i <;> rfl
  · intro hC k v hv w
    obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, h⟩ := (convex_cone hC).sum_mem
      (fun i _ => stdSimplex.zero_le w i) (stdSimplex.sum_eq_one w)
      fun i _ => ⟨toSheet (v i), ⟨v i, hv i, rfl⟩, 1, one_pos, (one_smul _ _).symm⟩
    have h' := (toSheet_straightPoint v w).trans
      (Hyperbolic.straightSimplex_eq_of_sum_eq_smul (v := toSheet ∘ v) hc h)
    rwa [toSheet.injective h']

end Published3.Links.StraightSimplices
