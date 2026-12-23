/-
The three-sphere modulo the even sign changes of three coordinates.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.FurtherProofs.WebHomology.Turnover

/-!
# The orbifold of the theta web

The even sign changes of three of its four coordinates act on the three-sphere.  The quotient is the
three-sphere again, with the angle `π` along a theta web.

## Main definitions

* `FurtherProofs.WebHomology.Theta.fold`: the quotient map.
* `FurtherProofs.WebHomology.Theta.action`: the action.

## Main result

* `FurtherProofs.WebHomology.Theta.isFiniteQuotient_fold`
-/

open scoped Manifold ContDiff
open Set Metric Manifold
open InstantonWeb (ThreeSphere signAct)

noncomputable section

namespace FurtherProofs.WebHomology.Theta

open TightWeb Orbifold

/-- The first three coordinates. -/
def base (p : ThreeSphere) : Space := !₂[p.1 0, p.1 1, p.1 2]

/-- The last coordinate. -/
def height (p : ThreeSphere) : ℝ := p.1 3

/-- The point with given coordinates. -/
def point (x : Space) (t : ℝ) (h : ‖x‖ ^ 2 + t ^ 2 = 1) : ThreeSphere :=
  ⟨!₂[x 0, x 1, x 2, t], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Fin.sum_univ_four] using h⟩

theorem norm_base_sq (p : ThreeSphere) : ‖base p‖ ^ 2 + height p ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere p)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simpa [base, height, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] using h

theorem ext {p q : ThreeSphere} (h : base p = base q) (h' : height p = height q) : p = q := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k
  exacts [congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h, h']

/-- The quotient map. -/
def fold (p : ThreeSphere) : ThreeSphere :=
  point ((1 + height p ^ 2)⁻¹ • vertexMap (base p)) (2 * height p / (1 + height p ^ 2)) (by
    have h := norm_base_sq p
    have h1 : 0 < 1 + height p ^ 2 := by positivity
    rw [norm_smul, norm_vertexMap, Real.norm_of_nonneg (by positivity), eq_sub_of_add_eq h]
    field_simp
    ring)

theorem base_fold (p : ThreeSphere) :
    base (fold p) = (1 + height p ^ 2)⁻¹ • vertexMap (base p) :=
  PiLp.ext fun k => by fin_cases k <;> rfl

theorem height_fold (p : ThreeSphere) : height (fold p) = 2 * height p / (1 + height p ^ 2) := rfl

/-- Two signs change an even number of the first three coordinates. -/
def flip (g : ℤˣ × ℤˣ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if ![g.2, g.1, g.1 * g.2, 1] k = 1 then .refl ℝ ℝ else .neg ℝ

theorem base_flip (g : ℤˣ × ℤˣ) (p : ThreeSphere) :
    base (sphereEquiv (flip g) p) = evenFlip g (base p) :=
  PiLp.ext fun k => by fin_cases k <;> rfl

theorem height_flip (g : ℤˣ × ℤˣ) (p : ThreeSphere) :
    height (sphereEquiv (flip g) p) = height p := rfl

/-- Pairs of signs act on the three-sphere. -/
@[implicit_reducible]
def action : MulAction (ℤˣ × ℤˣ) ThreeSphere where
  smul g := sphereEquiv (flip g)
  one_smul p := ext ((base_flip 1 p).trans (evenFlip_one _)) (height_flip 1 p)
  mul_smul g k p := ext ((base_flip _ p).trans ((evenFlip_mul g k _).trans
    ((congrArg _ (base_flip k p)).symm.trans (base_flip g (sphereEquiv (flip k) p)).symm)))
    ((height_flip _ p).trans ((height_flip g (sphereEquiv (flip k) p)).trans
      (height_flip k p)).symm)

/-- The fibres of the quotient map are the orbits. -/
theorem fold_eq_iff {p q : ThreeSphere} :
    fold p = fold q ↔ ∃ g, sphereEquiv (flip g) p = q := by
  constructor
  · intro h
    have h1 := norm_base_sq p
    have h2 := norm_base_sq q
    have ht : height p = height q := by
      have h3 := congrArg height h
      rw [height_fold, height_fold, div_eq_div_iff (by positivity) (by positivity)] at h3
      have h4 : (height p - height q) * (1 - height p * height q) = 0 := by
        linear_combination h3 / 2
      obtain h5 | h5 := mul_eq_zero.1 h4
      · exact sub_eq_zero.1 h5
      · refine sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm ?_ (sq_nonneg _)))
        have h6 : (height p - height q) ^ 2 = -(‖base p‖ ^ 2 + ‖base q‖ ^ 2) := by
          linear_combination h1 + h2 + 2 * h5
        rw [h6]
        exact neg_nonpos.2 (by positivity)
    have hb := congrArg base h
    rw [base_fold, base_fold, ht] at hb
    obtain ⟨g, hg⟩ := vertexMap_eq_iff_exists_evenFlip.1
      (smul_right_injective _ (inv_ne_zero (by positivity)) hb)
    exact ⟨g, ext ((base_flip g p).trans hg) ht⟩
  · rintro ⟨g, rfl⟩
    refine ext ?_ (by rw [height_fold, height_fold, height_flip])
    rw [base_fold, base_fold, base_flip, height_flip, vertexMap_eq_iff_exists_evenFlip.2 ⟨g, rfl⟩]

private theorem continuous_point {X : Type*} [TopologicalSpace X] {a : X → Space} {b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ x, ‖a x‖ ^ 2 + b x ^ 2 = 1) :
    Continuous fun x => point (a x) (b x) (h x) := by
  refine .subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
  fin_cases k
  exacts [(PiLp.continuous_apply 2 _ 0).comp ha, (PiLp.continuous_apply 2 _ 1).comp ha,
    (PiLp.continuous_apply 2 _ 2).comp ha, hb]

theorem continuous_fold : Continuous fold := by
  have hb : Continuous base := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
    fin_cases k <;> exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
  have ht : Continuous height := (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val
  have h0 (p) : 1 + height p ^ 2 ≠ 0 := by positivity
  exact continuous_point (((continuous_const.add (ht.pow 2)).inv₀ h0).smul
    (isProperMap_vertexMap.continuous.comp hb))
      ((continuous_const.mul ht).div (continuous_const.add (ht.pow 2)) h0) _

theorem surjective_fold : Function.Surjective fold := by
  intro q
  have h := norm_base_sq q
  set r := ‖base q‖ with hr
  have hr0 : 0 < 1 + r := by positivity
  obtain ⟨y, hy⟩ := surjective_vertexMap ((2 / (1 + r)) • base q)
  have hy' := congrArg norm hy
  rw [norm_vertexMap, norm_smul, Real.norm_of_nonneg (by positivity), ← hr] at hy'
  have h1 : ‖y‖ ^ 2 + (height q / (1 + r)) ^ 2 = 1 := by
    rw [hy', div_pow, eq_sub_of_add_eq' h]
    field_simp
    ring
  have h2 : 1 + (height q / (1 + r)) ^ 2 = 2 / (1 + r) := by
    rw [div_pow, eq_sub_of_add_eq' h]
    field_simp
    ring
  have h3 : base (point y _ h1) = y := PiLp.ext fun k => by fin_cases k <;> rfl
  have h4 : height (point y _ h1) = height q / (1 + r) := rfl
  refine ⟨point y _ h1, ext ?_ ?_⟩
  · rw [base_fold, h3, h4, h2, hy, inv_smul_smul₀ (by positivity)]
  · rw [height_fold, h4, h2]
    field_simp

theorem isFiniteQuotient_fold :
    letI := action
    IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ) fold := by
  let _ := action
  have := fact_finrank_euclideanSpace_succ 3
  refine ⟨fun g => (contMDiff_sphereEquiv (flip g)).of_le (by simp), continuous_fold,
    fun U hU => ?_, surjective_fold, fold_eq_iff, fun {_ _ g} c hg => ?_⟩
  · rw [← (continuous_fold.isClosedMap.isQuotientMap continuous_fold
      surjective_fold).isOpen_preimage]
    have h : fold ⁻¹' (fold '' U) = ⋃ g, sphereEquiv (flip g) ⁻¹' U := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion]
      refine ⟨fun ⟨u, hu, h⟩ => ?_, fun ⟨g, hg⟩ => ⟨_, hg, (fold_eq_iff.2 ⟨g, rfl⟩).symm⟩⟩
      obtain ⟨g, rfl⟩ := fold_eq_iff.1 h.symm
      exact ⟨g, hu⟩
    rw [h]
    exact isOpen_iUnion fun g => hU.preimage (contMDiff_sphereEquiv (n := 3) (flip g)).continuous
  · let _ := sphereAction (⊤ : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)))
    refine (isFiniteQuotient_sphere (n := 3) (⊤ : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 4)))).null_fixed (g := ⟨flip g, trivial⟩) c fun h => hg ?_
    have h1 : flip g = .refl ℝ _ := congrArg Subtype.val h
    have h2 (u : ℤˣ) (h : (if u = 1 then LinearIsometryEquiv.refl ℝ ℝ else .neg ℝ) 1 = 1) :
        u = 1 := by
      by_contra hu
      norm_num [hu] at h
    exact Prod.ext (h2 _ (congrArg (fun e => e !₂[1, 1, 1, 1] 1) h1))
      (h2 _ (congrArg (fun e => e !₂[1, 1, 1, 1] 0) h1))

end FurtherProofs.WebHomology.Theta
