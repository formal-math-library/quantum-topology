/-
The product of the circle and the 2-sphere, cut along one of the spheres and capped off.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Cutting `S¹ × S²` along a sphere

The complement of the sphere `{1} × S²` in `S¹ × S²` is the 3-sphere without its two poles.  The
points near the sphere come near the north pole on one side and near the south pole on the other.

## Main results

* `Published3.exists_circle_prod_sphere_cut`.
-/

open Metric Module NormedSpace Set Topology

namespace Published3

/-- The point of `ℝ⁴` over a point of `ℝ³` at a given height. -/
private noncomputable def point (v : EuclideanSpace ℝ (Fin 3)) (h : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[v 0, v 1, v 2, h]

private theorem norm_point_sq (v : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    ‖point v h‖ ^ 2 = ‖v‖ ^ 2 + h ^ 2 := by
  simp [point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]

private theorem point_injective {v w : EuclideanSpace ℝ (Fin 3)} {h k : ℝ}
    (e : point v h = point w k) : v = w ∧ h = k := by
  have e' := fun i => congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) e
  refine ⟨?_, e' 3⟩
  ext i
  fin_cases i
  exacts [e' 0, e' 1, e' 2]

private theorem continuous_point : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
    point p.1 p.2 := by
  unfold point
  fun_prop

private theorem point_ne_zero {v : EuclideanSpace ℝ (Fin 3)} {h : ℝ} (hp : 0 < ‖v‖ ^ 2 + h ^ 2) :
    point v h ≠ 0 := fun e => by
  rw [← norm_point_sq, e] at hp
  simp at hp

private theorem smul_point (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    t • point v h = point (t • v) (t * h) := by
  ext i
  fin_cases i <;> simp [point]

/-- The radial projection of a point of `ℝ⁴` to the sphere. -/
private noncomputable def project {X : Type*} (g : X → EuclideanSpace ℝ (Fin 4))
    (hg : ∀ x, g x ≠ 0) (x : X) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨normalize (g x), by simpa using hg x⟩

private theorem continuous_project {X : Type*} [TopologicalSpace X]
    {g : X → EuclideanSpace ℝ (Fin 4)} (hg : ∀ x, g x ≠ 0) (hc : Continuous g) :
    Continuous (project g hg) :=
  .subtype_mk (.smul (.inv₀ (by fun_prop) fun x => norm_ne_zero_iff.2 (hg x)) hc) _

/-- A continuous family of points of `ℝ⁴` on different rays gives an open subset of the sphere. -/
private theorem isOpenEmbedding_project {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] (hE : finrank ℝ E = 3)
    {g : X → EuclideanSpace ℝ (Fin 4)} (hg : ∀ x, g x ≠ 0) (hc : Continuous g)
    (hi : ∀ x y (r : ℝ), 0 < r → g x = r • g y → x = y) : IsOpenEmbedding (project g hg) := by
  have hinj : Function.Injective (project g hg) := fun x y h => by
    have h' : normalize (g x) = normalize (g y) := congrArg Subtype.val h
    refine hi x y (‖g x‖ * ‖g y‖⁻¹)
      (mul_pos (norm_pos_iff.2 (hg x)) (inv_pos.2 (norm_pos_iff.2 (hg y)))) ?_
    rw [mul_smul]
    exact (norm_smul_normalize (g x)).symm.trans (congrArg _ h')
  exact .of_continuous_injective_isOpenMap (continuous_project hg hc) hinj
    (Brouwer.isOpenMap_of_continuous_of_injective (E := E) (F := EuclideanSpace ℝ (Fin 3))
      (by simp [hE]) continuous_id Function.injective_id
      (fun p => ⟨chartAt E p, mem_chart_source E p⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_project hg hc) hinj)

/-- The point of the circle on the ray of a point of the plane. -/
private noncomputable def circlePoint (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk, one_pow, ← h]
    ring)⟩

private theorem isOpenEmbedding_circle {g : ℝ → Circle} (hc : Continuous g)
    (hinj : Function.Injective g) : IsOpenEmbedding g :=
  .of_continuous_injective_isOpenMap hc hinj
    (Brouwer.isOpenMap_of_continuous_of_injective (E := ℝ) (F := EuclideanSpace ℝ (Fin 1))
      (by simp) continuous_id Function.injective_id
      (fun p => ⟨chartAt ℝ p, mem_chart_source ℝ p⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 1)) q, mem_chart_source _ q⟩) hc hinj)

/-- The circle without `1`, parametrised by the line. -/
private noncomputable def far (s : ℝ) : Circle :=
  circlePoint ((s ^ 2 - 1) / (s ^ 2 + 1)) (2 * s / (s ^ 2 + 1)) (by field_simp; ring)

/-- The circle without `-1`, parametrised by the line. -/
private noncomputable def near (t : ℝ) : Circle :=
  circlePoint ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) (by field_simp; ring)

private theorem continuous_circlePoint {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (h : ∀ x, a x ^ 2 + b x ^ 2 = 1) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => circlePoint (a x) (b x) (h x) :=
  .subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)) _

private theorem im_div_far (s : ℝ) : (far s : ℂ).im / (1 - (far s : ℂ).re) = s := by
  change 2 * s / (s ^ 2 + 1) / (1 - (s ^ 2 - 1) / (s ^ 2 + 1)) = s
  have : (s ^ 2 + 1) ≠ 0 := by positivity
  field_simp
  ring

private theorem isOpenEmbedding_far : IsOpenEmbedding far :=
  isOpenEmbedding_circle (continuous_circlePoint _
    (.div (by fun_prop) (by fun_prop) fun s => by positivity)
    (.div (by fun_prop) (by fun_prop) fun s => by positivity))
    (Function.LeftInverse.injective (g := fun z : Circle => (z : ℂ).im / (1 - (z : ℂ).re))
      im_div_far)

private theorem isOpenEmbedding_near : IsOpenEmbedding near := by
  refine isOpenEmbedding_circle (continuous_circlePoint _ ?_ ?_) (Function.LeftInverse.injective
    (g := fun z : Circle => (z : ℂ).im / (1 + (z : ℂ).re)) fun s => ?_)
  · exact .div (by fun_prop) (by fun_prop) fun s => by positivity
  · exact .div (by fun_prop) (by fun_prop) fun s => by positivity
  · change 2 * s / (1 + s ^ 2) / (1 + (1 - s ^ 2) / (1 + s ^ 2)) = s
    have : (1 + s ^ 2) ≠ 0 := by positivity
    field_simp
    ring

private theorem near_eq_far {t : ℝ} (ht : t ≠ 0) : near t = far t⁻¹ := by
  refine Subtype.ext (Complex.ext ?_ ?_)
  · change (1 - t ^ 2) / (1 + t ^ 2) = (t⁻¹ ^ 2 - 1) / (t⁻¹ ^ 2 + 1)
    field_simp
  · change 2 * t / (1 + t ^ 2) = 2 * t⁻¹ / (t⁻¹ ^ 2 + 1)
    field_simp

private theorem range_far : range far = {1}ᶜ := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩ h
    have h' : (s ^ 2 - 1) / (s ^ 2 + 1) = 1 :=
      congrArg (fun z : Circle => (z : ℂ).re) (mem_singleton_iff.1 h)
    rw [div_eq_one_iff_eq (by positivity)] at h'
    linarith
  · intro hz
    have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      linarith
    have h2 : (z : ℂ).re ≠ 1 := fun h => hz (Subtype.ext (Complex.ext h (by
      rw [h] at h1
      simpa using h1)))
    have h3 : 1 - (z : ℂ).re ≠ 0 := sub_ne_zero.2 h2.symm
    have h4 : ((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 = (1 + (z : ℂ).re) / (1 - (z : ℂ).re) := by
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 h3) h3]
      linear_combination (1 - (z : ℂ).re) * h1
    refine ⟨(z : ℂ).im / (1 - (z : ℂ).re), Subtype.ext (Complex.ext ?_ ?_)⟩
    · change (((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 - 1) / (((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 + 1) =
        (z : ℂ).re
      rw [h4]
      field_simp
      ring
    · change 2 * ((z : ℂ).im / (1 - (z : ℂ).re)) / (((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 + 1) =
        (z : ℂ).im
      rw [h4]
      field_simp
      ring

/-- A map is an open embedding of an open subset if it is one in a parametrisation. -/
theorem isOpenEmbedding_domRestrict_of_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {φ : X → Y} (hφ : IsOpenEmbedding φ) {U : Set Y}
    (hU : range φ = U) {f : Y → Z} (hf : IsOpenEmbedding (f ∘ φ)) :
    IsOpenEmbedding (U.domRestrict f) := by
  subst hU
  have h : (range φ).domRestrict f = f ∘ φ ∘ hφ.isEmbedding.toHomeomorph.symm := by
    ext y
    exact congrArg (fun y => f (Subtype.val y))
      (hφ.isEmbedding.toHomeomorph.apply_symm_apply y).symm
  rw [h]
  exact hf.comp hφ.isEmbedding.toHomeomorph.symm.isOpenEmbedding

/-- Without the sphere `{1} × S²` the product `S¹ × S²` is the 3-sphere without two points, and the
two sides of the sphere are punctured balls around these points. -/
theorem exists_circle_prod_sphere_cut :
    ∃ (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (f : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (b : Bool → EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsOpenEmbedding c ∧ (range fun x => c (x, 0)) = {1} ×ˢ univ ∧
      IsOpenEmbedding (({1} ×ˢ univ : Set (Circle × _))ᶜ.domRestrict f) ∧
      (∀ e, IsOpenEmbedding (b e)) ∧
      (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
        b true (t • x) = f (c (x, t)) ∧ b false (t • x) = f (c (x, -t))) ∧
      (f '' ({1} ×ˢ univ)ᶜ)ᶜ = range fun e => b e 0 := by
  have hband : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ, point p.1 p.2 ≠ 0 := fun p =>
    point_ne_zero (by rw [norm_eq_of_mem_sphere]; positivity)
  have hcap : ∀ (e : Bool) (v : EuclideanSpace ℝ (Fin 3)), point v (cond e 1 (-1)) ≠ 0 := fun e v =>
    point_ne_zero (by cases e <;> simp <;> positivity)
  let band := project _ hband
  let cap := fun e => project _ (hcap e)
  have hbandc : IsOpenEmbedding band := by
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
      inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) _)
    refine isOpenEmbedding_project (E := EuclideanSpace ℝ (Fin 2) × ℝ) (by simp) hband
      (continuous_point.comp (continuous_subtype_val.prodMap continuous_id)) fun p q r hr h => ?_
    rw [smul_point] at h
    have h' := point_injective h
    have hr1 : r = 1 := by
      have := congrArg norm h'.1
      rwa [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg
        hr.le, eq_comm] at this
    rw [hr1, one_smul, one_mul] at h'
    exact Prod.ext (Subtype.ext h'.1) h'.2
  have hcapc : ∀ e, IsOpenEmbedding (cap e) := fun e => by
    refine isOpenEmbedding_project (E := EuclideanSpace ℝ (Fin 3)) (by simp) (hcap e)
      (continuous_point.comp (.prodMk_left _)) fun v w r hr h => ?_
    rw [smul_point] at h
    have h' := point_injective h
    have hr1 : r = 1 := by
      cases e <;> simpa [eq_comm] using h'.2
    rw [hr1, one_smul] at h'
    exact h'.1
  let Φ := fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => (far p.2, p.1)
  have hΦ : range Φ = ({1} ×ˢ univ)ᶜ := by
    ext ⟨z, u⟩
    rw [mem_compl_iff, mem_prod, and_iff_left (mem_univ _), ← mem_compl_iff, ← range_far]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.2, congrArg Prod.fst hp⟩, fun ⟨s, hs⟩ => ⟨(u, s), Prod.ext hs rfl⟩⟩
  let f := fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    band (p.2, (p.1 : ℂ).im / (1 - (p.1 : ℂ).re))
  have hf : f ∘ Φ = band := funext fun p => congrArg (fun s => band (p.1, s)) (im_div_far p.2)
  have hfΦ : f '' ({1} ×ˢ univ)ᶜ = range band := by rw [← hΦ, ← range_comp, hf]
  refine ⟨fun p => (near p.2, p.1), f, cap,
    (isOpenEmbedding_near.prodMap .id).comp (Homeomorph.prodComm _ _).isOpenEmbedding, ?_,
    isOpenEmbedding_domRestrict_of_comp ((isOpenEmbedding_far.prodMap .id).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding) hΦ (hf ▸ hbandc), hcapc, fun x t ht => ?_, ?_⟩
  · have h : near 0 = 1 := Subtype.ext (Complex.ext (by simp [near, circlePoint])
      (by simp [near, circlePoint]))
    simp only [h]
    exact (Set.ext fun p => ⟨fun ⟨x, hx⟩ => hx ▸ ⟨rfl, trivial⟩,
      fun hp => ⟨p.2, Prod.ext hp.1.symm rfl⟩⟩)
  · have key : ∀ s : ℝ, s ≠ 0 → f (near s, x) = band (x, s⁻¹) := fun s hs => by
      rw [near_eq_far hs]
      exact congrFun hf (x, s⁻¹)
    constructor
    · refine Subtype.ext (Eq.trans ?_ (congrArg Subtype.val (key t ht.ne')).symm)
      change normalize (point (t • x) 1) = normalize (point x t⁻¹)
      rw [← normalize_smul_of_pos ht (point x t⁻¹), smul_point, mul_inv_cancel₀ ht.ne']
    · refine Subtype.ext (Eq.trans ?_ (congrArg Subtype.val (key (-t) (neg_ne_zero.2 ht.ne'))).symm)
      change normalize (point (t • x) (-1)) = normalize (point x (-t)⁻¹)
      rw [← normalize_smul_of_pos ht (point x (-t)⁻¹), smul_point, inv_neg, mul_neg,
        mul_inv_cancel₀ ht.ne']
  · rw [hfΦ]
    ext y
    constructor
    · intro hy
      obtain ⟨v, h, e⟩ : ∃ v h, point v h = y.1 :=
        ⟨!₂[y.1 0, y.1 1, y.1 2], y.1 3, by ext i; fin_cases i <;> rfl⟩
      have hy1 : normalize y.1 = y.1 := by simp [NormedSpace.normalize]
      by_cases hv : v = 0
      · have h1 : h ^ 2 = 1 := by
          have := norm_point_sq v h
          rw [e, hv, norm_eq_of_mem_sphere] at this
          simpa [eq_comm] using this
        obtain ⟨k, hk⟩ : ∃ k : Bool, h = cond k 1 (-1) :=
          (sq_eq_one_iff.1 h1).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
        refine ⟨k, Subtype.ext ?_⟩
        change normalize (point 0 (cond k 1 (-1))) = y.1
        rw [← hv, ← hk, e, hy1]
      · refine (hy ⟨(⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩, ‖v‖⁻¹ * h), Subtype.ext ?_⟩).elim
        change normalize (point (‖v‖⁻¹ • v) (‖v‖⁻¹ * h)) = y.1
        rw [← smul_point, normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hv)), e, hy1]
    · rintro ⟨e, rfl⟩ ⟨p, hp⟩
      have h : normalize (point p.1 p.2) = normalize (point 0 (cond e 1 (-1))) :=
        congrArg Subtype.val hp
      rw [NormedSpace.normalize, NormedSpace.normalize, smul_point, smul_point] at h
      have h' := (point_injective h).1
      rw [smul_zero, smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.2 (hband p)))] at h'
      exact ne_zero_of_mem_unit_sphere p.1 h'

end Published3
