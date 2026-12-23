/-
Seifert fibrations of lens spaces and of products with the circle.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Seifert fibrations of lens spaces and products

The cyclic group of `L(p, q)`, `q ≥ 1`, lies in the action `θ • (z, w) = (θ z, θ ^ q w)` of the
circle on the 3-sphere, so the orbits of this action are the fibres of a Seifert fibration of
`L(p, q)` over the sphere.  Only the fibre `z = 0` may be exceptional; it has the multiplicity `q`.

## Main results

* `FurtherTheory.LensFibration.exists_seifertFibration`: the fibration of a lens space.
* `FurtherTheory.LensFibration.exists_seifertFibration_isTube`: its exceptional fibre.
* `FurtherTheory.exists_seifertFibration_prod_circle`: the product of a closed surface and the
  circle, without exceptional fibres.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold3 Metric Set Topology
open Jordan (dir coe_dir norm_mul_dir dir_ofReal_mul continuousOn_dir)
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_coe_of_ne
  sphereInv_zero continuous_sphereInv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace LensFibration

/-- The norm of the second coordinate of the points over `ξ`. -/
def scale (ξ : ℂ) : ℝ := (√(1 + ‖ξ‖ ^ 2))⁻¹

/-- The scale is positive. -/
theorem scale_pos (ξ : ℂ) : 0 < scale ξ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The square of the scale. -/
theorem scale_sq (ξ : ℂ) : scale ξ ^ 2 = (1 + ‖ξ‖ ^ 2)⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity)]

/-- The scale is not zero as a complex number. -/
theorem scale_coe_ne_zero (ξ : ℂ) : (scale ξ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (scale_pos ξ).ne'

/-- The scale is continuous. -/
theorem continuous_scale : Continuous scale :=
  ((continuous_const.add (continuous_norm.pow 2)).sqrt).inv₀ fun ξ =>
    (Real.sqrt_pos.2 (by positivity : 0 < 1 + ‖ξ‖ ^ 2)).ne'

/-- The point of the 3-sphere whose second coordinate has the direction `v` and whose first
coordinate is `ξ v ^ m` times the norm of the second. -/
def point (m : ℤ) (a : ℂ × Circle) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk (scale a.1 * (a.1 * (a.2 ^ m : Circle))) (scale a.1 * a.2) (by
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (scale_pos _).le, mul_pow, scale_sq]
    field_simp
    ring)

variable {m : ℤ}

/-- The first coordinate of a point. -/
theorem point_zero (a : ℂ × Circle) : (point m a : EuclideanSpace ℂ (Fin 2)) 0 =
    scale a.1 * (a.1 * (a.2 ^ m : Circle)) := rfl

/-- The second coordinate of a point. -/
theorem point_one (a : ℂ × Circle) : (point m a : EuclideanSpace ℂ (Fin 2)) 1 =
    scale a.1 * a.2 := rfl

/-- The norm of the second coordinate of a point. -/
theorem norm_point_one (a : ℂ × Circle) : ‖(point m a : EuclideanSpace ℂ (Fin 2)) 1‖ =
    scale a.1 := by
  rw [point_one, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (scale_pos _).le]

/-- The points with second coordinate other than zero form an open solid torus. -/
def pointHomeomorph (m : ℤ) :
    ℂ × Circle ≃ₜ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} where
  toFun a := ⟨point m a, by
    rw [mem_ofPred_eq, point_one]
    exact mul_ne_zero (scale_coe_ne_zero _) (Circle.coe_ne_zero _)⟩
  invFun x := (((x.1 : EuclideanSpace ℂ (Fin 2)) 0 / ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖) *
    ((dir ((x.1 : EuclideanSpace ℂ (Fin 2)) 1) ^ (-m) : Circle) : ℂ),
    dir ((x.1 : EuclideanSpace ℂ (Fin 2)) 1))
  left_inv a := by
    have h1 : dir ((point m a : EuclideanSpace ℂ (Fin 2)) 1) = a.2 := by
      rw [point_one, dir_ofReal_mul (scale_pos _)]
    refine Prod.ext ?_ h1
    simp only [h1, norm_point_one, point_zero]
    have := scale_coe_ne_zero a.1
    rw [mul_div_cancel_left₀ _ this, mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Circle.coe_one, mul_one]
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    have hx' : (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := hx
    have hn : 0 < ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := norm_pos_iff.2 hx'
    set ξ : ℂ := ((x : EuclideanSpace ℂ (Fin 2)) 0 / ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖) *
      ((dir ((x : EuclideanSpace ℂ (Fin 2)) 1) ^ (-m) : Circle) : ℂ) with hξ
    have hs : scale ξ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      rw [← sq_eq_sq₀ (scale_pos _).le hn.le, scale_sq, hξ, norm_mul, Circle.norm_coe, mul_one,
        norm_div, Complex.norm_real, norm_norm, inv_eq_iff_eq_inv]
      have := ComplexSphere.norm_sq_add x
      field_simp
      linarith
    refine Subtype.ext (ComplexSphere.ext ?_ ?_)
    · change (scale ξ : ℂ) * (ξ * _) = _
      have h0 : (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
      rw [hs, hξ, mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Circle.coe_one, mul_one, mul_div_cancel₀ _ h0]
    · change (scale ξ : ℂ) * _ = _
      rw [hs]
      exact norm_mul_dir hx'
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h1 : Continuous fun a : ℂ × Circle => (scale a.1 : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_scale.comp continuous_fst)
    fin_cases i
    · exact h1.mul (continuous_fst.mul (continuous_circleCoe.comp
        ((continuous_zpow m).comp continuous_snd)))
    · exact h1.mul (continuous_circleCoe.comp continuous_snd)
  continuous_invFun := by
    have hc : ∀ i, Continuous fun x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} =>
        (x.1 : EuclideanSpace ℂ (Fin 2)) i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hd : Continuous fun x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} =>
        dir ((x.1 : EuclideanSpace ℂ (Fin 2)) 1) :=
      continuousOn_dir.comp_continuous (hc 1) fun x => x.2
    refine (((hc 0).div (Complex.continuous_ofReal.comp (hc 1).norm) fun x =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)).mul (continuous_circleCoe.comp
        ((continuous_zpow (-m)).comp hd))).prodMk hd

/-- The points form an open subset, embedded as a solid torus. -/
theorem isOpenEmbedding_point (m : ℤ) : IsOpenEmbedding (point m) := by
  have h : IsOpen {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} :=
    isOpen_ne_fun ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) continuous_const
  exact h.isOpenEmbedding_subtypeVal.comp (pointHomeomorph m).isOpenEmbedding

/-- The points are those with second coordinate other than zero. -/
theorem range_point (m : ℤ) :
    range (point m) = {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} := by
  change range (Subtype.val ∘ pointHomeomorph m) = _
  rw [range_comp, (pointHomeomorph m).surjective.range_eq, image_univ, Subtype.range_val]

/-- **The tube of a cyclic quotient.**  A quotient of the 3-sphere by a cyclic group of rotations
which is free on `z = 0` has an open solid torus, the image of the points off `w = 0`. -/
theorem exists_tube {X : Type*} [TopologicalSpace X]
    {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} (hfc : Continuous f)
    (hfo : IsOpenMap f) {p : ℕ} (hp : p ≠ 0) {ζ : Circle} (hζ : IsPrimitiveRoot ζ p) {a b : ℤ}
    (hb : IsCoprime (p : ℤ) b) (hm : m * b ≡ a [ZMOD p])
    (hker : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (ζ ^ (a * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (b * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ φ : ℂ × Circle → X, IsOpenEmbedding φ ∧ ∀ ξ v, φ (ξ, v ^ p) = f (point m (ξ, v)) := by
  have hζp := hζ.pow_eq_one
  -- two points of the torus above with one image
  have key : ∀ ξ v ξ' v', f (point m (ξ, v)) = f (point m (ξ', v')) ↔ ξ = ξ' ∧ v ^ p = v' ^ p := by
    intro ξ v ξ' v'
    rw [hker]
    constructor
    · rintro ⟨k, h0, h1⟩
      have hs : scale ξ' = scale ξ := by
        have := congrArg norm h1
        rwa [norm_mul, Circle.norm_coe, one_mul, norm_point_one, norm_point_one] at this
      have hv : v' = ζ ^ (b * k) * v := by
        rw [point_one, point_one, hs, mul_left_comm] at h1
        exact Circle.ext ((mul_right_injective₀ (scale_coe_ne_zero ξ) h1).trans
          (Circle.coe_mul _ _).symm)
      have hvp : v' ^ p = v ^ p := by
        rw [hv, mul_pow, ← zpow_natCast (ζ ^ (b * k)), ← zpow_mul, mul_comm (b * k), zpow_mul,
          zpow_natCast, hζp, one_zpow, one_mul]
      refine ⟨?_, hvp.symm⟩
      have hvm : v' ^ m = ζ ^ (a * k) * v ^ m := by
        rw [hv, mul_zpow, ← zpow_mul]
        congr 1
        refine ComplexSphere.zpow_eq_zpow_of_modEq hζp ?_
        calc b * k * m = m * b * k := by ring
          _ ≡ a * k [ZMOD p] := hm.mul_right k
      rw [point_zero, point_zero, hs] at h0
      simp only [hvm, Circle.coe_mul] at h0
      have h2 : (scale ξ : ℂ) * ((ζ ^ (a * k) : Circle) : ℂ) * ((v ^ m : Circle) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (scale_coe_ne_zero ξ) (Circle.coe_ne_zero _))
          (Circle.coe_ne_zero _)
      refine mul_left_cancel₀ h2 ?_
      linear_combination -h0
    · rintro ⟨rfl, hv⟩
      have h1 : (v' / v) ^ p = 1 := by rw [div_pow, hv, div_self']
      have hζ' : IsPrimitiveRoot (ζ : ℂ) p :=
        hζ.map_of_injective (f := Circle.coeHom) Circle.coe_injective
      have : NeZero p := ⟨hp⟩
      obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one
        (show ((v' / v : Circle) : ℂ) ^ p = 1 by rw [← Circle.coe_pow, h1, Circle.coe_one])
      replace hj : ζ ^ j = v' / v := Circle.ext (by rw [Circle.coe_pow, hj])
      obtain ⟨s, t, hst⟩ := hb
      have hv' : v' = ζ ^ (b * (t * j)) * v := by
        rw [← div_eq_iff_eq_mul, ← hj, ← zpow_natCast]
        refine ComplexSphere.zpow_eq_zpow_of_modEq hζp (Int.modEq_iff_dvd.2 ⟨-(s * j), ?_⟩)
        linear_combination (j : ℤ) * hst
      refine ⟨t * j, ?_, ?_⟩
      · have hvm : v' ^ m = ζ ^ (a * (t * j)) * v ^ m := by
          rw [hv', mul_zpow, ← zpow_mul]
          congr 1
          refine ComplexSphere.zpow_eq_zpow_of_modEq hζp ?_
          calc b * (t * j) * m = m * b * (t * j) := by ring
            _ ≡ a * (t * j) [ZMOD p] := hm.mul_right _
        rw [point_zero, point_zero]
        simp only [hvm, Circle.coe_mul]
        ring
      · rw [point_one, point_one]
        simp only
        rw [hv', Circle.coe_mul]
        ring
  choose r hr using fun u : Circle => exists_zpow_eq (Int.natCast_ne_zero.2 hp) u
  simp only [zpow_natCast] at hr
  let φ : ℂ × Circle → X := fun y => f (point m (y.1, r y.2))
  have hφ : ∀ ξ v, φ (ξ, v ^ p) = f (point m (ξ, v)) := fun ξ v => (key _ _ _ _).2 ⟨rfl, hr _⟩
  have hpow : IsOpenMap fun v : Circle => v ^ p := by
    simpa using isOpenMap_circle_zpow (Int.natCast_ne_zero.2 hp)
  have hg : IsOpenMap (Prod.map id fun v : Circle => v ^ p : ℂ × Circle → ℂ × Circle) :=
    IsOpenMap.id.prodMap hpow
  have hgc : Continuous (Prod.map id fun v : Circle => v ^ p : ℂ × Circle → ℂ × Circle) :=
    continuous_id.prodMap (continuous_pow p)
  have hgs : Function.Surjective (Prod.map id fun v : Circle => v ^ p : ℂ × Circle → ℂ × Circle) :=
    Function.surjective_id.prodMap fun u => ⟨r u, hr u⟩
  have hφg : φ ∘ (Prod.map id fun v : Circle => v ^ p) = f ∘ point m := funext fun y => hφ y.1 y.2
  refine ⟨φ, .of_continuous_injective_isOpenMap ?_ ?_ ?_, hφ⟩
  · rw [(hg.isQuotientMap hgc hgs).continuous_iff, hφg]
    exact hfc.comp (isOpenEmbedding_point m).continuous
  · intro y y' h
    obtain ⟨h1, h2⟩ := (key _ _ _ _).1 h
    rw [hr, hr] at h2
    exact Prod.ext h1 h2
  · intro U hU
    rw [← image_preimage_eq U hgs, ← image_comp, hφg]
    exact (hfo.comp (isOpenEmbedding_point m).isOpenMap) _ (hU.preimage hgc)

variable {p q : ℕ}

open Classical in
/-- The point of the Riemann sphere under a point of the 3-sphere: `z ^ q / w` up to the length. -/
def baseValue (q : ℕ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : OnePoint ℂ :=
  if (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 then OnePoint.infty else
    (((x : EuclideanSpace ℂ (Fin 2)) 0 ^ q / ((x : EuclideanSpace ℂ (Fin 2)) 1 *
      (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ^ (q - 1)) : ℂ) : OnePoint ℂ)

/-- The projection of the lens space onto the Riemann sphere. -/
def baseMap (p q : ℕ) : LensSpace p q → OnePoint ℂ :=
  Quotient.lift (baseValue q) fun x y => by
    rintro ⟨k, h0, h1⟩
    simp only [baseValue, h0, h1, mul_eq_zero, Circle.coe_ne_zero, false_or, norm_mul,
      Circle.norm_coe, one_mul, mul_pow]
    have hk : ((Circle.exp (2 * Real.pi / p) ^ k : Circle) : ℂ) ^ q =
        ((Circle.exp (2 * Real.pi / p) ^ ((q : ℤ) * k) : Circle) : ℂ) := by
      rw [← Circle.coe_pow, ← zpow_natCast, ← zpow_mul, mul_comm k]
    rw [hk, mul_assoc, mul_div_mul_left _ _ (Circle.coe_ne_zero _)]

/-- The radial stretch `ξ ↦ ξ ‖ξ‖ ^ (q - 1)` of the plane. -/
def stretch (q : ℕ) (ξ : ℂ) : ℂ := ξ * (‖ξ‖ : ℂ) ^ (q - 1)

/-- The stretch is injective. -/
theorem stretch_injective (hq : q ≠ 0) : Function.Injective (stretch q) := by
  intro ξ ξ' h
  have hn : ∀ ξ, ‖stretch q ξ‖ = ‖ξ‖ ^ q := fun ξ => by
    rw [stretch, norm_mul, norm_pow, Complex.norm_real, norm_norm, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq)]
  have h1 : ‖ξ‖ = ‖ξ'‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq, ← hn, ← hn, h]
  by_cases h0 : ξ' = 0
  · rw [h0, norm_zero, norm_eq_zero] at h1
    rw [h0, h1]
  · rw [stretch, stretch, h1] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))) h

/-- **The exceptional fibre of a lens space.**  For `q ≥ 1` the lens space `L(p, q)` is Seifert
fibred over the sphere with at most one exceptional fibre and a tube of multiplicity `q`. -/
theorem exists_seifertFibration_isTube (hp : p ≠ 0) (hq : q ≠ 0) (hpq : IsCoprime (p : ℤ) (q : ℤ))
    (hM : IsOrientableManifold (LensSpace p q)) : ∃ S : SeifertFibration (LensSpace p q),
      Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ) ∧ S.regularPartᶜ.Subsingleton ∧
        ∃ (k : ℤ) (φ : ℂ × Circle → LensSpace p q), S.IsTube k q φ := by
  have := hM.t2Space
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp
  have hf : IsQuotientMap (LensSpace.mk p q) := isQuotientMap_quotient_mk'
  have hfo : IsOpenMap (LensSpace.mk p q) :=
    ComplexSphere.isOpenMap_of_cyclic hf (LensSpace.mk_eq_mk_iff p q)
  have : CompactSpace (LensSpace p q) := ComplexSphere.compactSpace_of_isQuotientMap hf
  have hval : ∀ x, baseMap p q (LensSpace.mk p q x) = baseValue q x := fun x => rfl
  -- the tube around the exceptional fibre
  obtain ⟨s, r, hsr⟩ := id hpq
  obtain ⟨φ, hφ, hφv⟩ := exists_tube (m := r) hf.continuous hfo hp hζ (a := 1) (b := q) hpq
    (Int.modEq_iff_dvd.2 ⟨s, by linear_combination -hsr⟩)
    (by simpa only [one_mul] using LensSpace.mk_eq_mk_iff p q)
  have hcov : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 → LensSpace.mk p q x ∈ range φ := by
    intro x hx
    obtain ⟨⟨ξ, v⟩, rfl⟩ : x ∈ range (point r) := by rwa [range_point]
    exact ⟨_, hφv ξ v⟩
  have hT : IsTubeOver (baseMap p q) s q φ ((↑) : ℂ → OnePoint ℂ) := by
    refine ⟨hφ, ⟨p, r, by linear_combination hsr⟩, hq, OnePoint.coe_injective, ?_, ?_⟩
    · rintro ⟨ξ, u⟩
      obtain ⟨v, rfl⟩ := exists_zpow_eq (Int.natCast_ne_zero.2 hp) u
      have h1 : (point r (ξ, v) : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 :=
        mul_ne_zero (scale_coe_ne_zero _) (Circle.coe_ne_zero _)
      rw [zpow_natCast, hφv, hval, baseValue, if_neg h1, norm_point_one, point_zero, point_one]
      refine congrArg _ ?_
      have hv : (((v ^ r : Circle) : ℂ)) ^ q = v * ((v ^ p) ^ (-s) : Circle) := by
        rw [← Circle.coe_pow, ← Circle.coe_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast v p,
          ← zpow_mul, ← zpow_one_add]
        congr 2
        linear_combination hsr
      have hc : (scale ξ : ℂ) ^ q = scale ξ * (scale ξ : ℂ) ^ (q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq)]
      have h2 := scale_coe_ne_zero ξ
      have h3 := Circle.coe_ne_zero v
      rw [tubeProj, mul_pow, mul_pow, hv, hc]
      field_simp
    · intro y ξ hy
      obtain ⟨x, rfl⟩ := hf.surjective y
      refine hcov x fun h => ?_
      rw [hval, baseValue, if_pos h] at hy
      exact OnePoint.infty_ne_coe ξ hy
  -- the tube around the other core
  obtain ⟨ψ, hψ, hψv⟩ := exists_tube (m := q) (f := LensSpace.mk p q ∘ ComplexSphere.swap)
    (hf.continuous.comp ComplexSphere.swap.continuous)
    (hfo.comp ComplexSphere.swap.isOpenMap) hp hζ (a := q) (b := 1) isCoprime_one_right
    (by rw [mul_one]) (fun x y => by
      rw [Function.comp_apply, Function.comp_apply, LensSpace.mk_eq_mk_iff]
      simp only [ComplexSphere.swap_zero, ComplexSphere.swap_one, one_mul]
      exact exists_congr fun k => and_comm)
  have hcov' : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 → LensSpace.mk p q x ∈ range ψ := by
    intro x hx
    obtain ⟨⟨ξ, v⟩, h⟩ : ComplexSphere.swap x ∈ range (point q) := by
      rw [range_point, mem_ofPred_eq, ComplexSphere.swap_one]
      exact hx
    refine ⟨_, (hψv ξ v).trans ?_⟩
    rw [Function.comp_apply, h, ComplexSphere.swap_swap]
  have hψb : ∀ a, baseMap p q (ψ a) = sphereInv (stretch q a.1 : ℂ) := by
    rintro ⟨ξ, u⟩
    obtain ⟨v, rfl⟩ := exists_zpow_eq (Int.natCast_ne_zero.2 hp) u
    rw [zpow_natCast, hψv, Function.comp_apply, hval, baseValue, ComplexSphere.swap_zero,
      ComplexSphere.swap_one, point_zero, point_one]
    have h2 := scale_coe_ne_zero ξ
    by_cases hξ : ξ = 0
    · simp [hξ, stretch]
    have hst : stretch q ξ ≠ 0 :=
      mul_ne_zero hξ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)))
    rw [if_neg (mul_ne_zero h2 (mul_ne_zero hξ (Circle.coe_ne_zero _))), sphereInv_coe_of_ne hst]
    refine congrArg _ ?_
    have hc : (scale ξ : ℂ) ^ q = scale ξ * (scale ξ : ℂ) ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq)]
    have h3 := Circle.coe_ne_zero v
    have h4 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (scale_pos ξ).le, Complex.ofReal_mul, mul_pow, hc, stretch]
    rw [zpow_natCast, Circle.coe_pow]
    field_simp
  have hstc : Continuous fun ξ : ℂ => sphereInv (stretch q ξ : ℂ) :=
    continuous_sphereInv.comp (OnePoint.continuous_coe.comp
      (continuous_id.mul ((Complex.continuous_ofReal.comp continuous_norm).pow _)))
  have hT' : ∀ c : ℂ, IsTubeOver (baseMap p q) 0 1 (fun a => ψ (a.1 + c, a.2))
      fun ξ => sphereInv (stretch q (ξ + c) : ℂ) := by
    intro c
    let e : ℂ × Circle ≃ₜ ℂ × Circle := (Homeomorph.addRight c).prodCongr (Homeomorph.refl Circle)
    refine ⟨hψ.comp e.isOpenEmbedding, by simpa using isCoprime_one_right, one_ne_zero, ?_, ?_, ?_⟩
    · exact sphereInvHomeomorph.injective.comp (OnePoint.coe_injective.comp
        ((stretch_injective hq).comp (add_left_injective c)))
    · intro a
      rw [hψb]
      simp [tubeProj]
    · intro y ξ hy
      obtain ⟨x, rfl⟩ := hf.surjective y
      suffices LensSpace.mk p q x ∈ range ψ by
        obtain ⟨a, ha⟩ := this
        exact ⟨e.symm a, by rw [← ha]; exact congrArg ψ (e.apply_symm_apply a)⟩
      refine hcov' x fun h => ?_
      have h1 : (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := fun h1 => by
        have := ComplexSphere.norm_sq_add x
        simp [h, h1] at this
      rw [hval, baseValue, if_neg h1, h, zero_pow hq, zero_div] at hy
      by_cases h0 : stretch q (ξ + c) = 0
      · rw [h0, sphereInv_zero] at hy
        exact OnePoint.infty_ne_coe _ hy.symm
      · rw [sphereInv_coe_of_ne h0] at hy
        exact inv_ne_zero h0 (OnePoint.coe_injective hy).symm
  -- every point is over the centre of a tube
  have hloc : ∀ y, ∃ (k : ℤ) (n : ℕ) (φ : ℂ × Circle → LensSpace p q) (j : ℂ → OnePoint ℂ),
      IsTubeOver (baseMap p q) k n φ j ∧ Continuous j ∧ baseMap p q y = j 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hf.surjective y
    by_cases h : (x : EuclideanSpace ℂ (Fin 2)) 0 = 0
    · refine ⟨_, _, _, _, hT, OnePoint.continuous_coe, ?_⟩
      have h1 : (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := fun h1 => by
        have := ComplexSphere.norm_sq_add x
        simp [h, h1] at this
      rw [hval, baseValue, if_neg h1, h, zero_pow hq, zero_div]
    · obtain ⟨⟨c, u⟩, hc⟩ := hcov' x h
      exact ⟨_, _, _, _, hT' c, hstc.comp (continuous_add_const c), by rw [← hc, hψb, zero_add]⟩
  have hΨc : Continuous (baseMap p q) := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨k, n, χ, j, hχ, hj, hy⟩ := hloc y
    obtain ⟨w, rfl⟩ := hχ.exists_of_apply_eq_zero hy
    refine hχ.isOpenEmbedding.continuousAt_iff.1 ?_
    rw [show baseMap p q ∘ χ = j ∘ tubeProj k n from funext hχ.apply_eq]
    exact (hj.comp continuous_tubeProj).continuousAt
  have hΨs : Function.Surjective (baseMap p q) := fun b => by
    induction b using OnePoint.rec with
    | infty => exact ⟨ψ (0, 1), by rw [hψb]; simp [stretch]⟩
    | coe ξ =>
      obtain ⟨a, ha⟩ := tubeProj_surjective (p := s) hq ξ
      exact ⟨φ a, by rw [hT.apply_eq, ha]⟩
  obtain ⟨S, hS, hB⟩ := exists_seifertFibration_of_isTubeOver hM hΨc hΨs fun y => by
    obtain ⟨k, n, χ, j, hχ, -, hy⟩ := hloc y
    exact ⟨k, n, χ, j, hχ, hy⟩
  refine ⟨S, hB, fun b hb b' hb' => ?_, _, _, hT.isTube hS⟩
  -- the points off the second tube form one fibre
  have hreg : ∀ b ∈ S.regularPartᶜ,
      ∃ y, S.fibreMk y = b ∧ baseMap p q y = ((0 : ℂ) : OnePoint ℂ) := by
    intro b hb
    obtain ⟨y, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨x, rfl⟩ := hf.surjective y
    refine ⟨_, rfl, ?_⟩
    have h : (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
      by_contra h
      obtain ⟨⟨c, u⟩, hc⟩ := hcov' x h
      have := ((hT' c).isTube hS).mem_regularPart (0, u)
      rw [zero_add, hc] at this
      exact hb this
    have h1 : (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := fun h1 => by
      have := ComplexSphere.norm_sq_add x
      simp [h, h1] at this
    rw [hval, baseValue, if_neg h1, h, zero_pow hq, zero_div]
  obtain ⟨y, rfl, hy⟩ := hreg b hb
  obtain ⟨y', rfl, hy'⟩ := hreg b' hb'
  exact Quotient.sound (by rw [hS]; exact hy.trans hy'.symm)

/-- **The fibration of a lens space.**  For `q ≥ 1` the lens space `L(p, q)` is Seifert fibred
over the sphere with at most one exceptional fibre. -/
theorem exists_seifertFibration (hp : p ≠ 0) (hq : q ≠ 0) (hpq : IsCoprime (p : ℤ) (q : ℤ))
    (hM : IsOrientableManifold (LensSpace p q)) : ∃ S : SeifertFibration (LensSpace p q),
      Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ) ∧ S.regularPartᶜ.ncard ≤ 1 := by
  obtain ⟨S, hB, hS, -⟩ := exists_seifertFibration_isTube hp hq hpq hM
  exact ⟨S, hB, (Set.ncard_le_one hS.finite).2 hS⟩

end LensFibration

/-- The product of a closed surface and the circle is Seifert fibred over the surface without
exceptional fibres. -/
theorem exists_seifertFibration_prod_circle {F : Type*} [TopologicalSpace F] [CompactSpace F]
    [T2Space F] (hF : ∀ x : F, ∃ j : ℂ → F, IsOpenEmbedding j ∧ j 0 = x)
    (hM : IsOrientableManifold (F × Circle)) : ∃ S : SeifertFibration (F × Circle),
      Nonempty (Quotient S.fibres ≃ₜ F) ∧ S.regularPart = univ := by
  have hT : ∀ {j : ℂ → F}, IsOpenEmbedding j →
      IsTubeOver (Prod.fst : F × Circle → F) 0 1 (Prod.map j id) j := fun hj =>
    ⟨hj.prodMap .id, by simpa using isCoprime_one_right, one_ne_zero, hj.injective,
      fun a => by simp [tubeProj], fun x ξ h => ⟨(ξ, x.2), Prod.ext h.symm rfl⟩⟩
  obtain ⟨S, hS, hB⟩ := exists_seifertFibration_of_isTubeOver hM continuous_fst
    (Prod.fst_surjective (β := Circle)) fun x => by
      obtain ⟨j, hj, hx⟩ := hF x.1
      exact ⟨_, _, _, _, hT hj, hx.symm⟩
  refine ⟨S, hB, eq_univ_of_forall fun b => ?_⟩
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨j, hj, hx⟩ := hF x.1
  have := ((hT hj).isTube hS).mem_regularPart (0, x.2)
  rwa [Prod.map_apply, hx] at this

end FurtherTheory
