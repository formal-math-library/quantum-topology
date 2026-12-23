/-
The homology class of a closed curve in a lens space, read from a lift to the sphere.
-/
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass

/-!
# Closed curves in a lens space and their lifts

A closed curve in a lens space `L(p, q)` lifts to a path in the sphere whose end is the image of its
start under a power of the generator `(z, w) ↦ (ζ z, ζ ^ q w)` of the deck group.
-/

open Metric MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DualKnot

section Covering

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {G : Type*} [Group G]
  [MulAction G S] {π : S → X}

/-- Let `π` be a quotient covering map with simply connected total space.  An element of the
fundamental group of the base, whose monodromy is `g`, represents every closed curve that has a lift
from some point `y` to `g • y`. -/
theorem representsLoop_of_lift [SimplyConnectedSpace S] (hπ : IsQuotientCoveringMap π G) (e : S)
    (τ : FundamentalGroup X (π e)) (g : G)
    (hτ : hπ.fundamentalGroupToMulOpposite ⟨e, rfl⟩ τ = op g) (c : C(Circle, X))
    (Γ : C(unitInterval, S))
    (hΓ : ∀ s, π (Γ s) = c (Circle.exp (2 * Real.pi * s))) (hg : Γ 1 = g • Γ 0) :
    FundamentalGroup.RepresentsLoop τ c := by
  have h0 : π (Γ 0) = c 1 := by simpa using hΓ 0
  have h1 : π (Γ 1) = c 1 := by simpa [Circle.exp_two_pi] using hΓ 1
  let D : Path e (Γ 0) := PathConnectedSpace.somePath e (Γ 0)
  let Q : Path (π e) (c 1) := (D.map hπ.continuous).cast rfl h0.symm
  refine ⟨Q, hπ.fundamentalGroupToMulOpposite_injective ⟨Γ 0, h0⟩ ?_⟩
  have R : hπ.fundamentalGroupToMulOpposite ⟨Γ 0, h0⟩ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c))) = op g := by
    rw [hπ.fundamentalGroupToMulOpposite_apply_eq_Iff]
    let P : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
    have := hπ.isCoveringMap.monodromy_eq_of_map_eq
      (γ := Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c)) (ex := ⟨Γ 0, h0⟩)
      (ey := ⟨Γ 1, h1⟩) (Path.Homotopic.Quotient.mk P) (by
        refine congrArg Path.Homotopic.Quotient.mk ?_
        ext s
        exact hΓ s)
    rw [this]
    exact hg.symm
  rw [R, hπ.fundamentalGroupToMulOpposite_apply_eq_Iff]
  have hQ : hπ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk Q) ⟨e, rfl⟩ = ⟨Γ 0, h0⟩ :=
    hπ.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩) (ey := ⟨Γ 0, h0⟩)
      (Path.Homotopic.Quotient.mk D) rfl
  have hQ' : hπ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk Q.symm) ⟨Γ 0, h0⟩ =
      ⟨e, rfl⟩ :=
    hπ.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨Γ 0, h0⟩) (ey := ⟨e, rfl⟩)
      (Path.Homotopic.Quotient.mk D.symm) rfl
  change _ = (hπ.isCoveringMap.monodromy ((Path.Homotopic.Quotient.mk Q.symm).trans
    (Path.Homotopic.Quotient.trans τ (Path.Homotopic.Quotient.mk Q))) ⟨Γ 0, h0⟩ : S)
  rw [IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply, hQ']
  rw [hπ.fundamentalGroupToMulOpposite_apply_eq_Iff] at hτ
  have e1 : hπ.isCoveringMap.monodromy τ ⟨e, rfl⟩ = hπ.toPermFiber (π e) g ⟨e, rfl⟩ :=
    Subtype.ext hτ.symm
  rw [e1, hπ.monodromy_toPermFiber, hQ]
  rfl

end Covering

/-- A periodic curve is a curve of the circle. -/
theorem exists_circle_curve {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ c : C(Circle, X), ∀ t : ℝ, c (Circle.exp t) = f t := by
  have hc : Continuous (hp.lift : AddCircle (2 * Real.pi) → X) := continuous_quot_lift _ hf
  refine ⟨⟨hp.lift ∘ AddCircle.homeomorphCircle'.symm,
    hc.comp AddCircle.homeomorphCircle'.symm.continuous⟩, fun t => ?_⟩
  change hp.lift (AddCircle.homeomorphCircle'.symm
    (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)))) = f t
  rw [Homeomorph.symm_apply_apply]
  rfl

section Lens

open Manifold3 StandardForms.Blanchfield

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p : ℕ} {q : ℤ} {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- The point `(0, e^{it})` of the sphere. -/
def corePoint (t : ℝ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk 0 (Circle.exp t) (by simp)

theorem continuous_corePoint : Continuous corePoint := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp ?_) _
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_subtype_val.comp Circle.exp.continuous

theorem eq_corePoint {t : ℝ} {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : (x : EuclideanSpace ℂ (Fin 2)) 1 = Circle.exp t) : x = corePoint t := by
  have h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
    have h1 : ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere x, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  rw [hx, Circle.norm_coe, one_pow, add_eq_right, sq_eq_zero_iff, norm_eq_zero] at h
  exact ComplexSphere.ext h hx

/-- The core curve of the second solid torus of a lens space. -/
theorem exists_coreCurve (h : IsLensSpaceProjection I p q π) (hp : 0 < p) :
    ∃ b : C(Circle, M), ∀ t : ℝ, b (Circle.exp t) = π (corePoint (t / p)) := by
  refine exists_circle_curve (h.continuous.comp (continuous_corePoint.comp (by fun_prop)))
    fun t => ?_
  obtain ⟨a, b, hab⟩ := h.isCoprime hp
  have hζ := Circle.exp_two_pi_div_pow_self p
  refine ((h.eq_iff_exists_zpow _ _).2 ⟨b, by simp [corePoint], ?_⟩).symm
  have e : Circle.exp (2 * Real.pi / p) ^ (q * b) = Circle.exp (2 * Real.pi / p) := by
    rw [show q * b = 1 - (p : ℤ) * a by linarith, zpow_sub, zpow_mul, zpow_natCast, hζ, one_zpow,
      zpow_one, inv_one, mul_one]
  rw [e, corePoint, corePoint, ComplexSphere.mk_one, ComplexSphere.mk_one, add_div, Circle.exp_add,
    Circle.coe_mul, mul_comm]

/-- **The homology class of a closed curve of a lens space, read from a lift.**  If the end of a
lift is the image of its start under the `a`-th power of `(z, w) ↦ (ζ z, ζ ^ q w)`, the class of the
curve is `q a` times that of the core `z = 0`. -/
theorem curveClass_eq_zsmul_iff (h : IsLensSpaceProjection I p q π) (hp : 0 < p)
    {b c : C(Circle, M)} (hb : ∀ t : ℝ, b (Circle.exp t) = π (corePoint (t / p))) {k a : ℤ}
    (Γ : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
    (hΓ : ∀ s, π (Γ s) = c (Circle.exp (2 * Real.pi * s)))
    (ha : Γ 1 = ComplexSphere.rot (Circle.exp (2 * Real.pi / p) ^ a)
      (Circle.exp (2 * Real.pi / p) ^ (q * a)) (Γ 0)) :
    curveClass c = k • curveClass b ↔ q * a ≡ k [ZMOD p] := by
  have hpq := h.isCoprime hp
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  set ζ := Circle.exp (2 * Real.pi / p) with hζdef
  let _ : MulAction (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ComplexSphere.cyclicMulAction ζ q
  have hq : IsQuotientCoveringMap π (Subgroup.zpowers ζ) :=
    ComplexSphere.isQuotientCoveringMap_of_cyclic h.isQuotientMap hζ hp hpq h.eq_iff_exists_zpow
  have := ComplexSphere.simplyConnectedSpace
  have : PathConnectedSpace M := h.2.1.pathConnectedSpace h.continuous
  obtain ⟨r, q', hr⟩ := hpq
  let g : Subgroup.zpowers ζ := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  have hg : ∀ {i j : ℤ}, g ^ i = g ^ j ↔ i ≡ j [ZMOD p] := fun {i j} => by
    rw [Int.modEq_iff_dvd, ← hζ.zpow_eq_one_iff_dvd, zpow_sub, mul_inv_eq_one, eq_comm]
    exact Subtype.ext_iff
  have hsmul : ∀ (i : ℤ) x, g ^ i • x = ComplexSphere.rot (ζ ^ i) (ζ ^ (q * i)) x := fun i x => by
    rw [mul_comm, zpow_mul]
    rfl
  let e := corePoint 0
  let ψ := hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩
  obtain ⟨τ, hτ⟩ := hq.fundamentalGroupToMulOpposite_surjective ⟨e, rfl⟩ (op (g ^ q'))
  have hτm : ∀ m : ℤ, ψ (τ ^ m) = op (g ^ (q' * m)) := fun m => by
    rw [map_zpow, hτ, ← op_zpow, ← zpow_mul]
  have hbτ : FundamentalGroup.RepresentsLoop τ b := by
    refine representsLoop_of_lift hq e τ (g ^ q') hτ b
      ⟨fun s => corePoint (2 * Real.pi * s / p), continuous_corePoint.comp (by fun_prop)⟩
      (fun s => (hb _).symm) ?_
    rw [hsmul]
    refine ((ComplexSphere.rot_eq_iff).2 ⟨by simp [corePoint], ?_⟩).symm
    rw [show q * q' = 1 - (p : ℤ) * r by linarith, zpow_sub, zpow_mul, zpow_natCast, hζ.pow_eq_one,
      one_zpow, zpow_one, inv_one, mul_one]
    simp [corePoint, hζdef]
  have hcτ : FundamentalGroup.RepresentsLoop (τ ^ (q * a)) c := by
    refine representsLoop_of_lift hq e _ (g ^ a) ((hτm _).trans (congrArg op ?_)) c Γ hΓ
      (ha.trans (hsmul a _).symm)
    exact hg.2 (Int.modEq_iff_dvd.2 ⟨r * a, by linear_combination (-a) * hr⟩)
  have Hb := curveClass_eq_hurewicz hbτ
  have Hc := curveClass_eq_hurewicz hcτ
  rw [Hb, Hc, ← map_zsmul, (Hurewicz.hurewiczAddEquiv _ _).injective.eq_iff, ← ofMul_zpow,
    ← map_zpow]
  constructor
  · intro H
    have H' := congrArg (Abelianization.lift ψ) (Additive.ofMul.injective H)
    rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of, hτm, hτm] at H'
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.1 ((hg.1 (op_injective H')).mul_left q)
    exact Int.modEq_iff_dvd.2 ⟨w + r * (k - q * a), by
      linear_combination hw - (k - q * a) * hr⟩
  · intro H
    rw [hq.fundamentalGroupToMulOpposite_injective ⟨e, rfl⟩
      (((hτm _).trans (congrArg op (hg.2 (H.mul_left q')))).trans (hτm k).symm)]

end Lens

end Published2.Links.DualKnot

end
