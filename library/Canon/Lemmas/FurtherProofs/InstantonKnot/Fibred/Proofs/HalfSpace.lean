/-
Maps of closed three-manifolds to the circle, with charts in the half-space.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold3.ThurstonNorm.Proofs.FibreEuler
import Canon.Manifold3.ThurstonNorm.Proofs.Forward
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibred
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Basic

/-!
# Maps to the circle over charts in the half-space

Thurston's norm is studied on manifolds with charts in the half-space.  A closed three-manifold is
one.  A smooth map to the circle without critical points has a fibre whose complexity is the norm of
the class; and a map in a fibred class is homotopic to such a map.

## Main definitions and results

* `FurtherProofs.PropertyP.IsCircleMap.inCircle`, `FurtherProofs.PropertyP.IsCircleMap.toClass`
* `FurtherProofs.PropertyP.IsCircleMap.exists_angularSpeed_pos_iff`
* `FurtherProofs.PropertyP.IsCircleMap.thurstonNormOfHom_toClass`
* `FurtherProofs.PropertyP.IsCircleMap.exists_eq_mul_exp_of_class`
* `FurtherProofs.PropertyP.IsCircleMap.isFibredMap_of_fibersOverCircle`
-/

noncomputable section

open Set Function Topology Complex AlgebraicTopology
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP.IsCircleMap

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E : N → ℂ} (hE : IsCircleMap E)

/-- A smooth map to the circle, on the manifold charted over the half-space. -/
def inCircle : C(Manifold.OverHalfSpace 3 N, Circle) where
  toFun y := ⟨E ((Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm y),
    mem_sphere_zero_iff_norm.2 (hE.norm_eq_one _)⟩
  continuous_toFun := (hE.contMDiff.continuous.comp
    (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.continuous).subtype_mk _

/-- The map is smooth. -/
theorem contMDiff_inCircle : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (hE.inCircle y : ℂ) :=
  hE.contMDiff.comp (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.contMDiff

/-- The map at a point of the manifold itself. -/
theorem coe_inCircle_apply (x : N) :
    (hE.inCircle (Manifold.OverHalfSpace.diffeomorph 3 N ∞ x) : ℂ) = E x :=
  congrArg E ((Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm_apply_apply x)

/-- The fibres are those of the map of the manifold itself. -/
def fibreHomeomorph (z : Circle) : ↥(hE.inCircle ⁻¹' {z}) ≃ₜ {x | E x = z} :=
  (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.toHomeomorph.subtype fun _ => Circle.ext_iff

/-- Some tangent vector has positive angular speed exactly where the derivative is not zero. -/
theorem exists_angularSpeed_pos_iff {y : Manifold.OverHalfSpace 3 N} :
    (∃ Y : EuclideanSpace ℝ (Fin 3), 0 < Circle.angularSpeed (𝓡∂ 3) hE.inCircle y Y) ↔
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E ((Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm y) ≠ 0 := by
  set Φ := (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm
  have hL := (hE.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ (Φ y)).hasMFDerivAt
  have hΦ := (Φ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ y).hasMFDerivAt
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (Φ y)
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 3) (𝓡 3) Φ y
  have key : ∀ Y : EuclideanSpace ℝ (Fin 3),
      Circle.angularSpeed (𝓡∂ 3) hE.inCircle y Y = (conj (E (Φ y)) * L (P Y)).im := fun Y => by
    have hre : Circle.realDifferential (𝓡∂ 3) (fun z => (hE.inCircle z : ℂ).re) y Y =
        (L (P Y)).re :=
      DFunLike.congr_fun (reCLM.hasFDerivAt.hasMFDerivAt.comp y (hL.comp y hΦ)).mfderiv Y
    have him : Circle.realDifferential (𝓡∂ 3) (fun z => (hE.inCircle z : ℂ).im) y Y =
        (L (P Y)).im :=
      DFunLike.congr_fun (imCLM.hasFDerivAt.hasMFDerivAt.comp y (hL.comp y hΦ)).mfderiv Y
    rw [Circle.angularSpeed, hre, him, mul_im, conj_re, conj_im, neg_mul, ← sub_eq_add_neg]
    rfl
  refine ⟨fun ⟨Y, hY⟩ h => ?_, fun h => ?_⟩
  · rw [key, show L = 0 from h, zero_apply, mul_zero, zero_im] at hY
    exact hY.false
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h0
    exact h (ContinuousLinearMap.ext h0)
  obtain ⟨Y, hY⟩ : ∃ Y, P Y = v := ((Φ.isLocalDiffeomorph y).bijective_mfderiv (by simp)).2 v
  have h1 : Circle.angularSpeed (𝓡∂ 3) hE.inCircle y Y ≠ 0 := fun h1 => by
    rw [key, hY] at h1
    exact (mul_eq_zero.1 (Complex.ext (re_conj_mul_eq_zero hE.norm_eq_one hL v) h1)).elim
      ((map_ne_zero _).2 (norm_pos_iff.1 (hE.norm_eq_one (Φ y) ▸ one_pos))) hv
  rcases h1.lt_or_gt with h2 | h2
  · refine ⟨(-1 : ℝ) • Y, ?_⟩
    rw [Circle.angularSpeed_smul]
    linarith
  · exact ⟨Y, h2⟩

/-- The class of the map on fundamental groups. -/
def toClass (x₀ : Manifold.OverHalfSpace 3 N) :
    FundamentalGroup (Manifold.OverHalfSpace 3 N) x₀ →* Multiplicative ℤ :=
  (Circle.windingNumber (hE.inCircle x₀)).comp (FundamentalGroup.map hE.inCircle x₀)

/-- **The complexity of the fibre of a map without critical points** is the norm of its class, if
it is not negative. -/
theorem thurstonNormOfHom_toClass [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡 3) N) (h : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0)
    (x₀ : Manifold.OverHalfSpace 3 N) :
    Manifold3.thurstonNormOfHom (hE.toClass x₀) = (complexity E).toNat := by
  obtain ⟨v, hv, htan, hpos⟩ := Circle.exists_field_angularSpeed_pos hE.contMDiff_inCircle
    fun y => (hE.exists_angularSpeed_pos_iff.2 (h _)).imp fun _ hY =>
      ⟨fun hy => absurd hy (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
        BoundarylessManifold.isInteriorPoint), hY⟩
  obtain ⟨χ, hχ, hnorm, -⟩ := Manifold3.exists_hasEulerChar_fibre
    (Manifold.OverHalfSpace.orientation 3 o) hE.contMDiff_inCircle hv htan hpos
    (φ := hE.toClass x₀) (fun _ => rfl) 1
  rw [hnorm, complexity, ← hχ.eulerCharacteristic_eq, ← eulerCharacteristic_eq_other,
    eulerCharacteristic_eq_of_homeomorph (hE.fibreHomeomorph 1)]
  rfl

/-- A smooth map to the circle in the class of `E` is `E` times the exponential of a function. -/
theorem exists_eq_mul_exp_of_class [ConnectedSpace N] {x₀ : Manifold.OverHalfSpace 3 N}
    {g : C(Manifold.OverHalfSpace 3 N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (h : ∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = hE.toClass x₀ γ) :
    ∃ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ x, (g (Manifold.OverHalfSpace.diffeomorph 3 N ∞ x) : ℂ) = E x * Complex.exp (u x * I) := by
  have : LocallyPathConnectedSpace (Manifold.OverHalfSpace 3 N) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  have : PathConnectedSpace (Manifold.OverHalfSpace 3 N) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hwn : ∀ z (δ : FundamentalGroup Circle z),
      Circle.windingNumber z δ = Circle.fundamentalGroupEquiv z δ :=
    Circle.ofAdd_round_monodromy_exp
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_forall_map_eq_one (g * hE.inCircle⁻¹) x₀ fun γ => by
    apply (Circle.fundamentalGroupEquiv ((g * hE.inCircle⁻¹) x₀)).injective
    rw [Circle.fundamentalGroupEquiv_map_mul, Circle.fundamentalGroupEquiv_map_inv', ← hwn,
      ← hwn, h γ]
    exact (mul_inv_cancel _).trans (map_one _).symm
  let Φ := Manifold.OverHalfSpace.diffeomorph 3 N ∞
  have h1 : ∀ x, (g (Φ x) : ℂ) = E x * Complex.exp (L (Φ x) * I) := fun x => by
    have h2 : g (Φ x) = hE.inCircle (Φ x) * Circle.exp (L (Φ x)) := by
      rw [hL]
      exact (mul_inv_cancel_comm_assoc _ _).symm
    rw [h2, Circle.coe_mul, Circle.coe_exp, hE.coe_inCircle_apply]
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => L (Φ x) / (2 * Real.pi) :=
    Manifold.contMDiff_of_contMDiff_exp (𝓡 3) (by fun_prop) <| by
      refine (hE.star.mul ⟨hg.comp Φ.contMDiff, fun x => Circle.norm_coe _⟩).contMDiff.congr
        fun x => ?_
      have h4 : conj (E x) * E x = 1 := by rw [conj_mul', hE.norm_eq_one, ofReal_one, one_pow]
      rw [comp_apply, h1, ← mul_assoc, h4, one_mul]
      congr 1
      push_cast
      field_simp
  exact ⟨fun x => L (Φ x), ((contMDiff_const (c := 2 * Real.pi)).mul h3).congr fun x =>
    (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm, h1⟩

/-- **A map in a fibred class** is homotopic to a map without critical points, if its fibre is no
more complex than the norm of the class. -/
theorem isFibredMap_of_fibersOverCircle [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡 3) N) {x₀ : Manifold.OverHalfSpace 3 N}
    (h : Manifold3.FibersOverCircle (hE.toClass x₀)) (hc : 0 < complexity E)
    (hle : ((complexity E).toNat : ℕ∞) ≤ Manifold3.thurstonNormOfHom (hE.toClass x₀)) :
    InstantonKnot.IsFibredMap E := by
  obtain ⟨g, hg, v, -, -, hpos, hgw⟩ := Manifold3.exists_forward_of_isSmoothlyFibred
    (Manifold3.isSmoothlyFibred_of_fibersOverCircle h)
  obtain ⟨u, hu, hgu⟩ := hE.exists_eq_mul_exp_of_class hg hgw
  have hA : IsCircleMap fun x => E x * Complex.exp (u x * I) := hE.mul (.exp hu)
  have hAg : hA.inCircle = g := ContinuousMap.ext fun y => Circle.ext (by
    refine (hgu _).symm.trans ?_
    rw [Diffeomorph.apply_symm_apply])
  have hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => E y * Complex.exp (u y * I)) x ≠ 0 :=
    fun x => by
    have h1 := hA.exists_angularSpeed_pos_iff.1 ⟨_, hAg ▸ hpos
      (Manifold.OverHalfSpace.diffeomorph 3 N ∞ x)⟩
    rwa [Diffeomorph.symm_apply_apply] at h1
  have hnorm := hA.thurstonNormOfHom_toClass o hreg x₀
  have hcl : hA.toClass x₀ = hE.toClass x₀ := by
    subst hAg
    exact MonoidHom.ext hgw
  refine ⟨u, hu, hreg, ?_⟩
  rw [← hcl, hnorm, Nat.cast_le] at hle
  omega

end FurtherProofs.PropertyP.IsCircleMap

end
