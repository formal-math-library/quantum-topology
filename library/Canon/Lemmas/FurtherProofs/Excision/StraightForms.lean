/-
The two-form of a field which is straight near tori.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Join.AreaForm
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldDual
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Basic

/-!
# Straight fields near tori

An almost complex structure on a standard excision cobordism is a product near the core of the neck.
So the unit vector field which it gives on the slices has the direction of the height near the two
tori.  Then its two-form on the cylinder is the area form of the torus along short collars of the
tori, up to positive factors.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField.exists_mfderiv_eq`: the
  direction of the field.
* `FarTopology.Excision.TorusExcision.exists_isPulledBackAt_tube`: its two-form.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace (Cover lift proj proj_lift)
open FurtherProofs.InstantonKnot (cylinderTurn MetricFrame)

noncomputable section

namespace FarTopology.Excision.TorusExcision

/-- The dual two-form of the first row of a matrix. -/
private theorem smul_areaForm {B : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ} {s : ℝ} (hs : s ≠ 0)
    (h : ∀ j, B 0 j = s * v j) : (B.det / s) • areaForm =
      cylinderTurn B * dualForm (fun j => -v j) * (cylinderTurn B)ᵀ := by
  have h1 : cylinderTurn B = !![1, 0, 0, 0; 0, B 0 0, B 0 1, B 0 2; 0, B 1 0, B 1 1, B 1 2;
      0, B 2 0, B 2 1, B 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : B.det / s = v 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
      v 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) + v 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
    rw [Matrix.det_fin_three, h, h, h]
    field_simp
    ring
  rw [h1, h2, h, h, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [areaForm, dualForm, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {g : BifoldMetric A} {J : ComplexField g}
  {a : TwistedFloerData X (dualClasses D.tori)}

/-- The derivative of the neck along the plane, off the tori. -/
private theorem mfderiv_neck (θ : Circle × Circle) {u : ℂ} {s : ℝ} (hs : s ≠ 0)
    (hu : u ^ 2 = s * Complex.I) {k : Fin 2} (hk : (if 0 < u.im then 0 else 1) = k) (c : ℂ) :
    mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck (θ, u) ((0, 0), c) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body (0, D.collar k (θ, s)) ((2 * u * c).re,
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s)
          ((0, 0), (2 * u * c).im)) := by
  have h1 : (u ^ 2).re = 0 ∧ (u ^ 2).im = s := by simp [hu]
  have hu0 : u.im ≠ 0 := fun h => hs (by rw [← h1.2]; simp [sq, h])
  -- the square
  have h2 : HasFDerivAt (fun z : ℂ => z ^ 2) (ContinuousLinearMap.mul ℝ ℂ (2 * u)) u :=
    ((hasDerivAt_pow 2 u).hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext; simp [mul_comm])
  have h3 (L : ℂ →L[ℝ] ℝ) := (L.hasFDerivAt.comp u h2).hasMFDerivAt.comp (θ, u)
    (hasMFDerivAt_snd (I := (𝓡 1).prod (𝓡 1)) (I' := 𝓘(ℝ, ℂ)) (θ, u))
  have h4 := (D.isCollarPair.1 k).2.1.mdifferentiable (by simp) (θ, s)
  have h5 : HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, (u ^ 2).im)
    (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s)) := by
    rw [h1.2]
    exact h4.hasMFDerivAt
  have h6 := h5.comp (θ, u) ((hasMFDerivAt_fst (I := (𝓡 1).prod (𝓡 1)) (I' := 𝓘(ℝ, ℂ))
    (θ, u)).prodMk (h3 Complex.imCLM))
  have h7 := (h3 Complex.reCLM).prodMk h6
  have hy : D.collar k (θ, s) ∉ D.tori := D.isCollarPair.notMem_coreTori k θ hs
  have h8 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body ((u ^ 2).re, D.collar k (θ, (u ^ 2).im))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body (0, D.collar k (θ, s))) := by
    rw [h1.1, h1.2]
    exact ((S.isLocalDiffeomorphOn_body ⟨(0, D.collar k (θ, s)), trivial, hy⟩).contMDiffAt
      |>.mdifferentiableAt (by simp)).hasMFDerivAt
  have h9 : S.neck =ᶠ[𝓝 (θ, u)] fun q => S.body ((q.2 ^ 2).re, D.collar k (q.1, (q.2 ^ 2).im)) := by
    have h10 : ∀ᶠ z in 𝓝 u, (z ^ 2).im ≠ 0 ∧ (0 < z.im ↔ 0 < u.im) := by
      have h11 : ∀ᶠ z in 𝓝 u, (z ^ 2).im ≠ 0 := (Complex.continuous_im.comp
        (continuous_pow 2)).continuousAt.eventually_ne (h1.2.trans_ne hs)
      rcases hu0.lt_or_gt with h | h
      · filter_upwards [h11, Complex.continuous_im.continuousAt.eventually_lt_const h] with z hz hz'
        exact ⟨hz, iff_of_false hz'.not_gt h.not_gt⟩
      · filter_upwards [h11, Complex.continuous_im.continuousAt.eventually_const_lt h] with z hz hz'
        exact ⟨hz, iff_of_true hz' h⟩
    filter_upwards [(continuous_snd.tendsto (θ, u)).eventually h10] with q hq
    rw [← hk, S.neck_eq q.1 q.2 hq.1]
    simp only [hq.2]
  have h10 := (h8.comp (θ, u) h7).congr_of_eventuallyEq h9
  rw [h10.mfderiv]
  rfl

/-- The square roots over the sides of the two tori. -/
private theorem exists_sq_eq {s : ℝ} (hs : s ≠ 0) (k : Fin 2) :
    ∃ u : ℂ, u ^ 2 = s * Complex.I ∧ (if 0 < u.im then 0 else 1) = k := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s * Complex.I) two_pos
  have h1 : u.im ≠ 0 := fun h => hs (by simpa [sq, h] using (congrArg Complex.im hu).symm)
  rcases h1.lt_or_gt with h | h
  · fin_cases k
    · exact ⟨-u, (neg_sq u).trans hu, if_pos (by simpa using h)⟩
    · exact ⟨u, hu, if_neg h.not_gt⟩
  · fin_cases k
    · exact ⟨u, hu, if_pos h⟩
    · exact ⟨-u, (neg_sq u).trans hu, if_neg (by simpa using h.le)⟩

/-- **Product structures** give the field the direction of the height near the tori. -/
theorem StandardCobordism.IsProductField.exists_mfderiv_eq (hJ : S.IsProductField J a) :
    ∃ ε > (0 : ℝ), ∀ i, ∀ x ∈ a.atlas.domain i, ∀ k (p : TorusLine), |p.2| < ε →
      a.atlas.chart i x = D.collar k p → ∃ c > (0 : ℝ),
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x (a.field.toFun i x) =
          c • mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) p ((0, 0), (1 : ℝ)) := by
  obtain ⟨hc, ε, hε, _, J', hJ', hn⟩ := hJ
  -- beside the tori
  have key (i) (x) (hx : x ∈ a.atlas.domain i) (k) (θ : Circle × Circle) (s : ℝ) (hs : s ≠ 0)
      (hsε : |s| < ε) (h : a.atlas.chart i x = D.collar k (θ, s)) : ∃ c > (0 : ℝ),
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x (a.field.toFun i x) = c •
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s) ((0, 0), (1 : ℝ)) := by
    obtain ⟨u, hu, hk⟩ := exists_sq_eq hs k
    have hT : D.collar k (θ, s) ∉ D.tori := D.isCollarPair.notMem_coreTori k θ hs
    have hL : D.collar k (θ, s) ∉ X.link := disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1 ⟨_, rfl⟩
    have hu' : S.neck (θ, u) = S.body (0, D.collar k (θ, s)) := by
      rw [S.neck_eq θ u (by simpa [hu] using hs), hk, hu]
      simp
    obtain ⟨l, z, hz, hzS⟩ := A.exists_chart (S.body (0, D.collar k (θ, s)))
    have hbody := S.isLocalDiffeomorphOn_body ⟨(0, D.collar k (θ, s)), trivial, hT⟩
    have hzf : IsFree (A.axes l) z := not_not.1 fun h1 => by
      obtain ⟨⟨t, y⟩, ⟨-, hy⟩, h2⟩ := hzS ▸ (A.chart_mem_iff l z hz).2 h1
      have h3 : y = D.collar k (θ, s) := congrArg Prod.snd (S.injOn_body (show (t, y) ∈ _ from
        ⟨trivial, D.isCollarPair.notMem_coreTori_of_mem_link hy⟩)
          (show (0, D.collar k (θ, s)) ∈ _ from ⟨trivial, hT⟩) h2)
      exact hL (h3 ▸ hy)
    obtain ⟨v, hv⟩ := (A.bijective_mfderiv l z hz hzf).2
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body (0, D.collar k (θ, s)) ((1 : ℝ), (0 : Coord 3)))
    have hu0 : 2 * u ≠ 0 := mul_ne_zero two_ne_zero fun h1 => by simp [h1, hs] at hu
    -- the value on the direction of the time, in the plane
    set w : ℂ := J' u (2 * u)⁻¹
    have hw : 0 < (2 * u * w).im := by
      have h1 := hJ' u (2 * u)⁻¹ (inv_ne_zero hu0)
      rwa [div_inv_eq_mul, mul_comm] at h1
    have h1 := hn l z hz θ u (by simpa [hu] using hsε) (hzS.trans hu'.symm) v |>.2 (2 * u)⁻¹
      (hv.trans (by
        rw [mfderiv_neck θ hs hu hk, mul_inv_cancel₀ hu0]
        exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body (0, D.collar k (θ, s)))
          (Prod.ext rfl (map_zero (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k)
            (θ, s))).symm)))
    obtain ⟨c, h0, h2⟩ :=
      hc l z hz i x hx 0 (h ▸ hT) (h ▸ hL) (hzS.trans (by rw [h])) v (by rw [h]; exact hv)
    rw [mfderiv_neck θ hs hu hk, h2, h] at h1
    refine ⟨c⁻¹ * (2 * u * w).im, mul_pos (inv_pos.2 h0) hw,
      Eq.trans ((eq_inv_smul_iff₀ h0.ne').2 ?_) (smul_smul _ _ _)⟩
    refine (congrArg Prod.snd ((hbody.mfderivToContinuousLinearEquiv (by simp)).injective
      ((map_smul (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body (0, D.collar k (θ, s))) c _).trans
        h1))).trans ?_
    refine Eq.trans (congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s))
      ?_) (map_smul (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s)) _ _)
    exact Prod.ext (smul_zero _).symm (mul_one _).symm
  refine ⟨ε, hε, fun i x hx k p hp h => ?_⟩
  obtain ⟨θ, s⟩ := p
  by_cases hs : s = 0
  swap
  · exact key i x hx k θ s hs hp h
  subst hs
  -- the line through a point of a torus, in the chart
  have hfree {y} (hy : y ∈ a.atlas.domain i) {s} (h : a.atlas.chart i y = D.collar k (θ, s)) :
      IsFree (a.atlas.axes i) y := not_not.1 fun h1 => disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1
    ⟨_, h.symm⟩ ((a.atlas.chart_mem_iff i y hy).2 h1)
  obtain ⟨Φ, hΦ, hΦe⟩ := BifoldAtlas.isLocalDiffeomorphAt_chart ⟨hx, hfree hx h⟩
  have hl (s : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => D.collar k (θ, s)) s
      ((mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ)) :=
    ((D.isCollarPair.1 k).2.1.mdifferentiable (by simp) (θ, s)).hasMFDerivAt.comp s
      ((hasMFDerivAt_const θ s).prodMk (hasMFDerivAt_id s))
  let γ (s : ℝ) : Coord 3 := Φ.symm (D.collar k (θ, s))
  have hx0 : Φ x = D.collar k (θ, 0) := (hΦe hΦ).symm.trans h
  have hγ0 : γ 0 = x := (congrArg Φ.symm hx0.symm).trans (Φ.left_inv hΦ)
  have hγ : ContDiffAt ℝ ∞ γ 0 := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp 0
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ?_)) ?_)
    · exact hx0 ▸ Φ.map_source hΦ
    · exact ((D.isCollarPair.1 k).2.1 (θ, 0)).comp 0 (contMDiffAt_const.prodMk contMDiffAt_id)
  have h1 : ∀ᶠ s in 𝓝 0, γ s ∈ a.atlas.domain i ∧ a.atlas.chart i (γ s) = D.collar k (θ, s) := by
    have h2 : Continuous fun s => D.collar k (θ, s) :=
      (D.isCollarPair.1 k).1.continuous.comp (by fun_prop)
    filter_upwards [hγ.continuousAt.eventually_mem ((a.atlas.isOpen_domain i).mem_nhds (hγ0 ▸ hx)),
      h2.continuousAt.eventually_mem (Φ.open_target.mem_nhds (hx0 ▸ Φ.map_source hΦ))] with s h3 h4
    exact ⟨h3, (hΦe (Φ.map_target h4)).trans (Φ.right_inv h4)⟩
  have h2 : ∀ᶠ s in 𝓝 0, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) (γ s) (deriv γ s) =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s) ((0, 0), (1 : ℝ)) := by
    filter_upwards [h1.eventually_nhds, (hγ.of_le (m := 1) (by simp)).eventually (by simp)]
      with s h3 h4
    obtain ⟨h5, h6⟩ := h3.self_of_nhds
    have h7 := ((a.atlas.contMDiffAt_chart i _ h5 (hfree h5 h6)).mdifferentiableAt (by simp)
      |>.hasMFDerivAt.comp s (h4.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt)
    have h8 := hasMFDerivAt_unique (h7.congr_of_eventuallyEq (h3.mono fun _ h => h.2.symm)) (hl s)
    exact DFunLike.congr_fun h8 (1 : ℝ)
  have h3 : ‖deriv γ 0‖ • a.field.toFun i x = ‖a.field.toFun i x‖ • deriv γ 0 := by
    have h3 : ContinuousAt (deriv γ) 0 :=
      (hγ.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    have h4 : ContinuousAt (fun s => a.field.toFun i (γ s)) 0 :=
      ((a.field.contDiffOn_toFun i).continuousOn.continuousAt
        ((a.atlas.isOpen_domain i).mem_nhds (hγ0.symm ▸ hx))).comp hγ.continuousAt
    rw [← hγ0]
    refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝[≠] 0)
      (f := fun s => ‖deriv γ s‖ • a.field.toFun i (γ s))
      (g := fun s => ‖a.field.toFun i (γ s)‖ • deriv γ s)
      ((h3.norm.smul h4).mono_left nhdsWithin_le_nhds)
      ((h4.norm.smul h3).mono_left nhdsWithin_le_nhds) (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
      nhdsWithin_le_nhds (continuous_abs.continuousAt.eventually_lt_const (by simpa using hε))]
      with s hs h5 h6 h7
    obtain ⟨c, hc, h8⟩ := key i _ h5.1 k θ s hs h7 h5.2
    have h9 : a.field.toFun i (γ s) = c • deriv γ s :=
      (a.atlas.bijective_mfderiv i _ h5.1 (hfree h5.1 h5.2)).1 (h8.trans ((congrArg (c • ·)
        h6.symm).trans (map_smul (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) (γ s)) c _).symm))
    rw [h9, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_comm]
  let L : Coord 3 →L[ℝ] Coord 3 := mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x
  have h4 : L (deriv γ 0) = mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, 0)
      ((0, 0), (1 : ℝ)) := by
    have h4 := h2.self_of_nhds
    rwa [hγ0] at h4
  have h5 : 0 < ‖deriv γ 0‖ := norm_pos_iff.2 fun h5 => one_ne_zero (congrArg Prod.snd
    (((D.isCollarPair.isLocalDiffeomorph k (θ, 0)).mfderivToContinuousLinearEquiv
      (by simp)).injective (h4.symm.trans ((congrArg L h5).trans ((map_zero L).trans
        (map_zero (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, 0))).symm)))))
  have h6 : 0 < ‖a.field.toFun i x‖ := norm_pos_iff.2 fun h6 => by
    simpa [h6] using a.field.unit i x hx
  refine ⟨‖a.field.toFun i x‖ / ‖deriv γ 0‖, div_pos h6 h5,
    (congrArg L ?_).trans ((map_smul L _ _).trans (congrArg _ h4))⟩
  rw [div_eq_inv_mul, mul_smul, ← h3, inv_smul_smul₀ h5.ne']

/-- The tangent vectors of the torus. -/
private abbrev Angles : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

attribute [local instance] plainSpace

/-- The two-form of a field which has the direction of the height up to the height `ε`. -/
private theorem isPulledBackAt_tube {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} {g : BifoldMetric A}
    {ξ : OrbifoldField g} {ε : ℝ} (h : ∀ i, ∀ x ∈ A.domain i, ∀ k (p : TorusLine), |p.2| < ε →
      A.chart i x = D.collar k p → ∃ c > (0 : ℝ),
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x (ξ.toFun i x) =
          c • mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) p ((0, 0), (1 : ℝ)))
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    {T₂ : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
    {u : OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold A)} {κ : ℝ → ℝ} {k : Fin 2}
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ x, 0 < deriv κ x) (hκε : ∀ x, |κ x| < ε)
    (hu : ∀ q, u q = D.collar k (q.2, κ q.1))
    (hup : (plainFrame T₂).cylinder.IsPositive (metricFrame g ho hA) u)
    {p : ℝ × ℝ × Circle × Circle} (hp : p ∈ (tube u).source) :
    IsPulledBackAt (plainFrame T₂).cylinder.cylinder (metricFrame g ho hA).cylinder (tube u)
      (fieldDual hA ξ) p areaForm := by
  obtain ⟨t, q⟩ := p
  obtain ⟨e, he, hep⟩ := hup q hp.2
  let y : Over A := lift (u q)
  -- the chart at the point over the collar
  have h1 : A.chart y.index y.coord = D.collar k (q.2, κ q.1) :=
    (chart_coord y).trans ((proj_lift (u q)).trans (hu q))
  have h2 : IsFree (A.axes y.index) y.coord := by
    by_contra h2
    exact disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1 ⟨_, h1.symm⟩
      ((A.chart_mem_iff _ _ y.coord_mem).2 h2)
  have h3 : HasMFDerivAt 𝓘(ℝ, Coord 3) (𝓡 3) (fun w : Over A => A.chart y.index w.coord) y
      ((mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart y.index) y.coord).comp
        (mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) Over.coord y)) :=
    ((A.contMDiffAt_chart _ _ y.coord_mem h2).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      (Over.contMDiff_coord.mdifferentiable (by simp) y).hasMFDerivAt
  -- the map over the collar
  have he' := ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : (fun z : Cover (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (ℝ × Circle × Circle) =>
      A.chart y.index (Over.coord (e z))) =ᶠ[𝓝 (lift q)]
        fun z => D.collar k ((proj z).2, κ (proj z).1) := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      (e.continuousAt he.lift_mem_source).eventually_mem
        ((Over.isOpen_index_eq y.index).mem_nhds (congrArg Over.index he.apply_lift))] with z hz hz'
    rw [← hz']
    exact (chart_coord (e z)).trans ((he.proj_apply hz).trans (hu _))
  have h5 : HasMFDerivAt 𝓘(ℝ, Coord 3) (𝓡 3) (fun w : Over A => A.chart y.index w.coord)
      (e (lift q)) ((mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart y.index) y.coord).comp
        (mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) Over.coord y)) := he.apply_lift ▸ h3
  have h6 := (h5.comp (lift q) he').congr_of_eventuallyEq h4.symm
  have h7 : HasMFDerivAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun z : ℝ × Circle × Circle => (z.2, κ z.1)) q ((ContinuousLinearMap.snd ℝ ℝ Angles).prod
        ((fderiv ℝ κ q.1).comp (ContinuousLinearMap.fst ℝ ℝ Angles))) :=
    (hasMFDerivAt_snd q).prodMk
      ((hκ.differentiable (by simp) q.1).hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_fst q))
  have h8 := hasMFDerivAt_unique h6
    (((D.isCollarPair.1 k).2.1.mdifferentiable (by simp) (q.2, κ q.1)).hasMFDerivAt.comp q h7)
  -- the image of the direction of the height
  set B := (plainFrame T₂).cylinder.cover.derivMatrix (metricFrame g ho hA).cover e (lift q)
  have h9 := MetricFrame.mfderiv_frame_eq_sum (plainFrame T₂).cylinder.cover
    (metricFrame g ho hA).cover e (lift q) 0
  rw [he.apply_lift] at h9
  obtain ⟨c, hc, hξ⟩ := h _ _ y.coord_mem k (q.2, κ q.1) (hκε q.1) h1
  have h10 : mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart y.index) y.coord
      (mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) Over.coord y
        (∑ j, B 0 j • (metricFrame g ho hA).cover.frame j y)) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart y.index) y.coord
        ((deriv κ q.1 / c) • ξ.toFun y.index y.coord) := by
    rw [← h9]
    refine (congrArg (fun L : ℝ × Angles →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (1, 0)) h8).trans ?_
    refine Eq.trans ?_ ((map_smul _ _ _).trans ((congrArg ((deriv κ q.1 / c) • ·) hξ).trans
      ((smul_smul _ _ _).trans (congrArg (· • _) (div_mul_cancel₀ _ hc.ne'))))).symm
    refine Eq.trans (congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k)
      (q.2, κ q.1)) (Prod.ext (smul_zero _).symm ?_)) (map_smul _ (deriv κ q.1) ((0, 0), (1 : ℝ)))
    exact fderiv_apply_one_eq_deriv.trans (mul_one _).symm
  have h11 := eq_smul_fieldValue ho hA ξ ((A.bijective_mfderiv _ _ y.coord_mem h2).1 h10)
  have hB : 0 < B.det := by
    obtain ⟨C, hC, h12⟩ := hep.exists_matrix (lift q) he.lift_mem_source
    have h13 : B = C := (metricFrame g ho hA).cover.eq_of_sum_smul_frame_eq (x := e (lift q))
      fun i => (MetricFrame.mfderiv_frame_eq_sum (plainFrame T₂).cylinder.cover
        (metricFrame g ho hA).cover e (lift q) i).symm.trans (h12 i)
    rwa [h13]
  have hs := div_pos (hκ' q.1) hc
  refine ⟨_, he.cylinder t, B.det / (deriv κ q.1 / c), div_pos hB hs,
    (smul_areaForm hs.ne' (congrFun h11)).trans ?_⟩
  have h12 := MetricFrame.derivMatrix_prodMap
    (plainFrame T₂).cylinder.cover (metricFrame g ho hA).cover (r := e) (p := (t, lift q))
      he'.mdifferentiableAt
  exact congrArg (fun C => C * dualForm (fun j => -fieldValue hA ξ (u q) j) * Cᵀ) h12.symm

/-- **The two-form of the field** of a product structure is the area form along short collars of the
tori. -/
theorem exists_isPulledBackAt_tube (hJ : S.IsProductField J a)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) :
    ∃ ε > 0, ∀ {T₂ : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1))
      (Circle × Circle) 2} {u : OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas)}
      {κ : ℝ → ℝ} {k : Fin 2}, ContDiff ℝ ∞ κ → (∀ x, 0 < deriv κ x) → (∀ x, |κ x| < ε) →
        (∀ q, u q = D.collar k (q.2, κ q.1)) →
          (plainFrame T₂).cylinder.IsPositive (metricFrame a.metric a.bifold.isOriented hA) u →
            ∀ p ∈ (tube u).source, IsPulledBackAt (plainFrame T₂).cylinder.cylinder
              (metricFrame a.metric a.bifold.isOriented hA).cylinder (tube u)
              (fieldDual hA a.field) p areaForm :=
  have ⟨ε, hε, h⟩ := hJ.exists_mfderiv_eq
  ⟨ε, hε, fun hκ hκ' hκε hu hup _ => isPulledBackAt_tube h _ hA hκ hκ' hκε hu hup⟩

end FarTopology.Excision.TorusExcision
