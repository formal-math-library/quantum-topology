/-
The first symmetric product of the torus of two angles, and the Maslov index of the disks between
a meridian and a longitude.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Lemmas.HeegaardFloer.PlaneCurves
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# The first symmetric product of the torus, and the Maslov index on it

The first power of the torus of two angles is a complex manifold of dimension one, with the
charts of the torus, and the quotient map onto the first symmetric product of the torus is a
biholomorphism.  The changes of the charts of the torus are translations, so in the first power
a trivialisation of the tangent bundle along a disk is a continuous family of invertible linear
maps, as in the plane.

A circle of constant second angle (a meridian) and a circle of constant first angle (a
longitude) cross once; they are the two circles of the Heegaard diagram of genus one of the
three-sphere.  In the coordinate `x + i y` of the two angles their tangent lines are the real
and the imaginary line at every point, so the data of a Maslov index of a disk between them are
the data of a Maslov index of the constant disk at the origin of the plane between the two
axes: every class of Whitney disks has Maslov index zero.

## Main results

* `HeegaardFloer.TorusModel.symmDiffeomorph`: the biholomorphism from the first power of the
  torus onto its first symmetric product.
* `HeegaardFloer.TorusModel.hasMaslovIndex_axes`, `HeegaardFloer.TorusModel.hasMaslovIndex_zero`:
  a Maslov index of a disk between a meridian and a longitude is one of the constant disk
  between the axes of the plane, and a disk between the two circles has Maslov index zero.
* `HeegaardFloer.TorusModel.isMaslovIndex_iff`: in the first symmetric product of the torus,
  every class of Whitney disks between the tori of a meridian and a longitude has Maslov index
  zero, and no other.
* `HeegaardFloer.TorusModel.torus_inter_torus`: the two tori meet at one point.
-/

open scoped Manifold ContDiff Real Topology

open Complex Metric Set

namespace HeegaardFloer

namespace TorusModel

open AngleTorus ModelDisk PlaneModel

/-- The charts of the first power of the torus of two angles, modelled on `ℂ^1`: the chart at a
point is the chart of the torus at its entry. -/
noncomputable instance : ChartedSpace (Fin 1 → ℂ) (Fin 1 → AngleTorus) :=
  piChartedSpace (fun _ : Fin 1 => ℂ) fun _ => AngleTorus

/-- The first power of the torus of two angles is a complex manifold. -/
instance : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω (Fin 1 → AngleTorus) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  have h0 := (contDiffGroupoid ω 𝓘(ℂ)).compatible (he 0 (mem_univ 0)) (he' 0 (mem_univ 0))
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h0
  have h1 := h0.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ] at h1
  rw [contDiffOn_pi]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  refine (h1.comp (contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffOn ?_).congr fun x hx => rfl
  intro x hx
  exact ⟨hx.1 0 (mem_univ 0), hx.2 0 (mem_univ 0)⟩

/-- The first power of the torus of two angles is a smooth real manifold. -/
instance : IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ (Fin 1 → AngleTorus) :=
  IsManifold.real_of_complex _

/-! ### Charts -/

/-- The change of coordinates between two charts of the torus of two angles is a translation
near the coordinate of a point of both domains. -/
theorem eventually_chartAt_chartAt_symm (p q x : AngleTorus) (hp : x ∈ (chartAt ℂ p).source)
    (hq : x ∈ (chartAt ℂ q).source) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝 (chartAt ℂ p x), chartAt ℂ q ((chartAt ℂ p).symm w) = w + c := by
  have h1 : (chart p).symm (chart p x) = x := (chart p).left_inv hp
  have h2 : proj (chart p x + (((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I)) ∈
      (chart q).source := by
    rw [← chart_symm_eq_proj, h1]
    exact hq
  obtain ⟨c, hc⟩ := eventually_chart_proj q _ h2
  refine ⟨(((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I) + c, ?_⟩
  have hcont : ContinuousAt (fun w : ℂ => w + (((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I))
      (chart p x) := (continuous_id.add continuous_const).continuousAt
  filter_upwards [hcont.eventually hc] with w hw
  change chart q ((chart p).symm w) = _
  rw [chart_symm_eq_proj, hw, add_assoc]

/-- The derivative of the inverse of a chart of the first power of the torus, at the coordinates
of a point of its domain, is the identity: the changes of charts are translations. -/
theorem mfderiv_chartAt_symm (p : Fin 1 → AngleTorus) {x : Fin 1 → AngleTorus}
    (hx : x ∈ (chartAt (Fin 1 → ℂ) p).source) :
    mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) p).symm
      (chartAt (Fin 1 → ℂ) p x) = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
  have hx0 : x 0 ∈ (chartAt ℂ (p 0)).source := hx 0 (mem_univ 0)
  have h1 : (chartAt (Fin 1 → ℂ) p).symm (chartAt (Fin 1 → ℂ) p x) = x :=
    (chartAt (Fin 1 → ℂ) p).left_inv hx
  obtain ⟨c, hc⟩ := eventually_chartAt_chartAt_symm (p 0) (x 0) (x 0) hx0 (mem_chart_source ℂ _)
  have h : HasMFDerivAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) p).symm
      (chartAt (Fin 1 → ℂ) p x) (ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) := by
    refine ⟨(chartAt (Fin 1 → ℂ) p).continuousAt_symm
      ((chartAt (Fin 1 → ℂ) p).map_source hx), ?_⟩
    have hev : writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) p x)
        (chartAt (Fin 1 → ℂ) p).symm =ᶠ[𝓝 (chartAt (Fin 1 → ℂ) p x)] fun e => e + fun _ => c := by
      have hcont : ContinuousAt (fun e : Fin 1 → ℂ => e 0) (chartAt (Fin 1 → ℂ) p x) :=
        (continuous_apply 0).continuousAt
      filter_upwards [hcont.eventually hc] with e he
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, Function.comp_apply, id_eq, h1,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, chartAt_self_eq,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply]
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact he
    exact (((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq hev).hasFDerivWithinAt
  exact h.mfderiv

/-- A trivialisation of the tangent bundle of the first power of the torus along a disk is a
continuous family of invertible linear maps. -/
theorem isTrivialization_iff (u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus))
    (Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) :
    IsTrivialization u Ψ ↔ ∀ z₀ ∈ closedBall (0 : ℂ) 1,
      (∃ Φ : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ), Φ.comp (Ψ z₀) = ContinuousLinearMap.id ℂ _) ∧
        ContinuousWithinAt Ψ (closedBall 0 1) z₀ := by
  unfold IsTrivialization
  refine forall₂_congr fun z₀ hz₀ => and_congr_right fun _ => ?_
  have hsrc : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀,
      diskExtension u z ∈ (chartAt (Fin 1 → ℂ) (diskExtension u z₀)).source :=
    (MaslovTransport.continuousOn_diskExtension u z₀ hz₀).eventually
      ((chartAt (Fin 1 → ℂ) (diskExtension u z₀)).open_source.mem_nhds
        (mem_chart_source _ _))
  have hev : (fun z => (Ψ z).comp (mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
      (chartAt (Fin 1 → ℂ) (diskExtension u z₀)).symm
      (chartAt (Fin 1 → ℂ) (diskExtension u z₀) (diskExtension u z))))
      =ᶠ[𝓝[closedBall (0 : ℂ) 1] z₀] Ψ := by
    filter_upwards [hsrc] with z hz
    rw [mfderiv_chartAt_symm _ hz]
    exact ContinuousLinearMap.comp_id _
  have h0 : (Ψ z₀).comp (mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
      (chartAt (Fin 1 → ℂ) (diskExtension u z₀)).symm
      (chartAt (Fin 1 → ℂ) (diskExtension u z₀) (diskExtension u z₀))) = Ψ z₀ := by
    rw [mfderiv_chartAt_symm _ (mem_chart_source _ _)]
    exact ContinuousLinearMap.comp_id _
  exact ⟨fun h => h.congr_of_eventuallyEq hev.symm h0.symm, fun h => h.congr_of_eventuallyEq hev h0⟩

/-- A trivialisation along a disk in the first power of the torus is one along every disk of
the plane. -/
theorem isTrivialization_planeDisk {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} (v : C(closedBall (0 : ℂ) 1, ℂ)) :
    IsTrivialization u Ψ ↔ IsTrivialization (planeDisk v) Ψ :=
  (isTrivialization_iff u Ψ).trans (PlaneModel.isTrivialization_iff (planeDisk v) Ψ).symm

/-- The derivative of the identity map from the first power of the torus, as a product of
manifolds, to the same power as a manifold modelled on `ℂ^1` is the identity. -/
theorem mfderiv_pi_id (P : Fin 1 → AngleTorus) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
      (fun p : Fin 1 → AngleTorus => p) P = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
      (fun p : Fin 1 → AngleTorus => p) P (ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) := by
    refine ⟨continuousAt_id, ?_⟩
    have hev : writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ) P
        (fun p : Fin 1 → AngleTorus => p) =ᶠ[𝓝 (chartAt (Fin 1 → ℂ) P P)] id := by
      filter_upwards [(chartAt (Fin 1 → ℂ) P).open_target.mem_nhds
        ((chartAt (Fin 1 → ℂ) P).map_source (mem_chart_source _ P))] with e he
      exact (chartAt (Fin 1 → ℂ) P).right_inv he
    exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt
  exact h.mfderiv

/-- The determinant in the definition of the boundary angle, in the first power of the torus. -/
theorem det_eq (Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) (z : ℂ) (P : Fin 1 → AngleTorus)
    (τ : Fin 1 → ℂ) :
    (Matrix.of fun i k : Fin 1 => Ψ z
      (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
        (fun p : Fin 1 → AngleTorus => p) P (Pi.single k (τ k))) i).det = τ 0 * scalar Ψ z := by
  rw [Matrix.det_fin_one, Matrix.of_apply, mfderiv_pi_id]
  exact apply_single (Ψ z) (τ 0)

/-! ### Tangent vectors of the meridians and the longitudes -/

/-- A tangent vector of a circle of constant second angle is real. -/
theorem im_eq_zero_of_isTangentVector {c : Circle} {p : AngleTorus} {τ : ℂ}
    (h : IsTangentVector {q : AngleTorus | q.2 = c} p τ) : τ.im = 0 := by
  obtain ⟨γ, h0, hγ, -, hd⟩ := h
  refine im_eq_zero_of_hasDerivAt hd fun t => ?_
  have h2 : (γ t).2 = p.2 := (hγ t).trans ((hγ 0).symm.trans (congrArg Prod.snd h0))
  have e : angleChart p.2 p.2 = 0 := by
    rw [angleChart_apply, div_self']
    simp
  change (chart p (γ t)).im = 0
  rw [chart_apply, h2, e]
  simp

/-- A tangent vector of a circle of constant first angle is imaginary. -/
theorem re_eq_zero_of_isTangentVector {c : Circle} {p : AngleTorus} {τ : ℂ}
    (h : IsTangentVector {q : AngleTorus | q.1 = c} p τ) : τ.re = 0 := by
  obtain ⟨γ, h0, hγ, -, hd⟩ := h
  refine re_eq_zero_of_hasDerivAt hd fun t => ?_
  have h2 : (γ t).1 = p.1 := (hγ t).trans ((hγ 0).symm.trans (congrArg Prod.fst h0))
  have e : angleChart p.1 p.1 = 0 := by
    rw [angleChart_apply, div_self']
    simp
  change (chart p (γ t)).re = 0
  rw [chart_apply, h2, e]
  simp

/-- The number `1` is a tangent vector of a circle of constant second angle at each of its
points. -/
theorem isTangentVector_one {c : Circle} {p : AngleTorus} (hp : p.2 = c) :
    IsTangentVector {q : AngleTorus | q.2 = c} p 1 := by
  have e : angleChart p.2 p.2 = 0 := by
    rw [angleChart_apply, div_self']
    simp
  refine ⟨fun t => AngleTorus.mk (p.1 * Circle.exp t) p.2, ?_, fun t => hp, ?_, ?_⟩
  · change AngleTorus.mk (p.1 * Circle.exp (0 : ℝ)) p.2 = p
    rw [Circle.exp_zero, mul_one]
    rfl
  · exact (continuous_mk (continuous_const.mul Circle.exp.continuous)
      continuous_const).continuousAt
  · have hev : (fun t : ℝ => chartAt ℂ p (AngleTorus.mk (p.1 * Circle.exp t) p.2)) =ᶠ[𝓝 0]
        fun t => (t : ℂ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos] with t ht
      change chart p (AngleTorus.mk (p.1 * Circle.exp t) p.2) = _
      rw [chart_apply]
      change ((angleChart p.1 (p.1 * Circle.exp t) : ℝ) : ℂ) +
        ((angleChart p.2 p.2 : ℝ) : ℂ) * I = _
      rw [angleChart_mul_exp p.1 ht.1 ht.2, e]
      simp
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    exact hd.congr_of_eventuallyEq hev

/-- The number `i` is a tangent vector of a circle of constant first angle at each of its
points. -/
theorem isTangentVector_I {c : Circle} {p : AngleTorus} (hp : p.1 = c) :
    IsTangentVector {q : AngleTorus | q.1 = c} p I := by
  have e : angleChart p.1 p.1 = 0 := by
    rw [angleChart_apply, div_self']
    simp
  refine ⟨fun t => AngleTorus.mk p.1 (p.2 * Circle.exp t), ?_, fun t => hp, ?_, ?_⟩
  · change AngleTorus.mk p.1 (p.2 * Circle.exp (0 : ℝ)) = p
    rw [Circle.exp_zero, mul_one]
    rfl
  · exact (continuous_mk continuous_const
      (continuous_const.mul Circle.exp.continuous)).continuousAt
  · have hev : (fun t : ℝ => chartAt ℂ p (AngleTorus.mk p.1 (p.2 * Circle.exp t))) =ᶠ[𝓝 0]
        fun t => (t : ℂ) * I := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos] with t ht
      change chart p (AngleTorus.mk p.1 (p.2 * Circle.exp t)) = _
      rw [chart_apply]
      change ((angleChart p.1 p.1 : ℝ) : ℂ) +
        ((angleChart p.2 (p.2 * Circle.exp t) : ℝ) : ℂ) * I = _
      rw [angleChart_mul_exp p.2 ht.1 ht.2, e]
      simp
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
    exact hd.congr_of_eventuallyEq hev

/-! ### The Maslov index between a meridian and a longitude -/

/-- The extension of the constant disk at the origin of the plane, as a disk in the model. -/
theorem diskExtension_planeDisk_const (z : ℂ) :
    diskExtension (planeDisk (ContinuousMap.const _ 0)) z = fun _ => 0 := by
  rw [diskExtension_planeDisk]
  funext _
  unfold diskExtension
  split_ifs <;> rfl

/-- The boundary angle of a disk in the first power of the torus along an arc on a circle of
constant second angle is a boundary angle of the constant disk at the origin of the plane along
the real axis. -/
theorem isBoundaryAngle_real {c : Circle} {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun _ => {q : AngleTorus | q.2 = c})
      u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (planeDisk (ContinuousMap.const _ 0)) Ψ t₀ t₁ ϑ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  refine ⟨hc, fun _ _ => 0, τ, D, fun t ht => ?_⟩
  obtain ⟨-, hτ, hdet, hD0, hsq⟩ := hD t ht
  refine ⟨(diskExtension_planeDisk_const _).symm, fun k => ⟨zero_im, ?_⟩, ?_, hD0, hsq⟩
  · exact (isTangentVector_real_iff zero_im).2 (im_eq_zero_of_isTangentVector (hτ k).2)
  · exact hdet.trans ((det_eq Ψ _ (P t) (τ t)).trans (PlaneModel.det_eq Ψ _ _ (τ t)).symm)

/-- The boundary angle of a disk in the first power of the torus along an arc on a circle of
constant first angle is a boundary angle of the constant disk at the origin of the plane along
the imaginary axis. -/
theorem isBoundaryAngle_imag {c : Circle} {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun _ => {q : AngleTorus | q.1 = c})
      u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.re = 0})
      (planeDisk (ContinuousMap.const _ 0)) Ψ t₀ t₁ ϑ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  refine ⟨hc, fun _ _ => 0, τ, D, fun t ht => ?_⟩
  obtain ⟨-, hτ, hdet, hD0, hsq⟩ := hD t ht
  refine ⟨(diskExtension_planeDisk_const _).symm, fun k => ⟨zero_re, ?_⟩, ?_, hD0, hsq⟩
  · exact (isTangentVector_imag_iff zero_re).2 (re_eq_zero_of_isTangentVector (hτ k).2)
  · exact hdet.trans ((det_eq Ψ _ (P t) (τ t)).trans (PlaneModel.det_eq Ψ _ _ (τ t)).symm)

/-- A corner angle of a circle of constant second angle and a circle of constant first angle of
the torus is a corner angle of the real and the imaginary axis at the origin. -/
theorem isCornerAngle_axes {c₁ c₂ : Circle} {x : Fin 1 → AngleTorus} {Θ : ℝ}
    (h : IsCornerAngle (fun p : Fin 1 → AngleTorus => p) (fun _ => {q : AngleTorus | q.2 = c₂})
      (fun _ => {q : AngleTorus | q.1 = c₁}) x Θ) :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | w.re = 0}) 0 Θ := by
  obtain ⟨p, ta, tb, -, hk, hΘ⟩ := h
  refine ⟨fun _ => 0, ta, tb, rfl, fun k => ?_, hΘ⟩
  obtain ⟨-, h1, h2, h3, h4⟩ := hk k
  rw [Set.iUnion_const] at h3 ⊢
  exact ⟨zero_im, (isTangentVector_real_iff zero_im).2 (im_eq_zero_of_isTangentVector h1), h2,
    (isTangentVector_imag_iff zero_re).2 (re_eq_zero_of_isTangentVector h3), h4⟩

/-- A Maslov index of a disk in the first power of the torus between a circle of constant
second angle and a circle of constant first angle is a Maslov index of the constant disk at the
origin of the plane between the real and the imaginary axis: the tangent lines of the two
circles, in the coordinate `x + i y` of the two angles, are those of the two axes. -/
theorem hasMaslovIndex_axes {c₁ c₂ : Circle} {x y : Fin 1 → AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)} {μ : ℤ}
    (h : HasMaslovIndex (fun p : Fin 1 → AngleTorus => p) (fun _ => {q : AngleTorus | q.2 = c₂})
      (fun _ => {q : AngleTorus | q.1 = c₁}) x y u μ) :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | w.re = 0}) 0 0 (planeDisk (ContinuousMap.const _ 0)) μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  exact ⟨Ψ, ϑα, ϑβ, Θx, Θy, (isTrivialization_planeDisk _).1 hΨ, isBoundaryAngle_real hα,
    isBoundaryAngle_imag hβ, isCornerAngle_axes hx, isCornerAngle_axes hy, hμ⟩

/-- Every Maslov index of a disk in the first power of the torus between a circle of constant
second angle and a circle of constant first angle is zero. -/
theorem eq_zero_of_hasMaslovIndex {c₁ c₂ : Circle} {x y : Fin 1 → AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)} {μ : ℤ}
    (h : HasMaslovIndex (fun p : Fin 1 → AngleTorus => p) (fun _ => {q : AngleTorus | q.2 = c₂})
      (fun _ => {q : AngleTorus | q.1 = c₁}) x y u μ) : μ = 0 :=
  (hasMaslovIndex_axes_iff (fun _ _ => zero_im) fun _ _ => zero_re).1 (hasMaslovIndex_axes h)

/-- A corner angle of a circle of constant second angle and a circle of constant first angle of
the torus at their common point is a right angle. -/
theorem isCornerAngle_pi_div_two {c₁ c₂ : Circle} {x : Fin 1 → AngleTorus}
    (hx : (x 0).1 = c₁ ∧ (x 0).2 = c₂) :
    IsCornerAngle (fun p : Fin 1 → AngleTorus => p) (fun _ => {q : AngleTorus | q.2 = c₂})
      (fun _ => {q : AngleTorus | q.1 = c₁}) x (π / 2) := by
  refine ⟨x, fun _ => 1, fun _ => I, rfl, fun k => ?_, by simp [lineAngle_one_I]⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [Set.iUnion_const]
  exact ⟨hx.2, isTangentVector_one hx.2, one_ne_zero, isTangentVector_I hx.1, I_ne_zero⟩

/-- A disk in the first power of the torus whose boundary arcs lie on a circle of constant
second angle and on a circle of constant first angle, between two common points of the circles,
has Maslov index zero. -/
theorem hasMaslovIndex_zero {c₁ c₂ : Circle} {x y : Fin 1 → AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t) 0).2 = c₂)
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), (u (circlePt t) 0).1 = c₁)
    (hx : (x 0).1 = c₁ ∧ (x 0).2 = c₂) (hy : (y 0).1 = c₁ ∧ (y 0).2 = c₂) :
    HasMaslovIndex (fun p : Fin 1 → AngleTorus => p) (fun _ => {q : AngleTorus | q.2 = c₂})
      (fun _ => {q : AngleTorus | q.1 = c₁}) x y u 0 := by
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * I)) = u (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0, fun _ => π, π / 2, π / 2,
    (isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    ⟨continuousOn_const, fun t => u (circlePt t), fun _ _ => 1, fun _ => 1, fun t ht => ?_⟩,
    ⟨continuousOn_const, fun t => u (circlePt t), fun _ _ => I, fun _ => I, fun t ht => ?_⟩,
    isCornerAngle_pi_div_two hx, isCornerAngle_pi_div_two hy, by simp⟩
  · refine ⟨(hext t).symm, fun k => ?_, ?_, one_ne_zero, by simp⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact ⟨hα t ht, isTangentVector_one (hα t ht)⟩
    · exact ((det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (Complex.exp (t * I))
        (u (circlePt t)) (fun _ => 1)).trans (by simp [scalar])).symm
  · refine ⟨(hext t).symm, fun k => ?_, ?_, I_ne_zero, by simp⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact ⟨hβ t ht, isTangentVector_I (hβ t ht)⟩
    · exact ((det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (Complex.exp (t * I))
        (u (circlePt t)) (fun _ => I)).trans (by simp [scalar])).symm

/-! ### The first symmetric product of the torus -/

/-- The entry of a point of the first power of the torus is a holomorphic function of the
point. -/
theorem contMDiff_eval :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω (fun p : Fin 1 → AngleTorus => p 0) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply 0).continuousAt, ?_⟩
  have hev : (extChartAt 𝓘(ℂ) (p 0) ∘ (fun p : Fin 1 → AngleTorus => p 0) ∘
      (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p).symm) =ᶠ[𝓝 (chartAt (Fin 1 → ℂ) p p)]
      fun e : Fin 1 → ℂ => e 0 := by
    filter_upwards [(chartAt (Fin 1 → ℂ) p).open_target.mem_nhds
      ((chartAt (Fin 1 → ℂ) p).map_source (mem_chart_source _ p))] with e he
    exact (chartAt ℂ (p 0)).right_inv (he 0 (mem_univ 0))
  exact ((contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- A holomorphic map to the torus is a holomorphic map to its first power. -/
theorem contMDiffAt_const_pi {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → AngleTorus} {x : N} (hf : ContMDiffAt I 𝓘(ℂ) ω f x) :
    ContMDiffAt I 𝓘(ℂ, Fin 1 → ℂ) ω (fun y (_ : Fin 1) => f y) x := by
  rw [contMDiffAt_iff_target] at hf ⊢
  refine ⟨continuousAt_pi.2 fun _ => hf.1, contMDiffAt_pi_space.2 fun _ => hf.2⟩

/-- The quotient map onto the first symmetric product of a space is injective. -/
theorem mk_injective {S : Type*} [TopologicalSpace S] :
    Function.Injective (SymmetricProductSpace.mk : (Fin 1 → S) → SymmetricProductSpace S 1) := by
  intro p p' h
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 h
  funext i
  rw [Function.comp_apply, Subsingleton.elim (σ i) i]

/-- The coordinate of a point of the first symmetric product of the torus, for a chart `φ` of
the torus: minus the coordinate of the point. -/
theorem coefficients_mk (φ : AngleTorus → ℂ) (p : Fin 1 → AngleTorus) (i : Fin 1) :
    SymmetricProductSpace.coefficients φ (SymmetricProductSpace.mk p) i = -φ (p 0) := by
  rw [SymmetricProductSpace.coefficients_mk, Fin.prod_univ_one, Subsingleton.elim i 0]
  simp

/-- The quotient map from the first power of the torus onto its first symmetric product is
holomorphic. -/
theorem contMDiff_mk :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
      (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) := by
  intro p
  rw [contMDiffAt_iff_target]
  refine ⟨SymmetricProductSpace.mk.continuous.continuousAt, ?_⟩
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source (SymmetricProductSpace.mk p))
  set φ := Classical.choose
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source (SymmetricProductSpace.mk p))
  have hfun : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p) ∘
      SymmetricProductSpace.mk) = fun p' : Fin 1 → AngleTorus => fun _ : Fin 1 => -φ (p' 0) :=
    funext fun p' => funext fun i => coefficients_mk φ p' i
  rw [hfun, contMDiffAt_pi_space]
  intro _
  have h0 : p 0 ∈ φ.source := hsrc (p 0) (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
  have hφ' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (p 0) :=
    (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds h0)
  exact (contDiff_neg (𝕜 := ℂ) (F := ℂ)).contMDiff.contMDiffAt.comp p
    (hφ'.comp p (contMDiff_eval p))

/-- The first power of the torus of two angles is its first symmetric product: the quotient map
is a biholomorphism. -/
noncomputable def symmDiffeomorph :
    (Fin 1 → AngleTorus) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace AngleTorus 1 where
  toEquiv := Equiv.ofBijective SymmetricProductSpace.mk
    ⟨mk_injective, SymmetricProductSpace.mk_surjective⟩
  contMDiff_toFun := contMDiff_mk
  contMDiff_invFun := by
    intro s
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
    obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
      (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source
        (SymmetricProductSpace.mk p))
    set φ := Classical.choose
      (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source
        (SymmetricProductSpace.mk p))
    have h0 : p 0 ∈ φ.source := hsrc (p 0) (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
    have hev : (Equiv.ofBijective (SymmetricProductSpace.mk :
        (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1)
        ⟨mk_injective, SymmetricProductSpace.mk_surjective⟩).symm
        =ᶠ[𝓝 (SymmetricProductSpace.mk p)] fun s' _ =>
          φ.symm (-(extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p) s') 0) := by
      filter_upwards [(chartAt (Fin 1 → ℂ) (SymmetricProductSpace.mk p)).open_source.mem_nhds
        (mem_chart_source _ _)] with s' hs'
      obtain ⟨p', rfl⟩ := SymmetricProductSpace.mk_surjective s'
      have h0' : p' 0 ∈ φ.source := hs' (p' 0) (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
      have e1 : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk p')) 0 = -φ (p' 0) := coefficients_mk φ p' 0
      have e2 : (fun _ : Fin 1 => φ.symm (-(extChartAt 𝓘(ℂ, Fin 1 → ℂ)
          (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk p')) 0)) = p' := by
        funext i
        rw [e1, neg_neg, φ.left_inv h0', Subsingleton.elim i 0]
      rw [e2]
      exact (Equiv.symm_apply_eq _).2 rfl
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const_pi ?_) hev
    have h1' : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
        (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p))
        (SymmetricProductSpace.mk p) := contMDiffAt_extChartAt
    have h1 : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω
        (fun s' => -(extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p) s') 0)
        (SymmetricProductSpace.mk p) :=
      (contDiff_neg (𝕜 := ℂ) (F := ℂ)).contMDiff.contMDiffAt.comp _
        (contMDiffAt_pi_space.1 h1' 0)
    have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm (φ (p 0)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source h0))
    refine h3.comp_of_eq h1 ?_
    have e1 : (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace.mk p)
        (SymmetricProductSpace.mk p)) 0 = -φ (p 0) := coefficients_mk φ p 0
    rw [e1, neg_neg]

/-- The biholomorphism from the first power of the torus onto its first symmetric product is
the quotient map. -/
theorem symmDiffeomorph_apply (p : Fin 1 → AngleTorus) :
    symmDiffeomorph p = SymmetricProductSpace.mk p :=
  rfl

/-! ### Classes of Whitney disks between a meridian and a longitude -/

section Classes

variable {c₁ c₂ : Circle}

/-- The circle of the points of the torus of two angles with the second angle `c` (a meridian),
as a family of one curve. -/
abbrev meridian (c : Circle) : Fin 1 → Set AngleTorus := fun _ => {q | q.2 = c}

/-- The circle of the points of the torus of two angles with the first angle `c` (a longitude),
as a family of one curve. -/
abbrev longitude (c : Circle) : Fin 1 → Set AngleTorus := fun _ => {q | q.1 = c}

/-- A point of the first power of the torus lies on the torus of a family of one curve exactly
when its entry lies on the curve. -/
theorem mem_torus_model_iff {γ : Fin 1 → Set AngleTorus} {x : Fin 1 → AngleTorus} :
    x ∈ torus.model (fun p : Fin 1 → AngleTorus => p) γ ↔ x 0 ∈ γ 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp 0
  · intro h
    refine ⟨x, fun k => ?_, rfl⟩
    rw [Subsingleton.elim k 0]
    exact h

/-- In the first power of the torus, every class of Whitney disks between a circle of constant
second angle and a circle of constant first angle has Maslov index zero, and no other Maslov
index: in the coordinate `x + i y` of the two angles the tangent lines of the two circles are
the real and the imaginary line, which do not turn, and the two corners cancel. -/
theorem hasClassMaslovIndex_iff {x y : Fin 1 → AngleTorus}
    (hx : x ∈ torus.model (fun p : Fin 1 → AngleTorus => p) (meridian c₂) ∩
      torus.model (fun p : Fin 1 → AngleTorus => p) (longitude c₁))
    (hy : y ∈ torus.model (fun p : Fin 1 → AngleTorus => p) (meridian c₂) ∩
      torus.model (fun p : Fin 1 → AngleTorus => p) (longitude c₁))
    (φ : WhitneyClass (torus.model (fun p : Fin 1 → AngleTorus => p) (meridian c₂))
      (torus.model (fun p : Fin 1 → AngleTorus => p) (longitude c₁)) x y) (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → AngleTorus => p) (meridian c₂) (longitude c₁) φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨u, -, -, hμ⟩
    exact eq_zero_of_hasMaslovIndex hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨u, h⟩ := uh
      refine ⟨u, h, rfl, hasMaslovIndex_zero (fun t ht => ?_) (fun t ht => ?_)
        ⟨mem_torus_model_iff.1 hx.2, mem_torus_model_iff.1 hx.1⟩
        ⟨mem_torus_model_iff.1 hy.2, mem_torus_model_iff.1 hy.1⟩⟩
      · exact mem_torus_model_iff.1 (h.2.2.1 _ (norm_circlePt t)
          (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
      · exact mem_torus_model_iff.1 (h.2.2.2 _ (norm_circlePt t)
          (by rw [re_circlePt]; exact cos_nonpos_of_mem ht))

/-- **The Maslov index on a closed surface.**  In the first symmetric product of the torus of
two angles, every class of Whitney disks between the tori of a circle of constant second angle
and of a circle of constant first angle has Maslov index zero, and no other Maslov index. -/
theorem isMaslovIndex_iff {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (meridian c₂) ∩ torus (longitude c₁)) (hy : y ∈ torus (meridian c₂) ∩ torus (longitude c₁))
    (φ : WhitneyClass (torus (meridian c₂)) (torus (longitude c₁)) x y) (μ : ℤ) :
    IsMaslovIndex (meridian c₂) (longitude c₁) φ μ ↔ μ = 0 :=
  MaslovTransport.forall_mem_hasClassMaslovIndex_iff
    (⟨symmDiffeomorph.toEquiv, symmDiffeomorph.contMDiff.of_le le_top,
      symmDiffeomorph.symm.contMDiff.of_le le_top⟩ :
      (Fin 1 → AngleTorus) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
        SymmetricProductSpace AngleTorus 1)
    (fun _ => rfl) (meridian c₂) (longitude c₁) (fun _ _ hx hy φ μ => hasClassMaslovIndex_iff hx hy φ μ)
    hx hy φ μ

/-- In the first symmetric product of the torus of two angles, the tori of a circle of constant
second angle and of a circle of constant first angle meet at one point: the crossing point of
the two circles. -/
theorem torus_inter_torus :
    torus (meridian c₂) ∩ torus (longitude c₁) =
      {SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk c₁ c₂} := by
  ext x
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  have hiff : ∀ γ : Fin 1 → Set AngleTorus,
      SymmetricProductSpace.mk p ∈ torus γ ↔ p 0 ∈ γ 0 := by
    intro γ
    constructor
    · rintro ⟨p', hp', h⟩
      rw [← mk_injective h]
      exact hp' 0
    · intro h
      refine ⟨p, fun k => ?_, rfl⟩
      rw [Subsingleton.elim k 0]
      exact h
  rw [Set.mem_inter_iff, hiff, hiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, h1⟩
    congr 1
    funext k
    rw [Subsingleton.elim k 0]
    exact Prod.ext h1 h2
  · intro h
    rw [mk_injective h]
    exact ⟨rfl, rfl⟩

end Classes

end TorusModel

end HeegaardFloer
