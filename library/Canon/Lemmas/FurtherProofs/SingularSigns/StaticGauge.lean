/-
Gauge transformations over static parts of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Derivatives
import Canon.Lemmas.FurtherProofs.SingularCobordism.EndReading
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyReading

/-!
# Static parts of cobordisms

Near a time at which nothing moves the orbifold of a cobordism is the cylinder over a slice.  Over
the complement of the link and the arc both bundles are trivial, and the isomorphism between them is
the conjugation by a smooth function with values in the unit quaternions.  This is a gauge
transformation, which carries the connection of the cobordism to that of the cylinder.

## Main result

* `FurtherProofs.Orbifold.IsStaticSlab.exists_gauge`: the gauge transformation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton
open FurtherProofs.InstantonKnot (readForm readPath readPath_apply_eq_formValue)
open FurtherProofs.InstantonKnot.QuaternionBundle (re_sum_eq_zero)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Quaternions

/-- There is a quaternion with given components. -/
private theorem exists_components (a b c d : ℝ) :
    ∃ q : ℍ[ℝ], q.re = a ∧ q.imI = b ∧ q.imJ = c ∧ q.imK = d :=
  ⟨⟨a, b, c, d⟩, rfl, rfl, rfl, rfl⟩

/-- If the conjugations with continuous unit quaternions are smooth, then so are these. -/
private theorem contMDiffAt_of_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {w : M → ℍ[ℝ]} {x : M}
    (hT : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T x) (hw : ∀ y, ‖w y‖ = 1)
    (hc : ContinuousAt w x) (h : ∀ᶠ y in 𝓝 x, ∀ v, T y v = w y * v * (w y)⁻¹) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x := by
  have hx0 : w x ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  obtain ⟨i, j, k, hijk⟩ : ∃ i j k : ℍ[ℝ], ∀ r : ℍ[ℝ],
      r - i * r * i - j * r * j - k * r * k = (4 * r.re) • (1 : ℍ[ℝ]) := by
    obtain ⟨i, hi⟩ := exists_components 0 1 0 0
    obtain ⟨j, hj⟩ := exists_components 0 0 1 0
    obtain ⟨k, hk⟩ := exists_components 0 0 0 1
    refine ⟨i, j, k, fun r => ?_⟩
    ext <;> simp [hi, hj, hk, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring
  have hA (v : ℍ[ℝ]) : ContDiff ℝ ∞ fun A : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => A v :=
    contDiff_id.clm_apply contDiff_const
  obtain ⟨P, hP, hP1⟩ : ∃ P : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ], ContDiff ℝ ∞ P ∧
      ∀ y, (∀ v, T y v = w y * v * (w y)⁻¹) →
        P (T y) = (4 * ((w y)⁻¹ * w x).re) • w y := by
    refine ⟨fun A => A 1 * w x - A i * w x * i - A j * w x * j - A k * w x * k,
      ((((hA 1).mul contDiff_const).sub (((hA i).mul contDiff_const).mul contDiff_const)).sub
        (((hA j).mul contDiff_const).mul contDiff_const)).sub
          (((hA k).mul contDiff_const).mul contDiff_const), fun y hy => ?_⟩
    have h1 := congrArg (w y * ·) (hijk ((w y)⁻¹ * w x))
    simp only [mul_sub, mul_smul_comm, mul_one, ← mul_assoc] at h1
    simp only [hy, mul_one]
    exact h1
  have h0 : P (T x) ≠ 0 := by
    rw [hP1 x h.self_of_nhds, inv_mul_cancel₀ hx0]
    simp [hx0]
  have h1 := ContDiffAt.comp (f := P) (T x) (contDiffAt_inv_norm_smul h0) hP.contDiffAt
  have h2 : ContinuousAt (fun y => ((w y)⁻¹ * w x).re) x :=
    Quaternion.continuous_re.continuousAt.comp ((hc.inv₀ hx0).mul continuousAt_const)
  have h3 := h2.eventually_const_lt (show 0 < ((w x)⁻¹ * w x).re by
    rw [inv_mul_cancel₀ hx0]; simp)
  refine (h1.contMDiffAt.comp x hT).congr_of_eventuallyEq ?_
  filter_upwards [h, h3] with y hy hy'
  have h4 : 0 < 4 * ((w y)⁻¹ * w x).re := mul_pos four_pos hy'
  change w y = ‖P (T y)‖⁻¹ • P (T y)
  rw [hP1 y hy, norm_smul, hw, mul_one, Real.norm_of_nonneg h4.le, smul_smul,
    inv_mul_cancel₀ h4.ne', one_smul]

private theorem contDiffAt_inv {q : ℍ[ℝ]} (hq : q ≠ 0) : ContDiffAt ℝ ∞ Inv.inv q := by
  simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 q hq)

/-- The derivative of the conjugates of a quaternion. -/
private theorem deriv_inv_mul_mul {Q : ℝ → ℍ[ℝ]} {s : ℝ} (hQ : DifferentiableAt ℝ Q s)
    (h0 : Q s ≠ 0) (v : ℍ[ℝ]) : deriv (fun s => (Q s)⁻¹ * v * Q s) s =
      ⁅(Q s)⁻¹ * v * Q s, (Q s)⁻¹ * deriv Q s⁆ := by
  have h1 : HasDerivAt (fun s => (Q s)⁻¹) (-((Q s)⁻¹ * deriv Q s * (Q s)⁻¹)) s :=
    ((hasFDerivAt_inv' (𝕜 := ℝ) h0).comp_hasDerivAt s hQ.hasDerivAt).congr_deriv (by simp)
  refine ((h1.mul_const v).fun_mul hQ.hasDerivAt).deriv.trans ?_
  rw [Ring.lie_def]
  simp only [neg_mul, mul_assoc, mul_inv_cancel_left₀ h0]
  abel

/-- The logarithmic derivative of a path of unit quaternions is imaginary. -/
private theorem re_inv_mul_deriv {Q : ℝ → ℍ[ℝ]} {s : ℝ} (hQ : DifferentiableAt ℝ Q s)
    (h : ∀ s, ‖Q s‖ = 1) : ((Q s)⁻¹ * deriv Q s).re = 0 := by
  have h1 := hQ.hasDerivAt.norm_sq.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun q => by simp [h]))
  simp only [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, h]
  simp [Quaternion.inner_def, Quaternion.re_mul] at h1 ⊢
  linarith

/-- An imaginary quaternion that commutes with all quaternions is zero. -/
private theorem eq_zero_of_re_of_lie {z : ℍ[ℝ]} (h0 : z.re = 0) (h : ∀ w : ℍ[ℝ], ⁅z, w⁆ = 0) :
    z = 0 := by
  obtain ⟨i, hi⟩ := exists_components 0 1 0 0
  obtain ⟨j, hj⟩ := exists_components 0 0 1 0
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imJ) (h i)
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) (h i)
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) (h j)
  simp [Ring.lie_def, hi, hj, Quaternion.imJ_mul, Quaternion.imK_mul] at h1 h2 h3
  ext <;> simp <;> linarith

/-- The transform of a connection form is determined by the commutators. -/
private theorem eq_of_forall_lie_eq {Q a b m d : ℍ[ℝ]} (hQ : Q ≠ 0) (ha : a.re = 0) (hb : b.re = 0)
    (hm : m.re = 0) (hd : (Q⁻¹ * d).re = 0) (h : ∀ v, ⁅Q⁻¹ * v * Q, Q⁻¹ * d⁆ + ⁅m, Q⁻¹ * v * Q⁆ =
      Q⁻¹ * ⁅a, v⁆ * Q - ⁅b, Q⁻¹ * v * Q⁆) : b = Q⁻¹ * a * Q + Q⁻¹ * d - m := by
  rw [← sub_eq_zero]
  refine eq_zero_of_re_of_lie ?_ fun w => ?_
  · have re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
      simp only [Quaternion.re_mul]
      ring
    have : (Q⁻¹ * a * Q).re = a.re := by
      rw [re_mul_comm, mul_inv_cancel_left₀ hQ]
    simp [this, ha, hb, hm, hd]
  · have h1 := h (Q * w * Q⁻¹)
    have h2 : Q⁻¹ * (Q * w * Q⁻¹) * Q = w := by
      simp [mul_assoc, hQ]
    have h3 : Q⁻¹ * ⁅a, Q * w * Q⁻¹⁆ * Q = ⁅Q⁻¹ * a * Q, w⁆ := by
      simp [Ring.lie_def, mul_sub, sub_mul, mul_assoc, hQ]
    rw [h2, h3, ← sub_eq_zero] at h1
    refine Eq.trans ?_ h1
    simp only [Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add]
    abel

end Quaternions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4}
  {r : X → ℝ × ℍ[ℝ]} {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {A₀ : PairPath} {t₀ : ℝ}
  {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {g : Gram} {M : Form} {R' : Gram} {ρ : N.Slice → ℍ[ℝ]}
  {c : OpenPartialHomeomorph (ℝ × N.Slice) X} {u : ℝ × N.Slice → ℍ[ℝ]}
  {U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ℝ × N.Slice → FormSpace} {t : ℝ} {y : N.Slice}

section Constants

variable [MeasurableSpace E] [BorelSpace E] (h : IsCobordism W G A₀ R F r) {x : X}
  (hx : (r x).2 ∈ W (r x).1) (v : ℍ[ℝ])
include h hx

/-- Constants are smooth sections over the complement. -/
private theorem isSmoothAt_const : F.IsSmoothAt (fun _ => v) x := by
  obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge (y := lift x)
    (by rwa [Function.comp_apply, proj_lift])
  refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
    ((contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_)
  filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _

/-- The covariant derivatives of constants. -/
private theorem deriv_const (μ : Fin 4) : F.deriv μ (fun _ => v) x = ⁅readPath R r A₀ x μ, v⁆ := by
  refine ((h.isReading.isDiffAt_and_deriv_eq (y := lift x) (f := fun _ => v)
    (by rwa [Function.comp_apply, proj_lift]) mdifferentiableAt_const).2 μ).trans ?_
  rw [Manifold.frameDeriv, mfderiv_const]
  simp only [readPath, Function.comp_apply, proj_lift]
  exact zero_add _

end Constants

namespace IsStaticSlab

variable (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b)
include hs

private theorem ne_zero (p : ℝ × N.Slice) : u p ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hs.norm_eq_one]; exact one_ne_zero)

private theorem symm_apply_eq {p : ℝ × N.Slice} (hp : p ∈ c.source) (hV : ρ p.2 ∈ V) (v : ℍ[ℝ]) :
    (U p).symm v = (u p)⁻¹ * v * u p := by
  refine (U p).injective (((U p).apply_symm_apply v).trans ?_)
  rw [hs.turn_eq hp hV]
  simp [mul_assoc, hs.ne_zero]

private theorem extend_apply (t : ℝ) (y : N.Slice) :
    Function.extend ρ (fun y => u (t, y)) 1 (ρ y) = u (t, y) :=
  hs.isSphere.injective.extend_apply _ _ _

private theorem norm_extend (t : ℝ) (x : ℍ[ℝ]) :
    ‖Function.extend ρ (fun y => u (t, y)) 1 x‖ = 1 := by
  by_cases hx : ∃ y, ρ y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [hs.extend_apply, hs.norm_eq_one]
  · rw [Function.extend_apply' _ _ _ hx, Pi.one_apply, norm_one]

/-- The frames of a static slab. -/
private theorem isIdentification : N.frame.cylinder.IsIdentification T c := fun x hx => by
  obtain ⟨e, W, C, c', he⟩ := hs.isBundleMap.exists_lift hx
  refine ⟨e, he.toIsLift, fun i y hy hy' => ?_⟩
  have h1 := he.isBundleMap.mfderiv_frame i hy
  rw [(he.apply_eq hy hy').2.1] at h1
  simpa [Matrix.one_apply] using h1

variable [MeasurableSpace E] [BorelSpace E] (h : IsCobordism W G A₀ R F r) (hW : W t = V)
include h hW

/-- The matrices over a static slab. -/
private theorem eq_productGram (ht : ∀ y, (t, y) ∈ c.source) {x : ℍ[ℝ]} (hx : x ∈ V) :
    R t x = productGram (R' x) := by
  obtain ⟨y, rfl⟩ := hs.isSphere.subset_range hx
  simpa using h.eq_productGram (c := 0) hs.isSphere hs.isIdentification
    (fun p hp => by rw [hs.apply_eq hp, add_zero]) (ht y) (by rwa [add_zero, hW]) hx

/-- The model connection over a static slab. -/
private theorem readPath_eq (ht : ∀ y, (t, y) ∈ c.source) (hy : ρ y ∈ V) (i : Fin 4) :
    readPath R r A₀ (c (t, y)) i = (Fin.cons ((A₀ t).1 (ρ y))
      fun i => ∑ a, R' (ρ y) i a • (A₀ t).2 a (ρ y) : Fin 4 → ℍ[ℝ]) i := by
  have hr : r (c (t, y)) = (t, ρ y) := hs.apply_eq (ht y)
  rw [readPath_apply_eq_formValue, hr]
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [hs.eq_productGram h hW ht hy, productGram, formValue]

variable [I.Boundaryless]

private theorem isSmoothAt_symm (ht : (t, y) ∈ c.source) (hy : ρ y ∈ V) (v : ℍ[ℝ]) :
    N.bundle.cylinder.IsSmoothAt (fun p => (U p).symm v) (t, y) :=
  hs.isBundleMap.isSmoothAt_comp ht (isSmoothAt_const h (by rwa [hs.apply_eq ht, hW]) v)

/-- The unit quaternions are smooth on the manifold over the slab. -/
private theorem contMDiffAt_proj (ht : (t, y) ∈ c.source) (hy : ρ y ∈ V) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : ℝ × Cover (𝓡 3) N.Slice => u (z.1, proj z.2)) (t, lift y) := by
  obtain ⟨k, hk, h1⟩ := hs.isSphere.isReading.exists_gauge (y := lift y)
    (by rwa [Function.comp_apply, proj_lift])
  have h2 : Continuous fun z : ℝ × Cover (𝓡 3) N.Slice => (z.1, proj z.2) :=
    continuous_id.prodMap continuous_proj
  have h3 : ∀ᶠ z : ℝ × Cover (𝓡 3) N.Slice in 𝓝 (t, lift y),
      (z.1, proj z.2) ∈ c.source ∧ z.2 ∈ N.frame.cover.source k :=
    inter_mem (h2.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (by rwa [proj_lift])))
      (continuous_snd.continuousAt.preimage_mem_nhds ((N.frame.cover.isOpen_source k).mem_nhds hk))
  have h4 (v : ℍ[ℝ]) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : ℝ × Cover (𝓡 3) N.Slice => (U (z.1, proj z.2)).symm v) (t, lift y) := by
    have h5 : lift (t, y) ∈ N.frame.cylinder.cover.source k := hk
    refine ((InstantonKnot.MetricBundle.isSmoothAt_iff h5).1
      (hs.isSmoothAt_symm h hW ht hy v)).congr_of_eventuallyEq ?_
    filter_upwards [h3] with z hz using ((h1 z.2 hz.2).2.2.1 _).symm
  have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : ℝ × Cover (𝓡 3) N.Slice => (u (z.1, proj z.2))⁻¹) (t, lift y) := by
    refine contMDiffAt_of_conj (T := fun z : ℝ × Cover (𝓡 3) N.Slice =>
      ((U (z.1, proj z.2)).symm.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
      (InstantonKnot.contMDiffAt_clm_of_apply h4) (fun z => by simp [hs.norm_eq_one]) ?_ ?_
    · refine ContinuousAt.inv₀ (ContinuousWithinAt.continuousAt (s := {z : ℝ × Cover (𝓡 3) N.Slice |
        (z.1, proj z.2) ∈ c.source ∧ z.2 ∈ N.frame.cover.source k}) ?_ h3) (hs.ne_zero _)
      exact (hs.continuousOn _ ⟨by rwa [proj_lift], by rwa [proj_lift]⟩).comp
        h2.continuousWithinAt fun z hz => ⟨hz.1, (h1 _ hz.2).1⟩
    · filter_upwards [h3] with z hz v
      rw [inv_inv]
      exact hs.symm_apply_eq hz.1 (h1 _ hz.2).1 v
  exact (ContMDiffAt.comp_of_eq (contDiffAt_inv (inv_ne_zero (hs.ne_zero _))).contMDiffAt h5
    rfl).congr_of_eventuallyEq (.of_forall fun z => (inv_inv _).symm)

/-- The unit quaternions are smooth over the complement. -/
private theorem contDiffAt_extend (ht : (t, y) ∈ c.source) (hy : ρ y ∈ V) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] =>
      Function.extend ρ (fun y => u (p.1, y)) 1 (‖p.2‖⁻¹ • p.2)) (t, ρ y) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hs.isSphere.isReading.exists_section (y := lift y)
    (by rwa [Function.comp_apply, proj_lift])
  rw [Function.comp_apply, proj_lift] at hΨ hΨ1
  have h1 : Ψ (ρ y) = extChartAt (𝓡 3) (lift y : Cover (𝓡 3) N.Slice) (lift y) := by
    simpa only [Function.comp_apply, proj_lift] using hΨ0.self_of_nhds
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℍ[ℝ]) (𝓡 3) ∞ (fun p : ℝ × ℍ[ℝ] =>
      (extChartAt (𝓡 3) (lift y : Cover (𝓡 3) N.Slice)).symm (Ψ p.2)) (t, ρ y) :=
    ContMDiffAt.comp_of_eq ((contMDiffOn_extChartAt_symm _).contMDiffAt
      (extChartAt_target_mem_nhds _)) (hΨ.comp (t, ρ y) contDiffAt_snd).contMDiffAt h1
  refine (ContMDiffAt.comp_of_eq (hs.contMDiffAt_proj h hW ht hy)
    (contDiffAt_fst.contMDiffAt.prodMk h2)
      (by rw [h1, extChartAt_to_inv])).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually hΨ1] with p hp
  rw [← hp]
  exact hs.extend_apply _ _

private theorem differentiableAt (ht : (t, y) ∈ c.source) (hy : ρ y ∈ V) :
    DifferentiableAt ℝ (fun s => u (s, y)) t := by
  have h1 := (hs.contDiffAt_extend h hW ht hy).differentiableAt (by simp)
  have h2 := hs.isSphere.isReading.norm_eq_one (lift y)
  rw [Function.comp_apply, proj_lift] at h2
  refine (h1.comp t (f := fun s => (s, ρ y)) (differentiableAt_id.prodMk
    (differentiableAt_const _))).congr_of_eventuallyEq (.of_forall fun s => ?_)
  rw [Function.comp_apply, h2, inv_one, one_smul, hs.extend_apply]

/-- The derivatives of constants which are carried over. -/
private theorem deriv_eq (ht : (t, y) ∈ c.source) (hy : ρ y ∈ V) (i : Fin 4) (v : ℍ[ℝ]) :
    N.bundle.cylinder.deriv i (fun p => (U p).symm v) (t, y) =
      (u (t, y))⁻¹ * ⁅readPath R r A₀ (c (t, y)) i, v⁆ * u (t, y) -
        ⁅b (t, y) i, (u (t, y))⁻¹ * v * u (t, y)⁆ := by
  have hr : (r (c (t, y))).2 ∈ W (r (c (t, y))).1 := by rwa [hs.apply_eq ht, hW]
  refine (hs.isBundleMap.deriv_comp i ht (isSmoothAt_const h hr v).isDiffAt).trans ?_
  rw [hs.symm_apply_eq ht hy, hs.symm_apply_eq ht hy]
  congr 3
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  exact deriv_const h hr v i

variable (ht : ∀ y, (t, y) ∈ c.source)
include ht

private theorem smoothOn_extend : SmoothOn (Function.extend ρ (fun y => u (t, y)) 1) V := by
  intro x hx
  obtain ⟨y, hy⟩ := hs.isSphere.subset_range hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h1 := hs.isSphere.isReading.norm_eq_one (lift y)
    simp [proj_lift, hy] at h1
  have h1 := hs.contDiffAt_extend h hW (ht y) (hy ▸ hx)
  rw [hy] at h1
  refine ((ContDiffAt.comp (f := fun z : ℍ[ℝ] => (t, ‖z‖⁻¹ • z)) x h1
    (contDiffAt_const.prodMk (contDiffAt_inv_norm_smul hx0))).congr_of_eventuallyEq
      (.of_forall fun x => ?_)).contDiffWithinAt
  obtain hx | hx := eq_or_ne x 0
  · simp [hx]
  · simp [norm_inv_norm_smul hx]

variable (hy : ρ y ∈ V)
include hy

/-- The connection form in the direction of the line. -/
private theorem form_zero : b (t, y) 0 = (u (t, y))⁻¹ * (A₀ t).1 (ρ y) * u (t, y) +
    (u (t, y))⁻¹ * deriv (fun s => u (s, y)) t := by
  have hd := hs.differentiableAt h hW (ht y) hy
  have h1 (v : ℍ[ℝ]) : N.bundle.cylinder.deriv 0 (fun p => (U p).symm v) (t, y) =
      ⁅(u (t, y))⁻¹ * v * u (t, y), (u (t, y))⁻¹ * deriv (fun s => u (s, y)) t⁆ := by
    refine (MetricBundle.cylinder_deriv_zero (hs.isSmoothAt_symm h hW (ht y) hy v).isDiffAt).trans
      ((EventuallyEq.deriv_eq ?_).trans (deriv_inv_mul_mul hd (hs.ne_zero _) v))
    have h2 : Continuous fun s : ℝ => (s, y) := by fun_prop
    filter_upwards [h2.continuousAt.eventually (c.open_source.mem_nhds (ht y))] with s hs'
      using hs.symm_apply_eq hs' hy v
  have h2 : ((A₀ t).1 (ρ y)).re = 0 := h.re_eq_zero 0 (by rwa [hW])
  have h3 : (b (t, y) 0).re = 0 := hs.isBundleMap.re_eq_zero (t, y) 0
  have h4 := re_inv_mul_deriv hd fun s => hs.norm_eq_one (s, y)
  rw [eq_of_forall_lie_eq (hs.ne_zero _) h2 h3 Quaternion.re_zero h4 fun v => by
      rw [Ring.lie_def 0, zero_mul, mul_zero, sub_zero, add_zero, ← h1,
        hs.deriv_eq h hW (ht y) hy, hs.readPath_eq h hW ht hy, Fin.cons_zero], sub_zero]

variable {q : ℍ[ℝ] → ℍ[ℝ]} (hq : q = Function.extend ρ (fun y => u (t, y)) 1)
include hq

/-- The derivatives along the slices of constants which are carried over. -/
private theorem deriv_succ (i : Fin 3) (v : ℍ[ℝ]) :
    N.bundle.cylinder.deriv i.succ (fun p => (U p).symm v) (t, y) =
      ∑ a, R' (ρ y) i a • covDeriv M (fun x => (q x)⁻¹ * v * q x) a (ρ y) := by
  have h0 (x : ℍ[ℝ]) : q x ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hq, hs.norm_extend]; exact one_ne_zero)
  have h1 : SmoothOn q V := hq ▸ hs.smoothOn_extend h hW ht
  have h2 : SmoothOn (fun x => (q x)⁻¹ * v * q x) V := fun x hx =>
    (((contDiffAt_inv (h0 (‖x‖⁻¹ • x))).comp_contDiffWithinAt x (h1 x hx)).mul
      contDiffWithinAt_const).mul (h1 x hx)
  have h3 := hs.isSphere.isReading.deriv_comp (y := lift y) h2
    (by rwa [Function.comp_apply, proj_lift]) i
  rw [Function.comp_apply, proj_lift] at h3
  refine (MetricBundle.cylinder_deriv_succ (hs.isSmoothAt_symm h hW (ht y) hy v).isDiffAt i).trans
    ((InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq ?_ i).trans h3)
  filter_upwards [hs.isSphere.isThin.isClosed.isOpen_compl.mem_nhds (x := lift y) (not_not.2 (by
    rwa [mem_preimage, Function.comp_apply, proj_lift]))] with z hz
  have h4 : q (ρ (proj z)) = u (t, proj z) := by rw [hq, hs.extend_apply]
  rw [Function.comp_apply, hs.symm_apply_eq (ht _) (not_not.1 hz), ← h4]
  rfl

/-- The connection form in the directions of the slices. -/
private theorem form_succ (i : Fin 3) :
    b (t, y) i.succ = ∑ a, R' (ρ y) i a • (gaugeTransform q (A₀ t).2 - M) a (ρ y) := by
  have hq1 (x : ℍ[ℝ]) : ‖q x‖ = 1 := by rw [hq, hs.norm_extend]
  have h0 : q (ρ y) ≠ 0 := norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero)
  have hqy : u (t, y) = q (ρ y) := by rw [hq, hs.extend_apply]
  have h1 (a : Fin 3) := GaugeAnalysis.HopfHessian.hasDerivAt_frame hs.isSphere.isReading.isOpen
    hs.isSphere.eq_inter_sphere (hq ▸ hs.smoothOn_extend h hW ht : SmoothOn q V) a hy
  have h2 (a : Fin 3) : ((q (ρ y))⁻¹ * frameDeriv a q (ρ y)).re = 0 := by
    have h3 := re_inv_mul_deriv (h1 a).differentiableAt fun s => hq1 _
    rwa [frameCurve_zero, (h1 a).deriv] at h3
  have h3 (v : ℍ[ℝ]) (a : Fin 3) : frameDeriv a (fun x => (q x)⁻¹ * v * q x) (ρ y) =
      ⁅(q (ρ y))⁻¹ * v * q (ρ y), (q (ρ y))⁻¹ * frameDeriv a q (ρ y)⁆ := by
    have h4 := deriv_inv_mul_mul (h1 a).differentiableAt (by rwa [frameCurve_zero]) v
    rwa [frameCurve_zero, (h1 a).deriv] at h4
  have h4 (a : Fin 3) : ((A₀ t).2 a (ρ y)).re = 0 := h.re_eq_zero a.succ (by rwa [hW])
  rw [eq_of_forall_lie_eq (a := ∑ a, R' (ρ y) i a • (A₀ t).2 a (ρ y))
    (m := ∑ a, R' (ρ y) i a • M a (ρ y)) (d := ∑ a, R' (ρ y) i a • frameDeriv a q (ρ y)) h0
    (re_sum_eq_zero fun a => by rw [Quaternion.re_smul, h4, smul_zero])
    (hs.isBundleMap.re_eq_zero (t, y) i.succ)
    (re_sum_eq_zero fun a => by rw [Quaternion.re_smul, hs.isSphere.re_eq_zero a hy, smul_zero])
    (by
      rw [Finset.mul_sum]
      exact re_sum_eq_zero fun a => by rw [mul_smul_comm, Quaternion.re_smul, h2, smul_zero])
    fun v => by
      have h5 := hs.deriv_eq h hW (ht y) hy i.succ v
      rw [hs.deriv_succ h hW ht hy hq, hs.readPath_eq h hW ht hy, Fin.cons_succ, hqy] at h5
      rw [← h5]
      simp only [covDeriv, h3, Ring.lie_def, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]]
  simp only [Pi.sub_apply, gaugeTransform, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

omit hW ht hy hq

/-- **The gauge transformation on a static part of a cobordism.** -/
theorem exists_gauge (hW : ∀ᶠ t in 𝓝 t₀, W t = V) :
    (∀ᶠ t in 𝓝 t₀, ∀ x ∈ V, R t x = productGram (R' x)) ∧
    ∃ q : ℝ → ℍ[ℝ] → ℍ[ℝ], (∀ t x, ‖q t x‖ = 1) ∧
      (∀ᶠ t in 𝓝 t₀, ∀ x ∈ V,
        ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => q p.1 (‖p.2‖⁻¹ • p.2)) (t, x)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ y, ρ y ∈ V → (∀ p, U (t, y) p = q t (ρ y) * p * (q t (ρ y))⁻¹) ∧
        b (t, y) = WithLp.toLp 2 (Fin.cons ((q t (ρ y))⁻¹ * (A₀ t).1 (ρ y) * q t (ρ y) +
            (q t (ρ y))⁻¹ * deriv (fun s => q s (ρ y)) t)
          (readForm R' ρ (gaugeTransform (q t) (A₀ t).2 - M) y)) := by
  refine ⟨?_, fun t => Function.extend ρ (fun y => u (t, y)) 1, hs.norm_extend, ?_, ?_⟩
  · filter_upwards [hs.mem_source, hW] with t ht hW x hx using hs.eq_productGram h hW ht hx
  · filter_upwards [hs.mem_source, hW] with t ht hW x hx
    obtain ⟨y, rfl⟩ := hs.isSphere.subset_range hx
    exact hs.contDiffAt_extend h hW (ht y) hx
  · filter_upwards [hs.mem_source, hW] with t ht hW y hy
    simp only [hs.extend_apply]
    exact ⟨hs.turn_eq (ht y) hy, PiLp.ext fun i => i.cases (hs.form_zero h hW ht hy)
      fun i => hs.form_succ h hW ht hy rfl i⟩

end IsStaticSlab

end FurtherProofs.Orbifold
