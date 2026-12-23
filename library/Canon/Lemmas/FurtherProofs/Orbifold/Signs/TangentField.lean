/-
The one-form of a vector field tangent to a link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldForm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughSegments
import Canon.Lemmas.FurtherProofs.SingularForms.Presents
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Fields tangent to a link

The signs of the singular instanton homology of a link in the three-sphere belong to a vector field
without zeros which is tangent to the link.  Divided by its length in the cone metric it is a
one-form over the orbifold which has bounded derivatives, and a smooth one-form is near to it.

## Main results

* `FurtherProofs.Orbifold.exists_isRoughForm_readField`: the bounds.
* `FurtherProofs.Orbifold.exists_isSmooth_inner_readField_ge`: the smooth one-form.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace Topology
open Set SingularInstanton Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {ζ : SimpleFunction} {j : OpenPartialHomeomorph X (ConeSphere ζ)} {G R : Gram} {A₀ : Form}

/-- The part over the link and the arc is closed. -/
theorem IsSphere.isClosed {V : Set ℍ[ℝ]} {r : X → ℍ[ℝ]} (h : IsSphere V G A₀ R F r) :
    IsClosed {x | r x ∉ V} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  rw [← proj_lift (I := 𝓡 3) x, mem_compl_iff, mem_ofPred_eq, not_not] at hx
  obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge hx
  rw [← proj_lift (I := 𝓡 3) x, ← map_proj_nhds, mem_map]
  filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using not_not.2 (h1 z hz).1

/-- The defining function has no derivative along fields which are tangent to the link. -/
private theorem sum_smul_frameDeriv_eq_zero {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ)
    (J : TangentField Γ.link) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h0 : ζ x = 0) :
    ∑ a, J.toFun a x • frameDeriv a ζ x = 0 := by
  have h1 : ∑ a, J.toFun a x • frameDeriv a ζ x =
      fderiv ℝ (fun y => ζ (‖y‖⁻¹ • y)) x (J.vector x) := by
    simp only [TangentField.vector, map_sum, map_smul, ArcLink.fderiv_mul_imUnit hζ hx]
  obtain ⟨i, t, rfl⟩ := (hζ.2.1 _ hx).1 h0
  obtain ⟨c, hc⟩ := J.exists_vector_eq i t
  rw [h1, hc, map_smul, ArcLink.fderiv_link_eq_zero hζ, smul_zero]

private theorem isSmoothAt_readField_proj (h : IsSphere Γ.complement G A₀ R F fun x => (j x).1)
    (J : TangentField Γ.link) {y : Cover (𝓡 3) X} (hy : (j (proj y)).1 ∈ Γ.complement) :
    (MetricBundle.trivial T ℝ).forms.cover.IsSmoothAt
      (readField G R (fun x => (j x).1) J.toFun ∘ proj) y :=
  isSmoothAt_readField h.isReading (fun a => (J.smoothOn a).mono fun _ hx =>
    mem_sphere_zero_iff_norm.2 hx.1) hy

/-- The form of a field tangent to the link has bounded derivatives. -/
private theorem exists_norm_deriv_readField_le [CompactSpace X] (hζ : IsDefiningFunction Γ ζ.toFun)
    (hj : ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
    (h : IsSphere Γ.complement G A₀ R F fun x => (j x).1) (J : TangentField Γ.link) :
    ∃ C : ℝ, ∀ x, (j x).1 ∈ Γ.complement → ‖readField G R (fun x => (j x).1) J.toFun x‖ ≤ C ∧
      ∀ i, ‖(MetricBundle.trivial T ℝ).forms.deriv i
        (readField G R (fun x => (j x).1) J.toFun) x‖ ≤ C := by
  have h1 (x : X) : ∃ C : ℝ, ∀ᶠ z in 𝓝 x, (j z).1 ∈ Γ.complement →
      ‖readField G R (fun x => (j x).1) J.toFun z‖ ≤ C ∧
        ∀ i, ‖(MetricBundle.trivial T ℝ).forms.deriv i
          (readField G R (fun x => (j x).1) J.toFun) z‖ ≤ C := by
    obtain ⟨e, he⟩ := hj x
    have he' : OpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) e :=
      ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    obtain ⟨C, hC⟩ := exists_norm_readField_le (ζ := ζ) (v := J.toFun) (e := e) (y := lift x)
      h.isReading (fun x hx => ⟨hx.1, fun h0 => hx.2 (.inl ((hζ.2.1 _ hx.1).1 h0))⟩) J.smoothOn
      (fun x hx h0 => sum_smul_frameDeriv_eq_zero hζ J hx h0) (he.contMDiffAt he.lift_mem_source)
      (he'.mfderiv_injective he.lift_mem_source)
      (by filter_upwards [e.open_source.mem_nhds he.lift_mem_source] with z hz using
        congrArg Subtype.val (he.proj_apply hz))
    refine ⟨C, ?_⟩
    rw [← proj_lift (I := 𝓡 3) x, ← map_proj_nhds, eventually_map]
    filter_upwards [hC] with z hz hzV
    refine ⟨(hz hzV).1, fun i => ?_⟩
    rw [← (MetricBundle.isSmoothAt_proj.2 (isSmoothAt_readField_proj h J hzV)).isDiffAt.deriv_proj]
    exact (hz hzV).2 i
  choose C hC using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ => hC x
  obtain ⟨M, hM⟩ := (t.image C).exists_le
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  have h2 := hM _ (Finset.mem_image_of_mem C hz)
  exact ⟨(hzx hx).1.trans h2, fun i => ((hzx hx).2 i).trans h2⟩

/-- The one-form of a field tangent to the link, for the round metric. -/
private theorem exists_isSmooth_inner_readField_eq
    (h : IsSphere Γ.complement G A₀ R F fun x => (j x).1) (J : TangentField Γ.link) :
    ∃ θ, (MetricBundle.trivial T ℝ).forms.IsSmooth θ ∧ ∀ x, (j x).1 ∈ Γ.complement →
      ⟪θ x, readField G R (fun x => (j x).1) J.toFun x⟫ = ‖J.vector (j x).1‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  refine ⟨fun x => ∑ c, ⟪b c, J.vector (j x).1⟫ • (MetricBundle.trivial T ℝ).gradient
    (fun x => ⟪b c, (j x).1⟫) x, ?_, fun x hx => ?_⟩
  · have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : Cover (𝓡 3) X => J.vector (j (proj y)).1 :=
      contMDiff_sum_smul_mul_imUnit J.smoothOn h.isReading.contMDiff h.isReading.norm_eq_one
    have h2 (c) : IsSmoothFunction (𝓡 3) fun x : X => ⟪b c, J.vector (j x).1⟫ :=
      (innerSL ℝ (b c)).contDiff.comp_contMDiff h1
    have h3 (c) : IsSmoothFunction (𝓡 3) fun x : X => ⟪b c, (j x).1⟫ :=
      (innerSL ℝ (b c)).contDiff.comp_contMDiff h.isReading.contMDiff
    exact InstantonKnot.MetricBundle.isSmooth_sum _ fun c => MetricBundle.IsSmooth.smul (h2 c)
      (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 (h3 c)))
  · rw [← b.sum_sq_inner_right, sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_left, sq]
    congr 1
    have h0 : (j (proj (lift x : Cover (𝓡 3) X))).1 = (j x).1 := by rw [proj_lift]
    have h1 := sum_readField_smul_frameDeriv (f := fun q => ⟪b c, q⟫) (y := lift x) h.isReading
      (fun q hq => ((innerSL ℝ (b c)).contDiff.contDiffAt.comp q
        (contDiffAt_inv_norm_smul fun h => by simpa [h] using hq.1)).contDiffWithinAt)
      (h0 ▸ hx :) J.toFun
    have h2 (a : Fin 3) (q : ℍ[ℝ]) : frameDeriv a (fun q => ⟪b c, q⟫) q = ⟪b c, q * imUnit a⟫ :=
      frameDeriv_eq_of_hasFDerivAt a (innerSL ℝ (b c)).hasFDerivAt
    have h3 : readField G R ((fun x => (j x).1) ∘ proj) J.toFun (lift x : Cover (𝓡 3) X) =
        readField G R (fun x => (j x).1) J.toFun x :=
      congrArg (readField G R (fun x => (j x).1) J.toFun) (proj_lift x)
    rw [h3] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
      rfl
    · simp only [h2, Function.comp_apply, proj_lift, TangentField.vector, inner_sum,
        real_inner_smul_right, smul_eq_mul]

/-- The lengths of the one-forms of a field tangent to the link, for the round metric and the other
one, have positive bounds. -/
private theorem exists_norm_readField_ge [CompactSpace X] (hζ : IsDefiningFunction Γ ζ.toFun)
    (hj : ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
    (h : IsSphere Γ.complement G A₀ R F fun x => (j x).1) (J : TangentField Γ.link) :
    ∃ (θ : X → PiLp 2 fun _ : Fin 3 => ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧
      (MetricBundle.trivial T ℝ).forms.IsSmooth θ ∧ (∀ x, c ≤ ‖θ x‖ ∧ ‖θ x‖ ≤ C) ∧
        ∀ x, (j x).1 ∈ Γ.complement → c ≤ ‖readField G R (fun x => (j x).1) J.toFun x‖ ∧
          ‖readField G R (fun x => (j x).1) J.toFun x‖ ≤ C ∧
            c ≤ ⟪θ x, readField G R (fun x => (j x).1) J.toFun x⟫ := by
  obtain ⟨θ, hθ, hθc⟩ := exists_isSmooth_inner_readField_eq h J
  obtain ⟨B, hB⟩ := exists_norm_deriv_readField_le hζ hj h J
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hθ.continuous_norm.continuousOn
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : Cover (𝓡 3) X => J.vector (j (proj y)).1 :=
    contMDiff_sum_smul_mul_imUnit J.smoothOn h.isReading.contMDiff h.isReading.norm_eq_one
  have h2 : Continuous fun x : X => ‖J.vector (j x).1‖ :=
    (isOpenQuotientMap_proj (𝓡 3) X).isQuotientMap.continuous_iff.2 h1.continuous.norm
  obtain ⟨m, hm, hm'⟩ := isCompact_univ.exists_forall_le' (a := 0) h2.continuousOn
    fun x _ => norm_pos_iff.2 fun h0 => by
      have h3 := h.isReading.norm_eq_one (lift x)
      rw [Function.comp_apply, proj_lift] at h3
      obtain ⟨a, ha⟩ := J.exists_ne_zero _ h3
      refine ha ?_
      rw [← inner_sum_smul_mul_imUnit h3 (fun b => J.toFun b _) a]
      exact (congrArg (⟪·, _⟫) h0).trans (inner_zero_left _)
  set C := max (max B K) 1
  have hC : 0 < C := one_pos.trans_le (le_max_right _ _)
  have hKC (x : X) : ‖θ x‖ ≤ C := ((norm_norm _).symm.trans_le (hK x (mem_univ x))).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  have hBC {x : X} (hx : (j x).1 ∈ Γ.complement) :
      ‖readField G R (fun x => (j x).1) J.toFun x‖ ≤ C :=
    (hB x hx).1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have h2 {x : X} (hx : (j x).1 ∈ Γ.complement) :
      m ^ 2 ≤ ⟪θ x, readField G R (fun x => (j x).1) J.toFun x⟫ := by
    rw [hθc x hx]
    gcongr
    exact hm' x (mem_univ x)
  have h3 {x : X} (hx : (j x).1 ∈ Γ.complement) := (h2 hx).trans (real_inner_le_norm _ _)
  have h4 (y : Cover (𝓡 3) X) : m ^ 2 / C ≤ ‖θ (proj y)‖ := by
    refine h.dense.induction (P := fun y => m ^ 2 / C ≤ ‖θ (proj y)‖) (fun y hy => ?_)
      (isClosed_le continuous_const (hθ.continuous_norm.comp continuous_proj)) y
    rw [div_le_iff₀ hC]
    exact (h3 hy).trans (mul_le_mul_of_nonneg_left (hBC hy) (norm_nonneg _))
  refine ⟨θ, m ^ 2 / C, C, by positivity, hC, hθ, fun x => ⟨?_, hKC x⟩, fun x hx =>
    ⟨?_, hBC hx, (div_le_self (by positivity) (le_max_right _ _)).trans (h2 hx)⟩⟩
  · have h5 := h4 (lift x)
    rwa [proj_lift] at h5
  · rw [div_le_iff₀' hC]
    exact (h3 hx).trans (mul_le_mul_of_nonneg_right (hKC x) (norm_nonneg _))

/-- At a point over the complement the field of length one is the other one, divided by its
length. -/
private theorem readField_unitField_apply (h : IsSphere Γ.complement G A₀ R F fun x => (j x).1)
    (v : Fin 3 → ℍ[ℝ] → ℝ) {x : X} (hx : (j x).1 ∈ Γ.complement) :
    readField G R (fun x => (j x).1) (unitField G v) x =
      ‖readField G R (fun x => (j x).1) v x‖⁻¹ • readField G R (fun x => (j x).1) v x := by
  rw [← proj_lift (I := 𝓡 3) x] at hx ⊢
  exact readField_unitField h.isReading hx v

variable [CompactSpace X]

/-- **The field tangent to the link** has length one and bounded derivatives. -/
theorem exists_isRoughForm_readField (hζ : IsDefiningFunction Γ ζ.toFun)
    (hj : ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
    (h : IsSphere Γ.complement G A₀ R F fun x => (j x).1) (J : TangentField Γ.link) :
    (∀ x, (j x).1 ∈ Γ.complement → ‖readField G R (fun x => (j x).1) (unitField G J.toFun) x‖ = 1) ∧
      ∃ C, T.IsRoughForm {x | (j x).1 ∉ Γ.complement} C
        (readField G R (fun x => (j x).1) (unitField G J.toFun)) := by
  obtain ⟨θ, c, C, hc, hC, -, -, h1⟩ := exists_norm_readField_ge hζ hj h J
  obtain ⟨B, hB⟩ := exists_norm_deriv_readField_le hζ hj h J
  have h0 {x : X} (hx : (j x).1 ∈ Γ.complement) :
      ‖readField G R (fun x => (j x).1) J.toFun x‖ ≠ 0 := (hc.trans_le (h1 x hx).1).ne'
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [readField_unitField_apply h _ hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 hx)]
  have h2 : T.IsRoughForm {x | (j x).1 ∉ Γ.complement} B.toNNReal
      (readField G R (fun x => (j x).1) J.toFun) := by
    refine ⟨fun hy => isSmoothAt_readField_proj h J (not_not.1 hy), fun hx =>
      (hB _ (not_not.1 hx)).1.trans (Real.le_coe_toNNReal _), fun {y} i hy => ?_⟩
    rw [(MetricBundle.isSmoothAt_proj.2
      (isSmoothAt_readField_proj h J (not_not.1 hy))).isDiffAt.deriv_proj]
    exact ((hB _ (not_not.1 hy)).2 i).trans (Real.le_coe_toNNReal _)
  obtain ⟨C', hC'⟩ := h2.exists_inv_norm_smul hc fun x hx => (h1 x (not_not.1 hx)).1
  exact ⟨C', hC'.congr h.isClosed fun x hx => readField_unitField_apply h _ (not_not.1 hx)⟩

/-- **A smooth one-form** is near to the field tangent to the link. -/
theorem exists_isSmooth_inner_readField_ge (hζ : IsDefiningFunction Γ ζ.toFun)
    (hj : ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
    (h : IsSphere Γ.complement G A₀ R F fun x => (j x).1) (J : TangentField Γ.link) :
    ∃ w : X → PiLp 2 fun _ : Fin 3 => ℝ, (MetricBundle.trivial T ℝ).forms.IsSmooth w ∧
      (∀ x, ‖w x‖ = 1) ∧ ∃ c > 0, ∀ x, (j x).1 ∈ Γ.complement →
        c ≤ ⟪w x, readField G R (fun x => (j x).1) (unitField G J.toFun) x⟫ := by
  obtain ⟨θ, c, C, hc, hC, hθ, hθ1, h1⟩ := exists_norm_readField_ge hζ hj h J
  have h0 (x : X) : θ x ≠ 0 := norm_pos_iff.1 (hc.trans_le (hθ1 x).1)
  refine ⟨fun x => ‖θ x‖⁻¹ • θ x, InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
    (InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul
      (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hθ y) (h0 _)).2, fun x => ?_,
    C⁻¹ * (C⁻¹ * c), by positivity, fun x hx => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]
  · obtain ⟨h2, h3, h4⟩ := h1 x hx
    rw [readField_unitField_apply h _ hx, real_inner_smul_left, real_inner_smul_right]
    gcongr
    exacts [hc.trans_le (hθ1 x).1, (hθ1 x).2, hc.trans_le h2]

end FurtherProofs.Orbifold
