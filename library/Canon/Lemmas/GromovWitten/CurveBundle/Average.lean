/-
Charts of the total space of a curve bundle on which the group acts linearly.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Open
import Canon.Lemmas.GromovWitten.Orbibundle.Basic

/-!
# Linear charts of the total space

Over a chart of curves the group acts on the frames of a curve bundle by matrices which depend on
the point.  In the frame averaged over the group they are those at the centre, so that the total
space has a chart of an orbibundle.

## Main definitions

* `GromovWitten.CurveBundle.average`: the averaged change of frames.
* `GromovWitten.CurveBundle.rep`: the action on the fibre at the centre.

## Main results

* `GromovWitten.CurveBundle.average_act`: in the averaged frame the group acts as at the centre.
* `GromovWitten.CurveBundle.exists_orbibundleChart`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}

namespace CurveBundle

variable {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w) (X : CurveChart c)

/-- The action of the group on the fibre at the centre. -/
def rep : c.G →* ((ι → ℂ) ≃L[ℂ] (ι → ℂ)) :=
  have h : ∀ γ y, V.cocycle X γ⁻¹ 0 (V.cocycle X γ 0 y) = y := fun γ y => by
    have h := V.cocycle_mul X γ⁻¹ γ c.zero_mem
    rw [map_zero, inv_mul_cancel, V.cocycle_one X c.zero_mem] at h
    exact (DFunLike.congr_fun h y).symm
  { toFun := fun γ => .equivOfInverse (V.cocycle X γ 0) (V.cocycle X γ⁻¹ 0) (h γ)
      fun y => by simpa using h γ⁻¹ y
    map_one' := ContinuousLinearEquiv.ext (funext fun y =>
      DFunLike.congr_fun (V.cocycle_one X c.zero_mem) y)
    map_mul' := fun γ δ => ContinuousLinearEquiv.ext (funext fun y => by
      have h := V.cocycle_mul X γ δ c.zero_mem
      rw [map_zero] at h
      exact DFunLike.congr_fun h y) }

@[simp]
theorem rep_apply (γ : c.G) (y : ι → ℂ) : V.rep X γ y = V.cocycle X γ 0 y :=
  rfl

/-- The change of frames averaged over the group. -/
def average (v : Fin d → ℂ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  letI := Fintype.ofFinite c.G
  (Nat.card c.G : ℂ)⁻¹ • ∑ γ, (V.cocycle X γ⁻¹ 0).comp (V.cocycle X γ v)

/-- At the centre the frame stays. -/
@[simp]
theorem average_zero : V.average X 0 = 1 := by
  let := Fintype.ofFinite c.G
  have h : ∀ γ : c.G, (V.cocycle X γ⁻¹ 0).comp (V.cocycle X γ 0) = 1 := fun γ => by
    have h := V.cocycle_mul X γ⁻¹ γ c.zero_mem
    rw [map_zero, inv_mul_cancel, V.cocycle_one X c.zero_mem] at h
    exact h.symm
  have hc : (Nat.card c.G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [average, Finset.sum_congr rfl fun γ _ => h γ, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **In the averaged frame the group acts as at the centre.** -/
theorem average_act (δ : c.G) {v : Fin d → ℂ} (hv : v ∈ c.source) :
    (V.average X (c.act δ v)).comp (V.cocycle X δ v) =
      (V.cocycle X δ 0).comp (V.average X v) := by
  let := Fintype.ofFinite c.G
  simp only [average, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  congr 1
  rw [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_
  have h₁ := V.cocycle_mul X δ (γ * δ)⁻¹ c.zero_mem
  rw [map_zero, mul_inv_rev, mul_inv_cancel_left] at h₁
  rw [ContinuousLinearMap.comp_assoc, ← V.cocycle_mul X γ δ hv, Equiv.coe_mulRight, h₁,
    ContinuousLinearMap.comp_assoc, mul_inv_rev]

/-- The averaged change of frames commutes with the scalars. -/
theorem average_dilate (v : Fin d → ℂ) (t : ℂ) (y : ι → ℂ) (i : ι) :
    V.average X v (fun i => t ^ w i * y i) i = t ^ w i * V.average X v y i := by
  let := Fintype.ofFinite c.G
  have h : ∀ (γ : c.G) (v : Fin d → ℂ) (y : ι → ℂ), V.cocycle X γ v (fun i => t ^ w i * y i) =
      fun i => t ^ w i * V.cocycle X γ v y i := fun γ v y => funext (V.cocycle_dilate X γ v t y)
  simp only [average, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, h, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

/-- The averaged change of frames is continuous. -/
theorem continuousOn_average : ContinuousOn (V.average X)
    {v ∈ c.source | ∀ γ, X.param (c.act γ v) ∈ V.domain X.discs X.normalises} := by
  let := Fintype.ofFinite c.G
  have h : ∀ γ, ContinuousOn (fun v => (V.cocycle X γ⁻¹ 0).comp (V.cocycle X γ v))
      {v ∈ c.source | ∀ γ, X.param (c.act γ v) ∈ V.domain X.discs X.normalises} := fun γ => by
    refine continuousOn_const.clm_comp ((V.continuousOn_cocycle X γ).mono fun v hv => ?_)
    have := hv.2 1
    rw [map_one] at this
    exact ⟨hv.1, this, hv.2 γ⟩
  exact ContinuousOn.const_smul (c := (Nat.card c.G : ℂ)⁻¹)
    (continuousOn_finsetSum _ fun γ _ => h γ)

omit [Fintype ι] in
/-- The points where it is continuous are a neighbourhood of the centre. -/
theorem average_domain_mem_nhds : {v ∈ c.source | ∀ γ, X.param (c.act γ v) ∈
    V.domain X.discs X.normalises} ∈ 𝓝 (0 : Fin d → ℂ) := by
  refine inter_mem (c.isOpen_source.mem_nhds c.zero_mem) (eventually_all.2 fun γ => ?_)
  have h0 : (0 : Fin d → ℂ) ∈ V.chartBase X :=
    ⟨c.zero_mem, by rw [X.param_zero]; exact V.zero_mem_domain _ _⟩
  have hγ : Tendsto (c.act γ) (𝓝 0) (𝓝 0) := (c.act γ).continuous.tendsto' 0 0 (map_zero _)
  exact (hγ.eventually ((V.isOpen_chartBase X).mem_nhds h0)).mono fun v hv => hv.2

/-- Near the centre lies an open convex set, invariant under the group, inside every neighbourhood
of the centre. -/
theorem _root_.StableMappingClass.Moduli.OrbifoldChart.exists_invariant {B : Type*}
    [TopologicalSpace B] (c : OrbifoldChart d B) {N : Set (Fin d → ℂ)} (hN : N ∈ 𝓝 0) :
    ∃ S ⊆ N ∩ c.source, IsOpen S ∧ Convex ℝ S ∧ 0 ∈ S ∧ ∀ γ, ∀ u ∈ S, c.act γ u ∈ S := by
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1
    (inter_mem hN (c.isOpen_source.mem_nhds c.zero_mem))
  refine ⟨⋂ γ, c.act γ ⁻¹' Metric.ball 0 r, fun u hu => hrN ?_,
    isOpen_iInter_of_finite fun γ => Metric.isOpen_ball.preimage (c.act γ).continuous,
    convex_iInter fun γ => (convex_ball 0 r).linear_preimage
      (((c.act γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ).toLinearMap),
    by simp [hr], fun γ u hu => mem_iInter.2 fun δ => ?_⟩
  · have := mem_iInter.1 hu 1
    rwa [map_one] at this
  · have := mem_iInter.1 hu (δ * γ)
    rwa [map_mul] at this

/-- **A linear chart of the total space** over a part of the chart of curves. -/
theorem exists_orbibundleChart {r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w) (X : CurveChart c) :
    ∃ E : OrbibundleChart (Total.proj : V.Total → _) c r, ∀ u ∈ E.source,
      u ∈ V.chartBase X ∧ ∃ A : (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ), A = V.average X u ∧
        ∀ y, E.toFun (u, y) = V.ofChart X (u, A.symm y) := by
  have hD := V.average_domain_mem_nhds X
  have hinv : V.average X ⁻¹' range ((↑) : ((Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ)) → _) ∈
      𝓝 (0 : Fin d → ℂ) := by
    refine ((V.continuousOn_average X).continuousAt hD).preimage_mem_nhds ?_
    rw [average_zero]
    exact ContinuousLinearEquiv.nhds (.refl ℂ (Fin r → ℂ))
  obtain ⟨S, hS, hSo, hSc, h0S, hSi⟩ := c.exists_invariant (inter_mem hD hinv)
  have hSb : S ⊆ V.chartBase X := fun u hu => ⟨(hS hu).2, by
    have := (hS hu).1.1.2 1
    rwa [map_one] at this⟩
  choose! A hA using fun u hu => (hS (a := u) hu).1.2
  have hAc : ContinuousOn (fun u => (A u : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ))) S :=
    ((V.continuousOn_average X).mono fun u hu => (hS hu).1.1).congr hA
  have hAs : ContinuousOn (fun u => ((A u).symm : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ))) S := by
    intro u hu
    have h := ContinuousAt.comp_continuousWithinAt
      (f := fun u => (A u : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)))
      (contDiffAt_map_inverse (𝕜 := ℂ) (n := 0) (A u)).continuousAt (hAc u hu)
    exact h.congr (fun u _ => (ContinuousLinearMap.inverse_equiv (A u)).symm)
      (ContinuousLinearMap.inverse_equiv (A u)).symm
  have hAmap : ContinuousOn (fun q : (Fin d → ℂ) × (Fin r → ℂ) => (q.1, A q.1 q.2)) (S ×ˢ univ) :=
    continuousOn_fst.prodMk
      ((hAc.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd)
  have hSmap : ContinuousOn (fun q : (Fin d → ℂ) × (Fin r → ℂ) => (q.1, (A q.1).symm q.2))
      (S ×ˢ univ) :=
    continuousOn_fst.prodMk
      ((hAs.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd)
  refine ⟨{
    source := S
    isOpen_source := hSo
    convex_source := hSc
    zero_mem := h0S
    source_subset := fun u hu => (hS hu).2
    act_mem := hSi
    rep := V.rep X
    toFun := fun q => V.ofChart X (q.1, (A q.1).symm q.2)
    continuousOn := (V.continuousOn_ofChart X).comp hSmap fun q hq => ⟨hSb hq.1, trivial⟩
    isOpen_image := fun O hO hOo => ?_
    eq_iff := fun u hu u' hu' y y' => ?_
    proj_apply := fun u hu y => ((X.apply_eq u (hS hu).2).symm :) }, fun u hu =>
      ⟨hSb hu, A u, hA u hu, fun y => rfl⟩⟩
  · have : (fun q : (Fin d → ℂ) × (Fin r → ℂ) => V.ofChart X (q.1, (A q.1).symm q.2)) '' O =
        V.ofChart X '' (S ×ˢ univ ∩ (fun q => (q.1, A q.1 q.2)) ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, (A q.1).symm q.2), ⟨⟨(hO hq).1, trivial⟩, by simpa using hq⟩, rfl⟩
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        exact ⟨_, hq, by simp⟩
    rw [this]
    exact V.isOpen_image_ofChart X (hAmap.isOpen_inter_preimage (hSo.prod isOpen_univ) hOo)
      fun q hq => ⟨hSb hq.1.1, trivial⟩
  · rw [V.ofChart_eq_ofChart_iff X (hS hu).2 (hS hu').2]
    refine exists_congr fun γ => and_congr_right fun hγ => ?_
    subst hγ
    have h := DFunLike.congr_fun (V.average_act X γ (hS hu).2) ((A u).symm y)
    rw [← hA u hu, ← hA _ hu'] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h
    rw [rep_apply, ← h, ContinuousLinearEquiv.eq_symm_apply]

end CurveBundle

end GromovWitten
