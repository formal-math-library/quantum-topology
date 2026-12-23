/-
Normal sections of pushed-in spanning surfaces with finitely many transverse zeros.
-/
import Canon.Lemmas.Knot.GordonLitherland.PushIn
import Canon.Lemmas.Knot.GordonLitherland.NormalAlong
import Canon.Lemmas.Knot.GordonLitherland.ZeroIndex
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A normal section with prescribed boundary values and transverse zeros

On a spanning surface with depth function `f` a normal field `U` and a function `b` are built
whose values on the edge turn a given field `ν` into a tangent direction of the push-in.  Adding
`f` times a constant moves the common zeros of the pair without changing the edge values; for
almost every constant all of them are transverse, by an equidimensional theorem of Sard, so there
are finitely many.

## Main results

* `Knot.Link.IsSpanningSurface.exists_normalProjection`: the orthogonal projections onto the
  normal lines extend smoothly to a neighbourhood.
* `Knot.Link.IsSpanningSurface.exists_section`: the section.
-/

open scoped Manifold ContDiff Topology InnerProductSpace Gradient
open Set Filter MeasureTheory

noncomputable section

namespace Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace EdgeParam

variable {F C : Set E3} (c : EdgeParam F C)

/-- A vector orthogonal to the unit normal is in the range of the derivative of the
parametrisation. -/
theorem mem_range_fderiv_param_of_inner_normal {q : ℝ × ℝ} (hq : q ∈ c.dom) {a : E3}
    (ha : ⟪c.normal q, a⟫_ℝ = 0) : a ∈ range (fderiv ℝ c.param q) := by
  set T := fderiv ℝ c.param q (1, 0)
  set w := fderiv ℝ c.param q (0, 1)
  have hne : ⟪cross T w, cross T w⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.2 (c.rawNormal_ne_zero hq)
  have hraw : ⟪cross T w, a⟫_ℝ = 0 := by
    have hn : ‖c.rawNormal q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (c.rawNormal_ne_zero hq))
    rw [normal, inner_smul_left, conj_trivial, mul_eq_zero] at ha
    exact ha.resolve_left hn
  have he := inner_cross_self_smul T w a
  rw [hraw, zero_smul, zero_add] at he
  refine ⟨(⟪cross T w, cross T w⟫_ℝ)⁻¹ • (⟪w, w⟫_ℝ * ⟪a, T⟫_ℝ - ⟪T, w⟫_ℝ * ⟪a, w⟫_ℝ,
    ⟪T, T⟫_ℝ * ⟪a, w⟫_ℝ - ⟪T, w⟫_ℝ * ⟪a, T⟫_ℝ), ?_⟩
  have hlin : ∀ α β : ℝ, fderiv ℝ c.param q (α, β) = α • T + β • w := fun α β => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [map_smul, hlin, ← he, inv_smul_smul₀ hne]

/-- The map whose critical values are the constants that make a zero of the section degenerate. -/
def sardMap (a b₀ : ℝ × ℝ → ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) : ℝ × E3 :=
  (b₀ p.1, a p.1 • c.normal p.1 + fderiv ℝ c.param p.1 p.2)

variable {a b₀ : ℝ × ℝ → ℝ}

/-- The map is smooth over the open half-plane. -/
theorem contDiffOn_sardMap (ha : ContDiffOn ℝ ∞ a c.upper) (hb : ContDiffOn ℝ ∞ b₀ c.upper) :
    ContDiffOn ℝ ∞ (c.sardMap a b₀) (c.upper ×ˢ univ) := by
  have h1 : MapsTo Prod.fst (c.upper ×ˢ (univ : Set (ℝ × ℝ))) c.upper := fun _ hp => hp.1
  exact (hb.comp contDiff_fst.contDiffOn h1).prodMk
    (((ha.comp contDiff_fst.contDiffOn h1).smul
      ((c.contDiffOn_normal.mono inter_subset_left).comp contDiff_fst.contDiffOn h1)).add
      ((((c.contDiffOn_param.fderiv_of_isOpen c.isOpen_dom (by simp)).mono
        inter_subset_left).comp contDiff_fst.contDiffOn h1).clm_apply contDiff_snd.contDiffOn))

/-- Where the section `s` has a zero with degenerate derivative the derivative of the map is
degenerate: a kernel vector of the derivative of the section lifts to one of the map. -/
theorem exists_fderiv_sardMap_eq_zero (ha : ContDiffOn ℝ ∞ a c.upper)
    (hb : ContDiffOn ℝ ∞ b₀ c.upper) {q u ξ : ℝ × ℝ} (hq : q ∈ c.upper)
    (hbξ : fderiv ℝ b₀ q ξ = 0)
    (haξ : ⟪(c.sardMap a b₀ (q, u)).2, fderiv ℝ c.normal q ξ⟫_ℝ = fderiv ℝ a q ξ) :
    ∃ η, fderiv ℝ (c.sardMap a b₀) (q, u) (ξ, η) = 0 := by
  set M := c.sardMap a b₀ with hMdef
  have hnhds : c.upper ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (q, u) :=
    (c.isOpen_upper.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩
  have hM : HasFDerivAt M (fderiv ℝ M (q, u)) (q, u) :=
    (((c.contDiffOn_sardMap ha hb).contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  have hfst' : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) (q, u) :=
    hasFDerivAt_fst
  have hNq : HasFDerivAt c.normal (fderiv ℝ c.normal q) (q, u).1 :=
    ((c.contDiffOn_normal.contDiffAt (c.isOpen_dom.mem_nhds hq.1)).differentiableAt
      (by simp)).hasFDerivAt
  have haq : HasFDerivAt a (fderiv ℝ a q) (q, u).1 :=
    ((ha.contDiffAt (c.isOpen_upper.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hbq : HasFDerivAt b₀ (fderiv ℝ b₀ q) (q, u).1 :=
    ((hb.contDiffAt (c.isOpen_upper.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hN : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => c.normal p.1)
      ((fderiv ℝ c.normal q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) (q, u) :=
    hNq.comp (q, u) hfst'
  have ha' : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => a p.1)
      ((fderiv ℝ a q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) (q, u) :=
    haq.comp (q, u) hfst'
  have hb' : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => b₀ p.1)
      ((fderiv ℝ b₀ q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) (q, u) :=
    hbq.comp (q, u) hfst'
  have hid : (fun p : (ℝ × ℝ) × ℝ × ℝ => a p.1) =ᶠ[𝓝 (q, u)]
      fun p => ⟪(M p).2, c.normal p.1⟫_ℝ := by
    filter_upwards [hnhds] with p hp
    rw [real_inner_comm]
    simp [hMdef, sardMap, inner_add_right, inner_smul_right, c.inner_normal,
      c.norm_normal hp.1.1]
  have hfst : ∀ η, (fderiv ℝ M (q, u) (ξ, η)).1 = 0 := fun η => by
    have h := hM.fst.unique hb'
    have := congrArg (fun A : (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ => A (ξ, η)) h
    simpa [hbξ] using this
  have horth : ⟪(fderiv ℝ M (q, u) (ξ, 0)).2, c.normal q⟫_ℝ = 0 := by
    have h := (hM.snd.inner ℝ hN).unique (ha'.congr_of_eventuallyEq hid.symm)
    have := congrArg (fun A : (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ => A (ξ, 0)) h
    simp [fderivInnerCLM_apply, haξ] at this
    linarith
  obtain ⟨η, hη⟩ := c.mem_range_fderiv_param_of_inner_normal hq.1
    (by rw [real_inner_comm]; exact horth : ⟪c.normal q, (fderiv ℝ M (q, u) (ξ, 0)).2⟫_ℝ = 0)
  have hpart : ∀ v, fderiv ℝ M (q, u) (0, v) = (0, fderiv ℝ c.param q v) := fun v => by
    have h1 : HasFDerivAt (fun v => M (q, v))
        ((fderiv ℝ M (q, u)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ))) u :=
      hM.comp u (hasFDerivAt_prodMk_right q u)
    have h2 : HasFDerivAt (fun v => M (q, v))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (fderiv ℝ c.param q)) u :=
      (hasFDerivAt_const (b₀ q) u).prodMk
        ((fderiv ℝ c.param q).hasFDerivAt.const_add (a q • c.normal q))
    simpa using congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × E3 => A v) (h1.unique h2)
  refine ⟨-η, ?_⟩
  have hsplit : fderiv ℝ M (q, u) (ξ, -η) =
      fderiv ℝ M (q, u) (ξ, 0) + fderiv ℝ M (q, u) (0, -η) := by
    rw [← map_add]
    simp
  rw [hsplit, hpart, map_neg, hη]
  exact Prod.ext (by simp [hfst]) (by simp)

/-- The constants for which the pair with the given normal component and function, moved by `f`
times a constant, can have a degenerate zero in the chart, as an image of a negligible set. -/
theorem exists_null_forall_jac_ne_zero {W : Set E3} (hW : IsOpen W) (hFW : F ⊆ W)
    {P : E3 → E3 →L[ℝ] E3} (hP : ContDiffOn ℝ ∞ P W)
    (hPN : ∀ q ∈ c.dom, 0 ≤ q.2 → ∀ v, P (c.param q) v = ⟪v, c.normal q⟫_ℝ • c.normal q)
    {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hfpos : ∀ p ∈ F \ C, 0 < f p)
    {U₀ : E3 → E3} {b₀ : E3 → ℝ} (hU₀ : ContDiffOn ℝ ∞ U₀ W) (hb₀ : ContDiffOn ℝ ∞ b₀ W)
    (hUn : ∀ k : ℝ × E3, ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x,
      ⟪U₀ x + f x • P x k.2, w⟫_ℝ = 0)
    (e : (ℝ × E3) ≃L[ℝ] (ℝ × ℝ) × ℝ × ℝ) :
    ∃ S : Set ((ℝ × ℝ) × ℝ × ℝ), volume S = 0 ∧ ∀ k : ℝ × E3, e k ∉ S → ∀ q ∈ c.upper,
      U₀ (c.param q) + f (c.param q) • P (c.param q) k.2 = 0 →
      b₀ (c.param q) + f (c.param q) * k.1 = 0 →
      c.jac (fun x => U₀ x + f x • P x k.2) (fun x => b₀ x + f x * k.1) q ≠ 0 := by
  have hqF : ∀ q ∈ c.upper, c.param q ∈ F := fun q hq => c.param_mem hq.1 hq.2.le
  have hfq : ∀ q ∈ c.upper, 0 < f (c.param q) := fun q hq =>
    hfpos _ ⟨hqF q hq, fun h => hq.2.ne' ((c.param_mem_edge_iff hq.1).1 h)⟩
  have hps : ContDiffOn ℝ ∞ c.param c.upper := c.contDiffOn_param.mono inter_subset_left
  have hNs : ContDiffOn ℝ ∞ c.normal c.upper := c.contDiffOn_normal.mono inter_subset_left
  have hmaps : MapsTo c.param c.upper W := fun q hq => hFW (hqF q hq)
  have hFs : ContDiffOn ℝ ∞ (fun q => f (c.param q)) c.upper := hf.comp_contDiffOn hps
  set A : ℝ × ℝ → ℝ := fun q => -⟪U₀ (c.param q), c.normal q⟫_ℝ / f (c.param q) with hAdef
  set B : ℝ × ℝ → ℝ := fun q => -b₀ (c.param q) / f (c.param q) with hBdef
  have hA : ContDiffOn ℝ ∞ A c.upper :=
    (((hU₀.comp hps hmaps).inner ℝ hNs).neg).div hFs fun q hq => (hfq q hq).ne'
  have hB : ContDiffOn ℝ ∞ B c.upper :=
    ((hb₀.comp hps hmaps).neg).div hFs fun q hq => (hfq q hq).ne'
  set M : (ℝ × ℝ) × ℝ × ℝ → (ℝ × ℝ) × ℝ × ℝ := fun p => e (c.sardMap A B p) with hM
  set S₀ := {p : (ℝ × ℝ) × ℝ × ℝ | p.1 ∈ c.upper ∧ (fderiv ℝ M p).det = 0} with hS₀
  have hnhds : ∀ p : (ℝ × ℝ) × ℝ × ℝ, p.1 ∈ c.upper → c.upper ×ˢ univ ∈ 𝓝 p := fun p hp =>
    (c.isOpen_upper.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩
  have hdiff : ∀ p : (ℝ × ℝ) × ℝ × ℝ, p.1 ∈ c.upper →
      HasFDerivAt M ((e : ℝ × E3 →L[ℝ] (ℝ × ℝ) × ℝ × ℝ).comp (fderiv ℝ (c.sardMap A B) p)) p :=
    fun p hp => e.hasFDerivAt.comp p
      (((c.contDiffOn_sardMap hA hB).contDiffAt (hnhds p hp)).differentiableAt
        (by simp)).hasFDerivAt
  have : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine ⟨M '' S₀, addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun p hp => ((hdiff p hp.1).differentiableAt.hasFDerivAt.hasFDerivWithinAt))
    (fun p hp => hp.2), fun k hk q hq hU hb hjac => hk ?_⟩
  have hz := hPN q hq.1 hq.2.le k.2
  have hUN : ⟪U₀ (c.param q), c.normal q⟫_ℝ + f (c.param q) * ⟪k.2, c.normal q⟫_ℝ = 0 := by
    have := congrArg (fun v : E3 => ⟪v, c.normal q⟫_ℝ) hU
    simpa [hz, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      c.norm_normal hq.1] using this
  have hA1 : A q = ⟪k.2, c.normal q⟫_ℝ := by
    rw [hAdef, div_eq_iff (hfq q hq).ne']
    linarith
  have hB1 : B q = k.1 := by
    rw [hBdef, div_eq_iff (hfq q hq).ne']
    linarith
  obtain ⟨u, hu⟩ := c.mem_range_fderiv_param_of_inner_normal hq.1
    (a := k.2 - A q • c.normal q) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, c.norm_normal hq.1,
        hA1, real_inner_comm]
      ring)
  have hk' : c.sardMap A B (q, u) = k := Prod.ext hB1 (by simp [sardMap, hu])
  refine ⟨(q, u), ⟨hq, ?_⟩, congrArg e hk'⟩
  -- the degenerate derivative of the pair gives a kernel vector
  have hUs : ContDiffOn ℝ ∞ (fun x => U₀ x + f x • P x k.2) W :=
    hU₀.add (hf.contDiffOn.smul (hP.clm_apply contDiffOn_const))
  have hbs : ContDiffOn ℝ ∞ (fun x => b₀ x + f x * k.1) W :=
    hb₀.add (hf.contDiffOn.mul contDiffOn_const)
  set g := c.sectionMap (fun x => U₀ x + f x • P x k.2) (fun x => b₀ x + f x * k.1) with hg
  have hdet : (fderiv ℝ g q).det = 0 := by
    rw [hg, c.det_fderiv_sectionMap hW hUs hbs (hUn k) hq.1 hq.2.le (hmaps hq), hjac]
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ : ℝ × ℝ, fderiv ℝ g q ξ = 0 ∧ ξ ≠ 0 := by
    obtain ⟨ξ, h1, h2⟩ := SetLike.exists_of_lt
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ g q : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) hdet)
    exact ⟨ξ, h1, fun h => h2 (h ▸ Submodule.zero_mem _)⟩
  have hev : g =ᶠ[𝓝 q] fun r => (f (c.param r) * (⟪k.2, c.normal r⟫_ℝ - A r),
      f (c.param r) * (k.1 - B r)) := by
    filter_upwards [c.isOpen_upper.mem_nhds hq] with r hr
    have hr0 := (hfq r hr).ne'
    refine Prod.ext ?_ ?_
    · simp only [hg, sectionMap, hAdef, hPN r hr.1 hr.2.le, inner_add_left, inner_smul_left,
        conj_trivial, real_inner_self_eq_norm_sq, c.norm_normal hr.1]
      field_simp
      ring
    · simp only [hg, sectionMap, hBdef]
      field_simp
      ring
  have hFd : HasFDerivAt (fun r => f (c.param r)) (fderiv ℝ (fun r => f (c.param r)) q) q :=
    ((hFs.contDiffAt (c.isOpen_upper.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hNd : HasFDerivAt c.normal (fderiv ℝ c.normal q) q :=
    ((c.contDiffOn_normal.contDiffAt (c.isOpen_dom.mem_nhds hq.1)).differentiableAt
      (by simp)).hasFDerivAt
  have hAd : HasFDerivAt A (fderiv ℝ A q) q :=
    ((hA.contDiffAt (c.isOpen_upper.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hBd : HasFDerivAt B (fderiv ℝ B q) q :=
    ((hB.contDiffAt (c.isOpen_upper.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hD := ((hFd.mul (((hasFDerivAt_const k.2 q).inner ℝ hNd).sub hAd)).prodMk
    (hFd.mul ((hasFDerivAt_const k.1 q).sub hBd))).congr_of_eventuallyEq hev
  have h1 : ⟪k.2, fderiv ℝ c.normal q ξ⟫_ℝ = fderiv ℝ A q ξ ∧ fderiv ℝ B q ξ = 0 := by
    rw [hD.fderiv, Prod.ext_iff] at hξ
    obtain ⟨h1, h2⟩ := hξ
    simp [hA1, hB1, fderivInnerCLM_apply, (hfq q hq).ne', sub_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨η, hη⟩ := c.exists_fderiv_sardMap_eq_zero hA hB (u := u) hq h1.2 (by
    rw [hk']
    exact h1.1)
  by_contra hne
  have hdetM : LinearMap.det ((fderiv ℝ M (q, u)) :
      (ℝ × ℝ) × ℝ × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ × ℝ) ≠ 0 := hne
  have h3 : fderiv ℝ M (q, u) (ξ, η) = 0 := by
    rw [(hdiff (q, u) hq).fderiv]
    simp [hη]
  have h4 := congrArg ((LinearMap.equivOfDetNeZero _ hdetM).symm) h3
  have h5 : (LinearMap.equivOfDetNeZero _ hdetM).symm (fderiv ℝ M (q, u) (ξ, η)) = (ξ, η) :=
    (LinearMap.equivOfDetNeZero _ hdetM).symm_apply_apply (ξ, η)
  rw [h5, map_zero, Prod.mk_eq_zero] at h4
  exact hξ0 h4.1

end EdgeParam

namespace Link.IsSpanningSurface

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

/-- The orthogonal projections onto the normal lines of a spanning surface extend to a smooth
field of endomorphisms near it. -/
theorem exists_normalProjection (hF : L.IsSpanningSurface F) :
    ∃ (W : Set E3) (P : E3 → E3 →L[ℝ] E3), IsOpen W ∧ F ⊆ W ∧ ContDiffOn ℝ ∞ P W ∧
      ∀ (c : EdgeParam F L.carrier), ∀ q ∈ c.dom, 0 ≤ q.2 →
        ∀ v, P (c.param q) v = ⟪v, c.normal q⟫_ℝ • c.normal q := by
  have hloc : ∀ p : E3, p ∈ F → ∃ (O : Set E3) (N : E3 → E3), IsOpen O ∧ p ∈ O ∧
      ContDiffOn ℝ ∞ N O ∧ ∀ q ∈ O ∩ F, ‖N q‖ = 1 ∧
        ∀ w ∈ tangentConeAt ℝ F q, ⟪N q, w⟫_ℝ = 0 := fun p hp => by
    obtain ⟨O, N, hO, hpO, hN, -, hset⟩ := exists_localNormal hF.2.2.1 hF.2.2.2 hp
    refine ⟨O, N, hO, hpO, hN, fun q hq => ⟨(hset q hq).1, ?_⟩⟩
    have hmem : N q ∈ ({N q, -N q} : Set E3) := Or.inl rfl
    rw [← (hset q hq).2] at hmem
    exact hmem.2
  choose! O N hOo hpO hNs hN using hloc
  have hb : ∀ p : E3, p ∈ F → ∃ χ : E3 → ℝ, tsupport χ ⊆ O p ∧ HasCompactSupport χ ∧
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ χ p = 1 := fun p hp =>
    exists_contDiff_tsupport_subset ((hOo p hp).mem_nhds (hpO p hp))
  choose! χ hχO _ hχs hχr hχ1 using hb
  obtain ⟨s, hsF, hcov⟩ := hF.1.elim_nhds_subcover (fun p => {q | 0 < χ p q}) fun p hp =>
    (isOpen_lt continuous_const (hχs p hp).continuous).mem_nhds (by simp [hχ1 p hp])
  set S : E3 → ℝ := fun x => ∑ p ∈ s, χ p x with hSdef
  set Q : E3 → E3 →L[ℝ] E3 := fun x =>
    ∑ p ∈ s, χ p x • (innerSL ℝ (N p x)).smulRight (N p x) with hQdef
  have hS : ContDiff ℝ ∞ S := ContDiff.sum fun p hp => hχs p (hsF p hp)
  have hQ : ContDiff ℝ ∞ Q := ContDiff.sum fun p hp =>
    contDiff_smul_of_tsupport_subset (hχs p (hsF p hp)) (hOo p (hsF p hp))
      (((innerSL ℝ).contDiff.comp_contDiffOn (hNs p (hsF p hp))).smulRight (hNs p (hsF p hp)))
      (hχO p (hsF p hp))
  have hSpos : ∀ x ∈ F, 0 < S x := fun x hx => by
    obtain ⟨p₀, hp₀, hp₀x⟩ := mem_iUnion₂.1 (hcov hx)
    exact Finset.sum_pos' (fun p hp => (hχr p (hsF p hp) (mem_range_self x)).1)
      ⟨p₀, hp₀, hp₀x⟩
  refine ⟨{x | 0 < S x}, fun x => (S x)⁻¹ • Q x, isOpen_lt continuous_const hS.continuous, hSpos,
    (hS.contDiffOn.inv fun x hx => ne_of_gt hx).smul hQ.contDiffOn, fun c q hq h0 v => ?_⟩
  have hx := c.param_mem hq h0
  have hterm : ∀ p ∈ s, (χ p (c.param q) • (innerSL ℝ (N p (c.param q))).smulRight
      (N p (c.param q))) v = χ p (c.param q) • (⟪v, c.normal q⟫_ℝ • c.normal q) := by
    intro p hp
    rcases eq_or_ne (χ p (c.param q)) 0 with hz | hz
    · simp [hz]
    obtain ⟨h1, h2⟩ := hN p (hsF p hp) (c.param q)
      ⟨hχO p (hsF p hp) (subset_tsupport _ hz), hx⟩
    have he := c.eq_smul_normal hq (a := N p (c.param q)) fun ξ =>
      h2 _ ((c.mem_tangentConeAt_iff hq h0).2 (mem_range_self ξ))
    set k := ⟪N p (c.param q), c.normal q⟫_ℝ
    have hk : k * k = 1 := by
      have := congrArg norm he
      rw [h1, norm_smul, c.norm_normal hq, mul_one, Real.norm_eq_abs] at this
      rw [← abs_mul_abs_self, ← this, mul_one]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, he, inner_smul_left, conj_trivial, smul_smul,
      real_inner_comm (c.normal q) v]
    congr 1
    linear_combination (χ p (c.param q) * ⟪c.normal q, v⟫_ℝ) * hk
  show ((S (c.param q))⁻¹ • Q (c.param q)) v = _
  rw [smul_apply, hQdef, sum_apply,
    Finset.sum_congr rfl hterm, ← Finset.sum_smul, smul_smul,
    inv_mul_cancel₀ (hSpos _ hx).ne', one_smul]

/-- **A section with transverse zeros.**  Near a spanning surface with depth function `f` there
are a field `U`, normal to the surface, and a function `b` such that along the edge
`(lam ^ 2)⁻¹ • (U + b • ∇f) - ν` is tangent to the surface with derivative of `f` equal to `-b`,
and the common zeros of the pair are finitely many, off the edge, with nonzero index density. -/
theorem exists_section (hF : L.IsSpanningSurface F) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hfpos : ∀ p ∈ F \ L.carrier, 0 < f p)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ a : ℝ, w ≠ a • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {ν : E3 → E3} (hνs : ContDiff ℝ ∞ ν)
    (hν : ∀ i t, ‖ν (L i t)‖ = 1 ∧ ⟪ν (L i t), deriv (L i) t⟫_ℝ = 0)
    {lam : E3 → ℝ} (hlams : ContDiff ℝ ∞ lam) (hlam : ∀ x, 0 < lam x) :
    ∃ (W : Set E3) (U : E3 → E3) (b : E3 → ℝ) (Z : Finset E3),
      IsOpen W ∧ F ⊆ W ∧ ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ b W ∧
      (∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0) ∧
      (∀ i t,
        (lam (L i t) ^ 2)⁻¹ • (U (L i t) + b (L i t) • ∇ f (L i t)) - ν (L i t) ∈
            tangentConeAt ℝ F (L i t) ∧
          fderiv ℝ f (L i t)
            ((lam (L i t) ^ 2)⁻¹ • (U (L i t) + b (L i t) • ∇ f (L i t)) - ν (L i t)) =
              -b (L i t)) ∧
      (∀ x, x ∈ Z ↔ x ∈ F ∧ b x = 0 ∧ U x = 0) ∧ (∀ x ∈ Z, x ∉ L.carrier) ∧
      ∀ z ∈ Z, ∃ c : EdgeParam F L.carrier,
        z ∈ c.chart.source ∧ c.jac U b (c.coord z) ≠ 0 := by
  have hCc : IsClosed L.carrier := L.isClosed_carrier
  obtain ⟨W, P, hW, hFW, hP, hPN⟩ := hF.exists_normalProjection
  have hdot : ∀ x w, ⟪∇ f x, w⟫_ℝ = fderiv ℝ f x w := fun x w => by simp [gradient]
  have hgs : ContDiff ℝ ∞ fun x => ∇ f x :=
    (InnerProductSpace.toDual ℝ E3).symm.contDiff.comp (contDiff_infty_iff_fderiv.1 hf).2
  set v : E3 → E3 := fun x => ∇ f x - P x (∇ f x) with hvdef
  have hv : ContDiffOn ℝ ∞ v W := hgs.contDiffOn.sub (hP.clm_apply hgs.contDiffOn)
  set b₀ : E3 → ℝ := fun x => lam x ^ 2 * ⟪v x, ν x⟫_ℝ / (lam x ^ 2 + ‖v x‖ ^ 2) with hb₀def
  have hden : ∀ x, lam x ^ 2 + ‖v x‖ ^ 2 ≠ 0 := fun x => by
    have := hlam x
    positivity
  have hb₀ : ContDiffOn ℝ ∞ b₀ W :=
    ((hlams.contDiffOn.pow 2).mul (hv.inner ℝ hνs.contDiffOn)).div
      ((hlams.contDiffOn.pow 2).add (hv.norm_sq ℝ)) fun x _ => hden x
  set U₀ : E3 → E3 := fun x => P x (lam x ^ 2 • ν x - b₀ x • ∇ f x) with hU₀def
  have hU₀ : ContDiffOn ℝ ∞ U₀ W :=
    hP.clm_apply (((hlams.contDiffOn.pow 2).smul hνs.contDiffOn).sub (hb₀.smul hgs.contDiffOn))
  have hchart : ∀ x ∈ F, ∃ c : EdgeParam F L.carrier, x ∈ c.chart.source := fun x hx =>
    exists_edgeParam hCc hF.2.2.1 hF.2.2.2 hx
  have hUn : ∀ k : ℝ × E3, ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x,
      ⟪U₀ x + f x • P x k.2, w⟫_ℝ = 0 := by
    intro k x hx w hw
    obtain ⟨c, hc⟩ := hchart x hx
    obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hx
    rw [← hqp] at hw ⊢
    obtain ⟨ξ, rfl⟩ := (c.mem_tangentConeAt_iff hqd hq0).1 hw
    simp [hU₀def, hPN c _ hqd hq0, inner_add_left, inner_sub_left, inner_smul_left, c.inner_normal]
  -- the values on the edge
  have hedge : ∀ i t, ((lam (L i t) ^ 2)⁻¹ • (U₀ (L i t) + b₀ (L i t) • ∇ f (L i t)) -
        ν (L i t) ∈ tangentConeAt ℝ F (L i t) ∧
      fderiv ℝ f (L i t) ((lam (L i t) ^ 2)⁻¹ • (U₀ (L i t) + b₀ (L i t) • ∇ f (L i t)) -
        ν (L i t)) = -b₀ (L i t)) ∧ ¬ (b₀ (L i t) = 0 ∧ U₀ (L i t) = 0) := by
    intro i t
    have hx := hF.apply_mem i t
    obtain ⟨c, hc⟩ := hchart _ hx
    obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hx
    set q := c.coord (L i t)
    set x := L i t
    have hPx : ∀ a, P x a = ⟪a, c.normal q⟫_ℝ • c.normal q := hqp ▸ hPN c q hqd hq0
    set N := c.normal q with hNdef
    set g := ∇ f x with hg
    have hNN : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, c.norm_normal hqd, one_pow]
    have hl2 : lam x ^ 2 ≠ 0 := pow_ne_zero _ (hlam x).ne'
    have hvx : v x = g - ⟪g, N⟫_ℝ • N := by simp [hvdef, hPx, ← hg]
    have hvν : ⟪v x, ν x⟫_ℝ = ⟪g, ν x⟫_ℝ - ⟪g, N⟫_ℝ * ⟪ν x, N⟫_ℝ := by
      rw [hvx, inner_sub_left, inner_smul_left, conj_trivial, real_inner_comm (ν x) N]
    have hvv : ‖v x‖ ^ 2 = ⟪g, g⟫_ℝ - ⟪g, N⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hvx]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm g N, hNN]
      ring
    have hU : U₀ x = (lam x ^ 2 * ⟪ν x, N⟫_ℝ - b₀ x * ⟪g, N⟫_ℝ) • N := by
      simp [hU₀def, hPx, ← hg, sub_smul, mul_smul]
    have hb : b₀ x * (lam x ^ 2 + (⟪g, g⟫_ℝ - ⟪g, N⟫_ℝ ^ 2)) =
        lam x ^ 2 * (⟪g, ν x⟫_ℝ - ⟪g, N⟫_ℝ * ⟪ν x, N⟫_ℝ) := by
      rw [← hvν, ← hvv, hb₀def, div_mul_cancel₀ _ (hden x)]
    clear_value b₀
    have horth : ⟪N, (lam x ^ 2)⁻¹ • (U₀ x + b₀ x • g) - ν x⟫_ℝ = 0 := by
      simp only [hU, inner_sub_right, inner_smul_right, inner_add_right, hNN,
        real_inner_comm N g, real_inner_comm N (ν x)]
      field_simp [(hlam x).ne']
      ring
    have htan : ∀ a : E3, ⟪N, a⟫_ℝ = 0 → a ∈ tangentConeAt ℝ F x := fun a ha => by
      have := (c.mem_tangentConeAt_iff hqd hq0).2
        (c.mem_range_fderiv_param_of_inner_normal hqd ha)
      rwa [hqp] at this
    refine ⟨⟨htan _ horth, ?_⟩, ?_⟩
    · rw [← hdot, ← hg]
      simp only [hU, inner_sub_right, inner_smul_right, inner_add_right]
      field_simp [(hlam x).ne']
      linear_combination hb
    rintro ⟨hb0, hU0⟩
    have h1 : ⟪ν x, N⟫_ℝ = 0 := by
      have := congrArg (fun a => ⟪a, N⟫_ℝ) (hU ▸ hU0)
      have hN0 : N ≠ 0 := fun h => by simp [h] at hNN
      simpa [inner_smul_left, hNN, hb0, hl2, hN0] using this
    have h2 : ⟪g, ν x⟫_ℝ = 0 := by
      simpa [hb0, h1, hl2] using hb.symm
    obtain ⟨w, hw, hnt⟩ := hF.exists_mem_posTangentConeAt i t
    have hperp : ∀ a ∈ tangentConeAt ℝ F x, ⟪N, a⟫_ℝ = 0 := fun a ha => by
      obtain ⟨ξ, rfl⟩ := (c.mem_tangentConeAt_iff hqd hq0).1 (hqp.symm ▸ ha)
      exact c.inner_normal q ξ
    have hne := (inner_cross_self_pos (L.deriv_ne_zero i t) hnt).ne'
    have hNc := eq_smul_cross_of_inner_eq_zero hne
      (hperp _ (hF.deriv_mem_tangentConeAt i t)) (hperp _ (tangentConeAt_mono_field hw))
    have hcν : ⟪cross (deriv (L i) t) w, ν x⟫_ℝ = 0 := by
      rw [real_inner_comm, hNc, inner_smul_left, conj_trivial, mul_eq_zero] at h1
      refine h1.resolve_left fun h => ?_
      rw [h, zero_smul] at hNc
      simp [hNc] at hNN
    have hexp := inner_cross_self_smul (deriv (L i) t) w (ν x)
    rw [hcν, zero_smul, zero_add, (hν i t).2] at hexp
    have hT : fderiv ℝ f x (deriv (L i) t) = 0 := by
      rw [← fderiv_comp_deriv _ (hf.differentiable (by simp) _)
        ((L.contDiff i).differentiable (by simp) t)]
      rw [show f ∘ L i = fun _ => (0 : ℝ) from
        funext fun s => hf0 _ (mem_iUnion.2 ⟨i, s, rfl⟩), deriv_const]
    have hνf : fderiv ℝ f x (ν x) = 0 := by rw [← hdot, ← hg, h2]
    have h3 := congrArg (fderiv ℝ f x) hexp
    simp [hT, hνf] at h3
    have h4 := congrArg (fun a => ⟪ν x, a⟫_ℝ) hexp
    simp [inner_add_right, inner_smul_right] at h4
    rcases h3 with (h3 | h3) | h3
    · exact L.deriv_ne_zero i t h3
    · rw [h3] at h4
      have hν0 : ν x ≠ 0 := fun h => by simpa [x, h] using (hν i t).1
      simp [hν0] at h4
      exact hne (by simp [h4])
    · exact (hfd i t w hw hnt).ne' h3
  -- a constant that avoids the critical values in finitely many charts
  rcases F.eq_empty_or_nonempty with hFe | ⟨p₀, hp₀⟩
  · subst hFe
    exact ⟨univ, 0, 0, ∅, isOpen_univ, empty_subset _, contDiffOn_const, contDiffOn_const,
      fun _ hx => hx.elim, fun i t => (hF.apply_mem i t).elim, by simp, by simp, by simp⟩
  have : Nonempty (EdgeParam F L.carrier) := ⟨(hchart p₀ hp₀).choose⟩
  choose! d hd using hchart
  obtain ⟨s, hsF, hcov⟩ := hF.1.elim_nhds_subcover (fun x => (d x).chart.source) fun x hx =>
    (d x).chart.open_source.mem_nhds (hd x hx)
  let e : (ℝ × E3) ≃L[ℝ] (ℝ × ℝ) × ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  choose S hS0 hS using fun x : E3 => (d x).exists_null_forall_jac_ne_zero hW hFW hP
    (hPN (d x)) hf hfpos hU₀ hb₀ hUn e
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ⋃ x ∈ s, S x := by
    by_contra h
    push Not at h
    have h0 : volume (⋃ x ∈ s, S x) = 0 :=
      (measure_biUnion_null_iff s.countable_toSet).2 fun x _ => hS0 x
    rw [eq_univ_of_forall h] at h0
    exact (Measure.measure_univ_ne_zero.2 (NeZero.ne _)) h0
  set k := e.symm y with hk
  set U := fun x => U₀ x + f x • P x k.2 with hUdef
  set b := fun x => b₀ x + f x * k.1 with hbdef
  have hUs : ContDiffOn ℝ ∞ U W :=
    hU₀.add (hf.contDiffOn.smul (hP.clm_apply contDiffOn_const))
  have hbs : ContDiffOn ℝ ∞ b W := hb₀.add (hf.contDiffOn.mul contDiffOn_const)
  have hfL : ∀ i t, f (L i t) = 0 := fun i t => hf0 _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hUL : ∀ i t, U (L i t) = U₀ (L i t) ∧ b (L i t) = b₀ (L i t) := fun i t => by
    simp [hUdef, hbdef, hfL i t]
  set Z₀ := {x | x ∈ F ∧ b x = 0 ∧ U x = 0} with hZ₀def
  have hZL : ∀ x ∈ Z₀, x ∉ L.carrier := fun x hx hxL => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxL
    exact (hedge i t).2 ⟨(hUL i t).2 ▸ hx.2.1, (hUL i t).1 ▸ hx.2.2⟩
  have hjac : ∀ z ∈ Z₀, ∃ c : EdgeParam F L.carrier, z ∈ c.chart.source ∧
      c.coord z ∈ c.upper ∧ c.jac U b (c.coord z) ≠ 0 := by
    intro z hz
    obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.1 (hcov hz.1)
    obtain ⟨hqd, hq0, hqp⟩ := (d x).coord_mem_dom hzx hz.1
    have hu : (d x).coord z ∈ (d x).upper := ⟨hqd, lt_of_le_of_ne hq0 fun h =>
      hZL z hz (hqp ▸ ((d x).param_mem_edge_iff hqd).2 h.symm)⟩
    refine ⟨d x, hzx, hu, hS x k ?_ _ hu (by rw [hqp]; exact hz.2.2) (by rw [hqp]; exact hz.2.1)⟩
    rw [hk, e.apply_symm_apply]
    exact fun h => hy (mem_biUnion hxs h)
  have hfin : Z₀.Finite := by
    have hcl : IsClosed Z₀ := by
      have he : Z₀ = F ∩ (fun x => (b x, U x)) ⁻¹' {0} := by
        ext x
        simp [hZ₀def, Prod.ext_iff]
        tauto
      rw [he]
      exact ((hbs.continuousOn.prodMk hUs.continuousOn).mono hFW).preimage_isClosed_of_isClosed
        hF.1.isClosed isClosed_singleton
    have hiso : ∀ z ∈ Z₀, ∃ V : Set E3, IsOpen V ∧ z ∈ V ∧ V ∩ Z₀ ⊆ {z} := by
      intro z hz
      obtain ⟨c, hzc, hu, hne⟩ := hjac z hz
      have hqp := (c.coord_mem_dom hzc hz.1).2.2
      have hzero : ∀ x ∈ Z₀, x ∈ c.chart.source → c.sectionMap U b (c.coord x) = 0 :=
        fun x hx hxc => by
          simp [EdgeParam.sectionMap, (c.coord_mem_dom hxc hx.1).2.2, hx.2.1, hx.2.2]
      obtain ⟨G, hGo, hzG, -, hinj, -, -⟩ := c.exists_sectionMap_localDiffeo hW hUs hbs
        (hUn k) hu hW subset_rfl (hqp.symm ▸ hFW hz.1) (mul_self_pos.2 hne) (hzero z hz hzc)
      refine ⟨c.chart.source ∩ c.coord ⁻¹' G,
        c.contDiffOn_coord.continuousOn.isOpen_inter_preimage c.chart.open_source hGo,
        ⟨hzc, hzG⟩, ?_⟩
      rintro x ⟨⟨hxc, hxG⟩, hx⟩
      rw [mem_singleton_iff, ← (c.coord_mem_dom hxc hx.1).2.2, ← hqp,
        hinj hxG hzG ((hzero x hx hxc).trans (hzero z hz hzc).symm)]
    choose! V hVo hzV hVZ using hiso
    obtain ⟨T, hTZ, hTcov⟩ := (hF.1.of_isClosed_subset hcl fun x hx => hx.1).elim_nhds_subcover
      V fun z hz => (hVo z hz).mem_nhds (hzV z hz)
    refine T.finite_toSet.subset fun x hx => ?_
    obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.1 (hTcov hx)
    obtain rfl : x = z := hVZ z (hTZ z hzT) ⟨hxz, hx⟩
    exact hzT
  refine ⟨W, U, b, hfin.toFinset, hW, hFW, hUs, hbs, hUn k, fun i t => ?_,
    fun x => hfin.mem_toFinset, fun x hx => hZL x (hfin.mem_toFinset.1 hx), fun z hz => ?_⟩
  · rw [(hUL i t).1, (hUL i t).2]
    exact (hedge i t).1
  · obtain ⟨c, hzc, -, hne⟩ := hjac z (hfin.mem_toFinset.1 hz)
    exact ⟨c, hzc, hne⟩

end Link.IsSpanningSurface

end Knot
