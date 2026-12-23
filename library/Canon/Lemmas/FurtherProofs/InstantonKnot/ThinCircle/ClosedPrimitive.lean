/-
Closed one-forms on a manifold which is a cylinder off a part where they are exact.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Pasting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderPrimitive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature

/-!
# Primitives from a part of a manifold

The upper part of a manifold is identified with the upper part of a cylinder.  If a closed one-form
with values in a flat bundle is the covariant derivative of a section over the lower part, then it
is one over the whole manifold: after a cut-off the rest of the form lives on the cylinder, where it
has a primitive without support on the lower part.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_gradient_eq_of_lowerPart`: the section.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N]
  [T2Space N] [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M (n + 1)} {F : MetricBundle T ℍ[ℝ]}
  {T' : MetricFrame I' N n} {F' : MetricBundle T' ℍ[ℝ]} {h : M → ℝ} {h' : ℝ × N → ℝ}
  {j : OpenPartialHomeomorph M (ℝ × N)}

/-- **A closed form which is exact over the lower part is exact**, if the upper part is that of a
cylinder. -/
theorem exists_gradient_eq_of_lowerPart (hj : IsLowerPart j (fun x => -h x) fun q => -h' q)
    (hF : F.IsIdentification F'.cylinder j) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh' : Continuous h')
    (h0 : IsPreconnected {q | h' q < 0}) {R : ℝ} (hR : ∀ t < R, ∀ y, h' (t, y) < 0)
    (hc : ∀ i j x, F.curvatureMap i j x = 0) {a : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) (hd : ∀ i j x, F.extDeriv a i j x = 0) {s : M → ℍ[ℝ]}
    (hs : ∀ x, h x ≤ 1 / 2 → F.IsSmoothAt s x ∧ F.gradient s x = a x) :
    ∃ σ, F.IsSmooth σ ∧ F.gradient σ = a ∧ ∀ x, h x < 0 → σ x = s x := by
  classical
  have hgr {f g : M → ℍ[ℝ]} {x : M} (h : f =ᶠ[𝓝 x] g) : F.gradient f x = F.gradient g x :=
    PiLp.ext fun i => deriv_congr_of_eventuallyEq h i
  -- the section over the lower part, cut off
  let χ (x : M) : ℝ := Real.smoothTransition (4 * (3 / 8 - h x))
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))).contMDiff.comp hh
  have hχ1 {x : M} (hx : h x < 1 / 8) : χ x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  let s₁ (x : M) : ℍ[ℝ] := χ x • s x
  have hs1 {x : M} (hx : h x < 1 / 8) : s₁ =ᶠ[𝓝 x] s := by
    filter_upwards [(isOpen_lt hh.continuous continuous_const).mem_nhds hx] with y hy
    exact (congrArg (· • s y) (hχ1 hy)).trans (one_smul ℝ _)
  have hs₁ : F.IsSmooth s₁ := isSmooth_iff.2 fun x => by
    by_cases hx : h x ≤ 1 / 2
    · exact (hs x hx).1.smul hχ.contMDiffAt
    · have h1 : 3 / 8 < h x := by linarith
      refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hh.continuous).mem_nhds h1] with y hy
      have h2 : 3 / 8 < h y := hy
      have h2 : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      exact (congrArg (· • s y) h2).trans (zero_smul ℝ _)
  -- the rest of the form
  let b (x : M) : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] := a x - F.gradient s₁ x
  have hb : F.forms.IsSmooth b := ha.sub (isSmooth_gradient hs₁)
  have hb0 {x : M} (hx : h x < 1 / 8) : b x = 0 := by
    rw [show b x = a x - F.gradient s₁ x from rfl, hgr (hs1 hx), (hs x (by linarith)).2,
      sub_self]
  have hbd (i j : Fin (n + 1)) (x : M) : F.extDeriv b i j x = 0 := by
    have h1 := (isSmooth_gradient hs₁).isDiffAt x
    have h2 : F.extDeriv (F.gradient s₁) i j x = 0 := by
      rw [extDeriv_gradient (hs₁.isSmoothAt x), hc, zero_apply]
    have h3 : F.extDeriv b i j x = F.extDeriv a i j x - F.extDeriv (F.gradient s₁) i j x := by
      simp only [extDeriv, b, deriv_sub (ha.isDiffAt x) h1, PiLp.sub_apply]
      abel
    rw [h3, hd, h2, sub_zero]
  -- this part lives on the cylinder
  have hjs {x : M} : x ∈ j.source ↔ -1 < h x := by
    rw [hj.source_eq]
    exact neg_lt (a := h x)
  have hjt {q : ℝ × N} : q ∈ j.target ↔ -1 < h' q := by
    rw [hj.target_eq]
    exact neg_lt (a := h' q)
  have hjh {x : M} (hx : -1 < h x) : h' (j x) = h x :=
    neg_injective (hj.apply_eq x (neg_lt.1 hx))
  let c (q : ℝ × N) : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] := if -1 < h' q then b (j.symm q) else 0
  have hcb {x : M} (hx : -1 < h x) : c (j x) = b x :=
    (if_pos ((hjh hx).symm ▸ hx)).trans (congrArg b (j.left_inv (hjs.2 hx)))
  have hcb' {x : M} (hx : -1 < h x) : c ∘ j =ᶠ[𝓝 x] b := by
    filter_upwards [(isOpen_lt continuous_const hh.continuous).mem_nhds hx] with y hy using hcb hy
  have hc0 {q : ℝ × N} (hq : h' q < 1 / 8) : c q = 0 := by
    by_cases hq' : -1 < h' q
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = q :=
        ⟨_, j.map_target (hjt.2 hq'), j.right_inv (hjt.2 hq')⟩
      have hx' := hjs.1 hx
      exact (hcb hx').trans (hb0 ((hjh hx').symm.trans_lt hq))
    · exact if_neg hq'
  have hcase (q : ℝ × N) : c =ᶠ[𝓝 q] 0 ∨ ∃ x, -1 < h x ∧ j x = q := by
    by_cases hq : h' q < 1 / 8
    · left
      filter_upwards [(isOpen_lt hh' continuous_const).mem_nhds hq] with y hy using hc0 hy
    · have hq' := hjt.2 (by linarith : -1 < h' q)
      exact .inr ⟨_, hjs.1 (j.map_target hq'), j.right_inv hq'⟩
  have hcs : F'.cylinder.forms.IsSmooth c := isSmooth_iff.2 fun q => by
    obtain hq | ⟨x, hx, rfl⟩ := hcase q
    · exact (isSmooth_zero.isSmoothAt q).congr_of_eventuallyEq hq
    · exact (hF.forms.isSmoothAt_comp_iff (hjs.2 hx)).1
        ((hb.isSmoothAt x).congr_of_eventuallyEq (hcb' hx))
  have hcd (q : ℝ × N) (i : Fin n) : F'.cylinder.extDeriv c 0 i.succ q = 0 := by
    obtain hq | ⟨x, hx, rfl⟩ := hcase q
    · have h1 (i : Fin (n + 1)) : F'.cylinder.forms.deriv i c q = 0 :=
        (deriv_congr_of_eventuallyEq hq i).trans
          (deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport]))
      rw [extDeriv, h1, h1, PiLp.zero_apply, PiLp.zero_apply, sub_zero]
    · rw [← hF.extDeriv_comp (hjs.2 hx) (hcs.isDiffAt _), ← hbd 0 i.succ x]
      simp only [extDeriv, deriv_congr_of_eventuallyEq (hcb' hx)]
  obtain ⟨t, ht, htc, ht0⟩ := exists_gradient_cylinder_eq hcs hcd
    (isOpen_lt hh' continuous_const) h0 (fun q (hq : h' q < 0) => hc0 (by linarith)) hR
  -- the primitive on the manifold
  let τ (x : M) : ℍ[ℝ] := if -1 < h x then t (j x) else 0
  have hτ0 {x : M} (hx : h x < 0) : τ x = 0 := by
    by_cases hx' : -1 < h x
    · exact (if_pos hx').trans (ht0 _ ((hjh hx').trans_lt hx))
    · exact if_neg hx'
  have hτ (x : M) : F.IsSmoothAt τ x ∧ F.gradient τ x = b x := by
    by_cases hx : h x < 0
    · have h1 : τ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt hh.continuous continuous_const).mem_nhds hx] with y hy
          using hτ0 hy
      refine ⟨(isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq h1, ?_⟩
      rw [hgr h1, hb0 (by linarith)]
      exact gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])
    · have hx' : -1 < h x := by linarith
      have h1 : τ =ᶠ[𝓝 x] t ∘ j := by
        filter_upwards [(isOpen_lt continuous_const hh.continuous).mem_nhds hx'] with y hy
          using if_pos hy
      refine ⟨((hF.isSmoothAt_comp_iff (hjs.2 hx')).2 (ht.isSmoothAt _)).congr_of_eventuallyEq h1,
        ?_⟩
      rw [hgr h1, hF.gradient_comp (hjs.2 hx') (ht.isDiffAt _), htc, hcb hx']
  refine ⟨fun x => s₁ x + τ x, hs₁.add (isSmooth_iff.2 fun x => (hτ x).1), funext fun x => ?_,
    fun x hx => ?_⟩
  · rw [gradient_add (hs₁.isDiffAt x) (hτ x).1.isDiffAt, (hτ x).2]
    exact add_sub_cancel _ _
  · show s₁ x + τ x = s x
    rw [(hs1 (by linarith : h x < 1 / 8)).self_of_nhds, hτ0 hx, add_zero]

end FurtherProofs.InstantonKnot.MetricBundle
