/-
Directions in which a continuous function increases.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Directions in which a function increases

A continuous function `c` on a normed space *rises* at a point in the direction `v` if it increases
along all short segments near the point whose directions are near `v`.  Such directions form a
convex cone, and they are carried to each other by changes of coordinates.

## Main definitions

* `FurtherProofs.TautFoliation.shortSegments a v`: the short segments near `a` in the directions
  near `v`.
* `FurtherProofs.TautFoliation.Rises c a v`: the function `c` rises at `a` in the direction `v`.
-/

open Set Filter
open scoped Topology

namespace FurtherProofs.TautFoliation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {a v w : E} {c c' : E → ℝ}

/-- The short segments near `a` in the directions near `v`; the triple `(b, t, u)` stands for the
segment from `b` to `b + t u`. -/
def shortSegments (a v : E) : Filter (E × ℝ × E) := 𝓝 a ×ˢ 𝓝[>] 0 ×ˢ 𝓝 v

omit [NormedSpace ℝ E] in
/-- Short segments near `a` begin near `a`. -/
theorem tendsto_start (a v : E) : Tendsto (fun p => p.1) (shortSegments a v) (𝓝 a) := tendsto_fst

omit [NormedSpace ℝ E] in
/-- Short segments are short. -/
theorem tendsto_length (a v : E) : Tendsto (fun p => p.2.1) (shortSegments a v) (𝓝[>] 0) :=
  tendsto_fst.comp tendsto_snd

omit [NormedSpace ℝ E] in
/-- Short segments in the directions near `v` have such directions. -/
theorem tendsto_direction (a v : E) : Tendsto (fun p => p.2.2) (shortSegments a v) (𝓝 v) :=
  tendsto_snd.comp tendsto_snd

/-- Short segments near `a` end near `a`. -/
theorem tendsto_end (a v : E) :
    Tendsto (fun p => p.1 + p.2.1 • p.2.2) (shortSegments a v) (𝓝 a) := by
  have h := (tendsto_start a v).add
    (((tendsto_length a v).mono_right nhdsWithin_le_nhds).smul (tendsto_direction a v))
  rwa [zero_smul, add_zero] at h

/-- The difference quotients of a strictly differentiable map, in all directions near `v`. -/
theorem tendsto_inv_smul_sub {f : E → F} {f' : E →L[ℝ] F} (hf : HasStrictFDerivAt f f' a) (v : E) :
    Tendsto (fun p => p.2.1⁻¹ • (f (p.1 + p.2.1 • p.2.2) - f p.1)) (shortSegments a v)
      (𝓝 (f' v)) := by
  have h1 := hf.isLittleO.comp_tendsto ((tendsto_end a v).prodMk_nhds (tendsto_start a v))
  have h2 : (fun p : E × ℝ × E => p.1 + p.2.1 • p.2.2 - p.1) =O[shortSegments a v]
      fun p => p.2.1 := by
    simp only [add_sub_cancel_left]
    simpa using (Asymptotics.isBigO_refl (fun p : E × ℝ × E => p.2.1) (shortSegments a v)).smul
      ((tendsto_direction a v).isBigO_one ℝ)
  have h3 := (h1.trans_isBigO h2).tendsto_inv_smul_nhds_zero
  have h4 := h3.add ((f'.continuous.tendsto v).comp (tendsto_direction a v))
  rw [zero_add] at h4
  refine h4.congr' (((tendsto_length a v).eventually self_mem_nhdsWithin).mono fun p hp => ?_)
  simp only [Function.comp_apply, add_sub_cancel_left, map_smul, smul_sub,
    inv_smul_smul₀ (ne_of_gt hp), sub_add_cancel]

/-- The function `c` increases along the short segments near `a` in the directions near `v`. -/
def Rises (c : E → ℝ) (a v : E) : Prop :=
  ∀ᶠ p in shortSegments a v, c p.1 < c (p.1 + p.2.1 • p.2.2)

/-- Whether a function rises depends only on its values near the point. -/
theorem Rises.congr (h : Rises c a v) (hc : c =ᶠ[𝓝 a] c') : Rises c' a v := by
  filter_upwards [h, (tendsto_start a v).eventually hc, (tendsto_end a v).eventually hc]
    with p h0 h1 h2
  rwa [← h1, ← h2]

/-- A function that rises at a point rises near it. -/
theorem Rises.eventually (h : Rises c a v) : ∀ᶠ b in 𝓝 a, Rises c b v := by
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h
  filter_upwards [hp.eventually_nhds] with b hb
  exact eventually_prod_iff.2 ⟨p, hb, q, hq, hpq⟩

/-- A function does not rise in the direction zero. -/
theorem Rises.ne_zero (h : Rises c a v) : v ≠ 0 := by
  rintro rfl
  have h1 : Tendsto (fun t : ℝ => (a, t, (0 : E))) (𝓝[>] 0) (shortSegments a 0) :=
    tendsto_const_nhds.prodMk (tendsto_id.prodMk tendsto_const_nhds)
  obtain ⟨t, ht⟩ := (h1.eventually h).exists
  simp at ht

/-- The directions in which a function rises form a convex cone. -/
theorem Rises.add (hv : Rises c a v) (hw : Rises c a w) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Rises c a (r • v + s • w) := by
  set u := r • v + s • w
  have ht : ∀ {q : ℝ}, 0 < q → Tendsto (fun p => p.2.1 * q) (shortSegments a u) (𝓝[>] 0) :=
    fun {q} hq => Tendsto.comp (g := fun t => t * q) (tendsto_nhdsWithin_iff.2
      ⟨((continuous_mul_const q).tendsto' 0 0 (zero_mul q)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => mul_pos ht hq⟩) (tendsto_length a u)
  have hd : ∀ (q : ℝ) (z : E), Tendsto (fun p => z + q • (p.2.2 - u)) (shortSegments a u) (𝓝 z) :=
    fun q z => by
      have h : Tendsto (fun y => z + q • (y - u)) (𝓝 u) (𝓝 z) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact h.comp (tendsto_direction a u)
  have h1 := (tendsto_start a u).prodMk ((ht hr).prodMk (hd (2 * r)⁻¹ v))
  have h2 := ((tendsto_end a v).comp h1).prodMk ((ht hs).prodMk (hd (2 * s)⁻¹ w))
  filter_upwards [h1.eventually hv, h2.eventually hw] with p hp hq
  refine hp.trans (hq.trans_eq (congrArg c ?_))
  simp only [Function.comp_apply, u]
  match_scalars <;> field_simp <;> ring

/-- The function `c` rises in the image of a direction under a change of coordinates `f` exactly
if the composition with `f` rises in this direction. -/
theorem Rises.comp {f : F → E} {f' : F →L[ℝ] E} {b u : F} (hf : HasStrictFDerivAt f f' b)
    (h : Rises c (f b) (f' u)) : Rises (c ∘ f) b u := by
  filter_upwards [((hf.continuousAt.tendsto.comp (tendsto_start b u)).prodMk
    ((tendsto_length b u).prodMk (tendsto_inv_smul_sub hf u))).eventually h,
    (tendsto_length b u).eventually self_mem_nhdsWithin] with p hp ht
  refine hp.trans_eq ?_
  simp only [Function.comp_apply, smul_inv_smul₀ (ne_of_gt ht), add_sub_cancel]

/-- If the curves `t ↦ f (t, b)` begin at `b` with velocities near a direction in which `c` rises,
then `c` increases along them for a short time. -/
theorem Rises.eventually_lt {f : ℝ × E → E} {f' : ℝ × E →L[ℝ] E}
    (hf : HasStrictFDerivAt f f' (0, a)) (h0 : ∀ᶠ b in 𝓝 a, f (0, b) = b)
    (h : Rises c a (f' (1, 0))) : ∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] (0 : ℝ), c p.1 < c (f (p.2, p.1)) := by
  have h1 : Tendsto (fun p : E × ℝ => (((0 : ℝ), p.1), p.2, ((1 : ℝ), (0 : E))))
      (𝓝 a ×ˢ 𝓝[>] 0) (shortSegments (0, a) (1, 0)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_fst).prodMk (tendsto_snd.prodMk tendsto_const_nhds)
  have h2 := tendsto_fst.prodMk (tendsto_snd.prodMk ((tendsto_inv_smul_sub hf (1, 0)).comp h1))
  filter_upwards [h2.eventually h, tendsto_fst.eventually h0,
    tendsto_snd.eventually self_mem_nhdsWithin] with p hp hp0 ht
  refine hp.trans_eq ?_
  simp only [Function.comp_apply, smul_inv_smul₀ (ne_of_gt ht), hp0, add_sub_cancel]
  simp

/-- A continuous function that takes different values at the ends of the short segments in the
directions near `v` rises in the direction `v` or in the opposite one. -/
theorem rises_or_rises_neg (hc : ∀ᶠ b in 𝓝 a, ContinuousAt c b)
    (h : ∀ᶠ p in shortSegments a v, c p.1 ≠ c (p.1 + p.2.1 • p.2.2)) :
    Rises c a v ∨ Rises c a (-v) := by
  obtain ⟨⟨r, δ, ε⟩, ⟨hr, hδ, hε⟩, hQ⟩ := ((Metric.nhds_basis_ball.prod
    ((nhdsGT_basis (0 : ℝ)).prod Metric.nhds_basis_ball)).eventually_iff).1
      (h.and (((tendsto_start a v).eventually hc).and ((tendsto_end a v).eventually hc)))
  set Q := Metric.ball a r ×ˢ Ioo 0 δ ×ˢ Metric.ball v ε
  have hcon : IsPreconnected Q :=
    ((convex_ball a r).prod ((convex_Ioo 0 δ).prod (convex_ball v ε))).isPreconnected
  have hg : ContinuousOn (fun p : E × ℝ × E => c (p.1 + p.2.1 • p.2.2) - c p.1) Q := fun p hp => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.sub ?_ ?_)
    · exact ContinuousAt.comp (f := fun p : E × ℝ × E => p.1 + p.2.1 • p.2.2) (hQ hp).2.2
        (by fun_prop)
    · exact ContinuousAt.comp (hQ hp).2.1 continuousAt_fst
  have hmem : Q ∈ shortSegments a v := prod_mem_prod (Metric.ball_mem_nhds a hr)
    (prod_mem_prod (Ioo_mem_nhdsGT hδ) (Metric.ball_mem_nhds v hε))
  by_cases hpos : ∀ p ∈ Q, c p.1 < c (p.1 + p.2.1 • p.2.2)
  · exact Or.inl (eventually_of_mem hmem hpos)
  · push Not at hpos
    obtain ⟨p, hp, hpc⟩ := hpos
    have hneg : ∀ q ∈ Q, c (q.1 + q.2.1 • q.2.2) < c q.1 := fun q hq => by
      by_contra hqc
      obtain ⟨z, hz, hz0⟩ := hcon.intermediate_value hp hq hg
        (show (0 : ℝ) ∈ Icc _ _ from ⟨sub_nonpos.2 hpc, sub_nonneg.2 (not_lt.1 hqc)⟩)
      exact (hQ hz).1 (sub_eq_zero.1 hz0).symm
    have hlim : Tendsto (fun p : E × ℝ × E => (p.1 + p.2.1 • p.2.2, p.2.1, -p.2.2))
        (shortSegments a (-v)) (shortSegments a v) :=
      (tendsto_end a (-v)).prodMk ((tendsto_length a (-v)).prodMk
        ((continuous_neg.tendsto' (-v) v (neg_neg v)).comp (tendsto_direction a (-v))))
    refine Or.inr ((hlim.eventually hmem).mono fun q hq => ?_)
    simpa using hneg _ hq

end FurtherProofs.TautFoliation
