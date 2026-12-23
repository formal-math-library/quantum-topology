/-
Parametrisations of the product of a link with a line, and a criterion for the image of an open
set of the plane to be open in a subset of the slab.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The product of a link with a line

## Main results

* `Knot.exists_isOpen_image_inter_slab`: a local criterion for the images of open sets of the
  plane to be relatively open in a set of the slab.
* `Knot.Link.exists_isOpen_inter_carrier_subset`: near one of its points a link is a short piece
  of one component.
* `Knot.Link.exists_prodChart`: the map `(s, t) ↦ (L i s, t)` parametrises a piece of the product
  of a link with the interval.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- If the part in the slab of the image of `W` lies in `S`, and near every point of this part
`S` lies in the image of every neighbourhood of the parameter, then the images of the open
subsets of `W` are relatively open in `S`. -/
theorem exists_isOpen_image_inter_slab {M : Type*} [TopologicalSpace M] {ψ : ℝ × ℝ → M × ℝ}
    {W : Set (ℝ × ℝ)} {S : Set (M × ℝ)}
    (hsub : ψ '' W ∩ univ ×ˢ Icc (0 : ℝ) 1 ⊆ S)
    (h : ∀ q ∈ W, ψ q ∈ univ ×ˢ Icc (0 : ℝ) 1 → ∀ V ∈ 𝓝 q,
      ∃ U, IsOpen U ∧ ψ q ∈ U ∧ S ∩ U ⊆ ψ '' V ∩ univ ×ˢ Icc (0 : ℝ) 1) :
    ∀ W' ⊆ W, IsOpen W' → ∃ U, IsOpen U ∧ ψ '' W' ∩ univ ×ˢ Icc (0 : ℝ) 1 = S ∩ U := by
  intro W' hW' hWo
  refine ⟨⋃ U ∈ {U : Set (M × ℝ) | IsOpen U ∧ S ∩ U ⊆ ψ '' W' ∩ univ ×ˢ Icc (0 : ℝ) 1}, U,
    isOpen_biUnion fun U hU => hU.1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨q, hq, rfl⟩, hs⟩
    refine ⟨hsub ⟨⟨q, hW' hq, rfl⟩, hs⟩, ?_⟩
    obtain ⟨U, hU, hqU, hsU⟩ := h q (hW' hq) hs W' (hWo.mem_nhds hq)
    exact mem_biUnion (⟨hU, hsU⟩ : U ∈ {U | IsOpen U ∧ S ∩ U ⊆ _}) hqU
  · rintro p ⟨hp, hpU⟩
    obtain ⟨U, hU, hpU'⟩ := mem_iUnion₂.1 hpU
    exact hU.2 ⟨hp, hpU'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Near the point `L i s` the link is the piece `L i` of parameters near `s`. -/
theorem Link.exists_isOpen_inter_carrier_subset (L : Link I M n) (i : Fin n) (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ U, IsOpen U ∧ L i s ∈ U ∧ L.carrier ∩ U ⊆ L i '' Ioo (s - ε) (s + ε) := by
  have := L.t2Space
  let C : Set M := ⋃ j, L j '' (Icc (s - Real.pi) (s + Real.pi) ∩ {t | j = i → ε ≤ |t - s|})
  have hC : IsClosed C := by
    refine isClosed_iUnion_of_finite fun j => ?_
    refine ((isCompact_Icc.inter_right ?_).image (L.contMDiff j).continuous).isClosed
    by_cases hj : j = i
    · simp only [hj, forall_const]
      exact isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    · simp [hj]
  refine ⟨Cᶜ, hC.isOpen_compl, ?_, ?_⟩
  · intro hp
    obtain ⟨j, t, ⟨ht, htε⟩, e⟩ := mem_iUnion.1 hp
    obtain ⟨rfl, k, hk⟩ := L.injective e
    have hpi := Real.pi_pos
    have hkb : |(k : ℝ)| < 1 := by
      have : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), ← abs_mul, ← hk, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hkb)
    subst hk0
    have := htε rfl
    rw [hk, Int.cast_zero, zero_mul, abs_zero] at this
    linarith
  · rintro x ⟨hx, hxC⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨t', ht', e⟩ := (L.periodic j).exists_mem_Ico (by positivity) t (s - Real.pi)
    have ht'' : t' ∈ Icc (s - Real.pi) (s + Real.pi) :=
      ⟨ht'.1, by linarith [ht'.2]⟩
    have hj : j = i ∧ |t' - s| < ε := by
      by_contra hc
      refine hxC (mem_iUnion.2 ⟨j, t', ⟨ht'', fun hji => ?_⟩, e.symm⟩)
      exact not_lt.1 fun h => hc ⟨hji, h⟩
    obtain ⟨rfl, hlt⟩ := hj
    rw [abs_lt] at hlt
    exact ⟨t', ⟨by linarith [hlt.1], by linarith [hlt.2]⟩, e.symm⟩

/-- The differential of `(s, t) ↦ (γ s, t)` is injective where the differential of `γ` is not
zero. -/
theorem injective_mfderiv_prodLine {γ : ℝ → M} {q : ℝ × ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ q.1) (h : mfderiv 𝓘(ℝ, ℝ) I γ q.1 ≠ 0) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (γ q.1, q.2)) q) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.1) q :=
    differentiableAt_fst.mdifferentiableAt
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) q :=
    differentiableAt_snd.mdifferentiableAt
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => γ q.1) q := hγ.comp q hf
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => γ q.1) q =
      (mfderiv 𝓘(ℝ, ℝ) I γ q.1).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.1) q) :=
    mfderiv_comp q hγ hf
  rw [mfderiv_prodMk hc hg, e1, mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
  let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ q.1
  have hA : A 1 ≠ 0 := fun h0 => h (ContinuousLinearMap.ext_ring h0)
  show Function.Injective ((A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb⟩ := Prod.mk.inj hab
  have hb' : b = 0 := hb
  have ha' : A a = 0 := ha
  rw [← mul_one a, ← smul_eq_mul, map_smul, smul_eq_zero, or_iff_left hA] at ha'
  rw [ha', hb']
  rfl

/-- Near the parameter `(s, t)` the map `(s, t) ↦ (L i s, t)` is an injective smooth immersion
onto a piece of the product of the link with the interval `[0, 1]` inside a given open set. -/
theorem Link.exists_prodChart (L : Link I M n) (i : Fin n) (s : ℝ) {O : Set M} (hO : IsOpen O)
    (hs : L i s ∈ O) (t : ℝ) : ∃ W : Set (ℝ × ℝ),
      IsOpen W ∧ (s, t) ∈ W ∧ InjOn (fun q : ℝ × ℝ => (L i q.1, q.2)) W ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ => (L i q.1, q.2)) W ∧
        (∀ q ∈ W, Function.Injective
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (L i q.1, q.2)) q)) ∧
        (∀ q ∈ W, fderiv ℝ (fun q : ℝ × ℝ => ((L i q.1, q.2) : M × ℝ).2) q ≠ 0) ∧
        ∀ W' ⊆ W, IsOpen W' → ∃ U, IsOpen U ∧ U ⊆ O ×ˢ univ ∧
          (fun q : ℝ × ℝ => (L i q.1, q.2)) '' W' ∩ univ ×ˢ Icc (0 : ℝ) 1 =
            L.carrier ×ˢ Icc (0 : ℝ) 1 ∩ U := by
  have hpi := Real.pi_pos
  refine ⟨(Ioo (s - Real.pi / 2) (s + Real.pi / 2) ∩ L i ⁻¹' O) ×ˢ univ,
    ((isOpen_Ioo.inter (hO.preimage (L.contMDiff i).continuous))).prod isOpen_univ,
    ⟨⟨⟨by linarith, by linarith⟩, hs⟩, mem_univ _⟩, ?_, ?_, fun q _ => ?_, fun q _ h => ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨⟨ha, -⟩, -⟩ ⟨c, d⟩ ⟨⟨hc, -⟩, -⟩ e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, k, hk⟩ := L.injective e1
    have hkb : |(k : ℝ)| < 1 := by
      have : |(k : ℝ)| * (2 * Real.pi) < Real.pi := by
        rw [← abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), ← abs_mul, ← hk, abs_lt]
        exact ⟨by linarith [ha.1, hc.2], by linarith [ha.2, hc.1]⟩
      nlinarith
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hkb)
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext hk rfl
  · exact (((L.contMDiff i).comp contDiff_fst.contMDiff).prodMk
      contDiff_snd.contMDiff).contMDiffOn
  · exact injective_mfderiv_prodLine ((L.contMDiff i).mdifferentiable (by simp) _)
      (L.mfderiv_ne_zero i _)
  · have h1 : fderiv ℝ (fun q : ℝ × ℝ => q.2) q (0, 1) = 0 := by
      rw [show fderiv ℝ (fun q : ℝ × ℝ => q.2) q = 0 from h]
      rfl
    rw [fderiv_snd] at h1
    exact one_ne_zero h1
  · intro W' hW' hWo
    have h1 : (fun q : ℝ × ℝ => (L i q.1, q.2)) '' W' ∩ univ ×ˢ Icc (0 : ℝ) 1 ⊆
        L.carrier ×ˢ Icc (0 : ℝ) 1 := by
      rintro _ ⟨⟨q, -, rfl⟩, -, hq⟩
      exact mk_mem_prod (mem_iUnion.2 ⟨i, q.1, rfl⟩) hq
    have h2 : ∀ q ∈ W', ((L i q.1, q.2) : M × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 → ∀ V ∈ 𝓝 q,
        ∃ U, IsOpen U ∧ (L i q.1, q.2) ∈ U ∧ L.carrier ×ˢ Icc (0 : ℝ) 1 ∩ U ⊆
          (fun q : ℝ × ℝ => (L i q.1, q.2)) '' V ∩ univ ×ˢ Icc (0 : ℝ) 1 := by
      intro q _ _ V hV
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hV
      obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
      obtain ⟨U, hU, hqU, hsU⟩ := L.exists_isOpen_inter_carrier_subset i q.1 hε
      refine ⟨U ×ˢ interior B, hU.prod isOpen_interior,
        mk_mem_prod hqU (mem_interior_iff_mem_nhds.2 hB), ?_⟩
      rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hxU, htB⟩
      obtain ⟨s', hs', rfl⟩ := hsU ⟨hx, hxU⟩
      refine ⟨⟨(s', t), hAB (mk_mem_prod (hεA ?_) (interior_subset htB)), rfl⟩, mem_univ _, ht⟩
      rw [Real.ball_eq_Ioo]
      exact hs'
    obtain ⟨U, hU, e⟩ := exists_isOpen_image_inter_slab h1 h2 W' Subset.rfl hWo
    refine ⟨U ∩ O ×ˢ univ, hU.inter (hO.prod isOpen_univ), inter_subset_right, ?_⟩
    rw [← inter_assoc, ← e]
    refine (inter_eq_left.2 ?_).symm
    rintro _ ⟨⟨q, hq, rfl⟩, -⟩
    exact mk_mem_prod (hW' hq).1.2 (mem_univ _)

end Knot
