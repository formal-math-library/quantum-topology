/-
A twisted form which is orthogonal to all the terms of three families of paths vanishes on the box.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathWeights
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Forms orthogonal to the terms of a box

Three functions on the box of a family of paths, whose imaginary parts are linearly independent at
every point, detect the self-dual twisted forms on the image of the box: if such a form is
orthogonal to the twisted functions which come from the three functions and all weights, then it
vanishes there.

## Main results

* `FurtherProofs.PropertyP.PathFamily.ae_eq_zero_of_integral_term`: the criterion.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- An imaginary quaternion orthogonal to three quaternions with linearly independent imaginary
parts is zero. -/
theorem eq_zero_of_inner_linearIndependent {b : Fin 3 → ℍ[ℝ]}
    (hb : LinearIndependent ℝ fun j => (b j).im) {v : ℍ[ℝ]} (hv : v.re = 0)
    (h : ∀ j, ⟪v, b j⟫ = 0) : v = 0 := by
  have h1 : Submodule.span ℝ (range fun j => (b j).im) = (ℝ ∙ (1 : ℍ[ℝ]))ᗮ := by
    have h4 : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact mem_orthogonal_one.2 (re_im _)
    · rw [finrank_span_eq_card hb, Fintype.card_fin,
        Submodule.finrank_orthogonal_span_singleton (n := 3) (one_ne_zero : (1 : ℍ[ℝ]) ≠ 0)]
  have h2 : Submodule.span ℝ (range fun j => (b j).im) ≤ (ℝ ∙ v)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    rw [← h j, Quaternion.inner_def, Quaternion.inner_def]
    simp [hv]
    ring
  rw [h1] at h2
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (h2 (mem_orthogonal_one.2 hv)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]}

namespace PathFamily

variable {γ : PathFamily e G}

omit [T2Space M] in
/-- A smooth function with compact support in the image of the box comes from a function on the
box. -/
theorem exists_push_eq (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ γ.coord '' γ.box) : ∃ w, γ.IsBoxFunction w ∧ γ.push w = f := by
  obtain ⟨Φ, hs, ht, hΦ⟩ := γ.exists_partialDiffeomorph he
  set K : Set (Fin 4 → ℝ) := Φ.invFun '' tsupport f with hK
  have hKc : IsCompact K := hfc.isCompact.image_of_continuousOn
    (Φ.contMDiffOn_invFun.continuousOn.mono (ht ▸ hfs))
  have hKb : K ⊆ γ.box := by
    rintro _ ⟨x, hx, rfl⟩
    exact hs ▸ Φ.map_target (ht ▸ hfs hx)
  have hmem : ∀ p ∈ γ.box, p ∉ K → f (γ.coord p) = 0 := fun p hp hpK =>
    image_eq_zero_of_notMem_tsupport fun h => hpK ⟨_, h, by
      rw [← hΦ]
      exact Φ.left_inv (hs ▸ hp)⟩
  set w : (Fin 4 → ℝ) → ℝ := γ.box.indicator fun p => f (γ.coord p) with hw
  have hw0 : ∀ p, p ∉ K → w p = 0 := fun p hp => by
    by_cases h : p ∈ γ.box
    · rw [hw, indicator_of_mem h, hmem p h hp]
    · rw [hw, indicator_of_notMem h]
  have hsupp : tsupport w ⊆ K := closure_minimal (fun p hp => by
    by_contra h
    exact hp (hw0 p h)) hKc.isClosed
  refine ⟨w, ⟨contDiff_iff_contDiffAt.2 fun p => ?_, hKc.of_isClosed_subset (isClosed_tsupport w)
    hsupp, hsupp.trans hKb⟩, funext fun x => ?_⟩
  · by_cases h : p ∈ γ.box
    · refine (hf.comp γ.contMDiff_coord).contDiff.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [γ.isOpen_box.mem_nhds h] with p' hp' using indicator_of_mem hp' _
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h' => h (hKb h')] with p' hp'
        using hw0 p' hp'
  · by_cases hx : x ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [γ.push_coord _ hp, hw, indicator_of_mem hp]
    · rw [γ.push_eq_zero _ hx, image_eq_zero_of_notMem_tsupport fun h => hx (hfs h)]

variable [Fintype G]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The terms of a box are averages of forms with support in the image of the box. -/
theorem selfDualForm_term (ht : IsTwist e q) (w : Fin 3 → (Fin 4 → ℝ) → ℝ)
    (h : (Fin 4 → ℝ) → ℍ[ℝ]) : selfDualForm (γ.term q w h) =
      twistAverage (twistForm q) imaginaryForms
        (selfDualForm fun i => γ.push fun p => w i p • h p) := by
  rw [← average_starProjection ht.isIsometricAction_twistForm]
  funext x
  ext i : 1
  simp only [average, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, twistForm_apply,
    starProjection_imaginaryForms]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [selfDualForm]
  · rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

/-- **A self-dual form orthogonal to all terms of a box vanishes there.** -/
theorem ae_eq_zero_of_integral_term (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    {h : Fin 3 → (Fin 4 → ℝ) → ℍ[ℝ]} (hh : ∀ j, ContDiff ℝ ∞ (h j))
    (hli : ∀ p ∈ γ.box, LinearIndependent ℝ fun j => (h j p).im) {f : M → FormSpace}
    (hf : IsCarried (twistForm q) imaginaryForms f) (hf2 : MemLp f 2 (frameVolume e))
    (hf0 : ∀ᵐ x ∂frameVolume e, f x 0 = 0)
    (hint : ∀ j w, (∀ i, γ.IsBoxFunction (w i)) →
      ∫ x, ⟪f x, selfDualForm (γ.term q w (h j)) x⟫ ∂frameVolume e = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ γ.coord '' γ.box → f x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨Φ, hs, htΦ, hΦ⟩ := γ.exists_partialDiffeomorph he
  have hU : IsOpen (γ.coord '' γ.box) := htΦ ▸ Φ.open_target
  have hinv : ∀ p ∈ γ.box, Φ.invFun (γ.coord p) = p := fun p hp => by
    rw [← hΦ]
    exact Φ.left_inv (hs ▸ hp)
  -- each component is orthogonal to the three functions
  have key : ∀ i j, ∀ᵐ x ∂frameVolume e, x ∈ γ.coord '' γ.box →
      ⟪f x (Fin.succ i), h j (Φ.invFun x)⟫ = 0 := fun i j => by
    have hc : ContinuousOn (fun x => h j (Φ.invFun x)) (γ.coord '' γ.box) :=
      (hh j).continuous.comp_continuousOn (htΦ ▸ Φ.contMDiffOn_invFun.continuousOn)
    refine hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I (fun x hx => ?_)
      fun g hg hgc hgU => ?_
    · obtain ⟨K, hKc, hxK, hKU⟩ := exists_compact_subset hU hx
      have h1 : IntegrableOn f K (frameVolume e) :=
        (hf2.locallyIntegrable one_le_two).integrableOn_isCompact hKc
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hc.mono hKU)
      refine ⟨K, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxK),
        (h1.norm.mul_const C).mono' (((PiLp.continuous_apply 2 _ i.succ).comp_aestronglyMeasurable
          h1.aestronglyMeasurable).inner ((hc.mono hKU).aestronglyMeasurable hKc.measurableSet)) ?_⟩
      filter_upwards [ae_restrict_mem hKc.measurableSet] with y hy
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (PiLp.norm_apply_le _ _) (hC y hy)
        (norm_nonneg _) (norm_nonneg _))
    · obtain ⟨w, hw, rfl⟩ := exists_push_eq he hg hgc hgU
      have hw' : ∀ l, γ.IsBoxFunction (Pi.single (M := fun _ => (Fin 4 → ℝ) → ℝ) i w l) :=
        fun l => by
          rcases eq_or_ne l i with rfl | hl
          · rwa [Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hl]
            exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
      set b : M → FormSpace := selfDualForm fun l => γ.push fun p =>
        Pi.single (M := fun _ => (Fin 4 → ℝ) → ℝ) i w l p • h j p
      have hbl : ∀ x l, b x (Fin.succ l) =
          if l = i then γ.push w x • h j (Φ.invFun x) else 0 := fun x l => by
        by_cases hx : x ∈ γ.coord '' γ.box
        · obtain ⟨p, hp, rfl⟩ := hx
          refine (γ.push_coord _ hp).trans ?_
          rw [γ.push_coord _ hp, hinv p hp]
          split_ifs with hl
          · rw [hl, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hl, Pi.zero_apply, zero_smul]
        · refine (γ.push_eq_zero _ hx).trans ?_
          rw [γ.push_eq_zero _ hx, zero_smul, ite_self]
      have hb : Integrable (fun x => ⟪b x, f x⟫) (frameVolume e) := by
        refine integrable_inner_of_memLp (Continuous.memLp_of_hasCompactSupport
          (continuous_selfDualForm fun l =>
            (contMDiff_push he ((hw' l).smul γ (hh j))).continuous) ?_) hf2
        refine HasCompactSupport.intro hgc fun x hx => ?_
        ext l : 1
        refine Fin.cases rfl (fun l => ?_) l
        rw [hbl, image_eq_zero_of_notMem_tsupport hx, zero_smul, ite_self]
        rfl
      have h1 := ht.integral_inner_twistAverage ht.isIsometricAction_twistForm hf hb
      rw [← selfDualForm_term ht] at h1
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
        (h1.symm.trans ((integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)).trans
          (hint j _ hw')))
      have h2 : b x 0 = 0 := rfl
      simp only [PiLp.inner_apply, Fin.sum_univ_succ (n := 3), h2, inner_zero_left, zero_add, hbl]
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [if_neg hl, inner_zero_left])
        fun h => absurd (Finset.mem_univ i) h, if_pos rfl, real_inner_smul_left, smul_eq_mul,
        real_inner_comm]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i), hf0] with x hx hx0 hxU
  ext i : 1
  refine Fin.cases hx0 (fun i => ?_) i
  obtain ⟨p, hp, rfl⟩ := hxU
  refine eq_zero_of_inner_linearIndependent (hli p hp) (hf.mem _ _) fun j => ?_
  have h1 := hx i j ⟨p, hp, rfl⟩
  rwa [hinv p hp] at h1

end PathFamily

end FurtherProofs.PropertyP
