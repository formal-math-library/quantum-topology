/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Reparam

/-!
# Collars along thick boxes

A thick box with one level on the boundary is a collar of its tile, the part of the boundary in this
level.

## Main definitions

* `FurtherTheorems.GraphHQFT.boxCollar`: the lines of a box as a collar.

## Main results

* `FurtherTheorems.GraphHQFT.exists_boxCollar`: it is a collar of a neighbourhood of the tile.
-/

open Set Function Metric Manifold RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

/-- The height at the distance `t` from the level `e`. -/
def inward (e : Bool) (t : ℝ) : ℝ :=
  cond e (1 - t) t

variable {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W} {e : Bool}

/-- The lines of the box `f` that start in the level `e`, for coordinates `θ` of the tile and `κ` of
the lines. -/
def boxCollar (f : ℝ × ℝ × ℝ → W.W) (e : Bool) (θ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) (κ : ℝ → ℝ)
    (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2)) : W.W :=
  f ((θ p.2).1, inward e (κ (halfLineCoord p.1)), (θ p.2).2)

theorem exists_mem_Icc_abs_lt {a b η x : ℝ} (hη : 0 < η) (hab : a ≤ b)
    (hx : x ∈ Ioo (a - η) (b + η)) : ∃ y ∈ Icc a b, |x - y| < η := by
  refine ⟨max a (min b x), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, abs_lt.2 ?_⟩
  have h₁ := hx.1
  have h₂ := hx.2
  rcases le_total b x with h | h
  · rw [min_eq_left h, max_eq_right hab]
    constructor <;> linarith
  · rw [min_eq_right h]
    rcases le_total a x with h' | h'
    · rw [max_eq_right h']
      constructor <;> linarith
    · rw [max_eq_left h']
      constructor <;> linarith

/-- A smooth map on a half-open cylinder with bijective differentials that maps the bottom into the
boundary is a local diffeomorphism. -/
theorem isLocalDiffeomorph_halfLine_prod {m : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
    {c : EuclideanHalfSpace 1 × M → N} (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hd : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c p))
    (hb : ∀ x, c (halfLineMk 0, x) ∈ (𝓡∂ (m + 1)).boundary N) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c := by
  rintro ⟨t, x⟩
  by_cases ht : halfLineCoord t = 0
  · obtain rfl : t = halfLineMk 0 := by rw [← ht, halfLineMk_coord]
    exact isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hc x (hd _)
      (.of_forall hb)
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ (.of_forall hc) (hd _)
    refine (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ht ?_
    have h : (t, x) ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary (EuclideanHalfSpace 1 × M) := h
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    exact (mem_boundary_euclideanHalfSpace_iff _).1 h.1

theorem hasFDerivAt_lines {σ κ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hκ : Differentiable ℝ κ)
    (e : Bool) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ∃ L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ,
      HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (σ (p.2 0), inward e (κ p.1), 2 * σ (p.2 1) - 1)) L p ∧
      ∀ v, L v = (deriv σ (p.2 0) * v.2 0, cond e (-1) 1 * (deriv κ p.1 * v.1),
        2 * (deriv σ (p.2 1) * v.2 1)) := by
  have hp : ∀ i, HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 i)
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) p :=
    fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
  have h : ∀ i, HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => σ (p.2 i)) _ p := fun i =>
    (hσ (p.2 i)).hasDerivAt.comp_hasFDerivAt p (hp i)
  have hk : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => κ p.1) _ p :=
    (hκ p.1).hasDerivAt.comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  have hk' : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => inward e (κ p.1))
      ((cond e (-1) 1 : ℝ) • (deriv κ p.1 •
        ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) p := by
    cases e
    · simpa only [inward, cond_false, one_smul] using hk
    · exact (hk.const_sub 1).congr_fderiv (neg_one_smul ℝ _).symm
  exact ⟨_, (h 0).prodMk (hk'.prodMk (((h 1).const_mul 2).sub_const 1)), fun v => rfl⟩

/-- **A thick box is a collar of its tile.**  The lines of a box with the level `e` on the boundary
are, as far as their height is small, the lines of a collar of a neighbourhood of the tile.  This
collar lies in any given neighbourhood of the tile, and the other lines miss the box. -/
theorem exists_boxCollar (hf : IsThick W {e} f) {O : Set W.W} (hO : IsOpen O)
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f (p.1, level e, p.2) ∈ O) :
    ∃ (θ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ),
      0 < ε ∧ IsCompact K ∧ (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ q ∈ K, θ q = p) ∧
      ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ → (∀ t, 0 < deriv κ t) → κ 0 = 0 → (∀ t, κ t < ε) →
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (boxCollar f e θ κ) ∧
        Injective (boxCollar f e θ κ) ∧ range (boxCollar f e θ κ) ⊆ O ∧
        ∀ p, boxCollar f e θ κ p ∈ f '' box → θ p.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨U, hU, hbU, hs, hi, H⟩ := hf
  obtain ⟨u, hu, hOu⟩ := continuousOn_iff'.1 hs.continuousOn O hO
  set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ {level e} ×ˢ Icc (-1) 1 with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)
  have hlev : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hK₀b : K₀ ⊆ box := fun p hp => ⟨hp.1, (show p.2.1 = level e from hp.2.1) ▸ hlev, hp.2.2⟩
  have hlw : ∀ p : ℝ × ℝ × ℝ, p.2.1 = level e → p ∈ within {e} := fun p hp => by
    cases e <;> simp [within, hp, level]
  have hK₀V : K₀ ⊆ u ∩ U := fun p hp => by
    have hp' : p.2.1 = level e := hp.2.1
    have h₁ : p ∈ f ⁻¹' O ∩ (U ∩ within {e}) :=
      ⟨by simpa [← hp'] using h (p.1, p.2.2) ⟨hp.1, hp.2.2⟩, hbU (hK₀b hp), hlw p hp'⟩
    exact ⟨(hOu ▸ h₁).1, h₁.2.1⟩
  obtain ⟨δ, hδ, hδV⟩ := hK₀c.exists_thickening_subset_open (hu.inter hU) hK₀V
  obtain ⟨σ, hσ, hσd, hσl, hσr⟩ := exists_widen (ε := δ / 2) (half_pos hδ)
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  set θ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun q => (σ (q 0), 2 * σ (q 1) - 1) with hθ
  refine ⟨θ, {q | ∀ i, q i ∈ Icc (1 / 3 : ℝ) (2 / 3)}, δ, hδ, ?_, ?_,
    fun κ hκ hκd hκ0 hκlt => ?_⟩
  · have hc : IsCompact (univ.pi fun _ : Fin 2 => Icc (1 / 3 : ℝ) (2 / 3)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    convert (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2 hc
    exact Set.ext fun q => ⟨fun h i _ => h i, fun h i => h i trivial⟩
  · rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hs' : (s + 1) / 3 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by constructor <;> linarith [hs.1, hs.2]
    have hz' : ((z + 1) / 2 + 1) / 3 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
      constructor <;> linarith [hz.1, hz.2]
    refine ⟨!₂[(s + 1) / 3, ((z + 1) / 2 + 1) / 3], fun i => ?_, ?_⟩
    · fin_cases i
      exacts [hs', hz']
    · refine Prod.ext ((hσl _ hs').trans (by ring)) ?_
      show 2 * σ (((z + 1) / 2 + 1) / 3) - 1 = z
      rw [hσl _ hz']
      ring
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t : EuclideanHalfSpace 1, 0 ≤ κ (halfLineCoord t) := fun t =>
    hκ0 ▸ hκm.monotone (halfLineCoord_nonneg t)
  set A : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ := fun p =>
    ((θ p.2).1, inward e (κ (halfLineCoord p.1)), (θ p.2).2) with hA
  have hAw : ∀ p, A p ∈ within {e} := fun p => by
    have := hκnn p.1
    cases e <;> simp [within, hA, inward, this]
  have hAV : ∀ p, A p ∈ u ∩ U := fun p => hδV (mem_thickening_iff.2 (by
    obtain ⟨y, hy, hy'⟩ := exists_mem_Icc_abs_lt (half_pos hδ) zero_le_one (x := σ (p.2 0))
      (by simpa using hσr (p.2 0))
    obtain ⟨z, hz, hz'⟩ := exists_mem_Icc_abs_lt (half_pos hδ) zero_le_one (x := σ (p.2 1))
      (by simpa using hσr (p.2 1))
    refine ⟨(y, level e, 2 * z - 1), ⟨hy, rfl, by constructor <;> linarith [hz.1, hz.2]⟩,
      max_lt ?_ (max_lt ?_ ?_)⟩
    · exact hy'.trans (half_lt_self hδ)
    · show |inward e (κ (halfLineCoord p.1)) - level e| < δ
      have h₁ := hκlt (halfLineCoord p.1)
      have h₂ := hκnn p.1
      cases e <;> simp only [inward, level, cond_true, cond_false] <;> rw [abs_lt] <;>
        constructor <;> norm_num <;> linarith
    · show |2 * σ (p.2 1) - 1 - (2 * z - 1)| < δ
      rw [show 2 * σ (p.2 1) - 1 - (2 * z - 1) = 2 * (σ (p.2 1) - z) by ring, abs_mul, abs_two]
      linarith))
  have hAU : ∀ p, A p ∈ U ∩ within {e} := fun p => ⟨(hAV p).2, hAw p⟩
  have hfA : boxCollar f e θ κ = f ∘ A := rfl
  have hAi : Injective A := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ h
    obtain ⟨h₀, h⟩ := Prod.ext_iff.1 h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₀ : q 0 = q' 0 := hσm.injective h₀
    have h₂ : 2 * σ (q 1) - 1 = 2 * σ (q' 1) - 1 := h₂
    have h₂ : q 1 = q' 1 := hσm.injective (by linarith)
    have h₁ : κ (halfLineCoord t) = κ (halfLineCoord t') := by
      cases e
      · exact h₁
      · linarith [show 1 - κ (halfLineCoord t) = 1 - κ (halfLineCoord t') from h₁]
    refine Prod.ext (halfLine_ext (hκm.injective h₁)) (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [h₀, h₂]
  have hAd : ∀ p, ∃ L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ,
      HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) A p L ∧ Injective L := fun p => by
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_lines (hσ.differentiable (by simp))
      (hκ.differentiable (by simp)) e (halfLineCoord p.1, p.2)
    have h₁ := hL.hasMFDerivAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h₁
    have h₂ := h₁.comp p ((hasMFDerivAt_halfLineCoord p.1).prodMap (hasMFDerivAt_id p.2))
    rw [(hasMFDerivAt_halfLineCoord p.1).mfderiv, mfderiv_id] at h₂
    refine ⟨_, h₂, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    obtain ⟨h₀, hv⟩ := Prod.ext_iff.1 ((hLv (v.1 0, v.2)).symm.trans hv)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    have h₀ : v.2 0 = 0 := (mul_eq_zero.1 h₀).resolve_left (hσd _).ne'
    have h₁ : v.1 0 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h₁).resolve_left
      (by cases e <;> norm_num))).resolve_left (hκd _).ne'
    have h₂ : v.2 1 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h₂).resolve_left
      two_ne_zero)).resolve_left (hσd _).ne'
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · rw [Subsingleton.elim i 0]
      exact h₁
    · fin_cases i
      exacts [h₀, h₂]
  have hAs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ A := by
    have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (σ (p.2 0), inward e (κ p.1), 2 * σ (p.2 1) - 1) := by
      have hk : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => inward e (κ p.1) := by
        cases e
        · exact hκ.comp contDiff_fst
        · exact contDiff_const.sub (hκ.comp contDiff_fst)
      exact (hσ.comp (by fun_prop)).prodMk (hk.prodMk
        ((contDiff_const.mul (hσ.comp (by fun_prop))).sub contDiff_const))
    exact h.contMDiff.comp ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space contMDiff_snd)
  refine ⟨isLocalDiffeomorph_halfLine_prod (hs.comp_contMDiff hAs hAU) (fun p => ?_) fun q => ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨L, hL, hLi⟩ := hAd p
    have hfd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within {e}) (A p) :=
      ((hs _ (hAU p)).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hAU p).1)) self_mem_nhdsWithin)
    have hc := hfd.hasMFDerivWithinAt.comp p hL.hasMFDerivWithinAt (s := univ) fun q _ => hAw q
    rw [hasMFDerivWithinAt_univ] at hc
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (f ∘ A) p
    have hD : Injective D := by
      have h : Injective _ := (H _ (hAU p)).1.comp hLi
      rw [show D = _ from hc.mfderiv]
      exact h
    refine ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) ?_).1
      hD⟩
    simp
  · refine (H _ (hAU _)).2.1.2 ⟨e, rfl, ?_⟩
    show inward e (κ (halfLineCoord (halfLineMk 0))) = level e
    rw [halfLineCoord_mk_of_nonneg le_rfl, hκ0]
    cases e <;> simp [inward, level]
  · exact fun p p' h => hAi (hi (hAU p) (hAU p') h)
  · rintro _ ⟨p, rfl⟩
    have h₁ : A p ∈ u ∩ (U ∩ within {e}) := ⟨(hAV p).1, hAU p⟩
    exact (hOu ▸ h₁).1
  · rintro p ⟨q, hq, hqp⟩
    have hqw : q ∈ U ∩ within {e} := ⟨hbU hq, fun _ => hq.2.1.1, fun _ => hq.2.1.2⟩
    obtain rfl := hi hqw (hAU p) hqp
    exact ⟨hq.1, hq.2.2⟩

end FurtherTheorems.GraphHQFT

end
