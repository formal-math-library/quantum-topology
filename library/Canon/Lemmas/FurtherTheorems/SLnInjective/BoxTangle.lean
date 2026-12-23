/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Lemmas.FurtherTheorems.SLnInjective.BoxCut
import Canon.Lemmas.FurtherTheorems.SLnInjective.Plugged
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.Tangle.FramedStraighten

/-!
# The framed tangle in a box

The part of a web in a box of a thickened surface, where it has no vertices and its framing comes
from a smooth field, is a framed tangle with all its ends on the bottom.

## Main definitions

* `FurtherTheorems.SLnInjective.IsBoxNet`: circles and edges in a box.
* `FurtherTheorems.SLnInjective.IsReading`: a framed tangle made up of them.

## Main results

* `FurtherTheorems.SLnInjective.exists_isPlugged`: the framed tangle of a web in a box.
-/

open Set Filter Skein Skein.SLnCut TangleB
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The coordinates of a curve on the unit interval in a box, continued to a smooth curve. -/
theorem IsBoxCoord.exists_arc (hφ : IsBoxCoord φ)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (F t).proj) (Icc 0 1))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (F t).proj ∈ range φ) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      G t = boxInv φ (F t).proj ∧
        deriv G t = boxVec φ ⟨(F t).proj, curveVelocity F (Icc 0 1) t⟩ := by
  have hg : ContDiffOn ℝ ∞ (fun t => boxInv φ (F t).proj) (Icc 0 1) := fun t ht =>
    ((hφ.contMDiffAt_boxInv (hr t ht)).comp_contMDiffWithinAt t (hF t ht)).contDiffWithinAt
  choose G hG hGg using fun i : Fin 3 => KRel.exists_contDiff_extension_Icc zero_lt_one
    (f := fun t => boxInv φ (F t).proj i) (contDiffOn_euclidean.1 hg i)
  have hG' : ContDiff ℝ ∞ fun t => WithLp.toLp 2 fun i => G i t := contDiff_euclidean.2 hG
  have heq : EqOn (fun t => WithLp.toLp 2 fun i => G i t) (fun t => boxInv φ (F t).proj)
      (Icc 0 1) := fun t ht => PiLp.ext fun i => hGg i t ht
  refine ⟨_, hG', fun t ht => ⟨heq ht, ?_⟩⟩
  have h1 := hφ.hasDerivWithinAt ((hF t ht).mdifferentiableWithinAt (by simp)) (hr t ht)
  have h2 := ((hG'.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt.hasDerivWithinAt
    (s := Icc 0 1)
  exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h2 (h1.congr heq (heq ht))

/-- The coordinates of a curve in a box. -/
theorem IsBoxCoord.contDiff_circle (hφ : IsBoxCoord φ)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (F t).proj) univ)
    (hr : ∀ t, (F t).proj ∈ range φ) :
    ContDiff ℝ ∞ (fun t => boxInv φ (F t).proj) ∧ ∀ t, deriv (fun t => boxInv φ (F t).proj) t =
      boxVec φ ⟨(F t).proj, curveVelocity F univ t⟩ := by
  refine ⟨contDiffOn_univ.1 fun t ht => ((hφ.contMDiffAt_boxInv (hr t)).comp_contMDiffWithinAt t
    (hF t ht)).contDiffWithinAt, fun t => ?_⟩
  have h1 := hφ.hasDerivWithinAt ((hF t trivial).mdifferentiableWithinAt (by simp)) (hr t)
  exact (hasDerivWithinAt_univ.1 h1).deriv

variable [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Circles and edges in a box whose framing comes from a smooth field `X` on the box, and which up
to the height `δ` are vertical strands with upward framing over the bottom line. -/
structure IsBoxNet (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  isNet : IsNet c e
  contDiff : ContDiff ℝ ∞ X
  region : ∀ x ∈ webFrames c e, 0 ≤ boxHeight φ x.1 ∧ boxInv φ x.1 1 < 0 ∧ |boxInv φ x.1 2| < 1
  framing : ∀ x ∈ webFrames c e, HasFraming φ x (X (boxInv φ x.1))
  injective : Function.Injective fun y => (endFrame e y).proj
  bottom : ∀ x ∈ webFrames c e, boxHeight φ x.1 = 0 ↔ ∃ y, (endFrame e y).proj = x.1
  pos : 0 < δ
  line : ∀ x ∈ webFrames c e, boxHeight φ x.1 < δ →
    boxInv φ x.1 2 = 0 ∧ X (boxInv φ x.1) = upVector ∧
      boxVec φ ⟨x.1, x.2.1⟩ 1 = 0 ∧ boxVec φ ⟨x.1, x.2.1⟩ 2 = 0

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
theorem mem_range_of_boxHeight {p : S × ℝ} (h : 0 ≤ boxHeight φ p) : p ∈ range φ := by
  by_contra hr
  rw [boxHeight, if_neg hr] at h
  norm_num at h

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
theorem boxHeight_eq {p : S × ℝ} (h : p ∈ range φ) : boxHeight φ p = boxInv φ p 0 :=
  if_pos h

/-- The framed tangle `T` is in the coordinates of a box made up of the edges `e` and the
circles `c` with the framing `X`. -/
structure IsReading (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (T : FramedTangleB nE nC) :
    Prop where
  arc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, boxCoord (T.arc j t) = boxInv φ (e j t).proj ∧
    boxCoord (deriv (T.arc j) t) = boxVec φ ⟨(e j t).proj, curveVelocity (e j) (Icc 0 1) t⟩ ∧
      boxCoord (T.arcFrame j t) = X (boxInv φ (e j t).proj)
  circle : ∀ i t, boxCoord (T.circle i t) = boxInv φ (c i t).proj ∧
    boxCoord (deriv (T.circle i) t) = boxVec φ ⟨(c i t).proj, curveVelocity (c i) univ t⟩ ∧
      boxCoord (T.circleFrame i t) = X (boxInv φ (c i t).proj)

/-- **Circles and edges in a box are a framed tangle.** -/
theorem IsBoxNet.exists_tangle [T2Space S] (hφ : IsBoxCoord φ)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (h : IsBoxNet φ X δ c e) :
    ∃ T : FramedTangleB nE nC, IsReading φ X c e T := by
  have hmemE : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (⟨(e j t).proj, curveVelocity (e j) (Icc 0 1) t,
      (e j t).2⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e := fun j t ht =>
    .inr (mem_iUnion.2 ⟨j, t, ht, 1, 1, 0, one_pos, one_pos, by simp⟩)
  have hmemC : ∀ i t, (⟨(c i t).proj, curveVelocity (c i) univ t,
      (c i t).2⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e := fun i t =>
    .inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, by simp⟩)
  have hrE : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ range φ := fun j t ht =>
    mem_range_of_boxHeight (h.region _ (hmemE j t ht)).1
  have hrC : ∀ i t, (c i t).proj ∈ range φ := fun i t =>
    mem_range_of_boxHeight (h.region _ (hmemC i t)).1
  choose G hG hGe using fun j => hφ.exists_arc (h.isNet.edge j).1 (hrE j)
  have hC := fun i => hφ.contDiff_circle (h.isNet.circle i).1.1 (hrC i)
  -- a box that is large enough
  obtain ⟨M, hM, hME, hMC⟩ : ∃ M : ℝ, 0 < M ∧ (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖G j t‖ < M) ∧
      ∀ i t, ‖boxInv φ (c i t).proj‖ < M := by
    choose B hB using fun j => isCompact_Icc.exists_bound_of_continuousOn
      (hG j).continuous.continuousOn (s := Icc (0 : ℝ) 1)
    choose B' hB' using fun i => isCompact_Icc.exists_bound_of_continuousOn
      (hC i).1.continuous.continuousOn (s := Icc (0 : ℝ) 1)
    obtain ⟨M₁, hM₁⟩ := (finite_range B).bddAbove
    obtain ⟨M₂, hM₂⟩ := (finite_range B').bddAbove
    refine ⟨|M₁| + |M₂| + 1, by positivity, fun j t ht => ?_, fun i t => ?_⟩
    · have h1 := (hB j t ht).trans ((hM₁ ⟨j, rfl⟩).trans (le_abs_self M₁))
      linarith [abs_nonneg M₂]
    · have hper : Function.Periodic (c i) 1 := (h.isNet.circle i).2
      have h2 : c i t = c i (Int.fract t) := by
        have h3 := hper.sub_int_mul_eq (x := t) ⌊t⌋
        rw [mul_one] at h3
        rw [← h3, Int.fract]
      have h1 := (hB' i (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans
        ((hM₂ ⟨i, rfl⟩).trans (le_abs_self M₂))
      rw [h2]
      linarith [abs_nonneg M₁]
  have hinv : ∀ {p q : S × ℝ}, p ∈ range φ → q ∈ range φ → boxInv φ p = boxInv φ q → p = q :=
    fun hp hq he => by rw [← hφ.apply_boxInv hp, he, hφ.apply_boxInv hq]
  have hbox : ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ < M → q 1 < 0 → |q 2| < 1 →
      0 < (boxCoord.symm q).1 ∧ (boxCoord.symm q).1 < M ∧ -1 < (boxCoord.symm q).2.1 ∧
        (boxCoord.symm q).2.1 < 1 ∧ (boxCoord.symm q).2.2 = q 0 ∧ q 0 < M := by
    intro q hq h1 h2
    have h3 := fun k => abs_lt.1 ((PiLp.norm_apply_le q k).trans_lt hq)
    have h4 := abs_lt.1 h2
    have e : boxCoord.symm q = (-q 1, -q 2, q 0) := rfl
    rw [e]
    exact ⟨by simpa using h1, by linarith [(h3 1).1], by simpa using h4.2, by linarith [h4.1], rfl,
      (h3 0).2⟩
  have hends : ∀ y, boxCoord.symm (boxInv φ (endFrame e y).proj) ∈ TangleB.endLines M M := by
    rintro ⟨j, b⟩
    have hb : endTime b ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc b
    have h1 := h.region _ (hmemE j _ hb)
    have h0 : boxHeight φ (e j (endTime b)).proj = 0 := (h.bottom _ (hmemE j _ hb)).2 ⟨(j, b), rfl⟩
    have h2 := h.line _ (hmemE j _ hb) (h0.trans_lt h.pos)
    have h3 := hbox _ ((hGe j _ hb).1 ▸ hME j _ hb) h1.2.1 h1.2.2
    rw [boxHeight_eq (hrE j _ hb)] at h0
    refine ⟨h3.1, h3.2.1, ?_, .inl (h3.2.2.2.2.1.trans h0)⟩
    show -(boxInv φ (e j (endTime b)).proj 2) = 0
    rw [h2.1, neg_zero]
  have hup : boxCoord.symm upVector = (0, -1, 0) := by
    show (-upVector 1, -upVector 2, upVector 0) = _
    simp [upVector]
  have hdE : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => boxCoord.symm (G j t)) t =
      boxCoord.symm (boxVec φ ⟨(e j t).proj, curveVelocity (e j) (Icc 0 1) t⟩) := fun j t ht => by
    rw [← (hGe j t ht).2]
    exact (boxCoord.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hG j).differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have hdC : ∀ i t, deriv (fun t => boxCoord.symm (boxInv φ (c i t).proj)) t =
      boxCoord.symm (boxVec φ ⟨(c i t).proj, curveVelocity (c i) univ t⟩) := fun i t => by
    rw [← (hC i).2]
    exact (boxCoord.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hC i).1.differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have hind : ∀ x ∈ webFrames c e, LinearIndependent ℝ
      ![(x.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ), x.2.2] →
      boxCoord.symm (boxVec φ ⟨x.1, x.2.1⟩) ≠ 0 ∧ ∀ k : ℝ, boxCoord.symm (X (boxInv φ x.1)) ≠
        k • boxCoord.symm (boxVec φ ⟨x.1, x.2.1⟩) := by
    intro x hx hi
    have h1 := (hφ.linearIndependent_boxVec_iff (mem_range_of_boxHeight (h.region x hx).1)).2 hi
    refine ⟨fun h0 => h1.ne_zero 0 (by simpa using h0), fun k hk => ?_⟩
    obtain ⟨b, r, hb, hbr⟩ := h.framing x hx
    rw [← map_smul] at hk
    have h2 := boxCoord.symm.injective hk
    rw [h2, smul_smul, ← add_smul] at hbr
    have h3 := LinearIndependent.pair_iff.1 h1 (-(b * k + r)) 1 (by rw [hbr]; module)
    exact one_ne_zero h3.2
  refine ⟨{ width := M, height := M, width_pos := hM, height_pos := hM
            arc := fun j t => boxCoord.symm (G j t)
            circle := fun i t => boxCoord.symm (boxInv φ (c i t).proj)
            arc_contDiff := fun j => boxCoord.symm.contDiff.comp (hG j)
            circle_contDiff := fun i => boxCoord.symm.contDiff.comp (hC i).1
            circle_periodic := fun i t => congrArg (fun x : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
              (S × ℝ) => boxCoord.symm (boxInv φ x.proj)) ((h.isNet.circle i).2 t)
            arc_deriv_ne_zero := ?_
            circle_deriv_ne_zero := ?_
            arc_injective := ?_
            circle_injective := ?_
            arc_ne_circle := ?_
            arc_mem_openBox := ?_
            circle_mem_openBox := ?_
            arc_zero_mem := ?_
            arc_one_mem := ?_
            arcFrame := fun j t => boxCoord.symm (X (G j t))
            circleFrame := fun i t => boxCoord.symm (X (boxInv φ (c i t).proj))
            arcFrame_not_tangent := ?_
            arcFrame_zero := ?_
            arcFrame_one := ?_
            arcFrame_contDiff := fun j => boxCoord.symm.contDiff.comp (h.contDiff.comp (hG j))
            circleFrame_not_tangent := ?_
            circleFrame_periodic := fun i t => congrArg (fun x : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
              (S × ℝ) => boxCoord.symm (X (boxInv φ x.proj))) ((h.isNet.circle i).2 t)
            circleFrame_contDiff := fun i =>
              boxCoord.symm.contDiff.comp (h.contDiff.comp (hC i).1) }, ⟨?_, ?_⟩⟩
  · intro j t ht
    rw [hdE j t ht]
    exact (hind _ (hmemE j t ht) ((h.isNet.edge j).2.2 t ht)).1
  · intro i t
    rw [hdC i t]
    exact (hind _ (hmemC i t) ((h.isNet.circle i).1.2.2 t trivial)).1
  · intro j j' t ht t' ht' he
    have h1 := boxCoord.symm.injective he
    rw [(hGe j t ht).1, (hGe j' t' ht').1] at h1
    rcases h.isNet.edge_edge j j' t ht t' ht' (hinv (hrE j t ht) (hrE j' t' ht') h1) with
      h2 | ⟨h2, h3⟩
    · exact h2
    · obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := h2.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
      obtain ⟨b', rfl⟩ : ∃ b, t' = endTime b := h3.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
      have h4 := h.injective (a₁ := (j, b)) (a₂ := (j', b'))
        (hinv (hrE j _ ht) (hrE j' _ ht') h1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact ⟨rfl, rfl⟩
  · intro i i' t ht t' ht' he
    obtain ⟨rfl, k, hk⟩ := h.isNet.circle_circle i i' t t'
      (hinv (hrC i t) (hrC i' t') (boxCoord.symm.injective he))
    refine ⟨rfl, ?_⟩
    have h1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.1, ht.2, ht'.1, ht'.2],
      by linarith [ht.1, ht.2, ht'.1, ht'.2]⟩
    have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hk, h2]
    simp
  · intro j i t ht t' he
    have h1 := boxCoord.symm.injective he
    rw [(hGe j t ht).1] at h1
    exact h.isNet.circle_edge i j t' t ht (hinv (hrE j t ht) (hrC i t') h1).symm
  · intro j t ht
    have ht' := Ioo_subset_Icc_self ht
    have h1 := h.region _ (hmemE j t ht')
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hbox _ (hME j t ht') ((hGe j t ht').1 ▸ h1.2.1)
      ((hGe j t ht').1 ▸ h1.2.2)
    refine ⟨h2, h3, h4, h5, ?_, h6.trans_lt h7⟩
    rw [h6, (hGe j t ht').1, ← boxHeight_eq (hrE j t ht')]
    refine lt_of_le_of_ne h1.1 fun h0 => ?_
    obtain ⟨⟨j', b⟩, hy⟩ := (h.bottom _ (hmemE j t ht')).1 h0.symm
    rcases h.isNet.edge_edge j j' t ht' (endTime b) (endTime_mem_Icc b) hy.symm with
      ⟨-, h8⟩ | ⟨h8, -⟩
    · cases b
      · exact ht.1.ne' h8
      · exact ht.2.ne h8
    · exact h8.elim ht.1.ne' ht.2.ne
  · intro i t
    have h1 := h.region _ (hmemC i t)
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hbox _ (hMC i t) h1.2.1 h1.2.2
    refine ⟨h2, h3, h4, h5, ?_, h6.trans_lt h7⟩
    rw [h6, ← boxHeight_eq (hrC i t)]
    refine lt_of_le_of_ne h1.1 fun h0 => ?_
    obtain ⟨⟨j', b⟩, hy⟩ := (h.bottom _ (hmemC i t)).1 h0.symm
    exact h.isNet.circle_edge i j' t (endTime b) (endTime_mem_Icc b) hy.symm
  · intro j
    rw [(hGe j 0 (by simp)).1]
    exact hends (j, false)
  · intro j
    rw [(hGe j 1 (by simp)).1]
    exact hends (j, true)
  · intro j t ht k
    rw [hdE j t ht, (hGe j t ht).1]
    exact (hind _ (hmemE j t ht) ((h.isNet.edge j).2.2 t ht)).2 k
  · intro j
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [(hGe j 0 h0).1, (h.line _ (hmemE j 0 h0)
      (((h.bottom _ (hmemE j 0 h0)).2 ⟨(j, false), rfl⟩).trans_lt h.pos)).2.1, hup]
  · intro j
    have h0 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [(hGe j 1 h0).1, (h.line _ (hmemE j 1 h0)
      (((h.bottom _ (hmemE j 1 h0)).2 ⟨(j, true), rfl⟩).trans_lt h.pos)).2.1, hup]
  · intro i t k
    rw [hdC i t]
    exact (hind _ (hmemC i t) ((h.isNet.circle i).1.2.2 t trivial)).2 k
  · intro j t ht
    simp only [hdE j t ht, (hGe j t ht).1, ContinuousLinearEquiv.apply_symm_apply, and_self]
  · intro i t
    simp only [hdC i t, ContinuousLinearEquiv.apply_symm_apply, and_self]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A framed point is the image of its coordinates. -/
theorem IsBoxCoord.tangentPairMap_boxVec (hφ : IsBoxCoord φ)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x.1 ∈ range φ) :
    tangentPairMap (J := 𝓡 3) φ
      ⟨boxInv φ x.1, boxVec φ ⟨x.1, x.2.1⟩, boxVec φ ⟨x.1, x.2.2⟩⟩ = x := by
  obtain ⟨p, v, f⟩ := x
  obtain ⟨q, rfl⟩ := hx
  show tangentPairMap (J := 𝓡 3) φ ⟨boxInv φ (φ q), _, _⟩ = _
  rw [hφ.boxInv_apply]
  exact tangentPair_ext rfl (hφ.mfderiv_boxVec v) (hφ.mfderiv_boxVec f)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The picture of the tangle.** -/
theorem IsReading.image_tanglePicture (hφ : IsBoxCoord φ) {T : FramedTangleB nE nC}
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsReading φ X c e T)
    (hr : ∀ x ∈ webFrames c e, x.1 ∈ range φ)
    (hfr : ∀ x ∈ webFrames c e, HasFraming φ x (X (boxInv φ x.1))) :
    tangentPairMap φ '' tanglePicture T = webFrames c e := by
  have hframe : ∀ q ∈ T.framing, boxCoord q.2 = X (boxCoord q.1) := by
    rintro _ (⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩)
    · exact (hT.arc j t ht).2.2.trans (congrArg X (hT.arc j t ht).1.symm)
    · exact (hT.circle i t).2.2.trans (congrArg X (hT.circle i t).1.symm)
  -- a point of the tangle on a strand of the web
  have key : ∀ (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) (t : ℝ),
      framedPointsAt F s t ⊆ webFrames c e → ∀ p v f : ℝ × ℝ × ℝ, boxCoord p = boxInv φ (F t).proj →
      boxCoord v = boxVec φ ⟨(F t).proj, curveVelocity F s t⟩ → boxCoord f = X (boxCoord p) →
      ∀ k : ℝ, 0 < k → ∀ b r : ℝ, 0 < b →
        tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ
          ⟨boxCoord p, boxCoord (k • v), b • boxCoord f + r • boxCoord (k • v)⟩ ∈
          webFrames c e := by
    intro F s t hF p v f hp hv hf k hk b r hb
    set x₀ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
      ⟨(F t).proj, curveVelocity F s t, (F t).2⟩ with hx₀
    have h0 : x₀ ∈ framedPointsAt F s t := ⟨1, 1, 0, one_pos, one_pos, by simp [hx₀]⟩
    obtain ⟨β, ρ, hβ, h1⟩ := hfr _ (hF h0)
    set x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := ⟨(F t).proj, k • curveVelocity F s t,
      (b / β) • (F t).2 + (r * k - b / β * ρ) • curveVelocity F s t⟩ with hx
    have h2 : x ∈ framedPointsAt F s t := ⟨k, b / β, _, hk, div_pos hb hβ, rfl⟩
    have h3 := hφ.tangentPairMap_boxVec (hr _ (hF h2))
    have h4 : boxVec φ ⟨x.1, x.2.1⟩ = boxCoord (k • v) := by
      rw [map_smul, hv]
      exact IsBoxCoord.boxVec_smul k _
    have h5 : boxVec φ ⟨x.1, x.2.2⟩ = b • boxCoord f + r • boxCoord (k • v) := by
      have h6 : boxVec φ ⟨x.1, x.2.2⟩ = (b / β) • boxVec φ ⟨x₀.1, x₀.2.2⟩ +
          (r * k - b / β * ρ) • boxVec φ ⟨x₀.1, x₀.2.1⟩ := IsBoxCoord.boxVec_add_smul _ _ _ _
      have h7 : b / β * β = b := div_mul_cancel₀ b hβ.ne'
      rw [h6, h1, hf, hp, map_smul, hv]
      have h8 : (b / β) • β • X (boxInv φ (F t).proj) = b • X (boxInv φ (F t).proj) := by
        rw [smul_smul, h7]
      rw [smul_add, h8]
      module
    rw [h4, h5] at h3
    rw [hp]
    exact h3 ▸ hF h2
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨_, ⟨p, v, f, hpv, hpf, b, r, hb, rfl⟩, rfl⟩
    rcases hpv with ⟨j, t, ht, k, hk, he⟩ | ⟨i, t, k, hk, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact key (e j) (Icc 0 1) t (fun x hx => .inr (mem_iUnion.2 ⟨j, t, ht, hx⟩)) _ _ f
        (hT.arc j t ht).1 (hT.arc j t ht).2.1 (hframe _ hpf) k hk b r hb
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact key (c i) univ t (fun x hx => .inl (mem_iUnion.2 ⟨i, t, trivial, hx⟩)) _ _ f
        (hT.circle i t).1 (hT.circle i t).2.1 (hframe _ hpf) k hk b r hb
  · refine ⟨_, ?_, hφ.tangentPairMap_boxVec (hr x hx)⟩
    obtain ⟨b, r, hb, h1⟩ := hfr x hx
    rw [h1]
    rcases hx with hx | hx
    · obtain ⟨i, t, -, a, b', d, ha, hb', rfl⟩ := mem_iUnion.1 hx
      refine ⟨T.circle i t, a • deriv (T.circle i) t, T.circleFrame i t, .inr ⟨i, t, a, ha, rfl⟩,
        .inr ⟨i, t, rfl⟩, b, r, hb, ?_⟩
      have e1 : boxVec φ ⟨(c i t).proj, a • curveVelocity (c i) univ t⟩ =
          boxCoord (a • deriv (T.circle i) t) := by
        rw [map_smul, (hT.circle i t).2.1]
        exact IsBoxCoord.boxVec_smul a _
      refine tangentPair_ext (hT.circle i t).1.symm e1 ?_
      show b • X _ + r • boxVec φ _ = _
      rw [e1, (hT.circle i t).2.2]
    · obtain ⟨j, t, ht, a, b', d, ha, hb', rfl⟩ := mem_iUnion.1 hx
      refine ⟨T.arc j t, a • deriv (T.arc j) t, T.arcFrame j t, .inl ⟨j, t, ht, a, ha, rfl⟩,
        .inl ⟨j, t, ht, rfl⟩, b, r, hb, ?_⟩
      have e1 : boxVec φ ⟨(e j t).proj, a • curveVelocity (e j) (Icc 0 1) t⟩ =
          boxCoord (a • deriv (T.arc j) t) := by
        rw [map_smul, (hT.arc j t ht).2.1]
        exact IsBoxCoord.boxVec_smul a _
      refine tangentPair_ext (hT.arc j t ht).1.symm e1 ?_
      show b • X _ + r • boxVec φ _ = _
      rw [e1, (hT.arc j t ht).2.2]

/-- All ends of the tangle are at the bottom. -/
theorem IsReading.arc_endTime {T : FramedTangleB nE nC}
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hT : IsReading φ X c e T)
    (h : IsBoxNet φ X δ c e) (j : Fin nE) (b : Bool) : (T.arc j (endTime b)).2.2 = 0 := by
  have hmem : (⟨(e j (endTime b)).proj, curveVelocity (e j) (Icc 0 1) (endTime b),
      (e j (endTime b)).2⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e :=
    .inr (mem_iUnion.2 ⟨j, _, endTime_mem_Icc b, 1, 1, 0, one_pos, one_pos, by simp⟩)
  rw [← (h.bottom _ hmem).2 ⟨(j, b), rfl⟩,
    boxHeight_eq (mem_range_of_boxHeight (h.region _ hmem).1),
    ← (hT.arc j _ (endTime_mem_Icc b)).1]
  rfl

/-- Near the bottom the tangle is vertical with the blackboard framing. -/
theorem IsReading.exists_ends {T : FramedTangleB nE nC}
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hT : IsReading φ X c e T)
    (h : IsBoxNet φ X δ c e) (j : Fin nE) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, ((deriv (T.arc j) t).1 = 0 ∧
      (deriv (T.arc j) t).2.1 = 0) ∧ T.arcFrame j t = (0, -1, 0) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (⟨(e j t).proj, curveVelocity (e j) (Icc 0 1) t,
      (e j t).2⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e := fun t ht =>
    .inr (mem_iUnion.2 ⟨j, t, ht, 1, 1, 0, one_pos, one_pos, by simp⟩)
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ range φ := fun t ht =>
    mem_range_of_boxHeight (h.region _ (hmem t ht)).1
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc j t).2.2 = boxHeight φ (e j t).proj := fun t ht => by
    rw [boxHeight_eq (hr t ht), ← (hT.arc j t ht).1]
    rfl
  have hcont : Continuous fun t => (T.arc j t).2.2 :=
    (T.arc_contDiff j).continuous.snd.snd
  have h0 : ∀ b, (T.arc j (endTime b)).2.2 < δ := fun b => by
    rw [hz _ (endTime_mem_Icc b), (h.bottom _ (hmem _ (endTime_mem_Icc b))).2 ⟨(j, b), rfl⟩]
    exact h.pos
  obtain ⟨ε₀, hε₀, h1⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually_lt_const (h0 false))
  obtain ⟨ε₁, hε₁, h2⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually_lt_const (h0 true))
  have hε : 0 < min (min ε₀ ε₁) 1 := lt_min (lt_min hε₀ hε₁) one_pos
  have hle : min (min ε₀ ε₁) 1 ≤ ε₀ ∧ min (min ε₀ ε₁) 1 ≤ ε₁ ∧ min (min ε₀ ε₁) 1 ≤ 1 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  refine ⟨min (min ε₀ ε₁) 1 / 2, half_pos hε, fun t ht => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with ht | ht
    · exact ⟨ht.1, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], ht.2⟩
  have hlt : boxHeight φ (e j t).proj < δ := by
    rw [← hz t ht']
    rcases ht with ht | ht
    · refine h1 ?_
      rw [Real.dist_eq, abs_lt]
      simp only [endTime]
      constructor <;> linarith [ht.1, ht.2]
    · refine h2 ?_
      rw [Real.dist_eq, abs_lt]
      simp only [endTime]
      constructor <;> linarith [ht.1, ht.2]
  obtain ⟨-, h3, h4, h5⟩ := h.line _ (hmem t ht') hlt
  obtain ⟨-, h6, h7⟩ := hT.arc j t ht'
  rw [← h6] at h4 h5
  rw [h3] at h7
  refine ⟨⟨neg_eq_zero.1 h4, neg_eq_zero.1 h5⟩, ?_⟩
  have h8 := congrArg boxCoord.symm h7
  rw [ContinuousLinearEquiv.symm_apply_apply] at h8
  rw [h8]
  show (-upVector 1, -upVector 2, upVector 0) = _
  simp [upVector]

/-- The directions of a web are not zero. -/
theorem ne_zero_of_mem_frames (W : FramedWeb (𝓡∂ 2) S n)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ W.frames) :
    (x.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ) ≠ 0 := by
  obtain ⟨nC, nE, c, e, s, hp, hf, -⟩ := W.exists_param
  rw [hf] at hx
  obtain ⟨κ, t, ht, a, b, d, ha, -, rfl⟩ := mem_webFrames_iff_exists_strand.1 hx
  exact smul_ne_zero ha.ne' (((isFramedCurve_strandCurve hp κ).2.2 t ht).ne_zero 0)

/-- A web with a framed tangle plugged in, from the circles and edges over the bottom of a box. -/
theorem exists_isPlugged [T2Space S] (hφ : IsBoxCoord φ) (W : FramedWeb (𝓡∂ 2) S n)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ ∞ X) {δ : ℝ}
    (hδ : 0 < δ) (hv : ∀ p ∈ W.vertices, boxHeight φ p < 0)
    (hregion : ∀ p ∈ W.carrier, 0 ≤ boxHeight φ p → boxInv φ p 1 < 0 ∧ |boxInv φ p 2| < 1)
    (hfr : ∀ x ∈ W.frames, 0 ≤ boxHeight φ x.1 → HasFraming φ x (X (boxInv φ x.1)))
    (hline : ∀ x ∈ W.frames, 0 ≤ boxHeight φ x.1 → boxHeight φ x.1 < δ →
      boxInv φ x.1 2 = 0 ∧ X (boxInv φ x.1) = upVector ∧
        boxVec φ ⟨x.1, x.2.1⟩ 1 = 0 ∧ boxVec φ ⟨x.1, x.2.1⟩ 2 = 0) :
    ∃ (a b : ℕ) (T : FramedTangleB a b), IsPlain T ∧ T.topWord = [] ∧ IsPlugged φ T W ∧
      ∀ q, 0 ≤ q 0 → φ q ∈ W.carrier → q ∈ tangleBox T.width T.height := by
  obtain ⟨nC, nE, c, e, hnet, hce, hinj, hbot⟩ := exists_isNet_box hφ W hv fun x hx h0 h1 => by
    obtain ⟨-, -, h2, h3⟩ := hline x hx h0.ge (h0.trans_lt hδ)
    have h4 : boxVec φ ⟨x.1, x.2.1⟩ = 0 := by
      ext k
      fin_cases k
      · exact h1
      · exact h2
      · exact h3
    refine ne_zero_of_mem_frames W hx ?_
    obtain ⟨q, hq⟩ := mem_range_of_boxHeight h0.ge
    obtain ⟨p, v, f⟩ := x
    obtain rfl : φ q = p := hq
    have h5 := hφ.mfderiv_boxVec (q := q) v
    rw [show boxVec φ ⟨φ q, v⟩ = 0 from h4] at h5
    rw [← h5]
    exact map_zero (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q)
  have hbn : IsBoxNet φ X δ c e := by
    refine ⟨hnet, hX, fun x hx => ?_, fun x hx => ?_, hinj, fun x hx => ?_, hδ,
      fun x hx hx' => ?_⟩ <;>
      rw [hce] at hx
    · exact ⟨hx.2, hregion _ ⟨x, hx.1, rfl⟩ hx.2⟩
    · exact hfr x hx.1 hx.2
    · exact hbot _ ⟨x, hx.1, rfl⟩
    · exact hline x hx.1 hx.2 hx'
  obtain ⟨T₀, hT₀⟩ := hbn.exists_tangle hφ
  have hends := hT₀.exists_ends hbn
  obtain ⟨T, hrep, hs, hvert, hb, hT⟩ := T₀.exists_isReparam_hasStraightEnds
    (fun j => (hends j).imp fun ε h => ⟨h.1, fun t ht => (h.2 t ht).1⟩)
    fun j => (hends j).imp fun ε h => ⟨h.1, fun t ht => (h.2 t ht).2⟩
  have htop : T.topWord = [] := by
    refine T.faceWord_eq_map_snd true (L := []) .nil fun x s => ?_
    simp only [List.not_mem_nil, false_iff, not_exists]
    intro j hj
    have h1 : (T.arc j (if s = true then 0 else 1)).2.2 = 0 := by
      split_ifs
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hT j).1).trans (hT₀.arc_endTime hbn j false)
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hT j).2).trans (hT₀.arc_endTime hbn j true)
    rw [hj] at h1
    exact T.height_pos.ne' h1
  have hpic : tangentPairMap φ '' tanglePicture T = webFrames c e := by
    have h1 : tanglePicture T = tanglePicture T₀ := by
      have h2 := hrep.framing_eq
      have h3 := hrep.toTangleB.orientedCarrier_eq
      simp only [tanglePicture, h2, h3]
    rw [h1]
    refine hT₀.image_tanglePicture hφ (fun x hx => ?_) fun x hx => ?_ <;> rw [hce] at hx
    · exact mem_range_of_boxHeight hx.2
    · exact hfr x hx.1 hx.2
  have hsub : ∀ x ∈ tanglePicture T, x.1 ∈ tangleBox T.width T.height := by
    rintro _ ⟨p, v, f, hpv, -, b, r, -, rfl⟩
    refine mem_image_of_mem _ ?_
    rcases hpv with ⟨j, t, ht, k, hk, he⟩ | ⟨i, t, k, hk, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact arc_mem_closedBox T.toTangleB j ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact circle_mem_closedBox T.toTangleB i t
  have hpos : ∀ q ∈ tangleBox T.width T.height, 0 ≤ q 0 := by
    rintro _ ⟨p, hp, rfl⟩
    exact (mem_closedBox.1 hp).2.2.2.2.1
  refine ⟨nE, nC, T, ⟨hs, hvert, hb⟩, htop, ⟨?_, ?_, fun k => ?_⟩, fun q hq hqW => ?_⟩
  · have h1 : tanglePicture T ∩ pairsOver (tangleBox T.width T.height) = tanglePicture T :=
      inter_eq_left.2 hsub
    rw [h1, hpic]
    refine Subset.antisymm ?_ fun x hx => ⟨(hce.subset hx).1, ?_⟩
    · rintro x ⟨hx, q, hq, hqx⟩
      refine hce.superset ⟨hx, ?_⟩
      rw [← hqx, hφ.boxHeight_apply]
      exact hpos q hq
    · obtain ⟨y, hy, rfl⟩ := hpic.superset hx
      exact ⟨_, hsub y hy, rfl⟩
  · rw [empty_inter, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hp, q, hq, rfl⟩
    have := hv _ hp
    rw [hφ.boxHeight_apply] at this
    exact this.not_ge (hpos q hq)
  · rw [empty_inter, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hp, q, hq, rfl⟩
    obtain ⟨_, _, _, _, _, -, -, -, hst⟩ := W.exists_param
    rw [hst] at hp
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (hφ.fst_mem_interior q) hp.1
  · obtain ⟨x, hx, hxq⟩ := hqW
    have h1 : x ∈ webFrames c e := hce.superset ⟨hx, by
      rw [show x.1 = φ q from hxq, hφ.boxHeight_apply]
      exact hq⟩
    obtain ⟨y, hy, rfl⟩ := hpic.superset h1
    have h2 : y.1 = q := hφ.injective hxq
    exact h2 ▸ hsub y hy

end FurtherTheorems.SLnInjective
