/-
The linking number of two closed curves counted along the rays of a generic direction.
-/
import Canon.Knot.TripleProduct
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.LinkingJump
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Linking numbers along a generic direction

Let `a` and `b` be disjoint closed curves in `ℝ³`.  For almost every direction `d` the pairs of
points `a s`, `b t` with `a s - b t` a multiple of `d` are finitely many in a period square, and
at each of them `a' s`, `b' t`, `d` are independent: by Sard's lemma the critical values of
`(s, t, τ) ↦ τ (a s - b t)` form a null set.  A shear that makes `d` vertical does not change the
Gauss integral, so the crossing formula gives the linking number as the signed number of those
pairs for which `a s` lies on the ray from `b t` in the direction `d`.

## Main results

* `GaussLinking.exists_shear_sum_over`: the statement in coordinates.
* `Knot.exists_direction_linkingIntegral_eq_sum`: the statement in Euclidean 3-space.
-/

open MeasureTheory Set Filter Topology Real

namespace GaussLinking

/-- The linear map sending `(x, y, z)` to `(x - u z, y - v z, z)`; it makes the vector
`(u, v, 1)` vertical. -/
noncomputable def shear (u v : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      u • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
      v • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The value of a shear. -/
theorem shear_apply (u v : ℝ) (p : ℝ × ℝ × ℝ) :
    shear u v p = (p.1 - u * p.2.2, p.2.1 - v * p.2.2, p.2.2) := by
  simp [shear]

/-- The Gauss linking integral of two disjoint closed curves does not change when both are
sheared along the third coordinate. -/
theorem gaussLinking_shear {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T)
    (hne : ∀ s t, c₁ s ≠ c₂ t) (u v : ℝ) :
    gaussLinking T c₁ c₂ =
      gaussLinking T (fun s => shear u v (c₁ s)) (fun t => shear u v (c₂ t)) := by
  have key := gaussLinking_comp_eq_of_family
    (Φ := fun r p => (p.1 - r * u * p.2.2, p.2.1 - r * v * p.2.2, p.2.2)) (by fun_prop)
    (fun r p q h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine Prod.ext ?_ (Prod.ext ?_ h3)
      · rw [h3] at h1; linarith
      · rw [h3] at h2; linarith)
    h₁ h₂ hp₁ hp₂ hne 0 1
  simpa [shear_apply] using key

/-- The velocity of a sheared curve is the sheared velocity. -/
theorem deriv_shear_comp {c : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hc : DifferentiableAt ℝ c s) (u v : ℝ) :
    deriv (fun s => shear u v (c s)) s = shear u v (deriv c s) :=
  ((shear u v).hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt).deriv

/-- **Sard's lemma for the chords of two curves.**  There are `u`, `v` such that, whenever a chord
`c₁ s - c₂ t` of the two disjoint curves is a multiple of `(u, v, 1)`, the velocities `c₁' s`,
`c₂' t` and `(u, v, 1)` are independent. -/
theorem exists_regular_direction {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    ∃ u v : ℝ, ∀ s t, (shear u v (c₁ s - c₂ t)).1 = 0 →
      (shear u v (c₁ s - c₂ t)).2.1 = 0 → det3 (deriv c₁ s) (deriv c₂ t) (u, v, 1) ≠ 0 := by
  let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => x.2.2 • (c₁ x.1 - c₂ x.2.1)
  let bad : Set (ℝ × ℝ × ℝ) :=
    {x | det3 (deriv c₁ x.1) (deriv c₂ x.2.1) (c₁ x.1 - c₂ x.2.1) = 0}
  let pz : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let py : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let G' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun x =>
    x.2.2 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c₁ x.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) -
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv c₂ x.2.1)).comp py) +
      pz.smulRight (c₁ x.1 - c₂ x.2.1)
  have hG : ∀ x ∈ bad, HasFDerivWithinAt G (G' x) bad x := fun x _ =>
    ((pz.hasFDerivAt (x := x)).smul
      (((h₁.differentiable (by norm_num) x.1).hasDerivAt.hasFDerivAt.comp x
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).sub
        ((h₂.differentiable (by norm_num) x.2.1).hasDerivAt.hasFDerivAt.comp x
          py.hasFDerivAt))).hasFDerivWithinAt
  have hdet : ∀ x ∈ bad, (G' x).det = 0 := by
    intro x hx
    by_contra hd
    have hinj : Function.Injective (G' x) :=
      (LinearMap.equivOfDetNeZero _ hd).injective
    set A := deriv c₁ x.1
    set B := deriv c₂ x.2.1
    set V := c₁ x.1 - c₂ x.2.1 with hV
    have hval : ∀ w : ℝ × ℝ × ℝ, G' x w = x.2.2 • (w.1 • A - w.2.1 • B) + w.2.2 • V := by
      intro w
      simp [G', py, pz, A, B, V]
    by_cases hτ : x.2.2 = 0
    · have h : G' x (1, 0, 0) = G' x 0 := by simp [hval, hτ]
      simpa using congrArg Prod.fst (hinj h)
    · obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2
        (show (!![A.1, A.2.1, A.2.2; B.1, B.2.1, B.2.2; V.1, V.2.1, V.2.2]).det = 0 by
          have hx' : det3 A B V = 0 := hx
          rw [Matrix.det_fin_three]
          simp only [det3] at hx'
          simp
          linear_combination hx')
      have e := fun j => congrFun hw j
      have e0 := e 0
      have e1 := e 1
      have e2 := e 2
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at e0 e1 e2
      have h : G' x (w 0, -(w 1), x.2.2 * w 2) = G' x 0 := by
        rw [hval, map_zero]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
        · linear_combination x.2.2 * e0
        · linear_combination x.2.2 * e1
        · linear_combination x.2.2 * e2
      have h' := hinj h
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, mul_eq_zero, hτ,
        false_or] at h'
      exact hw0 (funext fun j => by fin_cases j <;> simp [h'.1, h'.2.1, h'.2.2])
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let μ : Measure (ℝ × ℝ × ℝ) := (volume : Measure ℝ).prod ν
  have : ν.IsAddHaarMeasure := MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have : μ.IsAddHaarMeasure := MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hnull : μ (G '' bad) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hG hdet
  obtain ⟨p, hp, hpG⟩ : ∃ p, p ∈ {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} ∧ p ∉ G '' bad := by
    by_contra h
    have hsub : {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} ⊆ G '' bad := fun p hp => by
      by_contra h'
      exact h ⟨p, hp, h'⟩
    exact (IsOpen.measure_pos μ (isOpen_ne_fun (f := fun p : ℝ × ℝ × ℝ => p.2.2) (g := fun _ => 0) (by fun_prop)
      continuous_const) ⟨(0, 0, 1), show (1 : ℝ) ≠ 0 from one_ne_zero⟩).ne' (measure_mono_null hsub hnull)
  replace hp : p.2.2 ≠ 0 := hp
  refine ⟨p.1 / p.2.2, p.2.1 / p.2.2, fun s t h0 h1 hd => hpG ?_⟩
  simp only [shear_apply, sub_eq_zero] at h0 h1
  set V := c₁ s - c₂ t with hV
  have hz : V.2.2 ≠ 0 := fun hz => hne s t <| sub_eq_zero.1 <| by
    rw [← hV]
    exact Prod.ext (by rw [h0, hz, mul_zero, Prod.fst_zero])
      (Prod.ext (by rw [h1, hz, mul_zero]; rfl) hz)
  refine ⟨(s, t, p.2.2 / V.2.2), ?_, ?_⟩
  · show det3 (deriv c₁ s) (deriv c₂ t) V = 0
    have hlin : det3 (deriv c₁ s) (deriv c₂ t) V =
        V.2.2 * det3 (deriv c₁ s) (deriv c₂ t) (p.1 / p.2.2, p.2.1 / p.2.2, 1) := by
      simp only [det3, h0, h1]
      ring
    rw [hlin, hd, mul_zero]
  · show (p.2.2 / V.2.2) • V = p
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [h0]; field_simp
    · rw [h1]; field_simp
    · field_simp

/-- Finitely many chords in a compact set of parameters are multiples of a regular direction. -/
theorem finite_setOf_shear_eq_zero {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) {u v : ℝ}
    (hreg : ∀ s t, (shear u v (c₁ s - c₂ t)).1 = 0 → (shear u v (c₁ s - c₂ t)).2.1 = 0 →
      det3 (deriv c₁ s) (deriv c₂ t) (u, v, 1) ≠ 0)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    {p ∈ K | planeDistSq (fun s => shear u v (c₁ s)) (fun t => shear u v (c₂ t)) p = 0}.Finite := by
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).comp
      (shear u v)
  let g : ℝ × ℝ → ℝ × ℝ := fun p => P (c₁ p.1 - c₂ p.2)
  have hg0 : ∀ p, planeDistSq (fun s => shear u v (c₁ s)) (fun t => shear u v (c₂ t)) p = 0 ↔
      g p = 0 := by
    intro p
    rw [planeDistSq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp only [map_sub, shear_apply, g, P, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sq_eq_zero_iff]
  set Z := {p ∈ K | planeDistSq (fun s => shear u v (c₁ s)) (fun t => shear u v (c₂ t)) p = 0}
  by_contra hinf
  obtain ⟨q, -, hq⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun p hp => hp.1
  have hgc : Continuous g := by fun_prop
  have hq0 : g q = 0 := by
    by_contra h
    obtain ⟨p, hp, hpZ⟩ := Filter.frequently_iff.1 (accPt_iff_frequently.1 hq)
      (hgc.continuousAt.eventually_ne h)
    exact hp ((hg0 p).1 hpZ.2.2)
  set A := deriv c₁ q.1 with hA
  set B := deriv c₂ q.2 with hB
  let g' : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    P.comp ((ContinuousLinearMap.toSpanSingleton ℝ A).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ B).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hg : HasFDerivAt g g' q :=
    P.hasFDerivAt.comp q
      (((h₁.differentiable (by norm_num) q.1).hasDerivAt.hasFDerivAt.comp q
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).sub
        ((h₂.differentiable (by norm_num) q.2).hasDerivAt.hasFDerivAt.comp q
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt))
  have hd : det3 A B (u, v, 1) ≠ 0 := by
    have e : (shear u v (c₁ q.1 - c₂ q.2)).1 = 0 ∧ (shear u v (c₁ q.1 - c₂ q.2)).2.1 = 0 := by
      simpa [g, P, Prod.ext_iff] using hq0
    exact hreg q.1 q.2 e.1 e.2
  have hinj : Function.Injective g' := by
    refine (injective_iff_map_eq_zero g').2 fun w hw => ?_
    simp [g', P, shear_apply, Prod.ext_iff] at hw
    obtain ⟨e0, e1⟩ := hw
    have f1 : w.1 * det3 A B (u, v, 1) = 0 := by
      simp only [det3]
      linear_combination (B.2.1 - v * B.2.2) * e0 - (B.1 - u * B.2.2) * e1
    have f2 : w.2 * det3 A B (u, v, 1) = 0 := by
      simp only [det3]
      linear_combination (A.2.1 - v * A.2.2) * e0 - (A.1 - u * A.2.2) * e1
    exact Prod.ext ((mul_eq_zero.1 f1).resolve_right hd) ((mul_eq_zero.1 f2).resolve_right hd)
  obtain ⟨Kc, -, hKc⟩ := (g' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hev : ∀ᶠ p in 𝓝[≠] q, g p ≠ 0 := hg.eventually_ne ⟨Kc, hKc⟩
  obtain ⟨p, ⟨hp, hpq⟩, hpZ⟩ := Filter.frequently_iff.1 (accPt_iff_frequently.1 hq)
    (eventually_nhdsWithin_iff.1 hev |>.and (Filter.Eventually.of_forall fun p => trivial))
  exact hp hpZ.1 ((hg0 p).1 hpZ.2.2)

/-- **The Gauss linking integral along a generic direction.**  For disjoint closed curves `c₁`,
`c₂` of class `C²` there is a direction `(u, v, 1)` and there are finitely many parameter pairs in
an open period square, those for which the chord `c₁ s - c₂ t` is a positive multiple of the
direction, such that at each of them `c₁' s`, `c₂' t`, `(u, v, 1)` are independent and the sum of
the signs of their determinants, times `4π`, is the integral. -/
theorem exists_shear_sum_over {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T) (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T)
    (hne : ∀ s t, c₁ s ≠ c₂ t) :
    ∃ (u v a b : ℝ) (C : Finset (ℝ × ℝ)),
      (∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T) ∧
        ∃ τ > (0 : ℝ), c₁ p.1 = c₂ p.2 + τ • (u, v, 1)) ∧
      (∀ p ∈ Icc a (a + T) ×ˢ Icc b (b + T), ∀ τ > (0 : ℝ),
        c₁ p.1 = c₂ p.2 + τ • (u, v, 1) → p ∈ C) ∧
      (∀ p ∈ C, det3 (deriv c₁ p.1) (deriv c₂ p.2) (u, v, 1) ≠ 0) ∧
      gaussLinking T c₁ c₂ =
        4 * Real.pi * ∑ p ∈ C, Real.sign (det3 (deriv c₁ p.1) (deriv c₂ p.2) (u, v, 1)) := by
  have h₁' : ContDiff ℝ 1 c₁ := h₁.of_le (by norm_num)
  have h₂' : ContDiff ℝ 1 c₂ := h₂.of_le (by norm_num)
  obtain ⟨u, v, hreg⟩ := exists_regular_direction h₁' h₂' hne
  set d₁ := fun s => shear u v (c₁ s) with hd₁
  set d₂ := fun t => shear u v (c₂ t) with hd₂
  have hq₁ : Function.Periodic d₁ T := fun s => congrArg (shear u v) (hp₁ s)
  have hq₂ : Function.Periodic d₂ T := fun t => congrArg (shear u v) (hp₂ t)
  -- the window: no chord along the direction on its edges
  have hF := finite_setOf_shear_eq_zero h₁' h₂' hreg
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T)))
  have hcount : ∀ pr : ℝ × ℝ → ℝ,
      (⋃ k : ℤ, (fun x : ℝ => x + k * T) '' (pr '' {p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T |
        planeDistSq d₁ d₂ p = 0})).Countable := fun pr =>
    countable_iUnion fun k => ((hF.image pr).image _).countable
  have hexists : ∀ S : Set ℝ, S.Countable → ∃ x, x ∉ S := fun S hS => by
    by_contra h
    exact Cardinal.not_countable_real (hS.mono fun x _ => not_not.1 fun hx => h ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := hexists _ (hcount Prod.fst)
  obtain ⟨b, hb⟩ := hexists _ (hcount Prod.snd)
  have hred : ∀ x : ℝ, x - toIcoDiv hT 0 x • T ∈ Icc 0 T := fun x =>
    Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hT 0 x)
  have hedge : ∀ s t, planeDistSq d₁ d₂ (s, t) = 0 →
      (∀ k : ℤ, s ≠ a + k * T) ∧ ∀ k : ℤ, t ≠ b + k * T := by
    intro s t h
    have hmem : (s - toIcoDiv hT 0 s • T, t - toIcoDiv hT 0 t • T) ∈
        {p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T | planeDistSq d₁ d₂ p = 0} := by
      refine ⟨⟨hred s, hred t⟩, ?_⟩
      simp only [planeDistSq, hq₁.sub_zsmul_eq, hq₂.sub_zsmul_eq]
      exact h
    constructor
    · intro k hk
      refine ha (mem_iUnion.2 ⟨toIcoDiv hT 0 s - k, _, ⟨_, hmem, rfl⟩, ?_⟩)
      simp only [zsmul_eq_mul, Int.cast_sub]
      linarith
    · intro k hk
      refine hb (mem_iUnion.2 ⟨toIcoDiv hT 0 t - k, _, ⟨_, hmem, rfl⟩, ?_⟩)
      simp only [zsmul_eq_mul, Int.cast_sub]
      linarith
  -- all crossings of the sheared projections in the window
  have hK := finite_setOf_shear_eq_zero h₁' h₂' hreg
    ((isCompact_Icc (a := a) (b := a + T)).prod (isCompact_Icc (a := b) (b := b + T)))
  set C := hK.toFinset with hC
  have hmemC : ∀ p, p ∈ C ↔ p ∈ Icc a (a + T) ×ˢ Icc b (b + T) ∧ planeDistSq d₁ d₂ p = 0 :=
    fun p => hK.mem_toFinset
  have hopen : ∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T) := by
    intro p hp
    obtain ⟨⟨⟨l1, r1⟩, l2, r2⟩, hz⟩ := (hmemC p).1 hp
    obtain ⟨e1, e2⟩ := hedge p.1 p.2 hz
    have q1 : p.1 ≠ a := by simpa using e1 0
    have q2 : p.1 ≠ a + T := by simpa using e1 1
    have q3 : p.2 ≠ b := by simpa using e2 0
    have q4 : p.2 ≠ b + T := by simpa using e2 1
    exact ⟨⟨lt_of_le_of_ne l1 q1.symm, lt_of_le_of_ne r1 q2⟩,
      lt_of_le_of_ne l2 q3.symm, lt_of_le_of_ne r2 q4⟩
  have hplane : ∀ p, planeDistSq d₁ d₂ p = 0 ↔ (shear u v (c₁ p.1 - c₂ p.2)).1 = 0 ∧
      (shear u v (c₁ p.1 - c₂ p.2)).2.1 = 0 := fun p => by
    rw [planeDistSq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), map_sub]
    simp [hd₁, hd₂]
  have hdet : ∀ p, crossDet d₁ d₂ p = det3 (deriv c₁ p.1) (deriv c₂ p.2) (u, v, 1) := fun p => by
    rw [crossDet, hd₁, hd₂, deriv_shear_comp (h₁'.differentiable (by norm_num) _),
      deriv_shear_comp (h₂'.differentiable (by norm_num) _)]
    simp only [shear_apply, det3]
    ring
  have hray : ∀ p, (∃ τ > (0 : ℝ), c₁ p.1 = c₂ p.2 + τ • (u, v, (1 : ℝ))) ↔
      planeDistSq d₁ d₂ p = 0 ∧ 0 < heightDiff d₁ d₂ p := by
    intro p
    rw [hplane]
    simp only [heightDiff, hd₁, hd₂, shear_apply, Prod.fst_sub, Prod.snd_sub, sub_eq_zero]
    constructor
    · rintro ⟨τ, hτ, e⟩
      simp [e, hτ, mul_comm]
    · rintro ⟨⟨e0, e1⟩, e2⟩
      refine ⟨_, e2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        linarith
  refine ⟨u, v, a, b, {p ∈ C | 0 < heightDiff d₁ d₂ p}, fun p hp => ?_, fun p hp τ hτ e => ?_,
    fun p hp => ?_, ?_⟩
  · rw [Finset.mem_filter] at hp
    exact ⟨hopen p hp.1, (hray p).2 ⟨((hmemC p).1 hp.1).2, hp.2⟩⟩
  · obtain ⟨h0, h1⟩ := (hray p).1 ⟨τ, hτ, e⟩
    exact Finset.mem_filter.2 ⟨(hmemC p).2 ⟨hp, h0⟩, h1⟩
  · have hz := ((hmemC p).1 (Finset.mem_filter.1 hp).1).2
    exact hreg p.1 p.2 ((hplane p).1 hz).1 ((hplane p).1 hz).2
  · have hd1 : ContDiff ℝ 2 d₁ := (shear u v).contDiff.comp h₁
    have hd2 : ContDiff ℝ 2 d₂ := (shear u v).contDiff.comp h₂
    rw [gaussLinking_shear h₁ h₂ hp₁ hp₂ hne u v,
      gaussLinking_eq_sum_over hT hd1 hd2 hq₁ hq₂ (fun s t h => hne s t ?_) hopen (fun p hp => ((hmemC p).1 hp).2)
        (fun p hp hz => (hmemC p).2 ⟨hp, hz⟩) (fun p hp => ?_), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [← hdet p]
      congr 1
      rcases lt_trichotomy (crossDet d₁ d₂ p) 0 with h | h | h
      · simp [Real.sign_of_neg h, sign_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h, sign_pos h]
    · simp only [hd₁, hd₂, shear_apply, Prod.mk.injEq] at h
      obtain ⟨e0, e1, e2⟩ := h
      rw [e2] at e0 e1
      exact Prod.ext (by linarith) (Prod.ext (by linarith) e2)
    · rw [hdet]
      have hz := ((hmemC p).1 hp).2
      exact hreg p.1 p.2 ((hplane p).1 hz).1 ((hplane p).1 hz).2

end GaussLinking

namespace Knot

/-- **The linking integral as a count along the rays of a direction.**  For disjoint closed curves
`c₁`, `c₂` of `ℝ³` of class `C²` there are a vector `d ≠ 0`, a period square and finitely many
parameter pairs in its interior, exactly those pairs `(s, t)` of the closed square for which
`c₁ s` lies on the open ray from `c₂ t` along `d`, such that at each of them `c₁' s`, `c₂' t`, `d`
are independent, and the linking integral is `4π` times the sum of the signs of their triple
products. -/
theorem exists_direction_linkingIntegral_eq_sum {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    ∃ (d : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) (C : Finset (ℝ × ℝ)), d ≠ 0 ∧
      (∀ p ∈ C, p ∈ Ioo a (a + 2 * Real.pi) ×ˢ Ioo b (b + 2 * Real.pi) ∧
        ∃ τ > (0 : ℝ), c₁ p.1 = c₂ p.2 + τ • d) ∧
      (∀ p ∈ Icc a (a + 2 * Real.pi) ×ˢ Icc b (b + 2 * Real.pi), ∀ τ > (0 : ℝ),
        c₁ p.1 = c₂ p.2 + τ • d → p ∈ C) ∧
      (∀ p ∈ C, tripleProduct (deriv c₁ p.1) (deriv c₂ p.2) d ≠ 0) ∧
      linkingIntegral c₁ c₂ =
        4 * Real.pi * ∑ p ∈ C, Real.sign (tripleProduct (deriv c₁ p.1) (deriv c₂ p.2) d) := by
  obtain ⟨u, v, a, b, C, hC, hall, hdet, hsum⟩ := GaussLinking.exists_shear_sum_over
    (c₁ := fun s => coords3 (c₁ s)) (c₂ := fun t => coords3 (c₂ t)) Real.two_pi_pos
    (coords3.contDiff.comp h₁) (coords3.contDiff.comp h₂) (fun s => congrArg coords3 (hp₁ s))
    (fun t => congrArg coords3 (hp₂ t)) (fun s t h => hne s t (coords3_injective h))
  have hd : coords3 !₂[u, v, 1] = (u, v, 1) := by simp [coords3_apply]
  have htriple : ∀ p : ℝ × ℝ, GaussLinking.det3 (deriv (fun s => coords3 (c₁ s)) p.1)
      (deriv (fun t => coords3 (c₂ t)) p.2) (u, v, 1) =
      tripleProduct (deriv c₁ p.1) (deriv c₂ p.2) !₂[u, v, 1] := fun p => by
    rw [deriv_coords3_comp (h₁.differentiable (by norm_num) _),
      deriv_coords3_comp (h₂.differentiable (by norm_num) _), ← hd, det3_coords3]
  have hiff : ∀ (p : ℝ × ℝ) (τ : ℝ),
      coords3 (c₁ p.1) = coords3 (c₂ p.2) + τ • (u, v, (1 : ℝ)) ↔
        c₁ p.1 = c₂ p.2 + τ • !₂[u, v, 1] := fun p τ => by
    rw [← hd, ← map_smul, ← map_add, coords3_injective.eq_iff]
  refine ⟨!₂[u, v, 1], a, b, C, fun h => ?_, fun p hp => ?_, fun p hp τ hτ e => ?_,
    fun p hp => ?_, ?_⟩
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  · obtain ⟨h', τ, hτ, e⟩ := hC p hp
    exact ⟨h', τ, hτ, (hiff p τ).1 e⟩
  · exact hall p hp τ hτ ((hiff p τ).2 e)
  · rw [← htriple]
    exact hdet p hp
  · rw [linkingIntegral, hsum]
    simp only [htriple]

end Knot
