import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.RimField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.SideCircle

/-!
# Dual circles in a layout

A dual circle crosses its partner once, positively, so just after the crossing it is drawn next to
the rim of the left side and just before it next to that of the right side.  In between it runs in
the cut surface, drawn above the line.  So it is the image of an arc of the plane less the open
discs that runs above the line from the rim of the left side to that of the right side.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_dualLift`: the arc.
-/

noncomputable section

open Set Filter Complex FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology ComplexConjugate Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- A function with a positive derivative at a point is larger just after it and smaller just
before. -/
private theorem eventually_lt_of_hasDerivAt_pos {h : ℝ → ℝ} {h' t : ℝ} (hd : HasDerivAt h h' t)
    (hh : 0 < h') : (∀ᶠ y in 𝓝[>] t, h t < h y) ∧ ∀ᶠ y in 𝓝[<] t, h y < h t := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (Ioi_mem_nhds hh)
  refine ⟨?_, ?_⟩
  · filter_upwards [hs.filter_mono (nhdsWithin_mono t fun y (hy : t < y) => hy.ne'),
      self_mem_nhdsWithin] with y hy (hy' : t < y)
    rw [slope_def_field, div_pos_iff] at hy
    rcases hy with ⟨h1, -⟩ | ⟨-, h2⟩ <;> linarith
  · filter_upwards [hs.filter_mono (nhdsWithin_mono t fun y (hy : y < t) => hy.ne),
      self_mem_nhdsWithin] with y hy (hy' : y < t)
    rw [slope_def_field, div_pos_iff] at hy
    rcases hy with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith

namespace LineLayout

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

include L in
/-- The crossing of a dual circle with its partner is positive. -/
theorem im_conj_velocity_pos {i : Fin n} {s t : Circle} (h : a i s = b i t) :
    0 < (conj (velocity (a i) s) * velocity (b i) t).im := by
  obtain ⟨p, hp⟩ := L.isDualPair.meet_once i
  have hmem : ∀ {s' t' : Circle}, a i s' = b i t' → a i s' = p := fun {s' t'} e => by
    have hm : a i s' ∈ range (a i) ∩ range (b i) := ⟨mem_range_self _, t', e.symm⟩
    rwa [hp] at hm
  have hset : {q : Circle × Circle | a i q.1 = b i q.2} = {(s, t)} := by
    ext ⟨s', t'⟩
    refine ⟨fun e : a i s' = b i t' => ?_, fun e => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ (mem_singleton_iff.1 e); exact h⟩
    have hs : s' = s :=
      L.circle_attaching.isCurveFamily.injective i ((hmem e).trans (hmem h).symm)
    subst hs
    rw [L.dual_attaching.isCurveFamily.injective i (e.symm.trans h)]
    exact mem_singleton _
  have h1 := L.intersection_eq_one i
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign] at h1
  rcases lt_trichotomy (conj (velocity (a i) s) * velocity (b i) t).im 0 with hl | he | hg
  · rw [sign_neg hl] at h1
    simp at h1
  · rw [he, sign_zero] at h1
    simp at h1
  · exact hg

/-- **Next to the crossing** the dual circle is drawn by the extension from the side that turns
clockwise just after it, and by that from the side that turns counterclockwise just before it. -/
theorem eventually_dual_drawn {i : Fin n} {σ₀ τ₀ : ℝ}
    (h : b i (Circle.exp σ₀) = a i (Circle.exp τ₀)) {q : Fin (n * 2)}
    (hmem : ∀ u, a i u ∈ L.sideSet q)
    (hr : ∀ u, ‖L.sideMap q (a i u) - L.centre q‖ = L.radius q) {k : ℤ}
    (hk : loopTurns (fun u => L.sideMap q (a i u) - L.centre q) = k) {F : Filter ℝ}
    (hF : (k < 0 ∧ F = 𝓝[>] σ₀) ∨ (0 < k ∧ F = 𝓝[<] σ₀)) :
    Tendsto (fun y => L.draw (b i (Circle.exp y))) F (𝓝 (L.sideMap q (b i (Circle.exp σ₀)))) := by
  have ha := L.circle_attaching.isCurveFamily
  have hb := L.dual_attaching.isCurveFamily
  have hV : (0 : ℝ) < 1 * (conj (velocity (a i) (Circle.exp τ₀)) *
      velocity (b i) (Circle.exp σ₀)).im := by
    rw [one_mul]
    exact L.im_conj_velocity_pos h.symm
  obtain ⟨w, hw, hwk⟩ := L.toCutDrawing.exists_side_radial ha hmem hr hk (Circle.exp τ₀)
    (V := fun _ => velocity (b i) (Circle.exp σ₀)) (ς := 1) hV
  rw [one_mul] at hwk
  set P := L.centre q
  have hx : b i (Circle.exp σ₀) ∈ L.sideSet q := h ▸ hmem _
  have hat : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (L.sideMap q) (b i (Circle.exp σ₀)) :=
    (L.sideMap_smooth q).contMDiffAt ((L.isOpen_sideSet q).mem_nhds hx)
  have hd : HasDerivAt (fun y => L.sideMap q (b i (Circle.exp y)) - P) w σ₀ := by
    refine ((hasDerivAt_comp_circle (hb.contMDiff i) σ₀ hat).sub_const P).congr_deriv ?_
    rw [hw, h]
  have hsq := hd.norm_sq
  set e := L.sideMap q (b i (Circle.exp σ₀)) - P with he
  have e0 : ‖e‖ = L.radius q := by rw [he, h]; exact hr _
  have hre : (conj e * w).re = (w * conj e).re := by rw [mul_comm]
  have hwk' : (k : ℝ) * (w * conj e).re < 0 := by rw [← hre, he, h]; exact hwk
  have hout : ∀ᶠ y in F, L.radius q < ‖L.sideMap q (b i (Circle.exp y)) - P‖ := by
    rw [Complex.inner] at hsq
    rcases hF with ⟨hk', rfl⟩ | ⟨hk', rfl⟩
    · have hk'' : (k : ℝ) < 0 := by exact_mod_cast hk'
      filter_upwards [(eventually_lt_of_hasDerivAt_pos hsq (by nlinarith)).1] with y hy
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rwa [← e0])
    · have hk'' : (0 : ℝ) < k := by exact_mod_cast hk'
      filter_upwards [(eventually_lt_of_hasDerivAt_pos hsq.neg (by nlinarith)).2] with y hy
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
        (by rw [← e0]; simp only [Pi.neg_apply] at hy; linarith)
  have hle : F ≤ 𝓝 σ₀ := by rcases hF with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact nhdsWithin_le_nhds
  have hc : ContinuousAt (fun y => b i (Circle.exp y)) σ₀ :=
    (hb.contMDiff i).continuous.continuousAt
  refine ((hat.continuousAt.tendsto.comp hc.tendsto).mono_left hle).congr' ?_
  filter_upwards [hout, (hc.eventually_mem ((L.isOpen_sideSet q).mem_nhds hx)).filter_mono hle]
    with y hy hy'
  exact (L.sideMap_eq q _ hy' hy).2.symm

/-- **The dual circle is an arc above the line** from the rim of the left side to that of the
right side. -/
theorem exists_dualLift (i : Fin n) :
    ∃ (σ₀ τ₀ : ℝ) (e : C(unitInterval, ↥(holedPlane L.centre L.radius))),
      b i (Circle.exp σ₀) = a i (Circle.exp τ₀) ∧
      (e 0 : ℂ) = L.sideMap (sideA i) (b i (Circle.exp σ₀)) ∧
      (e 1 : ℂ) = L.sideMap (sideB i) (b i (Circle.exp σ₀)) ∧
      (∀ t, 0 ≤ (e t : ℂ).im) ∧
      ∀ t, (L.closedMap (e t) : S) = b i (Circle.exp (σ₀ + 2 * π * t)) := by
  obtain ⟨p, hp⟩ := L.isDualPair.meet_once i
  obtain ⟨⟨u, hu⟩, v, hv⟩ : p ∈ range (a i) ∩ range (b i) := hp ▸ mem_singleton p
  obtain ⟨τ₀, rfl⟩ := Circle.exp_surjective u
  obtain ⟨σ₀, rfl⟩ := Circle.exp_surjective v
  have h : b i (Circle.exp σ₀) = a i (Circle.exp τ₀) := hv.trans hu.symm
  have hb := L.dual_attaching.isCurveFamily
  set c : ℝ → S := fun y => b i (Circle.exp y) with hc
  have hcc : Continuous c := (hb.contMDiff i).continuous
  have hper : c (σ₀ + 2 * π) = c σ₀ := by rw [hc]; simp [Circle.exp_add]
  have hopen : ∀ y ∈ Ioo σ₀ (σ₀ + 2 * π), c y ∈ cutDomain z a := fun y hy hm => by
    rcases hm with hz | hm
    · exact L.dual_attaching.2.2.2 (mem_iUnion.2 ⟨i, hz ▸ mem_range_self _⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    rcases eq_or_ne j i with rfl | hji
    · have hm' : c y ∈ range (a j) ∩ range (b j) := ⟨hj, mem_range_self _⟩
      rw [hp, mem_singleton_iff, ← hv] at hm'
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hb.injective j hm')
      have h1 : (0 : ℝ) < m := by nlinarith [hy.1, Real.two_pi_pos]
      have h2 : (m : ℝ) < 1 := by nlinarith [hy.2, Real.two_pi_pos]
      norm_cast at h1 h2
      omega
    · exact (L.isDualPair.disjoint j i hji).notMem_of_mem_left hj (mem_range_self _)
  have hcs : ∀ q, (q = sideA i ∨ q = sideB i) → c σ₀ ∈ L.sideSet q ∧
      c σ₀ ∈ range (L.toCutDrawing.sideCircle q) := fun q hq => by
    rcases hq with rfl | rfl <;>
      simp only [CutDrawing.sideCircle, symm_sideA, symm_sideB, hc, h]
    exacts [⟨(L.range_subset i (mem_range_self _)).1, mem_range_self _⟩,
      ⟨(L.range_subset i (mem_range_self _)).2, mem_range_self _⟩]
  let G : ℝ → ℂ := fun y => if y = σ₀ then L.sideMap (sideA i) (c σ₀) else
    if y = σ₀ + 2 * π then L.sideMap (sideB i) (c σ₀) else L.draw (c y)
  have hpi := Real.two_pi_pos
  have hG1 : G (σ₀ + 2 * π) = L.sideMap (sideB i) (c σ₀) := by
    simp only [G, if_neg ((lt_add_of_pos_right _ hpi).ne' : σ₀ + 2 * π ≠ σ₀), if_pos]
  have hGmid : ∀ y ∈ Ioo σ₀ (σ₀ + 2 * π), G y = L.draw (c y) := fun y hy => by
    simp only [G, if_neg hy.1.ne', if_neg hy.2.ne]
  have hcases : ∀ y ∈ Icc σ₀ (σ₀ + 2 * π),
      (y ∈ Ioo σ₀ (σ₀ + 2 * π) ∧ G y = L.draw (c y)) ∨
        ∃ q, (q = sideA i ∨ q = sideB i) ∧ c y = c σ₀ ∧ G y = L.sideMap q (c σ₀) := fun y hy => by
    rcases hy.1.eq_or_lt with rfl | h1
    · exact Or.inr ⟨_, Or.inl rfl, rfl, if_pos rfl⟩
    rcases hy.2.lt_or_eq with h2 | rfl
    · exact Or.inl ⟨⟨h1, h2⟩, hGmid y ⟨h1, h2⟩⟩
    · exact Or.inr ⟨_, Or.inr rfl, hper, hG1⟩
  have hGh : ∀ y ∈ Icc σ₀ (σ₀ + 2 * π), G y ∈ holedPlane L.centre L.radius := fun y hy p => by
    rcases hcases y hy with ⟨hy', e⟩ | ⟨q, hq, -, e⟩ <;> rw [e]
    · exact (L.toCutDrawing.radius_lt_draw (hopen y hy') p).le
    · have hrim := (L.toCutDrawing.side_rim (hcs q hq).1).2 (hcs q hq).2
      rcases eq_or_ne p q with rfl | hpq
      exacts [hrim.ge, (L.toCutDrawing.radius_lt_of_rim hpq hrim).le]
  have hGim : ∀ y ∈ Icc σ₀ (σ₀ + 2 * π), 0 ≤ (G y).im := fun y hy => by
    rcases hcases y hy with ⟨hy', e⟩ | ⟨q, hq, -, e⟩ <;> rw [e]
    · exact (L.dual_upper i _ (mem_range_self _) (hopen y hy')).le
    · have hm := L.dual_side_upper i (c σ₀) ⟨⟨Circle.exp τ₀, h.symm⟩, mem_range_self _⟩
      rcases hq with rfl | rfl
      exacts [hm.1.le, hm.2.le]
  have hGS : ∀ y ∈ Icc σ₀ (σ₀ + 2 * π), L.toCutDrawing.glue (G y) = c y := fun y hy => by
    rcases hcases y hy with ⟨hy', e⟩ | ⟨q, hq, hce, e⟩ <;> rw [e]
    · exact L.toCutDrawing.glue_draw (hopen y hy')
    · rw [hce]
      exact L.toCutDrawing.glue_sideMap (hcs q hq).1
        ((L.toCutDrawing.side_rim (hcs q hq).1).2 (hcs q hq).2).ge
  have hGc : ContinuousOn G (Icc σ₀ (σ₀ + 2 * π)) := fun y hy => by
    rcases hy.1.eq_or_lt with rfl | h1
    · have ht := L.eventually_dual_drawn h (fun u => (L.range_subset i (mem_range_self u)).1)
        (fun u => (L.sideA_rim i _ (L.range_subset i (mem_range_self u)).1).2 (mem_range_self u))
        (L.turns_sideA i) (Or.inl ⟨by decide, rfl⟩)
      refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono Icc_subset_Ici_self
      rw [ContinuousWithinAt, show G σ₀ = L.sideMap (sideA i) (c σ₀) from if_pos rfl]
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right _ hpi : σ₀ < σ₀ + 2 * π)] with x hx
      exact (hGmid x hx).symm
    rcases hy.2.lt_or_eq with h2 | rfl
    · refine ((L.smooth.continuousOn.continuousAt ((isOpen_cutDomain L.circle_continuous).mem_nhds
        (hopen y ⟨h1, h2⟩))).comp hcc.continuousAt).congr_of_eventuallyEq ?_ |>.continuousWithinAt
      filter_upwards [Ioo_mem_nhds h1 h2] with x hx
      exact hGmid x hx
    · have h' : b i (Circle.exp (σ₀ + 2 * π)) = a i (Circle.exp τ₀) := hper.trans h
      have ht := L.eventually_dual_drawn h' (fun u => (L.range_subset i (mem_range_self u)).2)
        (fun u => (L.sideB_rim i _ (L.range_subset i (mem_range_self u)).2).2 (mem_range_self u))
        (L.turns_sideB i) (Or.inr ⟨by decide, rfl⟩)
      refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono Icc_subset_Iic_self
      rw [ContinuousWithinAt, hG1, ← hper]
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (lt_add_of_pos_right _ hpi : σ₀ < σ₀ + 2 * π)] with x hx
      exact (hGmid x hx).symm
  have hI : ∀ t : unitInterval, σ₀ + 2 * π * t ∈ Icc σ₀ (σ₀ + 2 * π) := fun t =>
    ⟨le_add_of_nonneg_right (mul_nonneg hpi.le t.2.1),
      add_le_add le_rfl (mul_le_of_le_one_right hpi.le t.2.2)⟩
  refine ⟨σ₀, τ₀, ⟨fun t => ⟨G (σ₀ + 2 * π * t), hGh _ (hI t)⟩,
    (hGc.comp_continuous (by fun_prop) hI).subtype_mk _⟩, h, ?_, ?_, fun t => hGim _ (hI t),
    fun t => hGS _ (hI t)⟩
  · show G (σ₀ + 2 * π * (0 : ℝ)) = _
    rw [mul_zero, add_zero]
    exact if_pos rfl
  · show G (σ₀ + 2 * π * (1 : ℝ)) = _
    rw [mul_one]
    exact hG1

end LineLayout

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
