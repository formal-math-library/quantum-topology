/-
Diagrams of curves with the same points.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.ParamChange
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Reparam
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Trails

/-!
# Diagrams with the same points

Two diagrams of curves on a marked surface with the same points are the same diagram up to the
numbering of the curves and smooth changes of their parameters: at a crossing the strands have
different directions, so a curve cannot turn from one strand to the other.

## Main results

* `Published2.Links.MarkedSurface.exists_paramChange_of_image_eq`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface
open Canon.MarkedSurface.CurveDiagram

variable {S : Canon.MarkedSurface} {D D' : CurveDiagram S}

/-- Two parameters of the inner domain of a curve are, together with a third one, well inside a
compact interval of parameters. -/
theorem exists_Icc_subset_innerDomain (a : Bool) {r s t : ℝ} (hr : r ∈ innerDomain a)
    (hs : s ∈ innerDomain a) (ht : t ∈ innerDomain a) :
    ∃ p q, Icc p q ⊆ innerDomain a ∧ r ∈ Ioo p q ∧ s ∈ Ioo p q ∧ t ∈ Ioo p q := by
  obtain ⟨p, hp', hp⟩ : ∃ p < min r (min s t), p ∈ innerDomain a := by
    have h : min r (min s t) ∈ innerDomain a := by
      rcases min_choice r (min s t) with h | h <;> rw [h]
      · exact hr
      · rcases min_choice s t with h | h <;> rw [h] <;> assumption
    exact ((isOpen_innerDomain a).eventually_mem h).exists_lt
  obtain ⟨q, hq', hq⟩ : ∃ q > max r (max s t), q ∈ innerDomain a := by
    have h : max r (max s t) ∈ innerDomain a := by
      rcases max_choice r (max s t) with h | h <;> rw [h]
      · exact hr
      · rcases max_choice s t with h | h <;> rw [h] <;> assumption
    exact ((isOpen_innerDomain a).eventually_mem h).exists_gt
  simp only [lt_min_iff, gt_iff_lt, max_lt_iff] at hp' hq'
  exact ⟨p, q, (isPreconnected_innerDomain a).ordConnected.out hp hq, ⟨hp'.1, hq'.1⟩,
    ⟨hp'.2.1, hq'.2.1⟩, ⟨hp'.2.2, hq'.2.2⟩⟩

/-- Two lifts of one interval of a curve that agree at one parameter agree. -/
theorem lift_eq_of_eq {i : Fin D.numCurves} {k : Fin D'.numCurves} {v w : ℝ → ℝ} {a b t₀ : ℝ}
    (hab : a < b) (hin : Icc a b ⊆ innerDomain (D.isArc i)) (hv : ContinuousOn v (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (hvl : ∀ r ∈ Icc a b, v r ∈ innerDomain (D'.isArc k) ∧ D'.curve k (v r) = D.curve i r)
    (hwl : ∀ r ∈ Icc a b, w r ∈ innerDomain (D'.isArc k) ∧ D'.curve k (w r) = D.curve i r)
    (ht₀ : t₀ ∈ Icc a b) (h : v t₀ = w t₀) : EqOn v w (Icc a b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨hreg, -⟩ := D.isRegularPath_affine (i := i) hab (hin.trans (innerDomain_subset _))
  have hmaps : MapsTo (fun x => a + (b - a) * x) (Icc 0 1) (Icc a b) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hback : ∀ r ∈ Icc a b, (r - a) / (b - a) ∈ Icc (0 : ℝ) 1 ∧
      a + (b - a) * ((r - a) / (b - a)) = r := fun r hr =>
    ⟨⟨div_nonneg (by linarith [hr.1]) hba.le, by rw [div_le_one hba]; linarith [hr.2]⟩,
      by field_simp; ring⟩
  obtain ⟨-, z, -, hz⟩ := lift_unique (D := D') hreg
    (v := v ∘ fun x => a + (b - a) * x) (w := w ∘ fun x => a + (b - a) * x)
    (hv.comp (by fun_prop) hmaps) (hw.comp (by fun_prop) hmaps)
    (fun x hx => hvl _ (hmaps hx)) fun x hx => hwl _ (hmaps hx)
  have key : ∀ r ∈ Icc a b, w r = v r + z := fun r hr => by
    have := hz _ (hback r hr).1
    simp only [Function.comp_apply, (hback r hr).2] at this
    exact this
  have hz0 : (z : ℝ) = 0 := by linarith [key t₀ ht₀]
  exact fun r hr => by rw [key r hr, hz0, add_zero]

/-- **A curve among the points of another diagram runs along one of its curves.** -/
theorem exists_lift_innerDomain (h : D.image ⊆ D'.image) (i : Fin D.numCurves) :
    ∃ k, ∃ u : ℝ → ℝ, ContinuousOn u (innerDomain (D.isArc i)) ∧
      InjOn u (innerDomain (D.isArc i)) ∧ ∀ t ∈ innerDomain (D.isArc i),
        (u t ∈ innerDomain (D'.isArc k) ∧ D'.curve k (u t) = D.curve i t) ∧
        ∃ ρ : ℝ, ρ ≠ 0 ∧ curveVelocityWithin S (D.isArc i) (D.curve i) t =
          ρ • curveVelocityWithin S (D'.isArc k) (D'.curve k) (u t) := by
  set J := innerDomain (D.isArc i) with hJ
  have ht₀ : (2⁻¹ : ℝ) ∈ J := by
    rw [hJ]; cases D.isArc i
    · trivial
    · exact ⟨by norm_num, by norm_num⟩
  have hmem : ∀ {a b}, Icc a b ⊆ J → ∀ r ∈ Icc a b, D.curve i r ∈ D'.image := fun hin r hr =>
    h (D.apply_mem_image i (innerDomain_subset _ (hin hr)))
  -- lifts over compact intervals with a fixed value at one parameter
  obtain ⟨p, q, hpq, ht₀', -, -⟩ := exists_Icc_subset_innerDomain (D.isArc i) ht₀ ht₀ ht₀
  obtain ⟨k, w₀, hw₀, -, hl₀, -⟩ := exists_lift_Icc (D := D') (ht₀'.1.trans ht₀'.2) hpq (hmem hpq)
  have H : ∀ {a b}, Icc a b ⊆ J → (2⁻¹ : ℝ) ∈ Ioo a b → ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧
      InjOn w (Icc a b) ∧
      (∀ r ∈ Icc a b, w r ∈ innerDomain (D'.isArc k) ∧ D'.curve k (w r) = D.curve i r) ∧
      w 2⁻¹ = w₀ 2⁻¹ := by
    intro a b hin hab
    obtain ⟨k', w, hw, hmono, hl, -⟩ := exists_lift_Icc (D := D') (hab.1.trans hab.2) hin (hmem hin)
    obtain ⟨ρ, hρ, hv⟩ := exists_smul_velocity_lift (ht₀'.1.trans ht₀'.2) hpq hw₀ hl₀
      (Ioo_subset_Icc_self ht₀')
    obtain ⟨σ, hσ, hv'⟩ := exists_smul_velocity_lift (hab.1.trans hab.2) hin hw hl
      (Ioo_subset_Icc_self hab)
    obtain ⟨rfl, z, hz, hzw⟩ := D'.samePlace_of_velocity (hl₀ _ (Ioo_subset_Icc_self ht₀')).1
      (hl _ (Ioo_subset_Icc_self hab)).1 ((hl₀ _ (Ioo_subset_Icc_self ht₀')).2.trans
        (hl _ (Ioo_subset_Icc_self hab)).2.symm) (r := ρ⁻¹ * σ)
      (by rw [mul_smul, ← hv', hv, smul_smul, inv_mul_cancel₀ hρ, one_smul])
    refine ⟨fun r => w r + ((-z : ℤ) : ℝ), hw.add continuousOn_const, fun r hr s hs e => ?_,
      fun r hr => ⟨?_, ?_⟩, by simp [hzw]⟩
    · have e' : w r = w s := by simpa using e
      rcases hmono with hm | hm
      exacts [hm.injOn hr hs e', hm.injOn hr hs e']
    · cases hA : D'.isArc k
      · trivial
      · rw [hz hA]; simpa [hA] using (hl r hr).1
    · rw [D'.isTransverse.apply_add_int (fun hA => by rw [hz hA, neg_zero]), (hl r hr).2]
  -- they fit together
  have hK : ∀ t : J, ∃ a b w, Icc a b ⊆ J ∧ (2⁻¹ : ℝ) ∈ Ioo a b ∧ (t : ℝ) ∈ Ioo a b ∧
      ContinuousOn w (Icc a b) ∧
      (∀ r ∈ Icc a b, w r ∈ innerDomain (D'.isArc k) ∧ D'.curve k (w r) = D.curve i r) ∧
      w 2⁻¹ = w₀ 2⁻¹ := fun t => by
    obtain ⟨a, b, hin, h1, h2, -⟩ := exists_Icc_subset_innerDomain (D.isArc i) ht₀ t.2 t.2
    obtain ⟨w, h3, -, h4, h5⟩ := H hin h1
    exact ⟨a, b, w, hin, h1, h2, h3, h4, h5⟩
  choose a b w hin h1 h2 h3 h4 h5 using hK
  classical
  set u : ℝ → ℝ := fun t => if ht : t ∈ J then w ⟨t, ht⟩ t else 0 with hu
  have hE : ∀ {a' b' w'}, Icc a' b' ⊆ J → (2⁻¹ : ℝ) ∈ Ioo a' b' → ContinuousOn w' (Icc a' b') →
      (∀ r ∈ Icc a' b', w' r ∈ innerDomain (D'.isArc k) ∧ D'.curve k (w' r) = D.curve i r) →
      w' 2⁻¹ = w₀ 2⁻¹ → EqOn u w' (Icc a' b') := by
    intro a' b' w' hin' h1' h3' h4' h5' t ht
    rw [hu]
    simp only [dif_pos (hin' ht)]
    set T : J := ⟨t, hin' ht⟩
    have hs1 : Icc (max (a T) a') (min (b T) b') ⊆ Icc (a T) (b T) :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hs2 : Icc (max (a T) a') (min (b T) b') ⊆ Icc a' b' :=
      Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    have hm : (2⁻¹ : ℝ) ∈ Ioo (max (a T) a') (min (b T) b') :=
      ⟨max_lt (h1 T).1 h1'.1, lt_min (h1 T).2 h1'.2⟩
    exact lift_eq_of_eq (hm.1.trans hm.2) (hs2.trans hin') ((h3 T).mono hs1) (h3'.mono hs2)
      (fun r hr => h4 T r (hs1 hr)) (fun r hr => h4' r (hs2 hr)) (Ioo_subset_Icc_self hm)
      ((h5 T).trans h5'.symm) ⟨max_le (h2 T).1.le ht.1, le_min (h2 T).2.le ht.2⟩
  have hloc : ∀ t (ht : t ∈ J), EqOn u (w ⟨t, ht⟩) (Icc (a ⟨t, ht⟩) (b ⟨t, ht⟩)) := fun t ht =>
    hE (hin _) (h1 _) (h3 _) (h4 _) (h5 _)
  refine ⟨k, u, fun t ht => ?_, fun r hr s hs e => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have hn : Icc (a ⟨t, ht⟩) (b ⟨t, ht⟩) ∈ 𝓝 t := Icc_mem_nhds (h2 ⟨t, ht⟩).1 (h2 ⟨t, ht⟩).2
    exact (((h3 ⟨t, ht⟩).congr (hloc t ht)).continuousAt hn).continuousWithinAt
  · obtain ⟨a', b', hin', h1', h2', h3'⟩ := exists_Icc_subset_innerDomain (D.isArc i) ht₀ hr hs
    obtain ⟨w', hw', hinj, hl', h5'⟩ := H hin' h1'
    have hEw := hE hin' h1' hw' hl' h5'
    refine hinj (Ioo_subset_Icc_self h2') (Ioo_subset_Icc_self h3') ?_
    rw [← hEw (Ioo_subset_Icc_self h2'), ← hEw (Ioo_subset_Icc_self h3'), e]
  · rw [hloc t ht (Ioo_subset_Icc_self (h2 ⟨t, ht⟩))]
    exact h4 ⟨t, ht⟩ t (Ioo_subset_Icc_self (h2 ⟨t, ht⟩))
  · rw [hloc t ht (Ioo_subset_Icc_self (h2 ⟨t, ht⟩))]
    exact exists_smul_velocity_lift ((h2 ⟨t, ht⟩).1.trans (h2 ⟨t, ht⟩).2) (hin _) (h3 _) (h4 _)
      (Ioo_subset_Icc_self (h2 ⟨t, ht⟩))

/-- A continuous change of parameter between curves of two diagrams is smooth and regular. -/
theorem contDiffOn_lift {i : Fin D.numCurves} {k : Fin D'.numCurves} {u : ℝ → ℝ} {a b p q : ℝ}
    (hab : a < b) (hin : Icc a b ⊆ paramDomain (D.isArc i)) (hu : ContinuousOn u (Icc a b))
    (hpq : p < q) (hin' : Icc p q ⊆ paramDomain (D'.isArc k)) (hm : MapsTo u (Icc a b) (Icc p q))
    (he : ∀ t ∈ Icc a b, D'.curve k (u t) = D.curve i t) :
    ContDiffOn ℝ ∞ u (Icc a b) ∧ ∀ t ∈ Ioo a b, deriv u t ≠ 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hqp : 0 < q - p := sub_pos.2 hpq
  obtain ⟨hreg, -⟩ := D.isRegularPath_affine (i := i) hab hin
  obtain ⟨hreg', -⟩ := D'.isRegularPath_affine (i := k) hpq hin'
  set f : ℝ → ℝ := fun x => a + (b - a) * x with hf
  set g : ℝ → ℝ := fun r => (r - a) / (b - a) with hg
  have hfm : MapsTo f (Icc 0 1) (Icc a b) := fun x hx =>
    ⟨by simp only [hf]; nlinarith [hx.1], by simp only [hf]; nlinarith [hx.2]⟩
  have hgm : MapsTo g (Icc a b) (Icc 0 1) := fun r hr =>
    ⟨div_nonneg (by linarith [hr.1]) hba.le, (div_le_one hba).2 (by linarith [hr.2])⟩
  have hfg : ∀ r, f (g r) = r := fun r => by simp only [hf, hg]; field_simp; ring
  set w : ℝ → ℝ := fun x => (u (f x) - p) / (q - p) with hw
  have hpw : ∀ x, p + (q - p) * w x = u (f x) := fun x => by simp only [hw]; field_simp; ring
  obtain ⟨hsm, hd⟩ := hreg.contDiffOn_reparam hreg' (u := w)
    (((hu.comp (by fun_prop) hfm).sub continuousOn_const).div_const _)
    (fun x hx => ⟨div_nonneg (by linarith [(hm (hfm hx)).1]) hqp.le,
      by simp only [hw]; rw [div_le_one hqp]; linarith [(hm (hfm hx)).2]⟩)
    fun x hx => by simp only [hpw]; exact he _ (hfm hx)
  have hue : u = fun r => p + (q - p) * w (g r) := funext fun r => by rw [hpw, hfg]
  have hgs : ContDiff ℝ ∞ g := (contDiff_id.sub contDiff_const).div_const _
  refine ⟨?_, fun t ht => ?_⟩
  · rw [hue]
    exact contDiffOn_const.add (contDiffOn_const.mul (hsm.comp hgs.contDiffOn hgm))
  · have hgt : g t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [ht.1]) hba, by simp only [hg]; rw [div_lt_one hba]; linarith [ht.2]⟩
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 (g t) := Icc_mem_nhds hgt.1 hgt.2
    have hdw := hd _ (Ioo_subset_Icc_self hgt)
    rw [derivWithin_of_mem_nhds hn] at hdw
    have hwd : HasDerivAt w (deriv w (g t)) (g t) :=
      ((hsm.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    have hgd : HasDerivAt g (1 / (b - a)) t := ((hasDerivAt_id t).sub_const a).div_const _
    have hdu : deriv (fun r => p + (q - p) * w (g r)) t =
        (q - p) * (deriv w (g t) * (1 / (b - a))) :=
      (((hwd.comp t hgd).const_mul (q - p)).const_add p).deriv
    rw [hue, hdu]
    exact mul_ne_zero hqp.ne' (mul_ne_zero hdw (one_div_pos.2 hba).ne')

/-- **A loop among the points of another diagram is one of its loops** after a smooth change of
parameter of degree `±1`. -/
theorem exists_reparam_loop (h : D.image ⊆ D'.image) {i : Fin D.numCurves}
    (hi : D.isArc i = false) :
    ∃ k, ∃ u : ℝ → ℝ, ∃ d : ℝ, D'.isArc k = false ∧ ContDiff ℝ ∞ u ∧
      (∀ t, D'.curve k (u t) = D.curve i t) ∧
      ((d = 1 ∧ ∀ t, 0 < deriv u t) ∨ (d = -1 ∧ ∀ t, deriv u t < 0)) ∧
      ∀ t, u (t + 1) = u t + d := by
  obtain ⟨k, u, hu, hinj, hl⟩ := exists_lift_innerDomain h i
  have hJ : innerDomain (D.isArc i) = univ := by rw [hi]; rfl
  rw [hJ] at hu hinj hl
  replace hu : Continuous u := continuousOn_univ.1 hu
  replace hinj : Function.Injective u := injOn_univ.1 hinj
  replace hl := fun t => hl t trivial
  have hv1 : ∀ t, curveVelocityWithin S (D.isArc i) (D.curve i) (t + 1) =
      curveVelocityWithin S (D.isArc i) (D.curve i) t := fun t => by
    rw [hi]
    have h := D.curveVelocityWithin_add_int hi t 1
    rwa [Int.cast_one] at h
  -- the change over a period
  have hz : ∀ t, ∃ z : ℤ, (D'.isArc k = true → z = 0) ∧ u (t + 1) = u t + z := fun t => by
    obtain ⟨⟨h1, h2⟩, ρ, hρ, h3⟩ := hl t
    obtain ⟨⟨h1', h2'⟩, ρ', hρ', h3'⟩ := hl (t + 1)
    obtain ⟨-, z, hz, hzu⟩ := D'.samePlace_of_velocity h1 h1' (h2.trans
      ((D.isTransverse.periodic hi t).symm.trans h2'.symm)) (r := ρ⁻¹ * ρ') (by
        rw [mul_smul, ← h3', hv1, h3, smul_smul, inv_mul_cancel₀ hρ, one_smul])
    exact ⟨z, hz, hzu⟩
  choose z hzA hz using hz
  have hk : D'.isArc k = false := by
    by_contra hk
    have h := hz 0
    rw [hzA 0 (by simpa using hk), Int.cast_zero, add_zero] at h
    simpa using hinj h
  have hzc : ∀ t, u (t + 1) = u t + z 0 := fun t => by
    have hc : Continuous z := Int.isClosedEmbedding_coe_real.continuous_iff.2 <| by
      rw [show ((↑) : ℤ → ℝ) ∘ z = fun t => u (t + 1) - u t from funext fun t => by simp [hz]]
      fun_prop
    rw [hz t, PreconnectedSpace.constant (α := ℝ) inferInstance hc]
  have hn : ∀ n : ℤ, u n = u 0 + n * z 0 := fun n => by
    have hp : Function.Periodic (fun t => u t - t * z 0) 1 := fun t => by
      simp only [hzc]; ring
    have := hp.int_mul n 0
    simp only [zero_add, mul_one, zero_mul, sub_zero] at this
    linarith
  -- the change over a period is that of a bijection
  have hone : z 0 = 1 ∨ z 0 = -1 := by
    obtain ⟨c, hc⟩ : u 0 + 1 ∈ range u := by
      have h0 : z 0 ≠ 0 := fun h0 => by
        have h := hz 0
        rw [h0, Int.cast_zero, add_zero] at h
        simpa using hinj h
      rcases lt_or_gt_of_ne h0 with h | h
      · refine intermediate_value_univ 0 ((-1 : ℤ) : ℝ) hu ⟨by linarith, ?_⟩
        have : ((z 0 : ℤ) : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
        rw [hn]; push_cast at this ⊢; linarith
      · refine intermediate_value_univ 0 ((1 : ℤ) : ℝ) hu ⟨by linarith, ?_⟩
        have : ((1 : ℤ) : ℝ) ≤ ((z 0 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
        rw [hn]; push_cast at this ⊢; linarith
    obtain ⟨⟨h1, h2⟩, ρ, hρ, h3⟩ := hl 0
    obtain ⟨⟨h1', h2'⟩, ρ', hρ', h3'⟩ := hl c
    have hper : D'.curve k (u c) = D'.curve k (u 0) := by
      rw [hc]; exact D'.isTransverse.periodic hk _
    have hvel : curveVelocityWithin S (D'.isArc k) (D'.curve k) (u c) =
        curveVelocityWithin S (D'.isArc k) (D'.curve k) (u 0) := by
      have h := D'.curveVelocityWithin_add_int hk (u 0) 1
      rw [Int.cast_one, ← hc] at h
      rwa [hk]
    obtain ⟨-, n, -, hcn⟩ := D.samePlace_of_velocity (i := i) (j := i) (p := 0) (q := c)
      (hJ ▸ trivial) (hJ ▸ trivial) (by rw [← h2, ← h2', hper]) (r := ρ * ρ'⁻¹) (by
        rw [h3, h3', hvel, smul_smul, mul_assoc, inv_mul_cancel₀ hρ', mul_one])
    rw [zero_add] at hcn
    rw [hcn, hn] at hc
    have : (n * z 0 : ℤ) = 1 := by
      have h : (n : ℝ) * z 0 = 1 := by linarith
      exact_mod_cast h
    exact Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm n (z 0) ▸ this)
  -- smoothness
  have hloc : ∀ t, ContDiffAt ℝ ∞ u t ∧ deriv u t ≠ 0 := fun t => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).exists_bound_of_continuousOn
      hu.continuousOn
    obtain ⟨h1, h2⟩ := contDiffOn_lift (D := D) (D' := D') (i := i) (k := k) (u := u)
      (a := t - 1) (b := t + 1) (p := -|C| - 1) (q := |C| + 1) (by linarith)
      (by rw [hi]; exact subset_univ _) hu.continuousOn (by linarith [abs_nonneg C])
      (by rw [hk]; exact subset_univ _) (fun r hr => by
        have h := abs_le.1 ((hC r hr).trans (le_abs_self C))
        exact ⟨by linarith [h.1], by linarith [h.2]⟩) fun r _ => (hl r).1.2
    exact ⟨h1.contDiffAt (Icc_mem_nhds (by linarith) (by linarith)),
      h2 t ⟨by linarith, by linarith⟩⟩
  refine ⟨k, u, z 0, hk, contDiff_iff_contDiffAt.2 fun t => (hloc t).1, fun t => (hl t).1.2, ?_,
    hzc⟩
  rcases hu.strictMono_of_inj hinj with hm | hm
  · refine .inl ⟨?_, fun t => lt_of_le_of_ne hm.monotone.deriv_nonneg (hloc t).2.symm⟩
    rcases hone with h | h
    · simp [h]
    · have := hm (zero_lt_one (α := ℝ))
      rw [← zero_add (1 : ℝ), hzc, h] at this
      push_cast at this; linarith
  · refine .inr ⟨?_, fun t => lt_of_le_of_ne hm.antitone.deriv_nonpos (hloc t).2⟩
    rcases hone with h | h
    · have := hm (zero_lt_one (α := ℝ))
      rw [← zero_add (1 : ℝ), hzc, h] at this
      push_cast at this; linarith
    · simp [h]

/-- **An arc among the points of another diagram is one of its arcs** after a smooth change of
parameter of the unit interval. -/
theorem exists_reparam_arc (h : D.image ⊆ D'.image) {i : Fin D.numCurves}
    (hi : D.isArc i = true) :
    ∃ k, ∃ u : ℝ → ℝ, D'.isArc k = true ∧ ContDiffOn ℝ ∞ u (Icc 0 1) ∧
      MapsTo u (Icc 0 1) (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, D'.curve k (u t) = D.curve i t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t ≠ 0 := by
  obtain ⟨k, u, hu, hinj, hl⟩ := exists_lift_innerDomain h i
  have hJ : innerDomain (D.isArc i) = Ioo 0 1 := by rw [hi]; rfl
  have hP : paramDomain (D.isArc i) = Icc 0 1 := by rw [hi]; rfl
  rw [hJ] at hu hinj hl
  have hc : ContinuousOn (D.curve i) (Icc 0 1) := hP ▸ D.isTransverse.continuousOn i
  have hend : ∀ b, D.curve i (endParam b) ∈ S.marked := D.isTransverse.end_mem_marked hi
  have hsub : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := (closure_Ioo (zero_ne_one (α := ℝ))).ge
  -- a loop is closed and misses the marked points
  have hk : D'.isArc k = true := by
    by_contra hk
    rw [Bool.not_eq_true] at hk
    have hcl : IsClosed (D'.component k) := (D'.isCompact_component k).isClosed
    have hmaps : MapsTo (D.curve i) (Ioo 0 1) (D'.component k) := fun t ht =>
      ⟨u t, innerDomain_subset _ (hl t ht).1.1, (hl t ht).1.2⟩
    have h0 := hmaps.closure_of_continuousOn (hc.mono (closure_Ioo (zero_ne_one (α := ℝ))).le)
      (hsub (left_mem_Icc.2 zero_le_one))
    rw [hcl.closure_eq] at h0
    obtain ⟨s, -, hs⟩ := h0
    refine D'.isTransverse.notMem_marked (i := k) (t := s) (by rw [hk]; trivial) ?_
    rw [hs]
    exact hend false
  have hP' : paramDomain (D'.isArc k) = Icc 0 1 := by rw [hk]; rfl
  have hJ' : innerDomain (D'.isArc k) = Ioo 0 1 := by rw [hk]; rfl
  have hum : MapsTo u (Ioo 0 1) (Ioo 0 1) := fun t ht => hJ' ▸ (hl t ht).1.1
  -- the change of parameter extends to the ends
  obtain ⟨l, l', hl0, hl1⟩ : ∃ l l', Tendsto u (𝓝[>] 0) (𝓝 l) ∧ Tendsto u (𝓝[<] 1) (𝓝 l') := by
    have hne : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.2 zero_lt_one
    have hb : BddBelow (u '' Ioo 0 1) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hum ht).1.le⟩
    have ha : BddAbove (u '' Ioo 0 1) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hum ht).2.le⟩
    rcases hu.strictMonoOn_of_injOn_Ioo zero_lt_one hinj with h | h
    · exact ⟨_, _, h.monotoneOn.tendsto_nhdsWithin_Ioo_right hne hb,
        h.monotoneOn.tendsto_nhdsWithin_Ioo_left hne ha⟩
    · exact ⟨_, _, h.antitoneOn.tendsto_nhdsWithin_Ioo_right hne ha,
        h.antitoneOn.tendsto_nhdsWithin_Ioo_left hne hb⟩
  set v := extendFrom (Ioo 0 1) u with hv
  have hvc : ContinuousOn v (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hu hl0 hl1
  have hvu : EqOn v u (Ioo 0 1) := fun t ht =>
    extendFrom_eq (subset_closure ht) (hu t ht)
  have hvm : MapsTo v (Icc 0 1) (Icc 0 1) := fun t ht => by
    have h : MapsTo v (Ioo 0 1) (Icc 0 1) := fun t ht => hvu ht ▸ Ioo_subset_Icc_self (hum ht)
    have h' := h.closure_of_continuousOn (hvc.mono (closure_Ioo (zero_ne_one (α := ℝ))).le)
      (hsub ht)
    rwa [isClosed_Icc.closure_eq] at h'
  have hve : ∀ t ∈ Icc (0 : ℝ) 1, D'.curve k (v t) = D.curve i t := fun t ht => by
    have heq : EqOn (fun t => D'.curve k (v t)) (D.curve i) (Ioo 0 1) := fun t ht => by
      simp only [hvu ht, (hl t ht).1.2]
    exact heq.of_subset_closure ((hP' ▸ D'.isTransverse.continuousOn k).comp hvc hvm) hc
      Ioo_subset_Icc_self hsub ht
  obtain ⟨hs, hd⟩ := (D.isRegularPath i).contDiffOn_reparam (D'.isRegularPath k) hvc hvm hve
  exact ⟨k, v, hk, hs, hvm, hve, hd⟩

/-- A curve among the points of another diagram is one of its curves after a change of parameter. -/
theorem exists_paramChange (h : D.image ⊆ D'.image) (i : Fin D.numCurves) :
    ∃ k r w, D'.isArc k = D.isArc i ∧ IsParamChange (D.isArc i) r w ∧
      ∀ t ∈ paramDomain (D.isArc i), D'.curve k (w t) = D.curve i t := by
  cases hi : D.isArc i
  · obtain ⟨k, w, d, hk, hw, he, hd, hper⟩ := exists_reparam_loop h hi
    refine ⟨k, decide (d = -1), w, hk, ⟨hw.contDiffOn, fun t _ => ?_, by simp, fun _ t => ?_⟩,
      fun t _ => he t⟩
    · rw [show paramDomain false = univ from rfl, derivWithin_univ]
      rcases hd with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
      · rw [decide_eq_false (by norm_num)]; simpa [turnSign] using hd t
      · simpa [turnSign] using hd t
    · rw [hper]
      rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [decide_eq_false (by norm_num)]; simp [turnSign]
      · simp [turnSign]
  · obtain ⟨k, w, hk, hw, hm, he, hd⟩ := exists_reparam_arc h hi
    have h01 : ∀ b, ∃ b', w (endParam b) = endParam b' := fun b => by
      have hb : w (endParam b) ∈ paramDomain (D'.isArc k) := by
        rw [hk]; exact hm (endParam_mem_paramDomain b)
      have hM : D'.curve k (w (endParam b)) ∈ S.marked := by
        rw [he _ (endParam_mem_paramDomain b)]
        exact D.isTransverse.end_mem_marked hi b
      exact ((D'.isTransverse.mem_marked_iff hb).1 hM).2
    have hI := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
    have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt w (derivWithin w (Icc 0 1) t) (Icc 0 1) t := fun t ht =>
      (hw.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hdi : ∀ t ∈ interior (Icc (0 : ℝ) 1), HasDerivWithinAt w (derivWithin w (Icc 0 1) t)
        (interior (Icc 0 1)) t := fun t ht => (hder t (interior_subset ht)).mono interior_subset
    have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    obtain ⟨b₀, h₀⟩ := h01 false
    obtain ⟨b₁, h₁⟩ := h01 true
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc 0 1) hder (m := 0) hd
      with hs | hs
    · have hlt := (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1) hw.continuousOn hdi
        fun t ht => hs t (interior_subset ht)) l0 l1 zero_lt_one
      refine ⟨k, true, w, hk, ⟨hw, fun t ht => ?_, fun _ b => ?_, by simp⟩, he⟩
      · rw [show paramDomain true = Icc 0 1 from rfl]
        simpa [turnSign] using hs t ht
      · simp only [endParam, cond_false, cond_true] at h₀ h₁
        rw [h₀, h₁] at hlt
        cases b₀ <;> cases b₁ <;> simp at hlt
        · norm_num at hlt
        · cases b <;> simp [endParam, h₀, h₁]
    · have hlt := (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hw.continuousOn hdi
        fun t ht => hs t (interior_subset ht)) l0 l1 zero_lt_one
      refine ⟨k, false, w, hk, ⟨hw, fun t ht => ?_, fun _ b => ?_, by simp⟩, he⟩
      · rw [show paramDomain true = Icc 0 1 from rfl]
        simpa [turnSign] using hs t ht
      · simp only [endParam, cond_false, cond_true] at h₀ h₁
        rw [h₀, h₁] at hlt
        cases b₀ <;> cases b₁ <;> simp at hlt
        · cases b <;> simp [endParam, h₀, h₁]
        · norm_num at hlt

/-- Changes of parameter there and back lead from a curve of a diagram to itself. -/
theorem eq_of_paramChange {i l : Fin D.numCurves} {k : Fin D'.numCurves} {r r' : Bool}
    {w w' : ℝ → ℝ} (hk : D'.isArc k = D.isArc i) (hw : IsParamChange (D.isArc i) r w)
    (he : ∀ t ∈ paramDomain (D.isArc i), D'.curve k (w t) = D.curve i t)
    (hl : D.isArc l = D'.isArc k) (hw' : IsParamChange (D'.isArc k) r' w')
    (he' : ∀ t ∈ paramDomain (D'.isArc k), D.curve l (w' t) = D'.curve k t) : l = i := by
  have ht : (2⁻¹ : ℝ) ∈ innerDomain (D.isArc i) := by
    cases D.isArc i
    exacts [trivial, ⟨by norm_num, by norm_num⟩]
  have ht₁ : w 2⁻¹ ∈ innerDomain (D'.isArc k) := hk ▸ hw.mapsTo_innerDomain ht
  have ht₂ : w' (w 2⁻¹) ∈ innerDomain (D.isArc l) := hl ▸ hw'.mapsTo_innerDomain ht₁
  have hv := hw.curveVelocityWithin_eq (hk ▸ D'.isTransverse.contMDiffOn k) he
    (innerDomain_subset _ ht)
  have hv' := hw'.curveVelocityWithin_eq (hl ▸ D.isTransverse.contMDiffOn l) he'
    (innerDomain_subset _ ht₁)
  rw [← hk, hv', smul_smul, hk] at hv
  exact (D.samePlace_of_velocity ht ht₂ (by
    rw [he' _ (innerDomain_subset _ ht₁), he _ (innerDomain_subset _ ht)])
    (by rw [hl.trans hk]; exact hv)).1.symm

/-- **Diagrams with the same points** have the same curves, up to the numbering and changes of
parameter. -/
theorem exists_paramChange_of_image_eq (h : D.image = D'.image) :
    ∃ (e : Fin D.numCurves ≃ Fin D'.numCurves) (r : Fin D.numCurves → Bool)
      (w : Fin D.numCurves → ℝ → ℝ), ∀ i, D'.isArc (e i) = D.isArc i ∧
        IsParamChange (D.isArc i) (r i) (w i) ∧
        ∀ t ∈ paramDomain (D.isArc i), D'.curve (e i) (w i t) = D.curve i t := by
  choose k r w hk hw he using exists_paramChange h.le
  choose k' r' w' hk' hw' he' using exists_paramChange h.ge
  exact ⟨⟨k, k', fun i => eq_of_paramChange (hk i) (hw i) (he i) (hk' _) (hw' _) (he' _),
    fun j => eq_of_paramChange (hk' j) (hw' j) (he' j) (hk _) (hw _) (he _)⟩, r, w,
    fun i => ⟨hk i, hw i, he i⟩⟩

end Published2.Links.MarkedSurface
