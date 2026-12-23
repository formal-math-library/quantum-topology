/-
The circles through the vertices of two saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Loops.Renaming

/-!
# The circles through the vertices

Where two branches at a saddle lie on one circle, the switched branches lie on two; two circles of
a section cannot both join the saddles, as the gaps between the branches have opposite signs and
lie on one side of either circle.  So a branch alone on its circle at one saddle gives one at the
other saddle.

## Main definitions

* `HandleCalculus.Gamma4.SaddlePair.IsAlone`: the left branch at the first saddle is alone on
  its circle among the four branches of the top section.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.vertex_notMem_circleAt_mid`: switching.
* `HandleCalculus.Gamma4.SaddlePair.false_of_pairs`
* `HandleCalculus.Gamma4.SaddlePair.exists_isAlone_other`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

/-- The weights over the slab. -/
def topWeight : Fin 2 → ℝ := ![1 / 100, -(1 / 100)]

/-- The weights at the middle level. -/
def midWeight : Fin 2 → ℝ := ![-(1 / 100), -(1 / 100)]

/-- The weights under the slab. -/
def bottomWeight : Fin 2 → ℝ := ![-(1 / 100), 1 / 100]

namespace SaddlePair

variable (X : SaddlePair)

theorem isWeight_topWeight : IsWeight topWeight :=
  Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩

theorem isWeight_midWeight : IsWeight midWeight :=
  Fin.forall_fin_two.2 ⟨Or.inr rfl, Or.inr rfl⟩

theorem sq_one_topWeight : (1 : ℂ) ^ 2 = ((100 * topWeight 0 : ℝ) : ℂ) := by
  norm_num [topWeight]

theorem sq_neg_one_topWeight : (-1 : ℂ) ^ 2 = ((100 * topWeight 0 : ℝ) : ℂ) := by
  norm_num [topWeight]

theorem sq_I_topWeight : Complex.I ^ 2 = ((100 * topWeight 1 : ℝ) : ℂ) := by
  norm_num [topWeight]

theorem sq_I_midWeight (i : Fin 2) : Complex.I ^ 2 = ((100 * midWeight i : ℝ) : ℂ) := by
  fin_cases i <;> norm_num [midWeight]

/-- The real and imaginary axes in the chart of the first saddle, near it. -/
theorem sectionFun_axis (c : Fin 2 → ℝ) (i : Fin 2) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    X.sectionFun (c 0) (c 1) (X.chart i (x : ℂ)) = X.factor i * (c i - x ^ 2) ∧
      X.sectionFun (c 0) (c 1) (X.chart i (Complex.I * (x : ℂ))) = X.factor i * (c i + x ^ 2) := by
  rw [X.sectionFun_bumped c i (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith),
    X.sectionFun_bumped c i (by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith),
    bumpedForm_ofReal _ hx, bumpedForm_I_mul_ofReal _ hx]
  exact ⟨rfl, rfl⟩

/-- **Switching.** If both branches at the first saddle lie on one circle of the top section, the
two branches of the middle section lie on two circles. -/
theorem vertex_notMem_circleAt_mid
    (h : X.vertex 0 1 ∈ X.circleAt topWeight (X.vertex 0 (-1))) :
    X.vertex 0 (-Complex.I) ∉ X.circleAt midWeight (X.vertex 0 Complex.I) := by
  intro h'
  have hp0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight)
    ((norm_neg _).trans norm_one) sq_neg_one_topWeight
  have hm0 := X.vertex_mem_sectionZeros (i := 0) Complex.norm_I (sq_I_midWeight 0)
  obtain ⟨ψ, hψ, -⟩ := X.exists_circleAt isWeight_topWeight hp0
  obtain ⟨χ, hχ, -⟩ := X.exists_circleAt isWeight_midWeight hm0
  set Gp := X.sectionFun (topWeight 0) (topWeight 1) with hGp
  set Gm := X.sectionFun (midWeight 0) (midWeight 1) with hGm
  set F : ℂ ≃ₘ[ℝ] ℂ := X.chart 0
  have hle : ∀ v, Gm v ≤ Gp v := fun v => by
    simp only [Gp, Gm, sectionFun, topWeight, midWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [(saddleBump_mem_Icc ((X.chart 0).symm v)).1, (X.factor_pos 0).le,
      mul_nonneg (X.factor_pos 0).le (saddleBump_mem_Icc ((X.chart 0).symm v)).1]
  have hf := X.factor_pos 0
  have axis : ∀ x : ℝ, |x| ≤ 1 / 5 →
      Gp (F x) = X.factor 0 * (1 / 100 - x ^ 2) ∧
      Gm (F x) = X.factor 0 * (-(1 / 100) - x ^ 2) ∧
      Gp (F (Complex.I * x)) = X.factor 0 * (1 / 100 + x ^ 2) ∧
      Gm (F (Complex.I * x)) = X.factor 0 * (-(1 / 100) + x ^ 2) := fun x hx =>
    ⟨(X.sectionFun_axis topWeight 0 (by linarith)).1,
      (X.sectionFun_axis midWeight 0 (by linarith)).1,
      (X.sectionFun_axis topWeight 0 (by linarith)).2,
      (X.sectionFun_axis midWeight 0 (by linarith)).2⟩
  set g : ℝ → ℝ → ℂ := fun σ t => F ((σ * (1 / 10 + t / 10) : ℝ) : ℂ) with hg
  set g' : ℝ → ℝ → ℂ := fun σ t => F (Complex.I * ((σ * (1 / 10 + t / 10) : ℝ) : ℂ)) with hg'
  have hgc : ∀ σ, Continuous (g σ) ∧ Continuous (g' σ) := fun σ =>
    ⟨F.continuous.comp (by fun_prop), F.continuous.comp (by fun_prop)⟩
  have hbd : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ t ∈ Ioc (0 : ℝ) 1,
      |σ * (1 / 10 + t / 10)| ≤ 1 / 5 ∧ 1 / 100 < (σ * (1 / 10 + t / 10)) ^ 2 := fun σ hσ t ht => by
    rw [abs_mul, mul_pow, abs_of_pos (a := 1 / 10 + t / 10) (by linarith [ht.1])]
    rcases hσ with rfl | rfl <;> norm_num <;> constructor <;> nlinarith [ht.1, ht.2]
  have hg0 : g (-1) 0 = X.vertex 0 (-1) ∧ g 1 0 = X.vertex 0 1 ∧
      g' (-1) 0 = X.vertex 0 (-Complex.I) ∧ g' 1 0 = X.vertex 0 Complex.I := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [g, g', F, vertex] <;> push_cast <;> congr 1 <;> ring
  obtain ⟨Y, hYc, hY, hYneg, ⟨t₁, ht₁, hY₁⟩, t₂, ht₂, hY₂⟩ :=
    exists_parallel (G := fun v => -Gp v) (ψ := ψ) (X.contDiff_sectionFun _ _).neg
      (fun w hw => neg_eq_zero.2
        (connectedComponentIn_subset (X.sectionZeros topWeight) _ (hψ.subset ⟨w, hw, rfl⟩)))
      (fun w hw => by
        rw [fderiv_fun_neg, neg_ne_zero]
        exact X.fderiv_sectionFun_ne_zero isWeight_topWeight.abs_le
          (fun i _ => isWeight_topWeight.ne_zero i)
          (connectedComponentIn_subset _ _ (hψ.subset ⟨w, hw, rfl⟩)))
      (hgc (-1)).1 (hgc 1).1
      (by rw [hg0.1, hψ]; exact mem_connectedComponentIn hp0) (by rw [hg0.2.1, hψ]; exact h)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := hbd (-1) (Or.inr rfl) t ht
        rw [neg_pos, (axis _ h1).1]; nlinarith)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := hbd 1 (Or.inl rfl) t ht
        rw [neg_pos, (axis _ h1).1]; nlinarith)
  have hpos : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ t ∈ Ioc (0 : ℝ) 1, 0 < Gm (g' σ t) :=
      fun σ hσ t ht => by
    obtain ⟨h1, h2⟩ := hbd σ hσ t ht
    rw [(axis _ h1).2.2.2]; nlinarith
  obtain ⟨Z, -, hZ, hZpos, ⟨t₃, ht₃, hZ₁⟩, t₄, ht₄, hZ₂⟩ :=
    exists_parallel (G := Gm) (ψ := χ) (X.contDiff_sectionFun _ _)
      (fun w hw => connectedComponentIn_subset (X.sectionZeros midWeight) _
        (hχ.subset ⟨w, hw, rfl⟩))
      (fun w hw => X.fderiv_sectionFun_ne_zero isWeight_midWeight.abs_le
        (fun i _ => isWeight_midWeight.ne_zero i)
        (connectedComponentIn_subset _ _ (hχ.subset ⟨w, hw, rfl⟩)))
      (hgc 1).2 (hgc (-1)).2
      (by rw [hg0.2.2.2, hχ]; exact mem_connectedComponentIn hm0) (by rw [hg0.2.2.1, hχ]; exact h')
      (hpos 1 (Or.inl rfl)) (hpos (-1) (Or.inr rfl))
  set W := Z ∪ g' 1 '' Ioc 0 1 ∪ g' (-1) '' Ioc 0 1
  have hWpos : ∀ v ∈ W, 0 < Gm v := by
    rintro v ((hv | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    exacts [hZpos v hv, hpos 1 (Or.inl rfl) t ht, hpos (-1) (Or.inr rfl) t ht]
  have hWc : IsPreconnected W :=
    (hZ.union (g' 1 t₃) hZ₁ (mem_image_of_mem (g' 1) ht₃)
      (isPreconnected_Ioc.image _ (hgc 1).2.continuousOn)).union (g' (-1) t₄)
      (Or.inl hZ₂) (mem_image_of_mem (g' (-1)) ht₄)
      (isPreconnected_Ioc.image _ (hgc (-1)).2.continuousOn)
  set K := F.symm '' Y ∪ ((↑) : ℝ → ℂ) '' Icc (-(1 / 5)) (1 / 5) with hK
  have hmemY : ∀ {w : ℂ}, w ∈ F.symm '' Y → 0 < -Gp (F w) := fun {w} ⟨v, hv, e⟩ => by
    rw [← e, F.apply_symm_apply]; exact hYneg v hv
  refine false_of_crossing (a := 1 / 5) (by norm_num) (K := K) (Y := F.symm '' W)
    ((hYc.image F.symm.continuous).union (isCompact_Icc.image Complex.continuous_ofReal)) ?_
    (fun x hx => Or.inr ⟨x, hx, rfl⟩) ?_ (hWc.image _ F.symm.continuous.continuousOn) ?_ ?_ ?_
  · have e : K \ {0} = F.symm '' Y ∪ ((↑) : ℝ → ℂ) '' Ico (-(1 / 5)) 0 ∪
        ((↑) : ℝ → ℂ) '' Ioc 0 (1 / 5) := by
      ext w
      constructor
      · rintro ⟨hw | ⟨x, hx, rfl⟩, hw0⟩
        · exact Or.inl (Or.inl hw)
        · rcases lt_trichotomy x 0 with h1 | h1 | h1
          · exact Or.inl (Or.inr ⟨x, ⟨hx.1, h1⟩, rfl⟩)
          · exact absurd (by simp [h1]) hw0
          · exact Or.inr ⟨x, ⟨h1, hx.2⟩, rfl⟩
      · rintro ((hw | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
        · refine ⟨Or.inl hw, fun e => ?_⟩
          obtain rfl : w = 0 := e
          have := hmemY hw
          rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, (axis 0 (by norm_num)).1] at this
          nlinarith
        · exact ⟨Or.inr ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩, by simpa using hx.2.ne⟩
        · exact ⟨Or.inr ⟨x, ⟨by linarith [hx.1], hx.2⟩, rfl⟩, by simpa using hx.1.ne'⟩
    rw [e]
    have hsx : ∀ σ t : ℝ, F.symm (g σ t) = ((σ * (1 / 10 + t / 10) : ℝ) : ℂ) := fun σ t =>
      F.symm_apply_apply _
    exact ((hY.image _ F.symm.continuous.continuousOn).union (F.symm (g (-1) t₁))
      (mem_image_of_mem _ hY₁)
      (show F.symm (g (-1) t₁) ∈ ((↑) : ℝ → ℂ) '' Ico (-(1 / 5)) 0 from
        ⟨_, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩, (hsx (-1) t₁).symm⟩)
      (isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn)).union
      (F.symm (g 1 t₂)) (Or.inl (mem_image_of_mem _ hY₂))
      (show F.symm (g 1 t₂) ∈ ((↑) : ℝ → ℂ) '' Ioc 0 (1 / 5) from
        ⟨_, ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩, (hsx 1 t₂).symm⟩)
      (isPreconnected_Ioc.image _ Complex.continuous_ofReal.continuousOn)
  · rintro y hy hy0 (hw | ⟨x, -, e⟩)
    · have := hmemY hw
      rw [(axis y (abs_le.2 hy)).2.2.1] at this
      nlinarith
    · exact hy0 (by simpa using (congrArg Complex.im e).symm)
  · refine disjoint_left.2 ?_
    rintro w ⟨v, hv, rfl⟩ (hw | ⟨x, hx, e⟩)
    · have := hmemY hw
      rw [F.apply_symm_apply] at this
      linarith [hWpos v hv, hle v]
    · have := hWpos v hv
      rw [← F.apply_symm_apply v, ← e, (axis x (abs_le.2 hx)).2.1] at this
      nlinarith
  · refine ⟨g' 1 1, Or.inl (Or.inr ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩), ?_⟩
    simp only [g', Diffeomorph.symm_apply_apply]
    norm_num
  · refine ⟨g' (-1) 1, Or.inr ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩, ?_⟩
    simp only [g', Diffeomorph.symm_apply_apply]
    norm_num

/-- Two circles of the top section do not both join the saddles. -/
theorem false_of_pairs (h₀ : X.vertex 0 1 ∉ X.circleAt topWeight (X.vertex 0 (-1)))
    (h₁ : X.vertex 1 Complex.I ∈ X.circleAt topWeight (X.vertex 0 (-1)))
    (h₂ : X.vertex 1 (-Complex.I) ∈ X.circleAt topWeight (X.vertex 0 1)) : False := by
  have hp0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight)
    ((norm_neg _).trans norm_one) sq_neg_one_topWeight
  have hq0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight) norm_one sq_one_topWeight
  obtain ⟨ψ, hψ, -⟩ := X.exists_circleAt isWeight_topWeight hp0
  set G := X.sectionFun (topWeight 0) (topWeight 1)
  set γ : ℝ → ℂ := fun t => X.chart 0 ((-(1 / 10) + t / 10 : ℝ) : ℂ) with hγ
  set γ' : ℝ → ℂ := fun t => X.chart 1 (Complex.I * ((1 / 10 - t / 10 : ℝ) : ℂ)) with hγ'
  have hγc : Continuous γ := (X.chart 0).continuous.comp (by fun_prop)
  have hγc' : Continuous γ' := (X.chart 1).continuous.comp (by fun_prop)
  have hb : ∀ t ∈ Ico (0 : ℝ) 2, |-(1 / 10) + t / 10| ≤ 1 / 2 ∧ |1 / 10 - t / 10| ≤ 1 / 2 :=
    fun t ht => ⟨abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < G (γ t) := fun t ht => by
    simp only [G, γ, (X.sectionFun_axis topWeight 0 (hb t ⟨ht.1.le, ht.2⟩).1).1]
    exact mul_pos (X.factor_pos 0) (by simp [topWeight]; nlinarith [ht.1, ht.2])
  have hneg : ∀ t ∈ Ioo (0 : ℝ) 2, G (γ' t) < 0 := fun t ht => by
    simp only [G, γ', (X.sectionFun_axis topWeight 1 (hb t ⟨ht.1.le, ht.2⟩).2).2]
    exact mul_neg_of_pos_of_neg (X.factor_pos 1) (by simp [topWeight]; nlinarith [ht.1, ht.2])
  obtain ⟨t, ht, t', ht', hprod⟩ := exists_opposite_sides (G := G) (ψ := ψ)
    (X.contDiff_sectionFun _ _)
    (fun w hw => connectedComponentIn_subset (X.sectionZeros topWeight) _ (hψ.subset ⟨w, hw, rfl⟩))
    (fun w hw => X.fderiv_sectionFun_ne_zero isWeight_topWeight.abs_le
      (fun i _ => isWeight_topWeight.ne_zero i)
      (connectedComponentIn_subset _ _ (hψ.subset ⟨w, hw, rfl⟩)))
    hγc hγc'
    (by rw [show γ 0 = X.vertex 0 (-1) by simp [γ, vertex, neg_div], hψ]
        exact mem_connectedComponentIn hp0)
    (by rw [show γ' 0 = X.vertex 1 Complex.I by simp [γ', vertex, div_eq_mul_inv], hψ]; exact h₁)
    (fun s hs => hpos s ⟨hs.1, by linarith [hs.2]⟩)
    (fun s hs => hneg s ⟨hs.1, by linarith [hs.2]⟩)
  set C' := X.circleAt topWeight (X.vertex 0 1) with hC'
  have e2 : γ 2 = X.vertex 0 1 := by simp only [γ, vertex]; push_cast; congr 1; ring
  have e2' : γ' 2 = X.vertex 1 (-Complex.I) := by simp only [γ', vertex]; push_cast; congr 1; ring
  set W := C' ∪ γ '' Ioc 0 2 ∪ γ' '' Ioc 0 2
  have hW : IsPreconnected W :=
    (isPreconnected_connectedComponentIn.union (X.vertex 0 1) (mem_connectedComponentIn hq0)
      (e2 ▸ mem_image_of_mem γ (right_mem_Ioc.2 two_pos))
      (isPreconnected_Ioc.image _ hγc.continuousOn)).union (X.vertex 1 (-Complex.I))
      (Or.inl h₂) (e2' ▸ mem_image_of_mem γ' (right_mem_Ioc.2 two_pos))
      (isPreconnected_Ioc.image _ hγc'.continuousOn)
  have hC : ∀ v ∈ C', v ∉ X.circleAt topWeight (X.vertex 0 (-1)) := fun v hv hv' => h₀ (by
    rw [← X.circleAt_eq hv', X.circleAt_eq hv]; exact mem_connectedComponentIn hq0)
  have havoid : ∀ v ∈ W, ‖ψ.symm v‖ - 1 ≠ 0 := fun v hv h1 => by
    have hv' : v ∈ X.circleAt topWeight (X.vertex 0 (-1)) := hψ.subset
      ⟨ψ.symm v, mem_sphere_zero_iff_norm.2 (sub_eq_zero.1 h1), ψ.apply_symm_apply v⟩
    have h0 : G v = 0 := connectedComponentIn_subset (X.sectionZeros topWeight) _ hv'
    rcases hv with (hv | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
    · exact hC v hv hv'
    · rcases hs.2.eq_or_lt with rfl | hlt
      · exact hC _ (e2 ▸ mem_connectedComponentIn hq0) hv'
      · exact (hpos s ⟨hs.1, hlt⟩).ne' h0
    · rcases hs.2.eq_or_lt with rfl | hlt
      · exact hC _ (e2' ▸ h₂) hv'
      · exact (hneg s ⟨hs.1, hlt⟩).ne h0
  have hWt : γ t ∈ W := Or.inl (Or.inr ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩)
  have hWt' : γ' t' ∈ W := Or.inr ⟨t', ⟨ht'.1, by linarith [ht'.2]⟩, rfl⟩
  have hcont : ContinuousOn (fun v => ‖ψ.symm v‖ - 1) W := by
    exact ((ψ.symm.continuous.norm).sub continuous_const).continuousOn
  rcases mul_neg_iff.1 hprod with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨v, hv, h0⟩ := hW.intermediate_value hWt' hWt hcont ⟨hb.le, ha.le⟩
    exact havoid v hv h0
  · obtain ⟨v, hv, h0⟩ := hW.intermediate_value hWt hWt' hcont ⟨ha.le, hb.le⟩
    exact havoid v hv h0

/-- The left branch at the first saddle is alone on its circle of the top section among the four
branches. -/
def IsAlone : Prop :=
  X.vertex 0 1 ∉ X.circleAt topWeight (X.vertex 0 (-1)) ∧
    X.vertex 1 Complex.I ∉ X.circleAt topWeight (X.vertex 0 (-1)) ∧
    X.vertex 1 (-Complex.I) ∉ X.circleAt topWeight (X.vertex 0 (-1))

theorem IsAlone.notMem_box {X : SaddlePair} (h : X.IsAlone) :
    ∀ p ∈ X.circleAt topWeight (X.vertex 0 (-1)), p ∉ X.box 1 :=
  X.circleAt_notMem_box Complex.norm_I sq_I_topWeight (isWeight_topWeight 1) h.2.1 h.2.2

theorem circleAt_flipNode (i : Fin 2) (c : Fin 2 → ℝ) (v : ℂ) :
    (X.flipNode i).circleAt c v = X.circleAt c v := by
  simp only [circleAt, sectionZeros_flipNode]

theorem sectionZeros_turnOver_exchange :
    X.exchange.turnOver.sectionZeros topWeight = X.sectionZeros topWeight := by
  rw [sectionZeros_turnOver, sectionZeros_exchange]
  simp [topWeight]

theorem circleAt_turnOver (v : ℂ) :
    X.turnOver.circleAt topWeight v = X.circleAt bottomWeight v := by
  simp [circleAt, sectionZeros_turnOver, topWeight, bottomWeight]

/-- A branch alone on a circle at the middle level is alone under the slab. -/
theorem isAlone_of_mid (h₀ : X.vertex 0 (-Complex.I) ∉ X.circleAt midWeight (X.vertex 0 Complex.I))
    (h₁ : X.vertex 1 Complex.I ∉ X.circleAt midWeight (X.vertex 0 Complex.I))
    (h₂ : X.vertex 1 (-Complex.I) ∉ X.circleAt midWeight (X.vertex 0 Complex.I)) :
    (X.turnOver.flipNode 0).IsAlone := by
  have hm0 := X.vertex_mem_sectionZeros (i := 0) Complex.norm_I (sq_I_midWeight 0)
  have hav := X.circleAt_notMem_box Complex.norm_I (sq_I_midWeight 1) (isWeight_midWeight 1) h₁ h₂
  have hcc := X.circleAt_congr (c' := bottomWeight) (i := 1) isWeight_midWeight
    (fun j hj => by fin_cases j <;> [rfl; exact absurd rfl hj]) hm0 hav
  simp only [IsAlone, circleAt_flipNode, circleAt_turnOver, vertex_flipNode_self,
    X.turnOver.vertex_flipNode_ne (show (1 : Fin 2) ≠ 0 by decide), vertex_turnOver, neg_neg,
    mul_one, mul_neg, Complex.I_mul_I, hcc]
  exact ⟨h₀, fun h => hav _ h (X.vertex_mem_box 1 ((norm_neg _).trans norm_one)),
    fun h => hav _ h (X.vertex_mem_box 1 norm_one)⟩

/-- A branch at the second saddle alone on its circle gives one at the first. -/
theorem exists_isAlone_of_lone
    (h₀ : X.vertex 0 1 ∉ X.circleAt topWeight (X.vertex 1 Complex.I))
    (h₀' : X.vertex 0 (-1) ∉ X.circleAt topWeight (X.vertex 1 Complex.I)) :
    ∃ Y : SaddlePair, X.IsRenaming Y ∧ Y.IsAlone ∧ ∀ j, Y.box j = X.box j := by
  have hp0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight)
    ((norm_neg _).trans norm_one) sq_neg_one_topWeight
  have hq0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight) norm_one sq_one_topWeight
  have hv1 := X.vertex_mem_sectionZeros (i := 1) Complex.norm_I sq_I_topWeight
  have hsym : ∀ p, p ∈ X.sectionZeros topWeight → p ∉ X.circleAt topWeight (X.vertex 1 Complex.I) →
      X.vertex 1 Complex.I ∉ X.circleAt topWeight p := fun p hp h h' => h (X.circleAt_symm hp h')
  have hflip : (X.flipNode 0).vertex 0 (-1) = X.vertex 0 1 ∧
      (X.flipNode 0).vertex 0 1 = X.vertex 0 (-1) := by simp [vertex_flipNode_self]
  by_cases hsame : X.vertex 0 1 ∈ X.circleAt topWeight (X.vertex 0 (-1))
  · have hsw := X.vertex_notMem_circleAt_mid hsame
    have hav := X.circleAt_notMem_box norm_one sq_one_topWeight (isWeight_topWeight 0) h₀ h₀'
    have hcc := X.circleAt_congr (c' := midWeight) (i := 0) isWeight_topWeight
      (fun j hj => by fin_cases j <;> [exact absurd rfl hj; rfl]) hv1 hav
    have hnot : ∀ u : ℂ, ‖u‖ = 1 → u ^ 2 = ((100 * midWeight 0 : ℝ) : ℂ) →
        X.vertex 1 Complex.I ∉ X.circleAt midWeight (X.vertex 0 u) := fun u hu hu2 h =>
      hav _ (hcc ▸ X.circleAt_symm (X.vertex_mem_sectionZeros hu hu2) h) (X.vertex_mem_box 0 hu)
    have hI := sq_I_midWeight 0
    by_cases h2 : X.vertex 1 (-Complex.I) ∈ X.circleAt midWeight (X.vertex 0 Complex.I)
    · refine ⟨(X.flipNode 0).turnOver.flipNode 0, ((X.isRenaming_flipNode 0).trans
        (isRenaming_turnOver _)).trans (isRenaming_flipNode _ _), isAlone_of_mid _ ?_ ?_ ?_,
        fun j => by simp [box_flipNode, box_turnOver]⟩
      all_goals simp only [circleAt_flipNode, vertex_flipNode_self, neg_neg,
        X.vertex_flipNode_ne (show (1 : Fin 2) ≠ 0 by decide)]
      · exact fun h => hsw (X.circleAt_symm (X.vertex_mem_sectionZeros
          ((norm_neg _).trans Complex.norm_I) (by rwa [neg_sq])) h)
      · exact hnot _ ((norm_neg _).trans Complex.norm_I) (by rwa [neg_sq])
      · intro h
        refine hsw ?_
        rw [← X.circleAt_eq h2, X.circleAt_eq h]
        exact mem_connectedComponentIn (X.vertex_mem_sectionZeros
          ((norm_neg _).trans Complex.norm_I) (by rwa [neg_sq]))
    · exact ⟨X.turnOver.flipNode 0, X.isRenaming_turnOver.trans (isRenaming_flipNode _ _),
        X.isAlone_of_mid hsw (hnot _ Complex.norm_I hI) h2,
        fun j => by simp [box_flipNode, box_turnOver]⟩
  · by_cases h2 : X.vertex 1 (-Complex.I) ∈ X.circleAt topWeight (X.vertex 0 (-1))
    · refine ⟨X.flipNode 0, X.isRenaming_flipNode 0, ?_, fun j => X.box_flipNode 0 j⟩
      simp only [IsAlone, circleAt_flipNode, hflip,
        X.vertex_flipNode_ne (show (1 : Fin 2) ≠ 0 by decide)]
      refine ⟨fun h => hsame (X.circleAt_symm hq0 h), hsym _ hq0 h₀, fun h => hsame ?_⟩
      rw [← X.circleAt_eq h2, X.circleAt_eq h]
      exact mem_connectedComponentIn hq0
    · exact ⟨X, IsRenaming.refl X, ⟨hsame, hsym _ hp0 h₀', h2⟩, fun _ => rfl⟩

/-- A branch alone at the first saddle gives one alone at the second. -/
theorem exists_isAlone_other (h : X.IsAlone) :
    ∃ Y : SaddlePair, X.IsRenaming Y ∧ Y.IsAlone ∧ ∀ j, Y.box j = X.box j.rev := by
  set Z := X.exchange.turnOver
  have hz : ∀ v, Z.circleAt topWeight v = X.circleAt topWeight v := fun v => by
    simp only [Z, circleAt, sectionZeros_turnOver_exchange]
  have hv : ∀ (j : Fin 2) (u : ℂ), Z.vertex j u = X.vertex j.rev (Complex.I * u) := fun j u => by
    simp [Z, vertex_turnOver]; rfl
  have e : Z.vertex 1 Complex.I = X.vertex 0 (-1) := by rw [hv, Complex.I_mul_I]; rfl
  obtain ⟨Y, hY, hal, hbox⟩ := Z.exists_isAlone_of_lone
    (by rw [hz, e, hv, mul_one]; exact h.2.1)
    (by rw [hz, e, hv, mul_neg, mul_one]; exact h.2.2)
  refine ⟨Y, (X.isRenaming_exchange.trans (isRenaming_turnOver _)).trans hY, hal, fun j => ?_⟩
  rw [hbox j, box_turnOver]
  rfl

end SaddlePair

end HandleCalculus.Gamma4

end
