import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.MovedWord
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.Proofs.PureNumber
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.TetherIdentity

/-!
# Pure symmetries move the tether by a framing

In a drawn reading a symmetry whose planar reading fixes every side has a framing whose words at
the first sides are those of the moved stems.  A function to the circle turns along the changed
tether as it does on the rims times the exponents of these words, so the class of the change is the
class of the framing, and the windings of the drawn loops make its number that of the framing.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.DrawnReading.pure_eq`: **the
  action of pure symmetries**. -/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace CutDrawing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {z : S} {D : Set S}
  {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (C : CutDrawing z D a σ stem β)

/-- A point drawn from the left side of a circle is in the holed plane. -/
theorem sideDrawn_mem {i : Fin n} {x : S} (hx : x ∈ cutDomain z a ∨ x ∈ range (a i)) :
    C.sideDrawn i x ∈ holedPlane C.centre C.radius := fun q => by
  rcases eq_or_ne q (sideA i) with rfl | hq
  · rcases hx with hx | ⟨t, rfl⟩
    · rw [C.sideDrawn_of_mem hx]
      exact (C.radius_lt_draw hx _).le
    · rw [C.sideDrawn_circle, C.norm_rim]
  · exact (C.radius_lt_sideDrawn hq hx).le

/-- A function turns round the rims as along the circles, the left sides reversed. -/
theorem loopTurns_rim [RiemannSurface S] (ha : ∀ i, Continuous (a i)) {f : S → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (i : Fin n) :
    loopTurns (fun t => f (C.glue (C.centre (sideA i) + C.radius (sideA i) * t))) =
        -loopTurns (fun t => f (a i t)) ∧
      loopTurns (fun t => f (C.glue (C.centre (sideB i) + C.radius (sideB i) * t))) =
        loopTurns (fun t => f (a i t)) := by
  have key : ∀ (p : Fin (n * 2)) (m : ℤ), (∀ t, a i t ∈ C.sideSet p) →
      (∀ t, ‖C.sideMap p (a i t) - C.centre p‖ = C.radius p) →
      loopTurns (fun t => C.sideMap p (a i t) - C.centre p) = m →
      loopTurns (fun t => f (a i t)) =
        loopTurns (fun t => f (C.glue (C.centre p + C.radius p * t))) * m := by
    intro p m hmem hr hm
    have hK : ∀ t, C.sideMap p (a i t) ∈ holedPlane C.centre C.radius := fun t q => by
      rcases eq_or_ne q p with rfl | hq
      exacts [(hr t).ge, (C.radius_lt_of_rim hq (hr t)).le]
    have hc : Continuous fun t => C.sideMap p (a i t) :=
      (C.sideMap_smooth p).continuousOn.comp_continuous (ha i) hmem
    have h := loopTurns_comp_eq_sum C.radius_pos C.separated (h := fun w => f (C.glue w))
      (hf.comp_continuousOn (C.continuousOn_glue ha)) (fun w _ => h0 _) hc hK
    rw [Finset.sum_eq_single p (fun q _ hq => by
        rw [loopTurns_sub_eq_zero hc (fun t => (hr t).le) (by
          linarith [C.separated hq.symm, C.radius_pos q]), mul_zero]) (by simp), hm] at h
    rw [← h]
    exact congrArg loopTurns (funext fun t =>
      (congrArg f (C.glue_sideMap (hmem t) (hr t).ge)).symm)
  have hA := key (sideA i) (-1) (fun t => (C.range_subset i (mem_range_self t)).1)
    (fun t => C.norm_rim i t) (C.turns_sideA i)
  have hB := key (sideB i) 1 (fun t => (C.range_subset i (mem_range_self t)).2)
    (fun t => (C.sideB_rim i _ (C.range_subset i (mem_range_self t)).2).2 (mem_range_self t))
    (C.turns_sideB i)
  constructor <;> linarith

/-- **The increment along a curve in the holed plane**: the change of a logarithm and the turns
round the centres by the turns on the rims. -/
theorem exists_increment_eq_sum {h : ℂ → ℂ}
    (hc : ContinuousOn h (holedPlane C.centre C.radius))
    (h0 : ∀ w ∈ holedPlane C.centre C.radius, h w ≠ 0) :
    ∃ L : ℂ → ℂ, ∀ (γ : ℝ → ℂ) (p q : ℝ), ContinuousOn γ (uIcc p q) →
      MapsTo γ (uIcc p q) (holedPlane C.centre C.radius) →
      increment (fun t => h (γ t)) p q = L (γ q) - L (γ p) +
        ∑ j, (loopTurns (fun t => h (C.centre j + C.radius j * t)) : ℂ) *
          increment (fun t => γ t - C.centre j) p q := by
  obtain ⟨L, hL, hLe⟩ := exists_exp_mul_prod_eq C.radius_pos C.separated hc h0
  refine ⟨L, fun γ p q hγ hK => ?_⟩
  have hne : ∀ j, ∀ t ∈ uIcc p q, γ t - C.centre j ≠ 0 := fun j t ht e => by
    have := hK ht j
    rw [e, norm_zero] at this
    linarith [C.radius_pos j]
  choose E hE hEe using fun j =>
    exists_log (f := fun t => γ t - C.centre j) (hγ.sub continuousOn_const) (hne j)
  set κ := fun j => loopTurns fun t => h (C.centre j + C.radius j * t)
  rw [increment_eq (L := fun t => L (γ t) + ∑ j, (κ j : ℂ) * E j t)
    ((hL.comp_continuousOn hγ).add
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hE j)))
    fun t ht => by
      rw [hLe _ (hK ht), Complex.exp_add, Complex.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [Complex.exp_int_mul, hEe j t ht]]
  simp only [fun j => increment_eq (hE j) (hEe j), mul_sub, Finset.sum_sub_distrib]
  ring

end CutDrawing

namespace GradingModel

namespace DrawnReading

variable {n : ℕ} {M : GradingModel n} {s : Symmetry M}

/-- **The class of a change of tether** whose words have the exponents of the drawn loops. -/
theorem tetherVector_eq (R : M.DrawnReading) (hperm : s.perm = 1)
    (hpos : ∀ k, 0 < deriv (s.lift k) (M.baseAngle k)) {u : Fin n → ℝ}
    (hu : ∀ k, u k ∈ Ioo (0 : ℝ) 1)
    (heq : ∀ k, EqOn (s.map ∘ M.stem k) (M.stem k) (Icc 0 (u k)))
    {U : Fin (n * 2) → FreeGroup (Fin (n * 2))}
    (hU : ∀ k q, (letterExp (U (sideA k)) q : ℝ) * (2 * π) =
      -R.drawing.loopAngle k (s.map ∘ M.stem k) (u k) (s.base k) (R.drawing.centre q)) :
    s.tetherVector = tetherClass U := by
  set C := R.drawing
  have hac := M.continuous_circle
  refine classMap_injective (M := M) (LinearMap.ext fun c => ?_)
  obtain ⟨v, rfl⟩ := cls_surjective c
  rw [Symmetry.classMap_tetherVector]
  set f : M.Surface → ℂ := fun p => (v p : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp v.continuous
  have hf0 : ∀ p, f p ≠ 0 := fun p => coe_circle_ne_zero v p
  set D : Fin n → ℤ := fun i => loopTurns fun t => f (M.circle i t)
  have hclass : ∀ i, circleClass ℚ (M.generatorMap (.inl i)) (cls v) = (D i : ℚ) := fun i => by
    have hloop : Continuous (arc (M.generatorMap (.inl i)) 0 (0 + 2 * π)) :=
      (M.generatorMap (.inl i)).continuous.comp (Circle.exp.continuous.comp (by fun_prop))
    refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [← chainClass_circle _ 0, chainClass_single_mul hloop
        (by rw [arc_zero, arc_one, Circle.exp_add, Circle.exp_two_pi, mul_one]),
      Rat.cast_intCast, loopTurns_mul_two_pi (f := fun t => f (M.circle i t)) (hf.comp (hac i))
        (fun t => hf0 _) 0, zero_add, turns]
    rw [increment_congr (g := fun t => f (M.circle i (Circle.exp (2 * π * t)))) fun t _ => by
        simp [arc, generatorMap, FloerTheory.AbsoluteGrading.circleMap, f, mul_comm],
      increment_comp (f := fun x => f (M.circle i (Circle.exp x))) (p := 0) (q := 2 * π)
        (by fun_prop) (fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht
          exact ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩)
        (hf.comp ((hac i).comp Circle.exp.continuous)).continuousOn fun x _ => hf0 _]
    simp
  obtain ⟨L, hL⟩ := C.exists_increment_eq_sum (h := fun w => f (C.glue w))
    (hf.comp_continuousOn (C.continuousOn_glue hac)) fun w _ => hf0 _
  set κ : Fin (n * 2) → ℤ := fun j =>
    loopTurns fun t => f (C.glue (C.centre j + C.radius j * t))
  have hterm : ∀ k, (increment (fun t => f (s.map (M.stem k t))) 0 1).im +
      (increment (fun x => f (M.circle k (Circle.exp x))) (s.base k) (M.baseAngle k)).im -
      (increment (fun t => f (M.stem k t)) 0 1).im =
      ∑ j, (κ j : ℝ) * (C.loopAngle k (s.map ∘ M.stem k) (u k) (s.base k) (C.centre j)) := by
    intro k
    have hu' := hu k
    have htrack := C.track_eq k
    have hmem : ∀ t ∈ Ico (u k) 1, M.stem k t ∈ cutDomain M.base M.circle := fun t ht => by
      rw [← htrack ⟨hu'.1.le.trans ht.1, ht.2.le⟩]
      exact C.track_mem k t ⟨hu'.1.trans_le ht.1, ht.2⟩
    have hγ1 : (s.map ∘ M.stem k) 1 = M.circle k (Circle.exp (s.base k)) := by
      rw [Function.comp_apply, M.stem_of_one_le k 1 le_rfl, Symmetry.map_circle hperm,
        Symmetry.base_eq hperm]
    have hside₀ : ∀ᶠ t in 𝓝[<] (1 : ℝ), M.stem k t ∈ C.sideSet (sideA k) ∧
        C.radius (sideA k) < ‖C.sideMap (sideA k) (M.stem k t) - C.centre (sideA k)‖ := by
      filter_upwards [C.track_side k,
        (Ioo_mem_nhdsLT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ))] with t ht ht'
      rwa [← htrack (Ioo_subset_Icc_self ht')]
    have hside := C.eventually_side_map M.circle_attaching.isCurveFamily k
      (s.map.contMDiff.of_le (by simp)) s.mem.1 (Symmetry.map_circle hperm k)
      ((s.isReparametrised.contDiff k).differentiable one_ne_zero _).hasDerivAt (hpos k)
      (M.stem_continuous k) (M.stem_of_one_le k 1 le_rfl) hside₀
    have path : ∀ (γ : ℝ → M.Surface) (x : ℝ), Continuous γ →
        (∀ t ∈ Ico (u k) 1, γ t ∈ cutDomain M.base M.circle) →
        γ 1 = M.circle k (Circle.exp x) →
        (∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ C.sideSet (sideA k) ∧
          C.radius (sideA k) < ‖C.sideMap (sideA k) (γ t) - C.centre (sideA k)‖) →
        increment (fun t => f (γ t)) (u k) 1 =
          L (C.sideMap (sideA k) (M.circle k (Circle.exp x))) - L (C.sideDrawn k (γ (u k))) +
            ∑ j, (κ j : ℂ) * increment (fun t => C.sideDrawn k (γ t) - C.centre j) (u k) 1 := by
      intro γ x hγ hm h1 hs
      have hor : ∀ t ∈ Icc (u k) 1, γ t ∈ cutDomain M.base M.circle ∨ γ t ∈ range (M.circle k) :=
        fun t ht => by
          rcases ht.2.lt_or_eq with h | rfl
          exacts [Or.inl (hm t ⟨ht.1, h⟩), Or.inr (h1 ▸ mem_range_self _)]
      have hI : uIcc (u k) 1 = Icc (u k) 1 := uIcc_of_le hu'.2.le
      rw [increment_congr (g := fun t => f (C.glue (C.sideDrawn k (γ t)))) fun t ht => by
          simp only [C.glue_sideDrawn (hor t (hI ▸ ht))],
        hL (fun t => C.sideDrawn k (γ t)) (u k) 1
          (hI ▸ C.continuousOn_sideDrawn hac hγ hm h1 hs)
          (fun t ht => C.sideDrawn_mem (hor t (hI ▸ ht)))]
      simp only [h1, C.sideDrawn_circle]
      rfl
    have e₁ := path _ (s.base k) (s.map.continuous.comp (M.stem_continuous k))
      (fun t ht => s.map_mem_cutDomain (hmem t ht)) hγ1 hside
    have e₂ := path _ (M.baseAngle k) (M.stem_continuous k) hmem (M.stem_of_one_le k 1 le_rfl)
      hside₀
    have e₃ := hL (fun x => (C.rimMap hac k x : ℂ)) (s.base k) (M.baseAngle k)
      (continuous_subtype_val.comp (C.rimMap hac k).continuous).continuousOn
      fun x _ => (C.rimMap hac k x).2
    rw [increment_congr (g := fun x => f (M.circle k (Circle.exp x))) fun x _ =>
      congrArg f (C.glue_rimMap hac k x)] at e₃
    simp only [CutDrawing.coe_rimMap] at e₃
    have hstem : ∀ {γ : ℝ → M.Surface}, Continuous γ →
        increment (fun t => f (γ t)) 0 1 =
          increment (fun t => f (γ t)) 0 (u k) + increment (fun t => f (γ t)) (u k) 1 :=
      fun hγ => (increment_add (p := 0) (q := 1) (hf.comp hγ).continuousOn (fun t _ => hf0 _)
        (left_mem_Icc.2 zero_le_one) ⟨hu'.1.le, hu'.2.le⟩ (right_mem_Icc.2 zero_le_one)).symm
    have hloop : ∀ j, C.loopAngle k (s.map ∘ M.stem k) (u k) (s.base k) (C.centre j) =
        (increment (fun t => C.sideDrawn k (s.map (M.stem k t)) - C.centre j) (u k) 1).im +
        (increment (fun x => C.sideMap (sideA k) (M.circle k (Circle.exp x)) - C.centre j)
          (s.base k) (M.baseAngle k)).im -
        (increment (fun t => C.sideDrawn k (M.stem k t) - C.centre j) (u k) 1).im := fun j => by
      rw [CutDrawing.loopAngle, increment_congr (f := fun t => C.sideDrawn k (C.track k t) - _)
        (g := fun t => C.sideDrawn k (M.stem k t) - C.centre j) fun t ht => by
          rw [uIcc_of_le hu'.2.le] at ht
          simp only [htrack ⟨hu'.1.le.trans ht.1, ht.2⟩]]
      rfl
    rw [hstem (γ := fun t => s.map (M.stem k t)) (s.map.continuous.comp (M.stem_continuous k)),
      hstem (γ := M.stem k) (M.stem_continuous k), e₂, e₃]
    erw [e₁]
    rw [increment_congr (f := fun t => f (s.map (M.stem k t))) (a := 0) (b := u k)
      (g := fun t => f (M.stem k t)) fun t ht => by
        rw [uIcc_of_le hu'.1.le] at ht
        exact congrArg f (heq k ht)]
    simp only [Complex.add_im, Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, hloop, Function.comp_apply,
      show s.map (M.stem k (u k)) = M.stem k (u k) from heq k ⟨hu'.1.le, le_rfl⟩]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  refine Rat.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
  have hcyc := congrArg Complex.im (chainClass_mul_increment s.isCycle_cycle v)
  simp only [Symmetry.cycle, tetherCycle, Symmetry.tether, GradingModel.tether, signAngle_true,
    map_add, map_sub, map_sum] at hcyc
  rw [chainIncrement_arcs hf hf0 hac] at hcyc
  simp only [chainIncrement, Finsupp.linearCombination_single, one_smul, Complex.add_im,
    Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Function.comp_apply] at hcyc
  refine hcyc.trans ((Finset.sum_congr rfl fun k _ => hterm k).trans ?_)
  have hcl : ∀ k, ∑ j, (κ j : ℝ) *
      C.loopAngle k (s.map ∘ M.stem k) (u k) (s.base k) (C.centre j) =
      ∑ i, (D i : ℝ) * (cl (sideHom n (U (sideA k))) (.inl i) : ℝ) * (2 * π) := fun k => by
    rw [sum_sides, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hA, hB⟩ := C.loopTurns_rim hac hf hf0 i
    simp only [κ, hA, hB, cl_sideHom_inl, D]
    push_cast
    linear_combination
      (-(loopTurns fun t => f (M.circle i t) : ℝ)) * hU k (sideA i) +
        (loopTurns fun t => f (M.circle i t) : ℝ) * hU k (sideB i)
  have hval : M.classMap ℚ (tetherClass U) (cls v) =
      ((∑ i, ∑ k, cl (sideHom n (U (sideA k))) (.inl i) * D i : ℤ) : ℚ) := by
    simp [classMap, tetherClass, Fintype.sum_sum_type, hclass, cl_sideHom_inr, Finset.sum_mul]
  rw [hval]
  simp only [hcl]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The action of pure symmetries**: a symmetry whose planar reading fixes every side moves the
tether by a framing. -/
theorem pure_eq (R : M.DrawnReading) (x : planarStabilizer n) (s : Symmetry M)
    (hs : M.reading s.map = x) (hx : planarPerm n x = 1) :
    ∃ U, IsFraming x U ∧ s.tetherVector = tetherClass U ∧
      s.symmetryNumber = (tetherNumber U : ℤ) := by
  obtain ⟨hperm, hsgn⟩ := Symmetry.perm_eq_one_of_planar hs hx
  have hpos : ∀ k, 0 < deriv (s.lift k) (M.baseAngle k) := fun k => by
    simpa [hsgn k] using s.turnSign_mul_deriv_pos k (M.baseAngle k)
  choose u hu heq w hw hexp using R.exists_movedWord hs hx
  obtain ⟨U, hU, hUw⟩ := exists_isFraming_sideA hx hw
  have hexp' : ∀ k q, (letterExp (U (sideA k)) q : ℝ) * (2 * π) =
      -R.drawing.loopAngle k (s.map ∘ M.stem k) (u k) (s.base k) (R.drawing.centre q) :=
    fun k q => by rw [hUw]; exact hexp k q
  refine ⟨U, hU, R.tetherVector_eq hperm hpos hu heq hexp', ?_⟩
  refine Rat.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
  rw [Symmetry.symmetryNumber_mul_two_pi R.drawing hperm hpos hu heq, tetherNumber]
  push_cast
  simp only [sub_mul, Finset.sum_mul, hexp', Finset.sum_neg_distrib]
  ring

end DrawnReading

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
