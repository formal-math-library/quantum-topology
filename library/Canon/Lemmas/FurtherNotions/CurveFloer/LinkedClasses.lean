/-
The least number of crossings of two free homotopy classes in the punctured torus.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.EndSidesInvariance
import Canon.Lemmas.BorderedFloer.CurveFloer.LinkedAxes
import Canon.Lemmas.BorderedFloer.CurvePosition.Positions
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.DoubleCoset

/-!
# The geometric intersection number of two classes

Transverse curves in two free homotopy classes of the punctured torus lift to lines in the disc.
Two lines with linked ends have to cross, and straight lines, pushed off one another when they are
parallel, cross once then and not otherwise.  So the least number of crossings is the number of
classes of translations under which the ends of the lines are linked.

## Main definitions

* `FurtherNotions.CurveFloer.linkedClasses`: the classes of such translations.

## Main statements

* `FurtherNotions.CurveFloer.ncard_linkedClasses_le`: transverse curves have as many crossings.
* `FurtherNotions.CurveFloer.exists_ncard_intersectionParameters_le`: some have no more.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.CurveFloer

open BorderedFloer BorderedFloer.CurveFloer BorderedFloer.CurvePosition BorderedFloer.PuncturedTorus

variable {W W' : FreeGroup (Fin 2)}

/-- The double cosets of the translations under which the ends of the lines of `W` and of `W'` are
linked. -/
def linkedClasses (W W' : FreeGroup (Fin 2)) :
    Set (DoubleCoset.Quotient (Subgroup.zpowers W : Set (FreeGroup (Fin 2)))
      (Subgroup.zpowers W' : Set (FreeGroup (Fin 2)))) :=
  {q | LinkedEnds W W' (Quotient.out q)}

/-- Lines with linked ends meet. -/
theorem exists_meet_of_linkedEnds (hW : W ≠ 1) (hW' : W' ≠ 1) {g : FreeGroup (Fin 2)}
    (h : LinkedEnds W W' g) {M M' : ℝ → ℝ × ℝ} (hM : IsEquivariantCurve W M)
    (hM' : IsEquivariantCurve W' M') : ∃ s t, M s = act g (M' t) := by
  by_cases e : IsEmpty (Axis W) ∨ IsEmpty (Axis W')
  · exact absurd h (not_linkedEnds_of_isEmpty_axis hW hW' e g)
  · rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at e
    obtain ⟨⟨A⟩, ⟨A'⟩⟩ := e
    exact exists_meet A (A'.conj g) hM (hM'.translate g) ((linkedEnds_iff_abs_form_lt A A' g).1 h)

/-- A meeting of two lines moved to the first periods of both. -/
theorem apply_fract_of_meet {M M' : ℝ → ℝ × ℝ} (hM : IsEquivariantCurve W M)
    (hM' : IsEquivariantCurve W' M') {g : FreeGroup (Fin 2)} {s t : ℝ} (e : M s = act g (M' t)) :
    M (Int.fract s) = act ((W ^ ⌊s⌋)⁻¹ * g * W' ^ ⌊t⌋) (M' (Int.fract t)) := by
  rw [hM.apply_eq_fract s, hM'.apply_eq_fract t, ← act_mul g _ (hM'.2.1 _)] at e
  rw [mul_assoc, act_mul _ _ (hM'.2.1 _), ← e, ← act_mul _ _ (hM.2.1 _), inv_mul_cancel, act_one]

/-- Transverse curves have at least as many crossings as there are linked classes. -/
theorem ncard_linkedClasses_le (hW : W ≠ 1) (hW' : W' ≠ 1) {δ δ' : ℝ → ℝ × ℝ}
    (hδ : IsImmersedCurve δ) (hδ' : IsImmersedCurve δ') (ht : IsTransverse δ δ')
    (h : holonomy δ = ConjClasses.mk W) (h' : holonomy δ' = ConjClasses.mk W') :
    (linkedClasses W W').Finite ∧
      (linkedClasses W W').ncard ≤ (intersectionParameters δ δ').ncard := by
  obtain ⟨M, c, hM, hc⟩ := exists_lift hδ.1 h
  obtain ⟨M', c', hM', hc'⟩ := exists_lift hδ'.1 h'
  have hmeet : ∀ q ∈ linkedClasses W W', ∃ x : ℝ × ℝ, M x.1 = act (Quotient.out q) (M' x.2) :=
    fun q hq => by
      obtain ⟨s, t, e⟩ := exists_meet_of_linkedEnds hW hW' hq hM hM'
      exact ⟨(s, t), e⟩
  choose! x hx using hmeet
  have hmaps : MapsTo (fun q => (Int.fract (x q).1, Int.fract (x q).2)) (linkedClasses W W')
      (intersectionParameters δ δ') := fun q hq => by
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have e := (proj_eq_proj_add_iff (hM.2.1 _) (hM'.2.1 _) _).2
      ⟨_, apply_fract_of_meet hM hM' (hx q hq), rfl⟩
    rw [hc, hc'] at e
    refine ⟨c' + ab ((W ^ ⌊(x q).1⌋)⁻¹ * Quotient.out q * W' ^ ⌊(x q).2⌋) - c, ?_⟩
    rw [sub_eq_add_neg, latticePoint_add, latticePoint_add, latticePoint_neg, ← add_assoc,
      ← add_assoc, ← e, add_neg_cancel_right]
  have hinj : InjOn (fun q => (Int.fract (x q).1, Int.fract (x q).2)) (linkedClasses W W') :=
    fun q hq q' hq' e => by
      simp only [Prod.mk.injEq] at e
      have e₁ := apply_fract_of_meet hM hM' (hx q hq)
      have e₂ := apply_fract_of_meet hM hM' (hx q' hq')
      rw [← e.1, ← e.2] at e₂
      have e₃ := eq_of_act_eq (hM'.2.1 _) (e₁.symm.trans e₂)
      rw [← DoubleCoset.out_eq' _ _ q, ← DoubleCoset.out_eq' _ _ q', DoubleCoset.eq]
      refine ⟨W ^ ⌊(x q').1⌋ * (W ^ ⌊(x q).1⌋)⁻¹, ?_, W' ^ ⌊(x q).2⌋ * (W' ^ ⌊(x q').2⌋)⁻¹, ?_, ?_⟩
      · exact mul_mem (zpow_mem (Subgroup.mem_zpowers W) _)
          (inv_mem (zpow_mem (Subgroup.mem_zpowers W) _))
      · exact mul_mem (zpow_mem (Subgroup.mem_zpowers W') _)
          (inv_mem (zpow_mem (Subgroup.mem_zpowers W') _))
      · calc Quotient.out q' = W ^ ⌊(x q').1⌋ * ((W ^ ⌊(x q').1⌋)⁻¹ * Quotient.out q' *
              W' ^ ⌊(x q').2⌋) * (W' ^ ⌊(x q').2⌋)⁻¹ := by group
          _ = _ := by rw [← e₃]; group
  have hfin := finite_intersectionParameters hδ hδ' ht
  exact ⟨Finite.of_injOn hmaps hinj hfin, ncard_le_ncard_of_injOn _ hmaps hinj hfin⟩

/-- Straight lines of two elements, pushed off one another when they are parallel: they project to
transverse immersed curves, a translate of the second meets the first only if the ends are linked,
and then once. -/
theorem exists_straight_lines (s : Axis W ⊕ Cusp W) (s' : Axis W' ⊕ Cusp W') :
    ∃ M M' : ℝ → ℝ × ℝ, IsEquivariantCurve W M ∧ IsEquivariantCurve W' M' ∧
      IsImmersedCurve (fun t => proj (M t)) ∧ IsImmersedCurve (fun t => proj (M' t)) ∧
      IsTransverse (fun t => proj (M t)) (fun t => proj (M' t)) ∧
      ∀ g s t, M s = act g (M' t) → LinkedEnds W W' g ∧
        ∀ s' t', M s' = act g (M' t') → s' = s ∧ t' = t := by
  have hper : ∀ y : ℝ, Function.Periodic (fun _ : ℝ => y) 1 := fun _ _ => rfl
  have hcurve : ∀ {V : FreeGroup (Fin 2)} (S : Strip V) (y : ℝ),
      IsEquivariantCurve V (S.line fun _ => y) ∧
        IsImmersedCurve fun t => proj (S.line (fun _ => y) t) :=
    fun S y => ⟨S.isEquivariantCurve_line continuous_const (hper y),
      (S.isImmersedCurve_proj_line contDiff_const (hper y)).1⟩
  rcases s with A | P <;> rcases s' with A' | P'
  · obtain ⟨ε, hε, -, hth⟩ := A.exists_threshold A'
    have hsmall : IsSmall (fun _ : ℝ => ε) ε :=
      ⟨contDiff_const, hper ε, fun _ => (abs_of_pos hε).le, fun _ => by simpa using hε.le⟩
    obtain ⟨h₁, h₂⟩ := hcurve A.strip ε
    obtain ⟨h₁', h₂'⟩ := hcurve A'.strip 0
    have key : ∀ g s t, A.strip.line (fun _ => ε) s = act g (A'.strip.line (fun _ => 0) t) →
        ¬(boost g A'.e = A.e ∨ boost g A'.e = -A.e) := fun g s t e hg =>
      hε.ne' (A.line_meet_of_fix A' hg contDiff_const e).1
    have hth' := hth _ _ hsmall (isSmall_zero hε.le)
    refine ⟨_, _, h₁, h₁', h₂, h₂', isTransverse_proj h₁.2.1 h₁'.2.1 fun g s t e =>
      (hth' g (key g s t e) s t e).2.2 fun _ => rfl, fun g s t e => ?_⟩
    have h := hth' g (key g s t e) s t e
    exact ⟨(linkedEnds_iff_abs_form_lt A A' g).2 h.1, h.2.1⟩
  · obtain ⟨h₁, h₂⟩ := hcurve A.strip 0
    obtain ⟨y₀, hy₀⟩ := exists_lt_height h₁
    obtain ⟨h₁', h₂'⟩ := hcurve P'.strip y₀
    have hno : ∀ g s t, A.strip.line (fun _ => 0) s ≠ act g (P'.strip.line (fun _ => y₀) t) :=
      fun g s t e => by
        have h := hy₀ g⁻¹ s
        rw [e, ← act_mul _ _ (h₁'.2.1 t), inv_mul_cancel, act_one, P'.height_line] at h
        exact lt_irrefl _ h
    exact ⟨_, _, h₁, h₁', h₂, h₂', isTransverse_proj h₁.2.1 h₁'.2.1 fun g s t e =>
      absurd e (hno g s t), fun g s t e => absurd e (hno g s t)⟩
  · obtain ⟨h₁', h₂'⟩ := hcurve A'.strip 0
    obtain ⟨y₀, hy₀⟩ := exists_lt_height h₁'
    obtain ⟨h₁, h₂⟩ := hcurve P.strip y₀
    have hno : ∀ g s t, P.strip.line (fun _ => y₀) s ≠ act g (A'.strip.line (fun _ => 0) t) :=
      fun g s t e => by
        have h := hy₀ g t
        rw [← e, P.height_line] at h
        exact lt_irrefl _ h
    exact ⟨_, _, h₁, h₁', h₂, h₂', isTransverse_proj h₁.2.1 h₁'.2.1 fun g s t e =>
      absurd e (hno g s t), fun g s t e => absurd e (hno g s t)⟩
  · obtain ⟨h₁, h₂⟩ := hcurve P.strip (-2)
    obtain ⟨h₁', h₂'⟩ := hcurve P'.strip (-3)
    have hno : ∀ g s t, P.strip.line (fun _ => -2) s ≠ act g (P'.strip.line (fun _ => -3) t) :=
      fun g s t e => by
        have h := (P.of_meet P' (fun _ => by norm_num) (fun _ => by norm_num) e).2
        norm_num at h
    exact ⟨_, _, h₁, h₁', h₂, h₂', isTransverse_proj h₁.2.1 h₁'.2.1 fun g s t e =>
      absurd e (hno g s t), fun g s t e => absurd e (hno g s t)⟩

/-- Some transverse curves have no more crossings than there are linked classes. -/
theorem exists_ncard_intersectionParameters_le (hW : W ≠ 1) (hW' : W' ≠ 1) (s : Axis W ⊕ Cusp W)
    (s' : Axis W' ⊕ Cusp W') :
    ∃ δ δ' : ℝ → ℝ × ℝ, IsImmersedCurve δ ∧ IsImmersedCurve δ' ∧
      holonomy δ = ConjClasses.mk W ∧ holonomy δ' = ConjClasses.mk W' ∧ IsTransverse δ δ' ∧
      (intersectionParameters δ δ').ncard = (linkedClasses W W').ncard := by
  obtain ⟨M, M', hM, hM', h₁, h₁', ht, hmeet⟩ := exists_straight_lines s s'
  have h₂ := (exists_isSheet_proj_comp hM).2
  have h₂' := (exists_isSheet_proj_comp hM').2
  obtain ⟨hfin, hle⟩ := ncard_linkedClasses_le hW hW' h₁ h₁' ht h₂ h₂'
  refine ⟨_, _, h₁, h₁', h₂, h₂', ht, le_antisymm ?_ hle⟩
  have hg : ∀ x ∈ intersectionParameters (fun t => proj (M t)) fun t => proj (M' t),
      ∃ g, M x.1 = act g (M' x.2) := fun x hx => by
    obtain ⟨-, -, p, hp⟩ := hx
    obtain ⟨g, hg, -⟩ := (proj_eq_proj_add_iff (hM.2.1 _) (hM'.2.1 _) p).1 hp
    exact ⟨g, hg⟩
  choose! g hg using hg
  refine ncard_le_ncard_of_injOn (fun x => DoubleCoset.mk _ _ (g x)) (fun x hx => ?_)
    (fun x hx y hy e => ?_) hfin
  · obtain ⟨a, b, ⟨m, rfl⟩, ⟨n, rfl⟩, e⟩ := DoubleCoset.mk_out_eq_mul (Subgroup.zpowers W)
      (Subgroup.zpowers W') (g x)
    show LinkedEnds W W' _
    rw [e]
    exact linkedEnds_of_coset (hmeet _ _ _ (hg x hx)).1 m n
  · obtain ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, e⟩ := (DoubleCoset.eq _ _ _ _).1 e
    have e' : M (y.1 + (-m : ℤ)) = act (g x) (M' (y.2 + n)) := by
      rw [hM.apply_add_intCast, hM'.apply_add_intCast, hg y hy, e, ← act_mul _ _ (hM'.2.1 _),
        ← act_mul _ _ (hM'.2.1 _)]
      congr 1
      group
    obtain ⟨e₁, e₂⟩ := (hmeet _ _ _ (hg x hx)).2 _ _ e'
    have key : ∀ {a b : ℝ} {k : ℤ}, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 → a + k = b → b = a :=
      fun {a b k} ha hb h => by
        have hk : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
        have hk' : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
        rw [← h, hk', Int.cast_zero, add_zero]
    exact Prod.ext (key hy.1 hx.1 e₁) (key hy.2.1 hx.2.1 e₂)

end FurtherNotions.CurveFloer
