/-
Carrying points to other pages along the orbits of a Lefschetz flow.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Turn

/-!
# Carrying points to other pages

A point whose orbit comes from the zero fibre is carried to another page of the boundary: follow
the orbit back to the zero fibre, turn the disc there, and follow the new orbit out of the domain.

## Main definitions

* `FurtherProofs.ContactClass.LefschetzFlow.carry f ι l x`: the point carried by the turn `l`.
* `FurtherProofs.ContactClass.LefschetzFlow.page f ι x`: the point carried to the page of
  angle `π`.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.carry_eq`: the value.
* `FurtherProofs.ContactClass.LefschetzFlow.exists_apply_eq_page`: the page is reached.
* `FurtherProofs.ContactClass.LefschetzFlow.exists_apply_eq_of_page_eq`: two points of one page
  that are carried to the same point lie on one orbit.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

namespace LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} {f : LefschetzFlow ρ c F C} {x x' : V} {l : ℂ} {s s' t : ℝ}

/-- Turning an orbit at different times near the zero fibre gives the same orbit. -/
theorem turn_apply_eq (hρ : Continuous ρ) (hx : ρ x ≤ c) (hs : s ≤ 0) (hs' : s' ≤ 0)
    (h : ‖F (f s x)‖ < f.depth) (h' : ‖F (f s' x)‖ < f.depth) (hl : ‖l‖ ≤ 1) :
    f.turn l (f s' x) = f (s' - s) (f.turn l (f s x)) := by
  have key : ∀ {s s' : ℝ}, s' ≤ s → s ≤ 0 → ‖F (f s x)‖ < f.depth →
      f.turn l (f s' x) = f (s' - s) (f.turn l (f s x)) := fun {s s'} hss hs h => by
    rw [apply_turn_eq (f.isRadialFlow.apply_le hρ hx hs) h hl (sub_nonpos.2 hss),
      ← f.isRadialFlow.map_add, sub_add_cancel]
  rcases le_total s' s with hss | hss
  · exact key hss hs h
  · rw [key hss hs' h', ← f.isRadialFlow.map_add]
    simp [f.isRadialFlow.map_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Nonempty M] {ι : M → V} {y : M}

open scoped Classical in
/-- The point at which the orbit of `x`, turned by `l` near the zero fibre, leaves the domain. -/
def carry (f : LefschetzFlow ρ c F C) (ι : M → V) (l : ℂ) (x : V) : M :=
  if h : ∃ s ≤ 0, ‖F (f s x)‖ < f.depth then exitPoint f F ι (f.turn l (f h.choose x)) else
    Classical.arbitrary M

/-- The point carried by the turn `l` may be computed from any turn near the zero fibre. -/
theorem carry_eq (hρ : Continuous ρ) (hι : IsLevelMap ρ c ι) (hx : ρ x ≤ c) (hs : s ≤ 0)
    (h : ‖F (f s x)‖ < f.depth) (hl : ‖l‖ ≤ 1) (hy : f t (f.turn l (f s x)) = ι y)
    (hFy : F (ι y) ≠ 0) : f.carry ι l x = y := by
  have hex : ∃ s ≤ 0, ‖F (f s x)‖ < f.depth := ⟨s, hs, h⟩
  rw [carry, dif_pos hex, turn_apply_eq hρ hx hs hex.choose_spec.1 h hex.choose_spec.2 hl,
    f.isRadialFlow.exitPoint_apply hρ hι hy hFy, f.isRadialFlow.exitPoint_eq hρ hι hy hFy]

/-- The point `x` carried to the page of angle `π`. -/
def page (f : LefschetzFlow ρ c F C) (ι : M → V) (x : V) : M := f.carry ι (-(‖F x‖ / F x)) x

omit [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] in
/-- The turn to the negative axis has modulus one. -/
theorem norm_neg_div (hFx : F x ≠ 0) : ‖-((‖F x‖ : ℂ) / F x)‖ = 1 := by
  rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hFx)]

/-- The values of `F` at a point turned to the negative axis. -/
theorem apply_turn_neg_div (hρ : Continuous ρ) (hx : ρ x ≤ c) (hFx : F x ≠ 0) (hs : s ≤ 0)
    (h : ‖F (f s x)‖ < f.depth) :
    F (f.turn (-(‖F x‖ / F x)) (f s x)) = -(‖F (f s x)‖ : ℂ) := by
  rw [apply_turn (f.isRadialFlow.apply_le hρ hx hs) h (norm_neg_div hFx).le]
  have h1 := f.isRadialFlow.apply_mul_norm hρ hx hs
  field_simp
  linear_combination -h1

/-- A point turned to the negative axis leaves the domain. -/
theorem exists_apply_eq_page (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hx : ρ x ≤ c) (hFx : F x ≠ 0)
    (hs : s ≤ 0) (h : ‖F (f s x)‖ < f.depth) :
    ∃ t, f t (f.turn (-(‖F x‖ / F x)) (f s x)) = ι (f.page ι x) ∧
      F (ι (f.page ι x)) = -(‖F (ι (f.page ι x))‖ : ℂ) ∧ F (ι (f.page ι x)) ≠ 0 := by
  have hρc := hρ.1.continuous
  have hsx := f.isRadialFlow.apply_le hρc hx hs
  have hFs : F (f s x) ≠ 0 := fun h0 => hFx <| by
    obtain ⟨a, -, h1, -⟩ := f.isRadialFlow.exists_mul hρc hx hs
    rw [h1, h0, mul_zero]
  set q := f.turn (-(‖F x‖ / F x)) (f s x) with hq
  have hFq : F q = -(‖F (f s x)‖ : ℂ) := apply_turn_neg_div hρc hx hFx hs h
  have hq0 : F q ≠ 0 := by
    rw [hFq, neg_ne_zero]
    exact_mod_cast norm_ne_zero_iff.2 hFs
  have hqn : ‖F q‖ = ‖F (f s x)‖ := by rw [hFq, norm_neg, Complex.norm_real, norm_norm]
  have hqc : ρ q ≤ c := level_turn hsx h (norm_neg_div hFx).le
  have hnot : ∀ p ∈ C, F p * ‖F q‖ ≠ ‖F p‖ * F q := fun p hp he => by
    have h1 := hF.mem_slitPlane p hp
    rw [hFq] at he
    rw [norm_neg, Complex.norm_real, norm_norm] at he
    have h2 : F p = ((-‖F p‖ : ℝ) : ℂ) := by
      have h3 : (‖F (f s x)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hFs
      refine mul_right_cancel₀ h3 ?_
      push_cast
      linear_combination he
    rw [h2, Complex.ofReal_mem_slitPlane] at h1
    exact h1.not_ge (neg_nonpos.2 (norm_nonneg (F p)))
  obtain ⟨t, ht, htc⟩ := f.isRadialFlow.exists_leaves hρ.2.1 hρc hF.contMDiff.continuous hqc
    (fun hqC => hnot q hqC (mul_comm _ _)) hq0 fun p hp he => absurd he (hnot p hp)
  obtain ⟨y, hy⟩ : f t q ∈ range ι := by
    rw [hι.range_eq]
    exact htc
  have hback : f (-t) (ι y) = q := by
    rw [hy, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]
  obtain ⟨a, ha, h1, -⟩ := f.isRadialFlow.exists_mul hρc (hι.apply_eq y).le (neg_nonpos.2 ht)
  rw [hback] at h1
  have hFy : F (ι y) ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (by exact_mod_cast (zero_lt_one.trans_le ha).ne') hq0
  have hpage : f.page ι x = y :=
    carry_eq hρc hι hx hs h (norm_neg_div hFx).le hy.symm hFy
  rw [hpage]
  refine ⟨t, hy.symm, ?_, hFy⟩
  rw [h1, hFq, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, norm_norm,
    Real.norm_of_nonneg (zero_le_one.trans ha)]
  push_cast
  exact mul_neg _ _

omit [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] in
/-- Turning a point by `l` changes the turn to the negative axis accordingly. -/
theorem neg_div_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : ‖l‖ = 1) (hFx : F x ≠ 0)
    (h : a * F x' = l * (b * F x)) : -((‖F x'‖ : ℂ) / F x') * l = -((‖F x‖ : ℂ) / F x) := by
  have hn : a * ‖F x'‖ = b * ‖F x‖ := by
    have := congrArg norm h
    rwa [norm_mul, norm_mul, norm_mul, hl, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at this
  have hl0 : l ≠ 0 := fun h0 => by simp [h0] at hl
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hFx' : F x' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact mul_ne_zero hl0 (mul_ne_zero hb' hFx) h.symm
  have hn' : (a : ℂ) * ‖F x'‖ = b * ‖F x‖ := by exact_mod_cast hn
  field_simp
  refine mul_left_cancel₀ (mul_ne_zero ha' hb') ?_
  linear_combination (b * ‖F x‖ : ℂ) * h - (l * b * F x) * hn'

/-- Points whose orbits differ by a turn near the zero fibre are carried to the same point of the
page of angle `π`. -/
theorem page_eq_of_turn (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hx : ρ x ≤ c) (hx' : ρ x' ≤ c)
    (hFx : F x ≠ 0) (hs : s ≤ 0) (hs' : s' ≤ 0) (h : ‖F (f s x)‖ < f.depth) (hl : ‖l‖ = 1)
    (e : f s' x' = f.turn l (f s x)) : f.page ι x' = f.page ι x := by
  have hρc := hρ.1.continuous
  have hsx := f.isRadialFlow.apply_le hρc hx hs
  have hsx' := f.isRadialFlow.apply_le hρc hx' hs'
  have h' : ‖F (f s' x')‖ < f.depth := e ▸ norm_turn_lt hsx h hl.le
  obtain ⟨a, ha, h1, -⟩ := f.isRadialFlow.exists_mul hρc hx hs
  obtain ⟨a', ha', h1', -⟩ := f.isRadialFlow.exists_mul hρc hx' hs'
  have ha0 := zero_lt_one.trans_le ha
  have ha0' := zero_lt_one.trans_le ha'
  have hl' : -((‖F x'‖ : ℂ) / F x') * l = -((‖F x‖ : ℂ) / F x) := by
    refine neg_div_mul (a := a) (b := a') ha0 ha0' hl hFx ?_
    rw [h1', e, apply_turn hsx h hl.le, h1]
    ring
  have hFx' : F x' ≠ 0 := fun h0 => norm_ne_zero_iff.2 (norm_neg_div hFx ▸ one_ne_zero) (by
    rw [← hl', h0]
    simp)
  obtain ⟨t, ht, -, hFy⟩ := exists_apply_eq_page hρ hF hι hx hFx hs h
  refine carry_eq hρc hι hx' hs' h' (norm_neg_div hFx').le (t := t) ?_ hFy
  rw [e, turn_turn hsx h hl.le, hl', ht]

/-- The points of an orbit are carried to the same point of the page of angle `π`. -/
theorem page_apply (hρ : IsSteinFillable.IsSteinDomain ρ c) (hF : IsLefschetzFunction ρ c F C)
    (hι : IsLevelMap ρ c ι) (hx : ρ x ≤ c) (hFx : F x ≠ 0) (hs : s ≤ 0)
    (h : ‖F (f s x)‖ < f.depth) (hx' : ρ (f t x) ≤ c) : f.page ι (f t x) = f.page ι x := by
  have hρc := hρ.1.continuous
  have h1 : min 0 (s - t) + t ≤ s := le_sub_iff_add_le.1 (min_le_right 0 (s - t))
  have h2 : ‖F (f (min 0 (s - t) + t) x)‖ < f.depth := by
    refine lt_of_le_of_lt ?_ h
    have := f.isRadialFlow.norm_apply_le hρc (f.isRadialFlow.apply_le hρc hx hs)
      (sub_nonpos.2 h1)
    rwa [← f.isRadialFlow.map_add, sub_add_cancel] at this
  refine page_eq_of_turn hρ hF hι hx hx' hFx (h1.trans hs) (min_le_left 0 (s - t)) h2 norm_one ?_
  rw [turn_one (f.isRadialFlow.apply_le hρc hx (h1.trans hs)) h2, f.isRadialFlow.map_add]

/-- Two points of one page that are carried to the same point lie on one orbit. -/
theorem exists_apply_eq_of_page_eq (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hx : ρ x ≤ c) (hx' : ρ x' ≤ c)
    (hFx : F x ≠ 0) (hs : s ≤ 0) (hs' : s' ≤ 0) (h : ‖F (f s x)‖ < f.depth)
    (h' : ‖F (f s' x')‖ < f.depth) (hray : F x' * ‖F x‖ = ‖F x'‖ * F x) (hFx' : F x' ≠ 0)
    (e : f.page ι x' = f.page ι x) : ∃ t, f t x = x' := by
  have hρc := hρ.1.continuous
  have key : ∀ {x x' : V} {s s' : ℝ}, ρ x ≤ c → ρ x' ≤ c → F x ≠ 0 → F x' ≠ 0 → s ≤ 0 → s' ≤ 0 →
      ‖F (f s x)‖ < f.depth → ‖F (f s' x')‖ < f.depth → F x' * ‖F x‖ = ‖F x'‖ * F x →
      ∀ r ≤ 0, f.turn (-(‖F x'‖ / F x')) (f s' x') = f r (f.turn (-(‖F x‖ / F x)) (f s x)) →
        ∃ t, f t x = x' := fun {x x' s s'} hx hx' hFx hFx' hs hs' h h' hray r hr e => by
    have hsx := f.isRadialFlow.apply_le hρc hx hs
    have hsx' := f.isRadialFlow.apply_le hρc hx' hs'
    have hl : -((‖F x'‖ : ℂ) / F x') = -((‖F x‖ : ℂ) / F x) := by
      field_simp
      linear_combination hray
    have hl0 : -((‖F x‖ : ℂ) / F x) ≠ 0 := fun h0 => by
      have := norm_neg_div hFx
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hn := norm_neg_div hFx
    rw [apply_turn_eq hsx h hn.le hr, hl] at e
    have e1 := congrArg (f.turn (-((‖F x‖ : ℂ) / F x))⁻¹) e
    have h1 : ‖F (f r (f s x))‖ < f.depth :=
      (f.isRadialFlow.norm_apply_le hρc hsx hr).trans_lt h
    rw [turn_turn hsx' h' hn.le, turn_turn (f.isRadialFlow.apply_le hρc hsx hr) h1 hn.le,
      inv_mul_cancel₀ hl0, turn_one hsx' h', turn_one (f.isRadialFlow.apply_le hρc hsx hr) h1] at e1
    refine ⟨-s' + (r + s), ?_⟩
    rw [f.isRadialFlow.map_add, f.isRadialFlow.map_add, ← e1, ← f.isRadialFlow.map_add,
      neg_add_cancel, f.isRadialFlow.map_zero]
  obtain ⟨t, ht, -, -⟩ := exists_apply_eq_page hρ hF hι hx hFx hs h
  obtain ⟨t', ht', -, -⟩ := exists_apply_eq_page hρ hF hι hx' hFx' hs' h'
  rw [e, ← ht] at ht'
  have h1 : f.turn (-(‖F x'‖ / F x')) (f s' x') =
      f (-t' + t) (f.turn (-(‖F x‖ / F x)) (f s x)) := by
    rw [f.isRadialFlow.map_add, ← ht', ← f.isRadialFlow.map_add, neg_add_cancel,
      f.isRadialFlow.map_zero]
  rcases le_total (-t' + t) 0 with hr | hr
  · exact key hx hx' hFx hFx' hs hs' h h' hray _ hr h1
  · obtain ⟨r, hr⟩ := key hx' hx hFx' hFx hs' hs h' h (by linear_combination -hray)
      (-(-t' + t)) (neg_nonpos.2 hr) (by
        rw [h1, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero])
    exact ⟨-r, by rw [← hr, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]⟩

end LefschetzFlow

end FurtherProofs.ContactClass
