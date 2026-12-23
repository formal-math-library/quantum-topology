/-
Turned cobordisms between cables whose pictures have the same ends are isotopic.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnedIsotopy.DiscFamilies
import Canon.Lemmas.FoamCategories.Kirby.TurnedIsotopy.StraightEnds
import Canon.FoamCategories.Kirby.AnnularCobordism

/-!
# Pictures with the same ends

Two cobordisms between alternating cables are swept out by turning curves of the plane of places
and times, and their curves join the same ends.  Then the cobordisms are isotopic: the curves are
lifted to different heights in the imaginary direction of the disc, where they no longer see one
another, and move linearly to reference curves that depend on the ends alone.

## Main definitions

* `FoamCat.KirbyColour.RotatedCurves.HasEnds`: the ends of the curves of a picture.
* `FoamCat.KirbyColour.referencePoint`: the lifted reference curves.

## Main results

* `FoamCat.KirbyColour.isotopicB_of_hasEnds`: pictures with the same ends give isotopic
  cobordisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A point of a cable is a point of a parallel. -/
theorem mem_alternatingCable_iff (T : Knot.Tube L) (m : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (alternatingCable T m).carrier ↔ ∃ (a : Parallel m) (t : ℝ),
      x = T a.1 (t, (copyRadius a.2 : ℂ)) := by
  constructor
  · intro h
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 h
    exact ⟨(Fintype.equivFin (Parallel m)).symm k, _, hs.symm⟩
  · rintro ⟨a, t, rfl⟩
    refine mem_iUnion.2 ⟨Fintype.equivFin _ a, parallelSign a.2 * t, ?_⟩
    change parallelCurve T ((Fintype.equivFin _).symm (Fintype.equivFin _ a)) _ = _
    rw [Equiv.symm_apply_apply, parallelCurve, ← mul_assoc, parallelSign_mul_self, one_mul]

/-- The curve `x` runs from the place `P₀ x` on the side `D₀ x` of the time `1 / 2` to the place
`P₁ x` on the side `D₁ x`, a side being `1` for the late times and `-1` for the early ones. -/
def RotatedCurves.HasEnds {T : Knot.Tube L} {X : Type} (C : RotatedCurves T X)
    (P₀ P₁ D₀ D₁ : X → ℝ) : Prop :=
  ∀ x, D₀ x * D₀ x = 1 ∧ D₁ x * D₁ x = 1 ∧
    (∀ᶠ u in atBot, C.place x u = P₀ x ∧ 0 < D₀ x * (C.time x u - 1 / 2)) ∧
    ∀ᶠ u in atTop, C.place x u = P₁ x ∧ 0 < D₁ x * (C.time x u - 1 / 2)

/-- A cut-off: `1` on `[-b, b]` and `0` outside `[-b', b']`. -/
def bump (b b' v : ℝ) : ℝ :=
  Real.smoothTransition ((b' - v) / (b' - b)) * Real.smoothTransition ((b' + v) / (b' - b))

/-- The height of the `k`-th curve, increasing on `[-b, b]` between `k` and `k + 2`. -/
def height (b b' : ℝ) (k : ℕ) (v : ℝ) : ℝ := ((k : ℝ) * 2 + 1 + v) * bump b b' v

/-- The place of a reference curve. -/
def referencePlace (P₀ P₁ v : ℝ) : ℝ := P₀ + (P₁ - P₀) * Real.smoothTransition (8 * v)

/-- The time of a reference curve.  At `v = 0` it has derivative `0`, and so has `referencePlace`:
in the plane of places and times the curve stops there and is no curve of a `RotatedCurves`.  The
lifted curve `referencePoint` does not stop, because its height increases: `hasDerivAt_height`. -/
def referenceTime (D₀ D₁ v : ℝ) : ℝ :=
  1 / 2 + D₁ * (v * Real.smoothTransition (8 * v)) +
    D₀ * (-v * Real.smoothTransition (-(8 * v)))

/-- The lifted reference curve. -/
def referencePoint (b b' : ℝ) (k : ℕ) (P₀ P₁ D₀ D₁ v : ℝ) : ℂ × ℝ :=
  (⟨referencePlace P₀ P₁ v, height b b' k v⟩, referenceTime D₀ D₁ v)

theorem referencePlace_of_ge {P₀ P₁ v : ℝ} (h : 1 / 8 ≤ v) : referencePlace P₀ P₁ v = P₁ := by
  simp [referencePlace, Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * v by linarith)]

theorem referencePlace_of_le {P₀ P₁ v : ℝ} (h : v ≤ 0) : referencePlace P₀ P₁ v = P₀ := by
  simp [referencePlace, Real.smoothTransition.zero_of_nonpos (show 8 * v ≤ 0 by linarith)]

theorem referenceTime_of_ge {D₀ D₁ v : ℝ} (h : 1 / 8 ≤ v) :
    referenceTime D₀ D₁ v = 1 / 2 + D₁ * v := by
  simp [referenceTime, Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * v by linarith),
    Real.smoothTransition.zero_of_nonpos (show -(8 * v) ≤ 0 by linarith)]

theorem referenceTime_of_le {D₀ D₁ v : ℝ} (h : v ≤ -(1 / 8)) :
    referenceTime D₀ D₁ v = 1 / 2 - D₀ * v := by
  simp [referenceTime, Real.smoothTransition.one_of_one_le (show 1 ≤ -(8 * v) by linarith),
    Real.smoothTransition.zero_of_nonpos (show 8 * v ≤ 0 by linarith)]
  ring

/-- On `[-b, b]` a reference curve stays within `b` of the time `1 / 2`. -/
theorem abs_referenceTime_le {D₀ D₁ v b : ℝ} (h₀ : D₀ * D₀ = 1) (h₁ : D₁ * D₁ = 1)
    (hv : |v| ≤ b) : |referenceTime D₀ D₁ v - 1 / 2| ≤ b := by
  have hs : ∀ {D w r : ℝ}, D * D = 1 → |D * (w * Real.smoothTransition r)| ≤ |w| := by
    intro D w r hD
    have : |D| = 1 := by rcases mul_self_eq_one_iff.1 hD with h | h <;> simp [h]
    rw [abs_mul, this, one_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
  rcases le_total v 0 with h | h
  · simp only [referenceTime, Real.smoothTransition.zero_of_nonpos (show 8 * v ≤ 0 by linarith),
      mul_zero, add_zero, add_sub_cancel_left]
    exact (hs h₀).trans ((abs_neg v).le.trans hv)
  · simp only [referenceTime, Real.smoothTransition.zero_of_nonpos (show -(8 * v) ≤ 0 by linarith),
      mul_zero, add_zero, add_sub_cancel_left]
    exact (hs h₁).trans hv

theorem bump_one {b b' v : ℝ} (hbb : b < b') (h : |v| ≤ b) : bump b b' v = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [bump, Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hbb)).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hbb)).2 (by linarith)), one_mul]

theorem bump_zero {b b' v : ℝ} (hbb : b < b') (h : b' ≤ |v|) : bump b b' v = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [bump, Real.smoothTransition.zero_of_nonpos (x := (b' + v) / (b' - b))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hbb).le), mul_zero]
  · rw [bump, Real.smoothTransition.zero_of_nonpos (x := (b' - v) / (b' - b))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hbb).le), zero_mul]

theorem contDiff_height (b b' : ℝ) (k : ℕ) : ContDiff ℝ ∞ (height b b' k) :=
  (contDiff_const.add contDiff_id).mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _)))

/-- On `[-b, b]` the height increases with speed `1`. -/
theorem hasDerivAt_height {b b' v : ℝ} (hbb : b < b') (k : ℕ) (hv : |v| ≤ b) :
    HasDerivAt (height b b' k) 1 v := by
  have hb' : DifferentiableAt ℝ (bump b b') v :=
    (((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.sub contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.add contDiff_id).div_const _))).differentiable one_ne_zero _
  have hmax : IsLocalMax (bump b b') v := Eventually.of_forall fun w => by
    rw [bump_one hbb hv]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  refine (((hasDerivAt_id v).const_add ((k : ℝ) * 2 + 1)).fun_mul hb'.hasDerivAt).congr_deriv ?_
  simp [bump_one hbb hv, hmax.deriv_eq_zero]

/-- Equal heights in the middle belong to one curve and one parameter. -/
theorem height_eq_height {b b' : ℝ} (hb : b < 1) (hbb : b < b') {k l : ℕ} {v w : ℝ}
    (hv : |v| ≤ b) (hw : |w| ≤ b) (h : height b b' k v = height b b' l w) : k = l ∧ v = w := by
  rw [height, height, bump_one hbb hv, bump_one hbb hw] at h
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have h1 : ((k : ℝ) < l + 1) ∧ (l : ℝ) < k + 1 := ⟨by linarith, by linarith⟩
  have e : k = l := by
    have a : k < l + 1 := by exact_mod_cast h1.1
    have c : l < k + 1 := by exact_mod_cast h1.2
    omega
  subst e
  exact ⟨rfl, by linarith⟩

/-- Where a picture agrees with a cylinder over a cable its places do not change. -/
theorem deriv_place_eq_zero {T : Knot.Tube L} {X : Type} (C : RotatedCurves T X)
    {m : Fin n → ℕ} {x : X} {u : ℝ}
    (h : ∀ᶠ v in 𝓝 u, ∀ z, (z, C.time x v) ∈ C.carrier → z ∈ (alternatingCable T m).carrier) :
    deriv (C.place x) u = 0 := by
  set F : Set ℝ := range fun a : Parallel m => copyRadius (a.2 : ℕ)
  have hev : ∀ᶠ v in 𝓝 u, C.place x v ∈ F := by
    filter_upwards [h] with v hv
    obtain ⟨a, t, ha⟩ := (mem_alternatingCable_iff T m _).1
      (hv (C.map x (0, v)).1 ⟨x, (0, v), rfl⟩)
    exact ⟨a, (Complex.ofReal_injective (T.injective ha).2.1).symm⟩
  have hfin : (F \ {C.place x u}).Finite := (finite_range _).subset sdiff_subset
  have hev' : ∀ᶠ v in 𝓝 u, C.place x v ∈ (F \ {C.place x u})ᶜ :=
    (C.contDiff_place x).continuous.continuousAt.eventually
      (hfin.isClosed.isOpen_compl.mem_nhds fun hm => hm.2 rfl)
  have e : C.place x =ᶠ[𝓝 u] fun _ => C.place x u := by
    filter_upwards [hev, hev'] with v h1 h2
    by_contra hne
    exact h2 ⟨h1, hne⟩
  exact e.deriv_eq.trans (deriv_const _ _)

/-- Between cables the places of a picture change only at times away from `0` and `1`. -/
theorem exists_deriv_place_eq_zero {T : Knot.Tube L} {X : Type} (C : RotatedCurves T X)
    {m m' : Fin n → ℕ} (S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m'))
    (hS : S.carrier = C.carrier) :
    ∃ b < (1 / 2 : ℝ), ∀ x u, b < |C.time x u - 1 / 2| → deriv (C.place x) u = 0 := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  refine ⟨1 / 2 - min ε ε', by linarith [lt_min hε hε'], fun x u hu => ?_⟩
  have hm₁ := min_le_left ε ε'
  have hm₂ := min_le_right ε ε'
  rcases lt_abs.1 hu with h | h
  · refine deriv_place_eq_zero C (m := m') ?_
    filter_upwards [(C.contDiff_time x).continuous.continuousAt.eventually_const_lt
      (show 1 - ε' < C.time x u by linarith)] with v hv z hz
    exact ((ht _ hv).1 z).1 (hS ▸ hz)
  · refine deriv_place_eq_zero C (m := m) ?_
    filter_upwards [(C.contDiff_time x).continuous.continuousAt.eventually_lt_const
      (show C.time x u < ε by linarith)] with v hv z hz
    exact ((hb _ hv).1 z).1 (hS ▸ hz)

/-- A function with zero derivative on a half line keeps its value there. -/
theorem eq_of_deriv_eq_zero {p : ℝ → ℝ} (hp : Differentiable ℝ p) {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ u ∈ interior s, deriv p u = 0) {P : ℝ} (hP : ∃ v ∈ s, p v = P) :
    ∀ u ∈ s, p u = P := by
  obtain ⟨v, hv, rfl⟩ := hP
  intro u hu
  have hc := hp.continuous.continuousOn (s := s)
  rcases le_total u v with h | h
  · exact le_antisymm
      ((monotoneOn_of_deriv_nonneg hs hc hp.differentiableOn fun w hw => (hd w hw).ge) hu hv h)
      ((antitoneOn_of_deriv_nonpos hs hc hp.differentiableOn fun w hw => (hd w hw).le) hu hv h)
  · exact le_antisymm
      ((antitoneOn_of_deriv_nonpos hs hc hp.differentiableOn fun w hw => (hd w hw).le) hv hu h)
      ((monotoneOn_of_deriv_nonneg hs hc hp.differentiableOn fun w hw => (hd w hw).ge) hv hu h)

/-- Normal form of one curve: in the parameter `θ` it is a reference curve outside a segment, and
on it the times of both stay within `b` of `1 / 2`. -/
theorem exists_parameter {T : Knot.Tube L} {X : Type} (C : RotatedCurves T X)
    {P₀ P₁ D₀ D₁ : X → ℝ} (hC : C.HasEnds P₀ P₁ D₀ D₁) {b₀ b : ℝ} (h₀ : 0 ≤ b₀) (hb₀ : b₀ < b)
    (hb : 1 / 8 ≤ b) (hstraight : ∀ x u, b₀ < |C.time x u - 1 / 2| → deriv (C.place x) u = 0)
    (x : X) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ u, 0 < deriv θ u) ∧ Function.Surjective θ ∧
      ∀ u, |C.time x u - 1 / 2| ≤ b ∧ |θ u| ≤ b ∨
        b < |θ u| ∧ |C.time x u - 1 / 2| = |θ u| ∧
          C.place x u = referencePlace (P₀ x) (P₁ x) (θ u) ∧
          C.time x u = referenceTime (D₀ x) (D₁ x) (θ u) := by
  obtain ⟨hD₀, hD₁, hbot, htop⟩ := hC x
  have hf : ContDiff ℝ ∞ fun u => C.time x u - 1 / 2 :=
    (C.contDiff_time x).sub contDiff_const
  have hder : ∀ u, b₀ < |C.time x u - 1 / 2| →
      deriv (fun u => C.time x u - 1 / 2) u ≠ 0 := fun u hu => by
    rw [deriv_sub_const]
    exact (C.regular x u).resolve_left (not_not_intro (hstraight x u hu))
  have hprop : Tendsto (fun u => |C.time x u - 1 / 2|) (cocompact ℝ) atTop :=
    tendsto_atTop_mono (fun u => (by
      linarith [abs_sub_abs_le_abs_sub (C.time x u) (1 / 2), abs_of_pos (one_half_pos (α := ℝ))] :
        |C.time x u| - 1 / 2 ≤ |C.time x u - 1 / 2|))
      (tendsto_atTop_add_const_right _ (-(1 / 2)) (C.proper x))
  obtain ⟨θ, l, r, hθ, hθ', hsurj, hl, hr, hin, hright, hleft⟩ := exists_straightening hf h₀ hb₀
    hder hprop hD₀ hD₁ (hbot.mono fun u h => h.2) (htop.mono fun u h => h.2)
  have hmono := strictMono_of_deriv_pos hθ'
  refine ⟨θ, hθ, hθ', hsurj, fun u => ?_⟩
  by_cases hu : u ∈ Icc l r
  · exact Or.inl ⟨hin u hu, abs_le.2 ⟨hl ▸ hmono.monotone hu.1, hr ▸ hmono.monotone hu.2⟩⟩
  have hd := (C.contDiff_place x).differentiable (by simp)
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hu | hu
  · have hθu : θ u < -b := hl ▸ hmono hu
    have habs : ∀ v ≤ l, |C.time x v - 1 / 2| = -θ v := fun v hv => by
      have h1 : |D₀ x| = 1 := by rcases mul_self_eq_one_iff.1 hD₀ with h | h <;> simp [h]
      rw [hleft v hv, abs_neg, abs_mul, h1, one_mul,
        abs_of_nonpos (by linarith [hmono.monotone hv])]
    refine Or.inr ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [habs u hu.le, abs_of_neg (by linarith)], ?_, ?_⟩
    · rw [referencePlace_of_le (by linarith)]
      refine eq_of_deriv_eq_zero hd (convex_Iic l) (fun v hv => hstraight x v ?_) ?_ u hu.le
      · rw [interior_Iic] at hv
        rw [habs v (le_of_lt hv)]
        linarith [hmono hv]
      · exact ((eventually_le_atBot l).and hbot).exists.imp fun v h => ⟨h.1, h.2.1⟩
    · rw [referenceTime_of_le (by linarith)]
      linarith [hleft u hu.le]
  · have hθu : b < θ u := hr ▸ hmono hu
    have habs : ∀ v, r ≤ v → |C.time x v - 1 / 2| = θ v := fun v hv => by
      have h1 : |D₁ x| = 1 := by rcases mul_self_eq_one_iff.1 hD₁ with h | h <;> simp [h]
      rw [hright v hv, abs_mul, h1, one_mul, abs_of_nonneg (by linarith [hmono.monotone hv])]
    refine Or.inr ⟨by rw [abs_of_pos (by linarith)]; exact hθu,
      by rw [habs u hu.le, abs_of_pos (by linarith)], ?_, ?_⟩
    · rw [referencePlace_of_ge (by linarith)]
      refine eq_of_deriv_eq_zero hd (convex_Ici r) (fun v hv => hstraight x v ?_) ?_ u hu.le
      · rw [interior_Ici] at hv
        rw [habs v (le_of_lt hv)]
        linarith [hmono hv]
      · exact ((eventually_ge_atTop r).and htop).exists.imp fun v h => ⟨h.1, h.2.1⟩
    · rw [referenceTime_of_ge (by linarith)]
      linarith [hright u hu.le]

/-- A motion carries the curves over one component onto lifted reference curves. -/
theorem exists_motion_to_reference {T : Knot.Tube L} {X : Type} [Finite X]
    (C : RotatedCurves T X) {P₀ P₁ D₀ D₁ : X → ℝ} (hC : C.HasEnds P₀ P₁ D₀ D₁) {b₀ b b' : ℝ}
    (h₀ : 0 ≤ b₀) (hb₀ : b₀ < b) (hb : 1 / 8 ≤ b) (hbb : b < b') (hb' : b' < 1 / 2)
    (hstraight : ∀ x u, b₀ < |C.time x u - 1 / 2| → deriv (C.place x) u = 0)
    {e : X → ℕ} (he : Function.Injective e) (k : Fin n) :
    ∃ φ : DiscMotion, φ.toFun 1 '' C.points k = {p | ∃ x v, C.comp x = k ∧
      referencePoint b b' (e x) (P₀ x) (P₁ x) (D₀ x) (D₁ x) v = p} := by
  choose θ hθ hθ' hsurj hcase using fun x : {x : X // C.comp x = k} =>
    exists_parameter C hC h₀ hb₀ hb hstraight x.1
  set H : {x : X // C.comp x = k} → ℝ → ℝ := fun x u => height b b' (e x.1) (θ x u) with hH
  have hHc : ∀ x, ContDiff ℝ ∞ (H x) := fun x => (contDiff_height _ _ _).comp (hθ x)
  set δ : ℝ := 1 / 2 - b' with hδdef
  have hδ : 0 < δ := sub_pos.2 hb'
  have hband : ∀ {τ : ℝ}, τ ∉ Icc δ (1 - δ) → b' < |τ - 1 / 2| := fun {τ} h => by
    refine not_le.1 fun h' => h ?_
    obtain ⟨h1, h2⟩ := abs_le.1 h'
    exact ⟨by linarith, by linarith⟩
  have hfar : ∀ x : {x : X // C.comp x = k}, ∀ u, b' < |C.time x.1 u - 1 / 2| →
      b < |θ x u| ∧ b' < |θ x u| := fun x u hu => by
    rcases hcase x u with ⟨h, -⟩ | ⟨h, h', -⟩
    · linarith
    · exact ⟨h, h' ▸ hu⟩
  have hRex : ∃ R, ∀ (x : {x : X // C.comp x = k}) u, R ≤ |u| → 1 < |C.time x.1 u| := by
    choose R hR using fun x : {x : X // C.comp x = k} =>
      (Filter.hasBasis_cocompact.eventually_iff).1
        ((C.proper x.1).eventually (eventually_gt_atTop 1))
    obtain ⟨M, hM⟩ := (isCompact_iUnion fun x => (hR x).1).isBounded.subset_closedBall 0
    refine ⟨M + 1, fun x u hu => (hR x).2 fun h => ?_⟩
    have := mem_closedBall_zero_iff.1 (hM (mem_iUnion.2 ⟨x, h⟩))
    rw [Real.norm_eq_abs] at this
    linarith
  obtain ⟨R, hR⟩ := hRex
  have hR' : ∀ (x : {x : X // C.comp x = k}) u, R ≤ |u| → b' < |C.time x.1 u - 1 / 2| :=
    fun x u hu => by
      have := hR x u hu
      have := abs_sub_abs_le_abs_sub (C.time x.1 u) (1 / 2)
      rw [abs_of_pos (one_half_pos (α := ℝ))] at this
      linarith
  have hnotIn : ∀ {τ : ℝ}, 1 < |τ| → τ ∉ Icc (δ / 2) (1 - δ / 2) := fun {τ} h hm => by
    obtain ⟨h1, h2⟩ := hm
    rw [abs_of_pos (by linarith)] at h
    linarith
  have hsub : ∀ {x y : {x : X // C.comp x = k}}, x.1 = y.1 → x = y := fun h => Subtype.ext h
  -- first lift, then move
  set lift : {x : X // C.comp x = k} → ℝ → ℝ → ℂ × ℝ := fun x s u =>
    ((C.place x.1 u : ℂ) + ((s * H x u : ℝ) : ℂ) * Complex.I, C.time x.1 u) with hlift
  set slide : {x : X // C.comp x = k} → ℝ → ℝ → ℂ × ℝ := fun x s u =>
    ((((1 - s) * C.place x.1 u + s * referencePlace (P₀ x) (P₁ x) (θ x u) : ℝ) : ℂ) +
        (H x u : ℂ) * Complex.I,
      (1 - s) * C.time x.1 u + s * referenceTime (D₀ x) (D₁ x) (θ x u)) with hslide
  have hCinj : ∀ {x y : {x : X // C.comp x = k}} {u v : ℝ}, C.place x.1 u = C.place y.1 v →
      C.time x.1 u = C.time y.1 v → x = y ∧ u = v := fun {x y u v} h h' => by
    obtain ⟨h1, h2⟩ := C.injective x.1 y.1 u v (x.2.trans y.2.symm) h h'
    exact ⟨hsub h1, h2⟩
  obtain ⟨φ, hφ⟩ := exists_discMotion_of_curves lift
    (fun x => ((Complex.ofRealCLM.contDiff.comp ((C.contDiff_place x.1).comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul ((hHc x).comp contDiff_snd))).mul
        contDiff_const)).prodMk ((C.contDiff_time x.1).comp contDiff_snd))
    (fun s hs x y u v h => hCinj (by simpa [hlift] using congrArg (fun p => p.1.re) h)
      (congrArg Prod.snd h))
    (fun x s hs u h => by
      have hd : HasDerivAt (lift x s) (((deriv (C.place x.1) u : ℝ) : ℂ) +
          ((s * deriv (H x) u : ℝ) : ℂ) * Complex.I, deriv (C.time x.1) u) u :=
        ((((C.contDiff_place x.1).differentiable (by simp) u).hasDerivAt.ofReal_comp).fun_add
          ((((hHc x).differentiable (by simp) u).hasDerivAt.const_mul s).ofReal_comp.mul_const
            Complex.I)).prodMk ((C.contDiff_time x.1).differentiable (by simp) u).hasDerivAt
      rw [hd.deriv] at h
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
      exact (C.regular x.1 u).elim (fun h => h (by simpa using congrArg Complex.re h1))
        fun h => h h2)
    hδ
    (fun x u s hs hout s' hs' => by
      have h0 : H x u = 0 := by
        rw [hH]
        simp [height, bump_zero hbb (hfar x u (hband hout)).2.le]
      simp [hlift, h0])
    (fun x u hu s hs => hnotIn (hR x u hu))
  obtain ⟨χ, hχ⟩ := exists_discMotion_of_curves slide
    (fun x => by
      have hP : ContDiff ℝ ∞ fun v => referencePlace (P₀ x) (P₁ x) v :=
        contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
          (contDiff_const.mul contDiff_id)))
      have hT : ContDiff ℝ ∞ fun v => referenceTime (D₀ x) (D₁ x) v :=
        (contDiff_const.add (contDiff_const.mul (contDiff_id.mul
          (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))))).add
          (contDiff_const.mul (contDiff_id.neg.mul (Real.smoothTransition.contDiff.comp
            (contDiff_const.mul contDiff_id).neg)))
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - q.1 := contDiff_const.sub contDiff_fst
      exact ((Complex.ofRealCLM.contDiff.comp ((h1.mul ((C.contDiff_place x.1).comp
        contDiff_snd)).add (contDiff_fst.mul ((hP.comp (hθ x)).comp contDiff_snd)))).add
        ((Complex.ofRealCLM.contDiff.comp ((hHc x).comp contDiff_snd)).mul
          contDiff_const)).prodMk ((h1.mul ((C.contDiff_time x.1).comp contDiff_snd)).add
          (contDiff_fst.mul ((hT.comp (hθ x)).comp contDiff_snd))))
    (fun s hs x y u v h => by
      have him : H x u = H y v := by simpa [hslide] using congrArg (fun p => p.1.im) h
      have hre := congrArg (fun p => p.1.re) h
      simp only [hslide, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
      have ht := congrArg Prod.snd h
      simp only [hslide] at ht
      have hmid : ∀ (z : {x : X // C.comp x = k}) w, |C.time z.1 w - 1 / 2| ≤ b ∧ |θ z w| ≤ b →
          |((1 - s) * C.time z.1 w + s * referenceTime (D₀ z) (D₁ z) (θ z w)) - 1 / 2| ≤ b := by
        intro z w hw
        obtain ⟨a1, a2⟩ := abs_le.1 hw.1
        obtain ⟨c1, c2⟩ := abs_le.1 (abs_referenceTime_le (hC z.1).1 (hC z.1).2.1 hw.2)
        rw [abs_le]
        constructor <;> nlinarith [hs.1, hs.2]
      rcases hcase x u with hu | ⟨hu, hu', hpu, htu⟩ <;>
        rcases hcase y v with hv | ⟨hv, hv', hpv, htv⟩
      · obtain ⟨h1, h2⟩ := height_eq_height (by linarith) hbb hu.2 hv.2 him
        obtain rfl := hsub (he h1)
        exact ⟨rfl, (strictMono_of_deriv_pos (hθ' x)).injective h2⟩
      · have := hmid x u hu
        rw [ht, ← htv,
          show (1 - s) * C.time y.1 v + s * C.time y.1 v = C.time y.1 v by ring] at this
        linarith
      · have := hmid y v hv
        rw [← ht, ← htu, show (1 - s) * C.time x.1 u + s * C.time x.1 u = C.time x.1 u by ring]
          at this
        linarith
      · rw [← hpu, ← hpv] at hre
        rw [← htu, ← htv] at ht
        exact hCinj (by linarith) (by linarith))
    (fun x s hs u h => by
      have hP : Differentiable ℝ fun v => referencePlace (P₀ x) (P₁ x) v :=
        (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff (n := 1).comp
          (contDiff_const.mul contDiff_id)))).differentiable one_ne_zero
      have hT : Differentiable ℝ fun v => referenceTime (D₀ x) (D₁ x) v :=
        ((contDiff_const.add (contDiff_const.mul (contDiff_id.mul
          (Real.smoothTransition.contDiff (n := 1).comp (contDiff_const.mul contDiff_id))))).add
          (contDiff_const.mul (contDiff_id.neg.mul (Real.smoothTransition.contDiff.comp
            (contDiff_const.mul contDiff_id).neg)))).differentiable one_ne_zero
      have hdθ := ((hθ x).differentiable (by simp) u).hasDerivAt
      have hd := ((((C.contDiff_place x.1).differentiable (by simp) u).hasDerivAt.const_mul
          (1 - s)).fun_add (((hP _).hasDerivAt.comp u hdθ).const_mul s)).ofReal_comp.fun_add
        ((((hHc x).differentiable (by simp) u).hasDerivAt.ofReal_comp).mul_const Complex.I)
          |>.prodMk ((((C.contDiff_time x.1).differentiable (by simp) u).hasDerivAt.const_mul
          (1 - s)).fun_add (((hT _).hasDerivAt.comp u hdθ).const_mul s))
      have hd' : HasDerivAt (slide x s) _ u := hd
      rw [hd'.deriv] at h
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
      have him : deriv (H x) u = 0 := by simpa using congrArg Complex.im h1
      have hre := congrArg Complex.re h1
      rcases le_or_gt |θ x u| b with hu | hu
      · -- in the middle the height increases
        rw [show H x = height b b' (e x.1) ∘ θ x from rfl,
          ((hasDerivAt_height hbb _ hu).comp u hdθ).deriv, one_mul] at him
        exact (hθ' x u).ne' him
      · -- outside nothing moves
        have hnear : ∀ᶠ w in 𝓝 u, referencePlace (P₀ x) (P₁ x) (θ x w) = C.place x.1 w ∧
            referenceTime (D₀ x) (D₁ x) (θ x w) = C.time x.1 w := by
          filter_upwards [((hθ x).continuous.abs.continuousAt).eventually_const_lt hu] with w hw
          rcases hcase x w with ⟨-, h⟩ | ⟨-, -, h1, h2⟩
          · exact absurd h (not_le.2 hw)
          · exact ⟨h1.symm, h2.symm⟩
        have e1 := ((hP _).hasDerivAt.comp u hdθ).congr_of_eventuallyEq
          (hnear.mono fun w h => h.1.symm)
        have e2 := ((hT _).hasDerivAt.comp u hdθ).congr_of_eventuallyEq
          (hnear.mono fun w h => h.2.symm)
        simp only [← e1.deriv, ← e2.deriv] at hre h2
        refine (C.regular x.1 u).elim (fun h => h ?_) fun h => h (by linarith)
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, mul_zero, sub_zero,
          Complex.I_re, Complex.I_im, mul_one, add_zero, Complex.zero_re] at hre
        linarith)
    hδ
    (fun x u s hs hout s' hs' => by
      rcases hcase x u with hu | ⟨hu, hu', hp, ht⟩
      · exfalso
        obtain ⟨a1, a2⟩ := abs_le.1 hu.1
        obtain ⟨c1, c2⟩ := abs_le.1 (abs_referenceTime_le (hC x.1).1 (hC x.1).2.1 hu.2)
        have h1 := hband hout
        simp only [hslide] at h1
        rcases lt_abs.1 h1 with h1 | h1 <;> nlinarith [hs.1, hs.2]
      · simp only [hslide, ← hp, ← ht]
        ring_nf)
    (fun x u hu s hs => by
      rcases hcase x u with hv | ⟨-, -, -, ht⟩
      · linarith [hR' x u hu]
      · simp only [hslide, ← ht]
        rw [show (1 - s) * C.time x.1 u + s * C.time x.1 u = C.time x.1 u by ring]
        exact hnotIn (hR x u hu))
  refine ⟨φ.trans χ, ?_⟩
  have key : ∀ (x : {x : X // C.comp x = k}) u, (φ.trans χ).toFun 1 (C.point x.1 u) =
      referencePoint b b' (e x.1) (P₀ x) (P₁ x) (D₀ x) (D₁ x) (θ x u) := fun x u => by
    have e0 : C.point x.1 u = lift x 0 u := by simp [hlift, RotatedCurves.point]
    have e1 : lift x 1 u = slide x 0 u := by simp [hlift, hslide]
    show χ.toFun 1 (φ.toFun 1 _) = _
    rw [e0, hφ, e1, hχ]
    simp only [hslide, hH, referencePoint, sub_self, zero_mul, zero_add, one_mul]
    exact Prod.ext (Complex.ext (by simp) (by simp)) rfl
  ext p
  constructor
  · rintro ⟨_, ⟨x, u, hx, rfl⟩, rfl⟩
    exact ⟨x, _, hx, (key ⟨x, hx⟩ u).symm⟩
  · rintro ⟨x, v, hx, rfl⟩
    obtain ⟨u, rfl⟩ := hsurj ⟨x, hx⟩ v
    exact ⟨_, ⟨x, u, hx, rfl⟩, key ⟨x, hx⟩ u⟩

/-- **Pictures with the same ends.**  Two cobordisms between alternating cables swept out by
curves with the same ends, component by component, are isotopic. -/
theorem isotopicB_of_hasEnds {T : Knot.Tube L} {X : Type} [Finite X]
    (C C' : RotatedCurves T X) {m m' : Fin n → ℕ}
    (S S' : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m'))
    (hS : S.carrier = C.carrier) (hS' : S'.carrier = C'.carrier) (hcomp : C'.comp = C.comp)
    {P₀ P₁ D₀ D₁ : X → ℝ} (hC : C.HasEnds P₀ P₁ D₀ D₁) (hC' : C'.HasEnds P₀ P₁ D₀ D₁) :
    S.IsotopicB S' := by
  obtain ⟨c, hc, hst⟩ := exists_deriv_place_eq_zero C S hS
  obtain ⟨c', hc', hst'⟩ := exists_deriv_place_eq_zero C' S' hS'
  set b₀ := max (max c c') (1 / 8)
  have hb₀ : b₀ < 1 / 2 := max_lt (max_lt hc hc') (by norm_num)
  have h₀ : 1 / 8 ≤ b₀ := le_max_right _ _
  obtain ⟨b, hb₀b, hb⟩ := exists_between hb₀
  obtain ⟨b', hbb, hb'⟩ := exists_between hb
  have hle : c ≤ b₀ ∧ c' ≤ b₀ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  cases nonempty_fintype X
  let E : X → ℕ := fun x => (Fintype.equivFin X x : ℕ)
  have hE : Function.Injective E := Fin.val_injective.comp (Fintype.equivFin X).injective
  choose φ hφ using exists_motion_to_reference C hC (by linarith) hb₀b (h₀.trans hb₀b.le) hbb hb'
    (fun x u h => hst x u (hle.1.trans_lt h)) hE
  choose φ' hφ' using exists_motion_to_reference C' hC' (by linarith) hb₀b (h₀.trans hb₀b.le)
    hbb hb' (fun x u h => hst' x u (hle.2.trans_lt h)) hE
  refine DiscMotion.isotopicB T (fun k => (φ k).trans (φ' k).symm) S S' C hS ?_
  rw [hS', C'.carrier_eq_turnedSet]
  refine congrArg (turnedSet T) (funext fun k => ?_)
  show C'.points k = (fun p => (φ' k).invFun 1 ((φ k).toFun 1 p)) '' C.points k
  rw [← image_image ((φ' k).invFun 1), hφ, ← hcomp, ← hφ', image_image]
  simp only [(φ' k).left_inv, image_id']

end FoamCat.KirbyColour

end
