import Canon.Lemmas.Knot.KinkEdges

/-!
# Two kinked circles side by side

A family of plane diagrams with two components and two crossings: the kinked curve with height
factor `c 0` and, moved by `3` along the first axis, the kinked curve with height factor `c 1`.
Each component passes twice over its crossing, `(0, 0)` or `(3, 0)`, and is cut by it into an
upper loop and a lower loop, so the diagram has four edges.  The crossing of the component `i`
has the sign `-1` when `c i` is positive and `+1` when it is negative, with the legs of the kinked
diagram with this height factor.

## Main definitions

* `Khovanov.PlaneDiagram.twoKinks c hc`: the diagram.
* `Khovanov.PlaneDiagram.twoKinksEdge c hc i β`: the upper loop (`β = true`) and the lower loop
  of the component `i`.

## Main results

* `Khovanov.PlaneDiagram.twoKinksEdge_injective`, `Khovanov.PlaneDiagram.exists_eq_twoKinksEdge`:
  these are four different edges, and there is no other edge.
* `Khovanov.PlaneDiagram.twoKinks_legOn_iff_of_pos`, `Khovanov.PlaneDiagram.twoKinks_legOn_iff_of_neg`:
  the edges of the four legs at a crossing.
-/

noncomputable section

namespace Khovanov.PlaneDiagram

open Set Real

/-- The component `i` of two kinked circles side by side: the kinked curve with height factor
`c i`, moved by `3 i` along the first axis. -/
def twoKinksMap (c : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((sin (2 * π * t) * cos (2 * π * t) + 3 * ((i : ℕ) : ℝ), sin (2 * π * t)),
    c i * cos (2 * π * t))

/-- The velocity of the plane projection of a component of two kinked circles. -/
theorem deriv_twoKinksMap_fst (c : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    deriv (fun t => (twoKinksMap c i t).1) t =
      (2 * π * (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2), 2 * π * cos (2 * π * t)) := by
  have h : HasDerivAt (fun t => (twoKinksMap c i t).1)
      (cos (2 * π * t) * (2 * π) * cos (2 * π * t) +
        sin (2 * π * t) * (-sin (2 * π * t) * (2 * π)), cos (2 * π * t) * (2 * π)) t :=
    (((hasDerivAt_two_pi_mul t).sin.mul (hasDerivAt_two_pi_mul t).cos).add_const _).prodMk
      (hasDerivAt_two_pi_mul t).sin
  rw [h.deriv]
  ext <;> simp only <;> ring

/-- Points of two kinked circles over one point of the plane lie on one component, over one
point of the kinked curve. -/
theorem twoKinksMap_fst_eq {c : Fin 2 → ℝ} {i j : Fin 2} {s t : ℝ}
    (h : (twoKinksMap c i s).1 = (twoKinksMap c j t).1) :
    i = j ∧ (kinkMap (c i) s).1 = (kinkMap (c i) t).1 := by
  have h1 : sin (2 * π * s) * cos (2 * π * s) + 3 * ((i : ℕ) : ℝ) =
      sin (2 * π * t) * cos (2 * π * t) + 3 * ((j : ℕ) : ℝ) := congrArg Prod.fst h
  have h2 : sin (2 * π * s) = sin (2 * π * t) := congrArg Prod.snd h
  have hs := sin_sq_add_cos_sq (2 * π * s)
  have ht := sin_sq_add_cos_sq (2 * π * t)
  have hij : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      norm_num at h1
      nlinarith [sq_nonneg (sin (2 * π * s) - cos (2 * π * s)),
        sq_nonneg (sin (2 * π * t) + cos (2 * π * t))]
    · exfalso
      norm_num at h1
      nlinarith [sq_nonneg (sin (2 * π * s) + cos (2 * π * s)),
        sq_nonneg (sin (2 * π * t) - cos (2 * π * t))]
    · rfl
  subst hij
  exact ⟨rfl, Prod.ext (by simpa [kinkMap] using h1) h2⟩

/-- Two distinct points of two kinked circles over one point of the plane lie on one component,
at the angles `0` and `π` in some order. -/
theorem twoKinksMap_double {c : Fin 2 → ℝ} {i j : Fin 2} {s t : ℝ}
    (h : (twoKinksMap c i s).1 = (twoKinksMap c j t).1)
    (hne : twoKinksMap c i s ≠ twoKinksMap c j t) :
    i = j ∧ sin (2 * π * s) = 0 ∧ sin (2 * π * t) = 0 ∧ cos (2 * π * t) = -cos (2 * π * s) ∧
      (cos (2 * π * s) = 1 ∨ cos (2 * π * s) = -1) := by
  obtain ⟨rfl, h'⟩ := twoKinksMap_fst_eq h
  refine ⟨rfl, kinkMap_double h' fun e => hne ?_⟩
  have e1 : sin (2 * π * s) = sin (2 * π * t) := congrArg (·.1.2) e
  have e2 : c i * cos (2 * π * s) = c i * cos (2 * π * t) := congrArg (·.2) e
  have e3 : sin (2 * π * s) * cos (2 * π * s) = sin (2 * π * t) * cos (2 * π * t) :=
    congrArg (·.1.1) e
  unfold twoKinksMap
  rw [e3, e1, e2]

/-- Two kinked circles side by side, with the height factors `c 0` and `c 1`: two components,
each with one crossing, over `(0, 0)` and over `(3, 0)`. -/
def twoKinks (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) : PlaneDiagram where
  n := 2
  toFun := twoKinksMap c
  smooth i := by unfold twoKinksMap; fun_prop
  periodic i t := by
    simp only [twoKinksMap, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  eq i j s t h := by
    obtain ⟨rfl, -⟩ := twoKinksMap_fst_eq (congrArg Prod.fst h)
    exact ⟨rfl, exists_int_of_sin_eq_of_cos_eq (congrArg (·.1.2) h)
      (mul_left_cancel₀ (hc i) (congrArg (·.2) h))⟩
  deriv_ne_zero i t := by
    rw [deriv_twoKinksMap_fst]
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hc0 : cos (2 * π * t) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (by positivity)
      · exact h
    have hs := sin_sq_add_cos_sq (2 * π * t)
    rw [hc0] at h1 hs
    nlinarith [pi_pos]
  no_triple i j k s t u h h' := by
    by_contra hn
    push Not at hn
    obtain ⟨rfl, -, ht0, ht, -⟩ := twoKinksMap_double h hn.1
    obtain ⟨rfl, -, hu0, hu, -⟩ := twoKinksMap_double h' hn.2.1
    apply hn.2.2
    simp only [twoKinksMap, ht, hu, ht0, hu0]
  transverse i j s t h hne := by
    obtain ⟨rfl, hs0, ht0, hct, hcs⟩ := twoKinksMap_double h hne
    rw [deriv_twoKinksMap_fst, deriv_twoKinksMap_fst, hs0, ht0, hct]
    rcases hcs with hc1 | hc1 <;> rw [hc1]
    · exact ne_of_lt (by nlinarith [pi_pos])
    · exact ne_of_gt (by nlinarith [pi_pos])
  finite := ((Set.finite_singleton ((0 : ℝ), (0 : ℝ))).insert ((3 : ℝ), (0 : ℝ))).subset
    fun x ⟨i, _, s, t, hs, ht, hne⟩ => by
      obtain ⟨-, hs0, -, -, -⟩ := twoKinksMap_double (hs.trans ht.symm) hne
      rw [← hs]
      fin_cases i <;> simp [twoKinksMap, hs0]

variable {c : Fin 2 → ℝ} {hc : ∀ i, c i ≠ 0}

/-- A point of a component of two kinked circles is a crossing exactly when its second
coordinate is zero. -/
theorem twoKinks_mem_crossings_iff {i : Fin 2} {t : ℝ} :
    ((twoKinks c hc).toFun i t).1 ∈ (twoKinks c hc).crossings ↔ sin (2 * π * t) = 0 := by
  constructor
  · rintro ⟨i', j', s', t', hs, ht, hne⟩
    obtain ⟨-, hs0, -, -, -⟩ := twoKinksMap_double (hs.trans ht.symm) hne
    have : sin (2 * π * s') = sin (2 * π * t) := congrArg Prod.snd hs
    rw [← this]
    exact hs0
  · intro h0
    have h1 : sin (2 * π * (t + 1 / 2)) = 0 := by
      rw [mul_add, show 2 * π * (1 / 2 : ℝ) = π by ring, sin_add_pi, h0, neg_zero]
    have h2 : cos (2 * π * (t + 1 / 2)) = -cos (2 * π * t) := by
      rw [mul_add, show 2 * π * (1 / 2 : ℝ) = π by ring, cos_add_pi]
    refine ⟨i, i, t, t + 1 / 2, rfl, ?_, fun e => ?_⟩
    · show (twoKinksMap c i (t + 1 / 2)).1 = (twoKinksMap c i t).1
      simp only [twoKinksMap, h0, h1, zero_mul]
    · have e2 : c i * cos (2 * π * t) = c i * cos (2 * π * (t + 1 / 2)) := congrArg Prod.snd e
      rw [h2] at e2
      have hcos : cos (2 * π * t) = 0 := by
        have := mul_left_cancel₀ (hc i) e2
        linarith
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [h0, hcos] at this
      norm_num at this

/-- The crossing of the component `i` of two kinked circles. -/
theorem twoKinks_crossing_mem (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) (i : Fin 2) :
    ((3 * ((i : ℕ) : ℝ), 0) : ℝ × ℝ) ∈ (twoKinks c hc).crossings := by
  have h := (twoKinks_mem_crossings_iff (c := c) (hc := hc) (i := i) (t := 0)).2 (by simp)
  have e : ((twoKinks c hc).toFun i 0).1 = (3 * ((i : ℕ) : ℝ), 0) := by
    show (twoKinksMap c i 0).1 = _
    simp [twoKinksMap]
  rwa [e] at h

/-- The crossings of two kinked circles are numbered by their components. -/
def twoKinksCrossingEquiv (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) :
    Fin 2 ≃ (twoKinks c hc).crossings :=
  Equiv.ofBijective (fun i => ⟨(3 * ((i : ℕ) : ℝ), 0), twoKinks_crossing_mem c hc i⟩) <| by
    constructor
    · intro i j h
      have h1 : 3 * ((i : ℕ) : ℝ) = 3 * ((j : ℕ) : ℝ) := congrArg (fun x => x.1.1) h
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) h1)
    · rintro ⟨x, i, j, s, t, hs, ht, hne⟩
      obtain ⟨-, hs0, -, -, -⟩ := twoKinksMap_double (hs.trans ht.symm) hne
      refine ⟨i, Subtype.ext ?_⟩
      show ((3 * ((i : ℕ) : ℝ), 0) : ℝ × ℝ) = x
      rw [← hs]
      show _ = (twoKinksMap c i s).1
      simp [twoKinksMap, hs0]

/-- The crossing number `i` of two kinked circles is the point `(3 i, 0)`. -/
theorem coe_twoKinksCrossingEquiv (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) (i : Fin 2) :
    (twoKinksCrossingEquiv c hc i : ℝ × ℝ) = (3 * ((i : ℕ) : ℝ), 0) := rfl

/-- Every component of two kinked circles passes through a crossing. -/
theorem twoKinks_free_eq_empty (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) :
    {i : Fin (twoKinks c hc).n | ∀ t, ((twoKinks c hc).toFun i t).1 ∉ (twoKinks c hc).crossings}
      = ∅ := by
  ext i
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨0, twoKinks_mem_crossings_iff.2 (by simp)⟩

/-- A point of a component of two kinked circles whose second coordinate is not zero is not a
crossing. -/
theorem twoKinks_not_mem_crossings {i : Fin 2} {t : ℝ} (h : sin (2 * π * t) ≠ 0) :
    ((twoKinks c hc).toFun i t).1 ∉ (twoKinks c hc).crossings :=
  fun hm => h (twoKinks_mem_crossings_iff.1 hm)

/-- The upper loop (`β = true`) and the lower loop (`β = false`) of the component `i` of two
kinked circles: the edges through the points at the parameters `1 / 4` and `3 / 4`. -/
def twoKinksEdge (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) (i : Fin 2) : Bool → (twoKinks c hc).Edge
  | true => ConnectedComponents.mk ⟨((twoKinks c hc).toFun i (1 / 4)).1,
      (twoKinks c hc).proj_mem_image i _, twoKinks_not_mem_crossings
        (sin_two_pi_mul_pos (by norm_num) (by norm_num)).ne'⟩
  | false => ConnectedComponents.mk ⟨((twoKinks c hc).toFun i (3 / 4)).1,
      (twoKinks c hc).proj_mem_image i _, twoKinks_not_mem_crossings
        (sin_two_pi_mul_neg (by norm_num) (by norm_num)).ne⟩

/-- The sine and the cosine of `2 π t` at the fractional part of `t`. -/
theorem sin_cos_two_pi_mul_fract (t : ℝ) :
    sin (2 * π * Int.fract t) = sin (2 * π * t) ∧ cos (2 * π * Int.fract t) = cos (2 * π * t) := by
  rw [Int.fract, show 2 * π * (t - ⌊t⌋) = 2 * π * t - ⌊t⌋ * (2 * π) by ring,
    sin_sub_int_mul_two_pi, cos_sub_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- The points of the component `j` with positive second coordinate make up its upper loop. -/
theorem mk_eq_twoKinksEdge_true_iff {i j : Fin 2} {t : ℝ} (h : sin (2 * π * t) ≠ 0) :
    (ConnectedComponents.mk ⟨((twoKinks c hc).toFun i t).1, (twoKinks c hc).proj_mem_image i t,
      twoKinks_not_mem_crossings h⟩ : (twoKinks c hc).Edge) = twoKinksEdge c hc j true ↔
      i = j ∧ 0 < sin (2 * π * t) := by
  have h0 : ((twoKinks c hc).toFun j 0).1 ∈ (twoKinks c hc).crossings :=
    twoKinks_mem_crossings_iff.2 (by simp)
  have h1 : ((twoKinks c hc).toFun j (1 / 2)).1 ∈ (twoKinks c hc).crossings :=
    twoKinks_mem_crossings_iff.2 (by rw [show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi])
  have hab : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      ((twoKinks c hc).toFun j s).1 ∉ (twoKinks c hc).crossings := fun s hs =>
    twoKinks_not_mem_crossings (sin_two_pi_mul_pos hs.1 hs.2).ne'
  rw [twoKinksEdge, mk_eq_mk_arc_iff h0 h1 hab (s := 1 / 4) ⟨by norm_num, by norm_num⟩]
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨rfl, -⟩ := twoKinksMap_fst_eq (show (twoKinksMap c j s).1 = (twoKinksMap c i t).1 from e)
    have e2 : sin (2 * π * s) = sin (2 * π * t) := congrArg Prod.snd e
    exact ⟨rfl, e2 ▸ sin_two_pi_mul_pos hs.1 hs.2⟩
  · rintro ⟨rfl, hpos⟩
    obtain ⟨hs, hc'⟩ := sin_cos_two_pi_mul_fract t
    have ht0 : 0 < Int.fract t := by
      rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
      · rw [← hs, ← h0] at hpos
        simp at hpos
      · exact h0
    have ht1 : Int.fract t < 1 / 2 := by
      by_contra hge
      rcases (not_lt.1 hge).eq_or_lt with heq | hlt
      · rw [← hs, ← heq, show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi] at hpos
        exact lt_irrefl _ hpos
      · rw [← hs] at hpos
        exact lt_asymm hpos (sin_two_pi_mul_neg hlt (Int.fract_lt_one t))
    exact ⟨Int.fract t, ⟨ht0, ht1⟩, by
      show (twoKinksMap c i (Int.fract t)).1 = (twoKinksMap c i t).1
      simp only [twoKinksMap, hs, hc']⟩

/-- The points of the component `j` with negative second coordinate make up its lower loop. -/
theorem mk_eq_twoKinksEdge_false_iff {i j : Fin 2} {t : ℝ} (h : sin (2 * π * t) ≠ 0) :
    (ConnectedComponents.mk ⟨((twoKinks c hc).toFun i t).1, (twoKinks c hc).proj_mem_image i t,
      twoKinks_not_mem_crossings h⟩ : (twoKinks c hc).Edge) = twoKinksEdge c hc j false ↔
      i = j ∧ sin (2 * π * t) < 0 := by
  have h0 : ((twoKinks c hc).toFun j (1 / 2)).1 ∈ (twoKinks c hc).crossings :=
    twoKinks_mem_crossings_iff.2 (by rw [show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi])
  have h1 : ((twoKinks c hc).toFun j 1).1 ∈ (twoKinks c hc).crossings :=
    twoKinks_mem_crossings_iff.2 (by rw [mul_one, sin_two_pi])
  have hab : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      ((twoKinks c hc).toFun j s).1 ∉ (twoKinks c hc).crossings := fun s hs =>
    twoKinks_not_mem_crossings (sin_two_pi_mul_neg hs.1 hs.2).ne
  rw [twoKinksEdge, mk_eq_mk_arc_iff h0 h1 hab (s := 3 / 4) ⟨by norm_num, by norm_num⟩]
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨rfl, -⟩ := twoKinksMap_fst_eq (show (twoKinksMap c j s).1 = (twoKinksMap c i t).1 from e)
    have e2 : sin (2 * π * s) = sin (2 * π * t) := congrArg Prod.snd e
    exact ⟨rfl, e2 ▸ sin_two_pi_mul_neg hs.1 hs.2⟩
  · rintro ⟨rfl, hneg⟩
    obtain ⟨hs, hc'⟩ := sin_cos_two_pi_mul_fract t
    have ht1 : 1 / 2 < Int.fract t := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with heq | hlt
      · rw [← hs, heq, show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi] at hneg
        exact lt_irrefl _ hneg
      · rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
        · rw [← hs, ← h0] at hneg
          simp at hneg
        · rw [← hs] at hneg
          exact lt_asymm hneg (sin_two_pi_mul_pos h0 hlt)
    exact ⟨Int.fract t, ⟨ht1, Int.fract_lt_one t⟩, by
      show (twoKinksMap c i (Int.fract t)).1 = (twoKinksMap c i t).1
      simp only [twoKinksMap, hs, hc']⟩

/-- The four loops of two kinked circles are different edges. -/
theorem twoKinksEdge_injective {i j : Fin 2} {β γ : Bool}
    (h : twoKinksEdge c hc i β = twoKinksEdge c hc j γ) : i = j ∧ β = γ := by
  have hpos : 0 < sin (2 * π * (1 / 4)) := sin_two_pi_mul_pos (by norm_num) (by norm_num)
  have hneg : sin (2 * π * (3 / 4)) < 0 := sin_two_pi_mul_neg (by norm_num) (by norm_num)
  cases β <;> cases γ
  · exact ⟨((mk_eq_twoKinksEdge_false_iff hneg.ne).1 h).1, rfl⟩
  · exact absurd ((mk_eq_twoKinksEdge_true_iff hneg.ne).1 h).2 (not_lt.2 hneg.le)
  · exact absurd ((mk_eq_twoKinksEdge_false_iff hpos.ne').1 h).2 (not_lt.2 hpos.le)
  · exact ⟨((mk_eq_twoKinksEdge_true_iff hpos.ne').1 h).1, rfl⟩

/-- Two kinked circles have no other edge than the four loops. -/
theorem exists_eq_twoKinksEdge (E : (twoKinks c hc).Edge) :
    ∃ i β, E = twoKinksEdge c hc i β := by
  obtain ⟨⟨x, hx, hx'⟩, rfl⟩ := ConnectedComponents.surjective_coe E
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
  have ht : sin (2 * π * t) ≠ 0 := fun h0 => hx' (twoKinks_mem_crossings_iff.2 h0)
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨i, false, (mk_eq_twoKinksEdge_false_iff ht).2 ⟨rfl, h⟩⟩
  · exact ⟨i, true, (mk_eq_twoKinksEdge_true_iff ht).2 ⟨rfl, h⟩⟩

/-- At a parameter `p` of the crossing of the component `i`, the leg in the direction `e` with
`e * cos (2 π p) > 0` lies on the upper loop. -/
theorem twoKinks_legOn_true {i : Fin 2} {p : ℝ} (hp : sin (2 * π * p) = 0) {e : SignType}
    (h : 0 < (e : ℝ) * cos (2 * π * p)) :
    (twoKinks c hc).LegOn i p e (twoKinksEdge c hc i true) := by
  refine ⟨1 / 4, by norm_num, fun δ hδ => ?_⟩
  have hδ' : 0 < sin (2 * π * δ) := sin_two_pi_mul_pos hδ.1 (by linarith [hδ.2])
  have hs : 0 < sin (2 * π * (p + e * δ)) := by
    rw [sin_two_pi_mul_add hp]
    obtain rfl | rfl | rfl := e.trichotomy
    · rw [SignType.coe_neg_one] at h ⊢
      rw [show 2 * π * (-1 * δ) = -(2 * π * δ) by ring, sin_neg]
      nlinarith
    · simp at h
    · rw [SignType.coe_one] at h ⊢
      rw [one_mul] at h ⊢
      exact mul_pos h hδ'
  exact ⟨⟨(twoKinks c hc).proj_mem_image i _, twoKinks_not_mem_crossings hs.ne'⟩,
    (mk_eq_twoKinksEdge_true_iff hs.ne').2 ⟨rfl, hs⟩⟩

/-- At a parameter `p` of the crossing of the component `i`, the leg in the direction `e` with
`e * cos (2 π p) < 0` lies on the lower loop. -/
theorem twoKinks_legOn_false {i : Fin 2} {p : ℝ} (hp : sin (2 * π * p) = 0) {e : SignType}
    (h : (e : ℝ) * cos (2 * π * p) < 0) :
    (twoKinks c hc).LegOn i p e (twoKinksEdge c hc i false) := by
  refine ⟨1 / 4, by norm_num, fun δ hδ => ?_⟩
  have hδ' : 0 < sin (2 * π * δ) := sin_two_pi_mul_pos hδ.1 (by linarith [hδ.2])
  have hs : sin (2 * π * (p + e * δ)) < 0 := by
    rw [sin_two_pi_mul_add hp]
    obtain rfl | rfl | rfl := e.trichotomy
    · rw [SignType.coe_neg_one] at h ⊢
      rw [show 2 * π * (-1 * δ) = -(2 * π * δ) by ring, sin_neg]
      nlinarith
    · simp at h
    · rw [SignType.coe_one] at h ⊢
      rw [one_mul] at h ⊢
      exact mul_neg_of_neg_of_pos h hδ'
  exact ⟨⟨(twoKinks c hc).proj_mem_image i _, twoKinks_not_mem_crossings hs.ne⟩,
    (mk_eq_twoKinksEdge_false_iff hs.ne).2 ⟨rfl, hs⟩⟩

/-- At a crossing of two kinked circles with over-strand at `p` and under-strand at `q`, the two
branches lie on one component, both parameters lie over its crossing, the height `c i cos (2 π p)`
of the over-strand is positive, and the under-strand lies at the opposite angle. -/
theorem twoKinks_isCrossing {x : ℝ × ℝ} {i j : Fin 2} {p q : ℝ}
    (h : (twoKinks c hc).IsCrossing x i p j q) :
    i = j ∧ sin (2 * π * p) = 0 ∧ sin (2 * π * q) = 0 ∧ cos (2 * π * q) = -cos (2 * π * p) ∧
      (cos (2 * π * p) = 1 ∨ cos (2 * π * p) = -1) ∧ 0 < c i * cos (2 * π * p) := by
  obtain ⟨hp, hq, hlt⟩ := h
  change (twoKinksMap c i p).1 = x at hp
  change (twoKinksMap c j q).1 = x at hq
  change c j * cos (2 * π * q) < c i * cos (2 * π * p) at hlt
  obtain ⟨rfl, hp0, hq0, hqp, hcp⟩ := twoKinksMap_double (hp.trans hq.symm) (fun e => by
    have e2 : c i * cos (2 * π * p) = c j * cos (2 * π * q) := congrArg Prod.snd e
    rw [e2] at hlt
    exact lt_irrefl _ hlt)
  refine ⟨rfl, hp0, hq0, hqp, hcp, ?_⟩
  rw [hqp] at hlt
  linarith

/-- The crossing of a component of two kinked circles with positive height factor has the sign
`-1`. -/
theorem twoKinks_crossingSign_of_pos {x : ℝ × ℝ} {i j : Fin 2} {p q : ℝ} (hc' : 0 < c i)
    (h : (twoKinks c hc).IsCrossing x i p j q) : (twoKinks c hc).crossingSign i p j q = -1 := by
  obtain ⟨rfl, hp0, hq0, hqp, hcp, hpos⟩ := twoKinks_isCrossing h
  have hp1 : cos (2 * π * p) = 1 := by
    rcases hcp with h1 | h1
    · exact h1
    · rw [h1] at hpos
      linarith
  show SignType.sign ((deriv (fun t => (twoKinksMap c i t).1) p).1 *
    (deriv (fun t => (twoKinksMap c i t).1) q).2 - (deriv (fun t => (twoKinksMap c i t).1) p).2 *
      (deriv (fun t => (twoKinksMap c i t).1) q).1) = -1
  rw [deriv_twoKinksMap_fst, deriv_twoKinksMap_fst, hp0, hq0, hqp, hp1, sign_eq_neg_one_iff]
  nlinarith [pi_pos]

/-- The crossing of a component of two kinked circles with negative height factor has the sign
`+1`. -/
theorem twoKinks_crossingSign_of_neg {x : ℝ × ℝ} {i j : Fin 2} {p q : ℝ} (hc' : c i < 0)
    (h : (twoKinks c hc).IsCrossing x i p j q) : (twoKinks c hc).crossingSign i p j q = 1 := by
  obtain ⟨rfl, hp0, hq0, hqp, hcp, hpos⟩ := twoKinks_isCrossing h
  have hp1 : cos (2 * π * p) = -1 := by
    rcases hcp with h1 | h1
    · rw [h1] at hpos
      linarith
    · exact h1
  show SignType.sign ((deriv (fun t => (twoKinksMap c i t).1) p).1 *
    (deriv (fun t => (twoKinksMap c i t).1) q).2 - (deriv (fun t => (twoKinksMap c i t).1) p).2 *
      (deriv (fun t => (twoKinksMap c i t).1) q).1) = 1
  rw [deriv_twoKinksMap_fst, deriv_twoKinksMap_fst, hp0, hq0, hqp, hp1, sign_eq_one_iff]
  nlinarith [pi_pos]

/-- A crossing of two kinked circles is the crossing of the component of its two branches, with
the sign `-1` when the height factor of the component is positive and `+1` otherwise. -/
theorem twoKinks_isCrossing_eq {x : ℝ × ℝ} {i j : Fin 2} {p q : ℝ}
    (h : (twoKinks c hc).IsCrossing x i p j q) :
    x = twoKinksCrossingEquiv c hc i ∧
      (twoKinks c hc).crossingSign i p j q = if 0 < c i then -1 else 1 := by
  obtain ⟨-, hp0, -, -, -, -⟩ := twoKinks_isCrossing h
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    show (twoKinksMap c i p).1 = (3 * ((i : ℕ) : ℝ), 0)
    simp only [twoKinksMap, hp0, zero_mul, zero_add]
  · by_cases hpos : 0 < c i
    · rw [if_pos hpos, twoKinks_crossingSign_of_pos hpos h]
    · rw [if_neg hpos,
        twoKinks_crossingSign_of_neg (lt_of_le_of_ne (not_lt.1 hpos) (hc i)) h]

/-- The four legs at the crossing of a component of two kinked circles with positive height
factor, for any choice of the parameters `p` of the over-strand and `q` of the under-strand: the
under-strand comes in along the upper loop and goes out along the lower loop, and the over-strand
comes in along the lower loop and goes out along the upper loop. -/
theorem twoKinks_legOn_iff_of_pos {x : ℝ × ℝ} {i j : Fin 2} {p q : ℝ} (hc' : 0 < c i)
    (h : (twoKinks c hc).IsCrossing x i p j q) (E : (twoKinks c hc).Edge) :
    ((twoKinks c hc).LegOn j q (-1) E ↔ E = twoKinksEdge c hc i true) ∧
      ((twoKinks c hc).LegOn j q 1 E ↔ E = twoKinksEdge c hc i false) ∧
      ((twoKinks c hc).LegOn i p (-1) E ↔ E = twoKinksEdge c hc i false) ∧
      ((twoKinks c hc).LegOn i p 1 E ↔ E = twoKinksEdge c hc i true) := by
  obtain ⟨rfl, hp0, hq0, hqp, hcp, hpos⟩ := twoKinks_isCrossing h
  have hp1 : cos (2 * π * p) = 1 := by
    rcases hcp with h1 | h1
    · exact h1
    · rw [h1] at hpos
      linarith
  have hq1 : cos (2 * π * q) = -1 := by rw [hqp, hp1]
  have h1 : (twoKinks c hc).LegOn i q (-1) (twoKinksEdge c hc i true) :=
    twoKinks_legOn_true hq0 (by rw [hq1]; simp)
  have h2 : (twoKinks c hc).LegOn i q 1 (twoKinksEdge c hc i false) :=
    twoKinks_legOn_false hq0 (by rw [hq1]; simp)
  have h3 : (twoKinks c hc).LegOn i p (-1) (twoKinksEdge c hc i false) :=
    twoKinks_legOn_false hp0 (by rw [hp1]; simp)
  have h4 : (twoKinks c hc).LegOn i p 1 (twoKinksEdge c hc i true) :=
    twoKinks_legOn_true hp0 (by rw [hp1]; simp)
  exact ⟨⟨fun hE => hE.unique h1, fun hE => hE ▸ h1⟩, ⟨fun hE => hE.unique h2, fun hE => hE ▸ h2⟩,
    ⟨fun hE => hE.unique h3, fun hE => hE ▸ h3⟩, ⟨fun hE => hE.unique h4, fun hE => hE ▸ h4⟩⟩

/-- The four legs at the crossing of a component of two kinked circles with negative height
factor, for any choice of the parameters `p` of the over-strand and `q` of the under-strand: the
under-strand comes in along the lower loop and goes out along the upper loop, and the over-strand
comes in along the upper loop and goes out along the lower loop. -/
theorem twoKinks_legOn_iff_of_neg {x : ℝ × ℝ} {i j : Fin 2} {p q : ℝ} (hc' : c i < 0)
    (h : (twoKinks c hc).IsCrossing x i p j q) (E : (twoKinks c hc).Edge) :
    ((twoKinks c hc).LegOn j q (-1) E ↔ E = twoKinksEdge c hc i false) ∧
      ((twoKinks c hc).LegOn j q 1 E ↔ E = twoKinksEdge c hc i true) ∧
      ((twoKinks c hc).LegOn i p (-1) E ↔ E = twoKinksEdge c hc i true) ∧
      ((twoKinks c hc).LegOn i p 1 E ↔ E = twoKinksEdge c hc i false) := by
  obtain ⟨rfl, hp0, hq0, hqp, hcp, hpos⟩ := twoKinks_isCrossing h
  have hp1 : cos (2 * π * p) = -1 := by
    rcases hcp with h1 | h1
    · rw [h1] at hpos
      linarith
    · exact h1
  have hq1 : cos (2 * π * q) = 1 := by rw [hqp, hp1, neg_neg]
  have h1 : (twoKinks c hc).LegOn i q (-1) (twoKinksEdge c hc i false) :=
    twoKinks_legOn_false hq0 (by rw [hq1]; simp)
  have h2 : (twoKinks c hc).LegOn i q 1 (twoKinksEdge c hc i true) :=
    twoKinks_legOn_true hq0 (by rw [hq1]; simp)
  have h3 : (twoKinks c hc).LegOn i p (-1) (twoKinksEdge c hc i true) :=
    twoKinks_legOn_true hp0 (by rw [hp1]; simp)
  have h4 : (twoKinks c hc).LegOn i p 1 (twoKinksEdge c hc i false) :=
    twoKinks_legOn_false hp0 (by rw [hp1]; simp)
  exact ⟨⟨fun hE => hE.unique h1, fun hE => hE ▸ h1⟩, ⟨fun hE => hE.unique h2, fun hE => hE ▸ h2⟩,
    ⟨fun hE => hE.unique h3, fun hE => hE ▸ h3⟩, ⟨fun hE => hE.unique h4, fun hE => hE ▸ h4⟩⟩

/-- The crossing of a component of two kinked circles with positive height factor: the branch at
`t = 0` passes over the branch at `t = 1 / 2`. -/
theorem twoKinks_isCrossing_of_pos {i : Fin 2} (hc' : 0 < c i) :
    (twoKinks c hc).IsCrossing (3 * ((i : ℕ) : ℝ), 0) i 0 i (1 / 2) := by
  have hh : 2 * π * (1 / 2 : ℝ) = π := by ring
  refine ⟨?_, ?_, ?_⟩
  · show (twoKinksMap c i 0).1 = _
    simp [twoKinksMap]
  · show (twoKinksMap c i (1 / 2)).1 = _
    simp only [twoKinksMap, hh, sin_pi, zero_mul, zero_add]
  · show (twoKinksMap c i (1 / 2)).2 < (twoKinksMap c i 0).2
    simp only [twoKinksMap, hh, cos_pi, mul_zero, cos_zero]
    linarith

/-- The crossing of a component of two kinked circles with negative height factor: the branch at
`t = 1 / 2` passes over the branch at `t = 0`. -/
theorem twoKinks_isCrossing_of_neg {i : Fin 2} (hc' : c i < 0) :
    (twoKinks c hc).IsCrossing (3 * ((i : ℕ) : ℝ), 0) i (1 / 2) i 0 := by
  have hh : 2 * π * (1 / 2 : ℝ) = π := by ring
  refine ⟨?_, ?_, ?_⟩
  · show (twoKinksMap c i (1 / 2)).1 = _
    simp only [twoKinksMap, hh, sin_pi, zero_mul, zero_add]
  · show (twoKinksMap c i 0).1 = _
    simp [twoKinksMap]
  · show (twoKinksMap c i 0).2 < (twoKinksMap c i (1 / 2)).2
    simp only [twoKinksMap, hh, cos_pi, mul_zero, cos_zero]
    linarith

/-- The numbering of the edges of two kinked circles that gives the loop `β` of the component
`i` the number `lab i β`. -/
def twoKinksLabel (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) (lab : Fin 2 → Bool → ℕ)
    (E : (twoKinks c hc).Edge) : ℕ :=
  lab (Classical.choose (exists_eq_twoKinksEdge E))
    (Classical.choose (Classical.choose_spec (exists_eq_twoKinksEdge E)))

/-- The number of a loop of two kinked circles. -/
theorem twoKinksLabel_twoKinksEdge (lab : Fin 2 → Bool → ℕ) (i : Fin 2) (β : Bool) :
    twoKinksLabel c hc lab (twoKinksEdge c hc i β) = lab i β := by
  obtain ⟨h1, h2⟩ := twoKinksEdge_injective
    (Classical.choose_spec (Classical.choose_spec (exists_eq_twoKinksEdge (twoKinksEdge c hc i β))))
  exact (congrArg₂ lab h1 h2).symm

/-- A numbering of the four loops by different numbers gives different numbers to different
edges of two kinked circles. -/
theorem twoKinksLabel_injective {lab : Fin 2 → Bool → ℕ}
    (h : ∀ i β j γ, lab i β = lab j γ → i = j ∧ β = γ) :
    Function.Injective (twoKinksLabel c hc lab) := by
  intro E E' e
  obtain ⟨i, β, rfl⟩ := exists_eq_twoKinksEdge E
  obtain ⟨j, γ, rfl⟩ := exists_eq_twoKinksEdge E'
  rw [twoKinksLabel_twoKinksEdge, twoKinksLabel_twoKinksEdge] at e
  obtain ⟨rfl, rfl⟩ := h i β j γ e
  rfl

end Khovanov.PlaneDiagram
