import Canon.Lemmas.Links3.Hyperbolic.PlaneProduct
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.CentreTriangles
import Canon.Published3.Hyperbolic.CirclePattern

/-!
# Circle patterns

The patterns of the proofs have conditions on the graph as well, and they bound the product of the
normal vectors of two planes that are apart.  That leaves open which sides of the planes are
disjoint.  On the graphs of the proofs it is the same for all pairs: the planes or their opposites
are an official orthogonal circle pattern.

## Main definition and results

* `Published3.Links.CirclePattern.IsPatternGraph`: the conditions on the graph.
* `Published3.Links.CirclePattern.isPattern_iff`: the patterns of the proofs and the official ones.
-/

namespace Published3.Links.CirclePattern

open Canon.CirclePattern Published3.Hyperbolic Published3.Links.OrientedPlane
open _root_.Hyperbolic (Wall UpperHalfSpace)

/-! ### Pairs of planes -/

section Wall

variable {u v w : Wall}

/-- The product of the opposite planes. -/
theorem inner_neg_neg : u.neg.inner v.neg = u.inner v := by
  simp only [Wall.inner, Wall.neg, map_neg, neg_mul_neg]

/-- The product with the opposite plane. -/
theorem inner_neg_right : u.inner v.neg = -u.inner v := by
  simp only [Wall.inner, Wall.neg, mul_neg, neg_mul, Complex.neg_re]
  ring

/-- Planes of product at most `-1` that are not opposite have functions with a sum that is nowhere
zero. -/
theorem value_add_ne_zero (h : u.inner v ≤ -1) (hne : v ≠ u.neg) (p : UpperHalfSpace) :
    u.value p + v.value p ≠ 0 := by
  intro h0
  have hp := p.t_pos
  have hB : Complex.normSq (u.b + v.b) = (u.a + v.a) * (u.d + v.d) + 2 * (1 + u.inner v) := by
    have hu := u.normal
    have hv := v.normal
    simp only [Wall.inner, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at hu hv ⊢
    linear_combination hu + hv
  have key : (u.a + v.a) * (p.t * (u.value p + v.value p)) =
      Complex.normSq ((u.a + v.a : ℝ) * p.z + (u.b + v.b)) + ((u.a + v.a) * p.t) ^ 2 -
        2 * (1 + u.inner v) := by
    have hp' := hp.ne'
    have h1 := hB
    simp only [Wall.value, Wall.coordN, Wall.coordW, Wall.coordD, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im] at h1 ⊢
    field_simp
    linear_combination -h1
  rw [h0, mul_zero, mul_zero] at key
  have h1 := Complex.normSq_nonneg ((u.a + v.a : ℝ) * p.z + (u.b + v.b))
  have ha : u.a + v.a = 0 := by
    have h2 : ((u.a + v.a) * p.t) ^ 2 = 0 := by nlinarith [sq_nonneg ((u.a + v.a) * p.t)]
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)).resolve_right hp.ne'
  have hb : u.b + v.b = 0 := by
    have h2 : Complex.normSq ((u.a + v.a : ℝ) * p.z + (u.b + v.b)) = 0 := by
      nlinarith [sq_nonneg ((u.a + v.a) * p.t)]
    simpa [ha] using h2
  have ha' := eq_neg_of_add_eq_zero_right ha
  have hb' := eq_neg_of_add_eq_zero_right hb
  have hd : (u.d + v.d) * (1 / p.t) = 0 := by
    rw [← h0, Wall.value, Wall.value, ha', hb', map_neg, neg_mul, neg_mul,
      Complex.neg_re, Wall.coordD]
    ring
  exact hne (Wall.ext ha' hb' (eq_neg_of_add_eq_zero_right
    ((mul_eq_zero.1 hd).resolve_right (one_div_pos.2 hp).ne')))

/-- For such planes the sum has a constant sign. -/
theorem value_add_pos_or_neg (h : u.inner v ≤ -1) (hne : v ≠ u.neg) :
    (∀ p, 0 < u.value p + v.value p) ∨ ∀ p, u.value p + v.value p < 0 := by
  let o : UpperHalfSpace := .mk 0 1 one_pos
  rcases (value_add_ne_zero h hne o).lt_or_gt with ho | ho
  · refine Or.inr fun p => ?_
    have h' := Wall.value_add_pos (u := u.neg) (v := v.neg) p (inner_neg_neg.trans_le h) (o := o)
      (by rw [Wall.value_neg, Wall.value_neg]; linarith)
    rw [Wall.value_neg, Wall.value_neg] at h'
    linarith
  · exact Or.inl fun p => Wall.value_add_pos p h ho

/-- Two pairs with a common plane have the same sign, if the other two planes do not meet at an
acute angle. -/
theorem not_value_add_neg (h : u.inner w ≤ 0) (huv : ∀ p, 0 < u.value p + v.value p)
    (hvw : ∀ p, v.value p + w.value p < 0) : False := by
  obtain ⟨p, hp, -⟩ := w.exists_value_eq_zero (.mk 0 1 one_pos)
  obtain ⟨q, hq, k, hk, hval⟩ := u.exists_value_eq_zero p
  have h1 : 0 < u.value p := by linarith [huv p, hvw p]
  have h2 : w.value q = k * (-u.inner w * u.value p) := by rw [hval, hp]; ring
  have h3 : 0 ≤ w.value q := h2 ▸ mul_nonneg hk.le (mul_nonneg (neg_nonneg.2 h) h1.le)
  linarith [huv q, hvw q]

end Wall

/-! ### Patterns -/

variable {F : Type*} {D : SimpleGraph F} {κ : F → Bool} {wall : F → Wall}

/-- The conditions on the graph of a pattern of the proofs: neighbours have different colours, the
shaded vertices have three neighbours, any two of which have a further neighbour in common, and
different ones have at most two neighbours in common. -/
structure IsPatternGraph (D : SimpleGraph F) (κ : F → Bool) : Prop where
  /-- Neighbours have different colours. -/
  colour_ne : ∀ {u v}, D.Adj u v → κ u ≠ κ v
  /-- A shaded vertex has three neighbours. -/
  ncard_neighbours : ∀ {v}, κ v = true → {a | D.Adj v a}.ncard = 3
  /-- Two shaded vertices have at most two neighbours in common. -/
  encard_common : ∀ {v w}, v ≠ w → κ v = true → κ w = true →
    {a | D.Adj v a ∧ D.Adj w a}.encard ≤ 2
  /-- Two neighbours of a shaded vertex have a further neighbour in common. -/
  exists_opposite : ∀ {v a b}, κ v = true → D.Adj v a → D.Adj v b → a ≠ b →
    ∃ w, w ≠ v ∧ D.Adj w a ∧ D.Adj w b

/-- The planes of two vertices that are not neighbours are not opposite. -/
theorem ne_neg (h : IsPattern D κ wall) {v₀ : F} (h₀ : κ v₀ = true) {u v : F} (huv : u ≠ v)
    (hn : ¬ D.Adj u v) : wall v ≠ (wall u).neg := by
  intro he
  -- every other vertex is a neighbour of both
  have hadj : ∀ w, w ≠ u → w ≠ v → D.Adj w u ∧ D.Adj w v := fun w hwu hwv => by
    have h1 : (wall w).inner (wall v) = -(wall w).inner (wall u) := he ▸ inner_neg_right
    by_cases h2 : D.Adj w u <;> by_cases h3 : D.Adj w v
    · exact ⟨h2, h3⟩
    · have := h.inner_le hwv h3
      rw [h1, h.inner_eq_zero h2] at this
      norm_num at this
    · have := h.inner_le hwu h2
      rw [h.inner_eq_zero h3] at h1
      linarith
    · have := h.inner_le hwu h2
      have := h.inner_le hwv h3
      linarith
  -- so the two vertices are shaded
  obtain ⟨x, hx, hxuv⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := {u, v})
    (t := {a | D.Adj v₀ a}) (by rw [Set.ncard_pair huv, h.ncard_neighbours h₀]; norm_num)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxuv
  have hκ : κ x = false := eq_false_of_ne_true (h₀ ▸ (h.colour_ne hx).symm)
  obtain ⟨hxu, hxv⟩ := hadj x hxuv.1 hxuv.2
  have hu : κ u = true := eq_true_of_ne_false (hκ ▸ (h.colour_ne hxu).symm)
  have hv : κ v = true := eq_true_of_ne_false (hκ ▸ (h.colour_ne hxv).symm)
  obtain ⟨a, hua, hva⟩ := h.exists_not_adj hu hv huv
  exact hva (hadj a hua.ne' fun e => hn (e ▸ hua)).2.symm

/-- If the sum of the functions of two planes that are apart is positive, so is the sum for every
pair with one of them. -/
theorem value_add_pos (h : IsPattern D κ wall) {v₀ : F} (h₀ : κ v₀ = true) {u v w : F}
    (hvw : v ≠ w) (hn : ¬ D.Adj v w)
    (hpos : ∀ p, 0 < (wall u).value p + (wall v).value p) (p : UpperHalfSpace) :
    0 < (wall v).value p + (wall w).value p := by
  rcases eq_or_ne u w with rfl | huw
  · rw [add_comm]
    exact hpos p
  refine (value_add_pos_or_neg (h.inner_le hvw hn) (ne_neg h h₀ hvw hn)).elim (· p) fun hneg =>
    (not_value_add_neg ?_ hpos hneg).elim
  by_cases ha : D.Adj u w
  · exact (h.inner_eq_zero ha).le
  · exact (h.inner_le huw ha).trans (by norm_num)

/-- If there is a shaded vertex and the sum of the functions is positive for a shaded and a plain
vertex that are not neighbours, then the planes are an official pattern. -/
theorem isCirclePattern_of_pos (h : IsPattern D κ wall) {w a : F} (hw : κ w = true)
    (ha : κ a = false) (hpos : ∀ p, 0 < (wall w).value p + (wall a).value p) :
    IsCirclePattern D fun v => planeEquiv (wall v) := by
  -- every vertex has the colour of one of the two
  have hpos' : ∀ p, 0 < (wall a).value p + (wall w).value p := fun p => by
    rw [add_comm]
    exact hpos p
  have hex : ∀ x, ∃ s, ∀ p, 0 < (wall s).value p + (wall x).value p := fun x => by
    rcases eq_or_ne w x with rfl | hwx
    · exact ⟨a, hpos'⟩
    rcases eq_or_ne a x with rfl | hax
    · exact ⟨w, hpos⟩
    cases hx : κ x
    · exact ⟨a, value_add_pos h hw hax (fun e => h.colour_ne e (ha.trans hx.symm)) hpos⟩
    · exact ⟨w, value_add_pos h hw hwx (fun e => h.colour_ne e (hw.trans hx.symm)) hpos'⟩
  refine ⟨fun u v huv => h.inner_eq_zero huv, fun u v huv hn p => ?_⟩
  obtain ⟨s, hs⟩ := hex u
  have := value_add_pos h hw huv hn hs p
  rw [value_eq, value_eq] at this
  by_contra! hc
  linarith [hc.1, hc.2]

/-- The opposite planes of a pattern of the proofs are one. -/
theorem isPattern_neg (h : IsPattern D κ wall) : IsPattern D κ fun v => (wall v).neg :=
  { h with
    inner_eq_zero := fun huv => inner_neg_neg.trans (h.inner_eq_zero huv)
    inner_le := fun huv hn => inner_neg_neg.trans_le (h.inner_le huv hn) }

/-- An official pattern on a graph of the proofs is a pattern of the proofs. -/
theorem isPattern_of_isCirclePattern (hD : IsPatternGraph D κ)
    (h : IsCirclePattern D fun v => planeEquiv (wall v)) : IsPattern D κ wall :=
  { hD with
    inner_eq_zero := fun huv => h.orthogonal huv
    inner_le := fun huv hn => OrientedPlane.lorentzProduct_le_neg_one (h.disjoint huv hn) }

/-- **Circle patterns.**  If there is a shaded vertex, a pattern of the proofs is an official
orthogonal circle pattern, of the planes or of their opposites, on a graph with the conditions of
the proofs. -/
theorem isPattern_iff (hκ : ∃ v, κ v = true) : IsPattern D κ wall ↔ IsPatternGraph D κ ∧
    (IsCirclePattern D (fun v => planeEquiv (wall v)) ∨
      IsCirclePattern D fun v => planeEquiv (wall v).neg) := by
  refine ⟨fun h => ⟨⟨h.colour_ne, h.ncard_neighbours, h.encard_common, h.exists_opposite⟩, ?_⟩,
    fun ⟨hD, h⟩ => h.elim (isPattern_of_isCirclePattern hD) fun h => ?_⟩
  · obtain ⟨v, hv⟩ := hκ
    have hplain : ∀ {w a}, κ w = true → D.Adj w a → κ a = false := fun hw hwa =>
      eq_false_of_ne_true fun ha => h.colour_ne hwa (hw.trans ha.symm)
    -- a shaded vertex and a plain one that are not neighbours
    obtain ⟨x, y, z, hxy, -, -, he⟩ := Set.ncard_eq_three.1 (h.ncard_neighbours hv)
    have hx : D.Adj v x := he.symm.subset (by simp)
    have hy : D.Adj v y := he.symm.subset (by simp)
    obtain ⟨w, hwv, hwx, -⟩ := h.exists_opposite hv hx hy hxy
    have hw : κ w = true := eq_true_of_ne_false fun e =>
      h.colour_ne hwx (e.trans (hplain hv hx).symm)
    obtain ⟨a, hva, hwa⟩ := h.exists_not_adj hv hw hwv.symm
    have ha := hplain hv hva
    have hne : w ≠ a := fun e => by simp [e, ha] at hw
    refine (value_add_pos_or_neg (h.inner_le hne hwa) (ne_neg h hv hne hwa)).imp
      (isCirclePattern_of_pos h hw ha) fun hneg =>
        isCirclePattern_of_pos (isPattern_neg h) hw ha fun p => ?_
    rw [Wall.value_neg, Wall.value_neg]
    linarith [hneg p]
  · have hnn : ∀ u : Wall, u.neg.neg = u := fun u => Wall.ext (neg_neg _) (neg_neg _) (neg_neg _)
    simpa only [hnn] using isPattern_neg (isPattern_of_isCirclePattern hD h)

end Published3.Links.CirclePattern
