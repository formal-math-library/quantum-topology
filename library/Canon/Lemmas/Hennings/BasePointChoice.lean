/-
The Hennings evaluation of a plane diagram does not depend on the base points.
-/
import Canon.Hennings.Reading
import Canon.Lemmas.Hennings.BasePointMove
import Canon.Lemmas.Hennings.Reading

/-!
# The choice of the base points in the Hennings algorithm

A plane diagram of a link has many rotational Gauss codes: the base points of its components and
the numbering of its crossings are free.  Any two codes are related in the same way.  The passages
of a component read from another base point are the same ones, cut at the new base point and put
together in the other order, the half-turns being recounted; the crossings are renumbered; the
Whitney degrees and the signs of the crossings are the same.  Under the laws `S² x = G x G⁻¹` and
`λ (x y) = λ (S² y x)` the sum of the products of the beads is therefore the same for all of them.

## Main results

* `Hennings.IsTangentAngle.exists_eq_add`: two continuous angles of the tangent differ by a
  multiple of `2π`.
* `Hennings.exists_eq_append_of_periodic`: the points of a periodic set in two windows.
* `Hennings.IsRotationalGaussCode.exists_equiv`: two codes of a plane diagram.
* `Hennings.IsRotationalGaussCode.bracket_eq`: they have the same sum of products of beads.
-/

namespace Hennings

open Real Diagram HopfAlgebra

/-! ### Angles of the tangent -/

section Angle

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {θ θ' : ℝ → ℝ}

/-- Two continuous angles of the tangent of an immersed plane curve differ by a constant multiple
of `2π`. -/
theorem IsTangentAngle.exists_eq_add (h : IsTangentAngle γ θ) (h' : IsTangentAngle γ θ')
    (h0 : ∀ t, deriv γ t ≠ 0) : ∃ a : ℤ, ∀ t, θ' t = θ t + a * (2 * π) := by
  have h1 : ∀ t, ∃ a : ℤ, (a : ℝ) * (2 * π) = θ' t - θ t := fun t => by
    have h2 := smul_right_injective _ (norm_ne_zero_iff.2 (h0 t)) ((h.2 t).symm.trans (h'.2 t))
    have hc : cos (θ t) = cos (θ' t) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
    have hs : sin (θ t) = sin (θ' t) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h2
    rw [← cos_eq_one_iff, cos_sub, hc, hs, ← sq, ← sq, cos_sq_add_sin_sq]
  choose a ha using h1
  have hc : Continuous a := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    have : ((↑) : ℤ → ℝ) ∘ a = fun t => (θ' t - θ t) / (2 * π) := funext fun t => by
      rw [← ha t, mul_div_cancel_right₀ _ (by positivity)]
      rfl
    rw [this]
    exact (h'.1.sub h.1).div_const _
  refine ⟨a 0, fun t => ?_⟩
  rw [PreconnectedSpace.constant inferInstance hc (x := 0) (y := t), ha t]
  ring

/-- If the angle of the tangent of a closed plane curve grows by `2π W` along one turn, it grows
by `2π W N` along `N` turns from any point. -/
theorem IsTangentAngle.add_int_mul (h : IsTangentAngle γ θ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hp : Function.Periodic γ (2 * π)) {b : ℝ} {W : ℤ} (hW : θ (b + 2 * π) - θ b = 2 * π * W)
    (N : ℤ) (t : ℝ) : θ (t + N * (2 * π)) = θ t + ↑(W * N) * (2 * π) := by
  have h1 : IsTangentAngle γ fun t => θ (t + 2 * π) := by
    refine ⟨h.1.comp (continuous_add_const _), fun t => ?_⟩
    have h2 : deriv γ (t + 2 * π) = deriv γ t := by
      rw [← deriv_comp_add_const, funext hp]
    rw [← h2]
    exact h.2 _
  obtain ⟨a, ha⟩ := h.exists_eq_add h1 h0
  have haW : (a : ℝ) * (2 * π) = 2 * π * W := by rw [← hW, ha b, add_sub_cancel_left]
  have hper : Function.Periodic (fun t => θ t - W * t) (2 * π) := fun t => by
    simp only [ha t, haW]
    ring
  have h2 : θ (t + N * (2 * π)) - W * (t + N * (2 * π)) = θ t - W * t := hper.int_mul N t
  push_cast
  linear_combination h2

end Angle

/-! ### The points of a periodic set in two windows -/

/-- The points of a `2π`-periodic set between `b` and `b + 2π`, in increasing order, cut in two at
the right place, moved by multiples of `2π` and put together in the other order, are its points
between `b'` and `b' + 2π`. -/
theorem exists_eq_append_of_periodic {p : ℝ → Prop} (hp : Function.Periodic p (2 * π)) {b b' : ℝ}
    {l l' : List ℝ} (hl : l.Pairwise (· < ·)) (hl' : l'.Pairwise (· < ·))
    (hm : ∀ u, u ∈ l ↔ b ≤ u ∧ u < b + 2 * π ∧ p u)
    (hm' : ∀ u, u ∈ l' ↔ b' ≤ u ∧ u < b' + 2 * π ∧ p u) :
    ∃ (N : ℤ) (l₁ l₂ : List ℝ), l = l₁ ++ l₂ ∧
      l' = (l₂.map fun u => u + N * (2 * π)) ++ l₁.map fun u => u + ↑(N + 1) * (2 * π) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨m, ⟨hm1, hm2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico hpi b' b
  rw [zsmul_eq_mul] at hm1 hm2
  have hper : ∀ (N : ℤ) (u : ℝ), p (u + N * (2 * π)) ↔ p u := fun N u => by
    rw [hp.int_mul N u]
  refine ⟨-m, l.filter (· < b' + m * (2 * π)), l.filter (b' + m * (2 * π) ≤ ·), ?_, ?_⟩
  · refine hl.eq_of_mem_iff (List.pairwise_append.2 ⟨hl.filter _, hl.filter _, ?_⟩) fun u => ?_
    · intro u hu v hv
      simp only [List.mem_filter, decide_eq_true_eq] at hu hv
      exact hu.2.trans_le hv.2
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, ← and_or_left, lt_or_ge,
        and_true]
  · refine hl'.eq_of_mem_iff (List.pairwise_append.2 ⟨?_, ?_, ?_⟩) fun u => ?_
    · exact List.pairwise_map.2 ((hl.filter _).imp fun h => by simpa using h)
    · exact List.pairwise_map.2 ((hl.filter _).imp fun h => by simpa using h)
    · intro u hu v hv
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, hm] at hu hv
      obtain ⟨u, ⟨⟨hu1, hu2, -⟩, hu3⟩, rfl⟩ := hu
      obtain ⟨v, ⟨⟨hv1, hv2, -⟩, hv3⟩, rfl⟩ := hv
      push_cast
      linarith
    · simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, hm, hm']
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases lt_or_ge (u + m * (2 * π)) (b + 2 * π) with h4 | h4
        · exact .inl ⟨u + m * (2 * π), ⟨⟨by linarith, h4, (hper m u).2 h3⟩, by linarith⟩,
            by push_cast; ring⟩
        · refine .inr ⟨u + ↑(m - 1) * (2 * π), ⟨⟨?_, ?_, (hper _ u).2 h3⟩, ?_⟩, ?_⟩
          all_goals push_cast; linarith
      · rintro (⟨v, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩ | ⟨v, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩)
        · refine ⟨?_, ?_, (hper _ v).2 h3⟩
          all_goals push_cast; linarith
        · refine ⟨?_, ?_, (hper _ v).2 h3⟩
          all_goals push_cast; linarith

/-! ### Two codes of a plane diagram -/

section Codes

variable {n m m' : ℕ} {D : PlaneDiagram n} {b b' : Fin n → ℝ} {pos : Fin m → Bool}
  {pos' : Fin m' → Bool} {W W' : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}
  {code' : Fin n → List (Fin m' × Bool × ℤ)}

/-- Renumbering the crossings and adding full turns to all passages of a list does not change the
parity of the number of half-turns at a crossing. -/
theorem even_sum_map_sub (σ : Fin m ≃ Fin m') (a : ℤ) (c : Fin m)
    (l : List (Fin m × Bool × ℤ)) :
    Even ((((l.map fun p => (σ p.1, p.2.1, p.2.2 + 2 * a)).filter fun p => p.1 = σ c).map
      fun p => p.2.2).sum - ((l.filter fun p => p.1 = c).map fun p => p.2.2).sum) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hp : p.1 = c
    · simp only [List.map_cons, List.filter_cons, hp, decide_true, if_true, List.sum_cons]
      obtain ⟨r, hr⟩ := ih
      exact ⟨r + a, by linear_combination hr⟩
    · simpa [hp, List.filter_cons] using ih

/-- Two rotational Gauss codes of a plane diagram: the Whitney degrees are the same, the crossings
are renumbered, and the passages of every component are cut in two and put together in the other
order, with a full number of turns added to both parts. -/
theorem IsRotationalGaussCode.exists_equiv (hc : IsRotationalGaussCode D b pos W code)
    (hc' : IsRotationalGaussCode D b' pos' W' code') :
    W' = W ∧ ∃ σ : Fin m ≃ Fin m', (∀ c, pos' (σ c) = pos c) ∧
      ∀ i, ∃ (a : ℤ) (l₁ l₂ : List (Fin m × Bool × ℤ)), code i = l₁ ++ l₂ ∧
        code' i = (l₂.map fun p => (σ p.1, p.2.1, p.2.2 + 2 * a)) ++
          l₁.map fun p => (σ p.1, p.2.1, p.2.2 + 2 * (W i + a)) := by
  obtain ⟨θ, pt, par, hθ, hinj, hrange, hpar, hpos⟩ := hc
  obtain ⟨θ', pt', par', hθ', hinj', hrange', hpar', hpos'⟩ := hc'
  -- the angles
  choose a ha using fun i => (hθ i).1.exists_eq_add (hθ' i).1 (D.deriv_ne_zero i)
  have hturn := fun i => (hθ i).1.add_int_mul (D.deriv_ne_zero i) (D.periodic i) (hθ i).2.2.2
  have hW : W' = W := funext fun i => by
    have h1 := (hθ' i).2.2.2
    have h2 := hturn i 1 (b' i)
    rw [ha, ha] at h1
    rw [Int.cast_one, one_mul, mul_one] at h2
    have h3 : (2 * π) * ((W' i : ℝ) - W i) = 0 := by linear_combination h2 - h1
    have h4 : (W' i : ℝ) = W i :=
      sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))
    exact_mod_cast h4
  -- the numbering of the crossings
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin m ≃ Fin m', ∀ c, pt' (σ c) = pt c := by
    refine ⟨(Equiv.ofInjective pt hinj).trans
      ((Equiv.setCongr (hrange.trans hrange'.symm)).trans (Equiv.ofInjective pt' hinj').symm),
      fun c => ?_⟩
    simp [Equiv.apply_ofInjective_symm]
  -- the passages
  have hcode : ∀ i, ∃ (a : ℤ) (l₁ l₂ : List (Fin m × Bool × ℤ)), code i = l₁ ++ l₂ ∧
      code' i = (l₂.map fun p => (σ p.1, p.2.1, p.2.2 + 2 * a)) ++
        l₁.map fun p => (σ p.1, p.2.1, p.2.2 + 2 * (W i + a)) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hpar i
    obtain ⟨h1', h2', h3'⟩ := hpar' i
    obtain ⟨N, l₁, l₂, h4, h4'⟩ := exists_eq_append_of_periodic
      (fun u => by simp only [D.periodic i u]) h1 h1' h2 h2'
    -- the number of half-turns of a passage
    have hfloor : ∀ (N : ℤ) (u : ℝ), ⌊θ' i (u + N * (2 * π)) / π⌋ =
        ⌊θ i u / π⌋ + 2 * (W i * N + a i) := fun N u => by
      rw [← Int.floor_add_intCast, ha, hturn]
      congr 1
      field_simp
      push_cast
      ring
    have hg : ∀ (N : ℤ) (u : ℝ) (p : Fin m × Bool × ℤ) (q : Fin m' × Bool × ℤ),
        (D i u = pt p.1 ∧ (p.2.1 = true ↔ D.IsOver i u) ∧ p.2.2 = ⌊θ i u / π⌋) →
        (D i (u + N * (2 * π)) = pt' q.1 ∧ (q.2.1 = true ↔ D.IsOver i (u + N * (2 * π))) ∧
          q.2.2 = ⌊θ' i (u + N * (2 * π)) / π⌋) →
        q = (σ p.1, p.2.1, p.2.2 + 2 * (W i * N + a i)) := by
      rintro N u ⟨c, o, h⟩ ⟨c', o', h'⟩ ⟨e1, e2, e3⟩ ⟨e1', e2', e3'⟩
      have hN : D.IsOver i (u + N * (2 * π)) ↔ D.IsOver i u := by
        have hp : Function.Periodic (D.IsOver i) (2 * π) := fun u =>
          propext (D.isOver_periodic i u)
        rw [hp.int_mul N u]
      rw [(D.periodic i).int_mul N u, e1, ← hσ] at e1'
      rw [hN, ← e2, ← Bool.eq_iff_iff] at e2'
      rw [hfloor, ← e3] at e3'
      exact Prod.ext (hinj' e1').symm (Prod.ext e2' e3')
    rw [h4] at h3
    rw [h4'] at h3'
    have t₁ := List.forall₂_take l₁.length h3
    have t₂ := List.forall₂_drop l₁.length h3
    have t₁' := List.forall₂_drop (l₂.map fun u => u + N * (2 * π)).length h3'
    have t₂' := List.forall₂_take (l₂.map fun u => u + N * (2 * π)).length h3'
    rw [List.take_left] at t₁ t₂'
    rw [List.drop_left] at t₂ t₁'
    refine ⟨W i * N + a i, (code i).take l₁.length, (code i).drop l₁.length,
      (List.take_append_drop _ _).symm, ?_⟩
    rw [← List.take_append_drop (l₂.map fun u => u + N * (2 * π)).length (code' i),
      forall₂_eq_map (hg N) t₂ (List.forall₂_map_left_iff.1 t₂'),
      forall₂_eq_map (hg (N + 1)) t₁ (List.forall₂_map_left_iff.1 t₁')]
    simp only [mul_add, mul_one, add_left_comm, add_comm]
  refine ⟨hW, σ, fun c => ?_, hcode⟩
  -- the signs
  have hsum : Even (∑ i, (((code' i).filter fun p => p.1 = σ c).map fun p => p.2.2).sum -
      ∑ i, (((code i).filter fun p => p.1 = c).map fun p => p.2.2).sum) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    obtain ⟨a, l₁, l₂, h, h'⟩ := hcode i
    obtain ⟨r₁, h₁⟩ := even_sum_map_sub σ (W i + a) c l₁
    obtain ⟨r₂, h₂⟩ := even_sum_map_sub σ a c l₂
    rw [h, h']
    simp only [List.filter_append, List.map_append, List.sum_append]
    exact ⟨r₁ + r₂, by linear_combination h₁ + h₂⟩
  rw [Bool.eq_iff_iff, hpos, hpos', hσ, Int.even_sub.1 hsum]

/-! ### The sum of the products of beads -/

variable {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {s t : ι → H}

/-- If the crossings of a list of passages are renumbered and `a` full turns are added to every
passage, the product of the beads is conjugated by `G ^ a`. -/
theorem word_map_add (G : Hˣ) {σ : Fin m → Fin m'} (hσ : ∀ c, pos' (σ c) = pos c)
    (f : Fin m' → ι) (a : ℤ) (l : List (Fin m × Bool × ℤ)) :
    word k G s t pos' f (l.map fun p => (σ p.1, p.2.1, p.2.2 + 2 * a)) =
      ↑(G ^ a) * word k G s t pos (f ∘ σ) l * ↑(G ^ (-a)) := by
  have hbead : ∀ p : Fin m × Bool × ℤ, bead k G s t pos' f (σ p.1, p.2.1, p.2.2 + 2 * a) =
      ↑(G ^ a) * bead k G s t pos (f ∘ σ) p * ↑(G ^ (-a)) := fun p => by
    have h1 : (p.2.2 + 2 * a) / 2 = a + p.2.2 / 2 := by omega
    have h2 : (p.2.2 + 2 * a) % 2 = p.2.2 % 2 := by omega
    simp only [bead, antipodePow, h1, h2, hσ, neg_add_rev, zpow_add, Units.val_mul, mul_assoc,
      Function.comp_apply]
  induction l with
  | nil => simp [word, ← Units.val_mul]
  | cons p l ih =>
    simp only [word, List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_singleton, hbead] at ih ⊢
    rw [ih]
    simp only [zpow_neg, mul_assoc, Units.inv_mul_cancel_left]

/-- The sum of the products of the beads of a plane diagram does not depend on the base points of
its components and on the numbering of its crossings: it is the same for any two rotational Gauss
codes of the diagram, if `G` is a pivotal element and `λ (x y) = λ (S² y x)`. -/
theorem IsRotationalGaussCode.bracket_eq [Fintype ι] {lam : H →ₗ[k] k} {G : Hˣ}
    (hG : Hopf.IsPivotalElem k (G : H))
    (hlam : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
    (hc : IsRotationalGaussCode D b pos W code) (hc' : IsRotationalGaussCode D b' pos' W' code') :
    bracket lam G s t pos W code = bracket lam G s t pos' W' code' := by
  obtain ⟨rfl, σ, hσ, hcode⟩ := hc.exists_equiv hc'
  rw [bracket, bracket, ← (σ.symm.arrowCongr (Equiv.refl ι)).sum_comp]
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
  have happ : ∀ {m : ℕ} (pos : Fin m → Bool) (f : Fin m → ι) (l₁ l₂ : List (Fin m × Bool × ℤ)),
      word k G s t pos f (l₁ ++ l₂) = word k G s t pos f l₂ * word k G s t pos f l₁ := by
    simp [word]
  obtain ⟨a, l₁, l₂, h, h'⟩ := hcode i
  rw [h, h', happ, happ, word_map_add G hσ, word_map_add G hσ]
  have := apply_rotate G lam hG hlam (W' i) (-a) (word k G s t pos (f ∘ σ) l₁)
    (↑(G ^ a) * word k G s t pos (f ∘ σ) l₂ * ↑(G ^ (-a)))
  have hy : ∀ y : H, ↑(G ^ (-a)) * (↑(G ^ a) * y * ↑(G ^ (-a))) * ↑(G ^ a) = y := fun y => by
    simp only [zpow_neg, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  rw [neg_neg, sub_neg_eq_add, hy] at this
  exact this

end Codes

end Hennings
