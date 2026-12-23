import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Vertices

/-!
# The principal graph by minimal idempotents

Jones defines the vertices of the principal graph by sets of minimal idempotents and does not use
the involution.  In a subfactor planar algebra every such set represents the classes of minimal
projections that are the vertices of `ShadedPlanar.Operations.principalGraph`, and the numbers of
edges and the weights agree.

## Main definitions

* `FurtherNotions.PrincipalGraph.IsMinimalIdempotent`, `FurtherNotions.PrincipalGraph.IsVertexSystem`: the
  sets of minimal idempotents in Jones's definition of the principal graph.

## Main results

* `FurtherNotions.PrincipalGraph.exists_equiv_graphVertex`: they are the vertices of the principal
  graph, with its edges, weights and distinguished vertex.
* `FurtherNotions.PrincipalGraph.IsVertexSystem.exists_equiv_vertex`: the vertices of one depth.
* `FurtherNotions.PrincipalGraph.isVertexSystem_rep`: such sets exist.

## See more

* V. F. R. Jones, *Planar algebras, I*, Lemma 3.1.1 and Definition 3.1.2.
-/

noncomputable section

namespace FurtherNotions.PrincipalGraph

open ShadedPlanar Module SharedLemmas.Subfactor SharedLemmas.Subfactor.Level

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable (O : Operations P) {δ : ℝ}

/-- A minimal idempotent: a non-zero idempotent with no idempotent strictly between it and zero. -/
def IsMinimalIdempotent {s : Bool} {n : ℕ} (p : P (s, n)) : Prop :=
  O.mul p p = p ∧ p ≠ 0 ∧
    ∀ q, O.mul q q = q → O.mul p q = q → O.mul q p = q → q = 0 ∨ q = p

/-- Sets of minimal idempotents of the algebras `P (+, n)` with the properties that Jones asks of
the vertices of the principal graph. -/
structure IsVertexSystem (N : ∀ n, Set (P (false, n))) : Prop where
  /-- The elements are minimal idempotents. -/
  minimal : ∀ {n : ℕ}, ∀ p ∈ N n, IsMinimalIdempotent O p
  /-- There is nothing between them and the last Jones projection. -/
  mul_jones : ∀ {m : ℕ}, ∀ p ∈ N (m + 2), ∀ x, O.mul (O.mul p x) (O.jonesProjection m) = 0
  /-- There is nothing between two different ones. -/
  mul_mul : ∀ {n : ℕ}, ∀ p ∈ N n, ∀ q ∈ N n, p ≠ q → ∀ x, O.mul (O.mul p x) q = 0
  /-- They see every element outside the ideal of the last Jones projection. -/
  exists_mul_mul : ∀ {n : ℕ}, ∀ x ∉ O.basicIdeal n, ∃ p ∈ N n, ∃ y, O.mul (O.mul x y) p ≠ 0
  /-- Their traces are not zero. -/
  rightTrace : ∀ {n : ℕ}, ∀ p ∈ N n, O.rightTrace p ≠ 0

variable {O} {h : IsSubfactor O δ} {n : ℕ}

/-- An idempotent has a range projection, which it absorbs and by which it is absorbed. -/
theorem exists_range (h : IsSubfactor O δ) {e : Level h n} (he : e * e = e) :
    ∃ f : Level h n, IsStarProjection f ∧ f * e = e ∧ e * f = f := by
  have hc : star (e * star e) = e * star e := by rw [star_mul, star_star]
  obtain ⟨b, hb, hbc⟩ := exists_support hc
  refine ⟨e * star e * b, hb, ?_, by rw [← mul_assoc, ← mul_assoc, he]⟩
  set f := e * star e * b
  have h0 : (1 - f) * e = 0 := by
    refine star_eq_zero.1 (eq_zero_of_star_mul_self ?_)
    rw [star_star, star_mul, star_sub, star_one, hb.isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc e, ← mul_assoc, sub_mul, one_mul, hbc, sub_self, zero_mul]
  rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h0

/-- The range projection of a minimal idempotent is a minimal projection. -/
theorem isMinimalProjection_range {e f : Level h n} (he : IsMinimalIdempotent O e)
    (hf : IsStarProjection f) (hfe : f * e = e) (hef : e * f = f) : O.IsMinimalProjection f := by
  obtain ⟨hee, he0, hmin⟩ := he
  refine isMinimalProjection_iff.2 ⟨hf, fun h0 => he0 (by rw [← hfe, h0, zero_mul]; rfl), ?_⟩
  intro q hq hfq
  have hqf : q * f = q := by
    have := congrArg star hfq
    rwa [star_mul, hq.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] at this
  have heq : e * q = q := by rw [← hfq, ← mul_assoc, hef]
  have hqq := hq.isIdempotentElem.eq
  have hqe : q * e * f = q := by rw [mul_assoc, hef, hqf]
  refine (hmin (q * e) ?_ ?_ ?_).imp (fun H => ?_) fun H => ?_
  · show q * e * (q * e) = q * e
    rw [mul_assoc, ← mul_assoc e, heq, ← mul_assoc, hqq]
  · show e * (q * e) = q * e
    rw [← mul_assoc, heq]
  · show q * e * e = q * e
    rw [mul_assoc, show e * e = e from hee]
  · rw [← hqe, show q * e = 0 from H, zero_mul]
  · rw [← hqe, show q * e = e from H, hef]

/-- A minimal projection is a minimal idempotent. -/
theorem isMinimalIdempotent_of_isMinimalProjection {p : Level h n} (hp : O.IsMinimalProjection p) :
    IsMinimalIdempotent O p := by
  obtain ⟨hp', hp0, -⟩ := isMinimalProjection_iff.1 hp
  have hpp := hp'.isIdempotentElem.eq
  refine ⟨hpp, hp0, fun q hqq hpq hqp => ?_⟩
  change Level h n at q
  change q * q = q at hqq
  change p * q = q at hpq
  change q * p = q at hqp
  obtain ⟨c, hc⟩ := exists_eq_smul hp q
  rw [hpq, hqp] at hc
  have hcc : c * c = c := by
    refine smul_left_injective ℂ hp0 ?_
    show (c * c) • p = c • p
    rw [← hc, ← hqq, hc, smul_mul_smul_comm, hpp]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hcc with rfl | rfl
  · exact Or.inl (hc.trans (zero_smul ℂ p))
  · exact Or.inr (hc.trans (one_smul ℂ p))

/-- The dimension of the space between two elements does not change when they are replaced by
others, if the old and the new ones absorb each other. -/
theorem mult_congr_of_absorb {p p' q q' : Level h n} (hq : q' * q = q) (hq' : q * q' = q')
    (hp : p' * p = p) (hp' : p * p' = p') : mult q p = mult q' p' := by
  have key : ∀ {p p' q q' : Level h n}, q' * q = q → p' * p = p → mult q p ≤ mult q' p' := by
    intro p p' q q' hq hp
    refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
      (Submodule.finrank_map_le (LinearMap.mulRight ℂ p) _)
    rintro _ ⟨x, rfl⟩
    refine ⟨q' * (q * x) * p', Submodule.subset_span ⟨q * x, rfl⟩, ?_⟩
    rw [LinearMap.mulRight_apply, mul_assoc, hp, ← mul_assoc, hq]
  exact le_antisymm (key hq hp) (key hq' hp')

section System

variable {N : ∀ n, Set (P (false, n))} (hN : IsVertexSystem O N)

include hN

/-- The idempotents of a vertex system kill the ideal of the Jones projection. -/
theorem IsVertexSystem.mul_eq_zero {e x : Level h n} (he : e ∈ N n) (hx : x ∈ ideal h n) :
    e * x = 0 := by
  obtain rfl | ⟨m, rfl⟩ := eq_zero_or_of_mem_ideal hx
  · exact mul_zero e
  rw [ideal_add_two] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    rw [← mul_assoc, ← mul_assoc, show e * incl a * jones h m = 0 from hN.mul_jones e he (incl a),
      zero_mul]
  | zero => exact mul_zero e
  | add x x' _ _ hx hx' => rw [mul_add, hx, hx', add_zero]
  | smul c x _ hx => rw [mul_smul_comm, hx, smul_zero]

/-- The range projection of an idempotent of a vertex system gives a vertex. -/
theorem IsVertexSystem.range_mem {e f : Level h n} (he : e ∈ N n) (hf : IsStarProjection f)
    (hfe : f * e = e) (hef : e * f = f) : O.IsMinimalProjection f ∧ f ∉ O.basicIdeal n := by
  refine ⟨isMinimalProjection_range (hN.minimal e he) hf hfe hef, fun hfI => ?_⟩
  have h0 : e * f = 0 := hN.mul_eq_zero he hfI
  exact (hN.minimal e he).2.1 (by rw [← hfe, ← hef, h0, zero_mul]; rfl)

/-- **The principal graph by minimal idempotents.**  Sets of minimal idempotents with the properties
that Jones asks for are, in a subfactor planar algebra, the vertices of the principal graph; the
element of depth zero is the distinguished vertex, the numbers of edges are the dimensions of the
spaces between the idempotents, and the weights are their traces. -/
theorem exists_equiv_graphVertex (h : IsSubfactor O δ) :
    ∃ Φ : (Σ n, N n) ≃ O.GraphVertex,
      (∀ v, (Φ v).1 = v.1) ∧
      (∀ v, v.1 = 0 → Φ v = (O.principalGraph h).2) ∧
      (∀ (n : ℕ) (p : N n) (q : N (n + 1)),
        (O.principalGraph h).1.adj (Φ ⟨n, p⟩) (Φ ⟨n + 1, q⟩) =
          finrank ℂ (Submodule.span ℂ {z | ∃ x, O.mul (O.mul (O.incl p.1) x) q.1 = z})) ∧
      (∀ v w, v.1 ≠ w.1 + 1 → w.1 ≠ v.1 + 1 → (O.principalGraph h).1.adj (Φ v) (Φ w) = 0) ∧
      (∀ v, (O.vertexDim (Φ v) : ℂ) = O.rightTrace v.2.1) ∧
      ∀ (n : ℕ) (p : N n) (hp : O.IsMinimalProjection p.1 ∧ p.1 ∉ O.basicIdeal n),
        Φ ⟨n, p⟩ = O.vertexMk p.1 hp := by
  choose f hf hfe hef using fun (n : ℕ) (e : Level h n) (he : e ∈ N n) =>
    exists_range h (hN.minimal e he).1
  have hm := fun (n : ℕ) (e : Level h n) (he : e ∈ N n) =>
    hN.range_mem he (hf n e he) (hfe n e he) (hef n e he)
  let Ψ : (Σ n, N n) → O.GraphVertex := fun v =>
    O.vertexMk (f v.1 v.2.1 v.2.2) (hm v.1 v.2.1 v.2.2)
  have hΨ : ∀ {n : ℕ} {e : Level h n} (he : e ∈ N n) {q : Level h n}
      (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal n) {y : Level h n}, q * y * e ≠ 0 →
        Ψ ⟨n, e, he⟩ = O.vertexMk q hq := by
    intro n e he q hq y hy
    refine congrArg (Sigma.mk n) (Quot.sound (mvNEquiv_of_mul_mul_ne_zero (h := h) (hm n e he).1
      hq.1 (y := y) fun h0 => hy ?_))
    rw [← hfe n e he, ← mul_assoc, h0, zero_mul]
  have hinj : Function.Injective Ψ := by
    rintro ⟨n, e, he⟩ ⟨m, e', he'⟩ H
    obtain rfl : n = m := congrArg Sigma.fst H
    have H' := (equivalence_mvNEquiv h n).eqvGen_iff.1 (Quot.eqvGen_exact
      (sigma_mk_injective (β := O.Vertex) H))
    obtain ⟨v, hv, hve, hvs, -⟩ := exists_isometry (hf n e he) (hf n e' he') H'
    refine congrArg (Sigma.mk n) (Subtype.ext (by_contra fun hne => (hN.minimal e he).2.1 ?_))
    change Level h n at e e'
    have h0 : e' * v * e = 0 := hN.mul_mul e' he' e he (Ne.symm hne) v
    have hv0 : v = 0 := by
      rw [← hve, ← hef n e he, ← mul_assoc, ← hv, ← hef n e' he', mul_assoc e', hv, h0, zero_mul]
    show e = 0
    rw [← hfe n e he, ← hvs, hv0, mul_zero, zero_mul]
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨n, a⟩
    obtain ⟨e, he, y, hy⟩ := hN.exists_mul_mul (rep h a) (rep_notMem_ideal a)
    exact ⟨⟨n, e, he⟩, (hΨ he ⟨isMinimalProjection_rep a, rep_notMem_ideal a⟩ hy).trans
      (congrArg (Sigma.mk n) (Quot.out_eq a))⟩
  refine ⟨Equiv.ofBijective Ψ ⟨hinj, hsurj⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, e, he⟩ rfl
    change Level h 0 at e
    refine hΨ he (Operations.isMinimalProjection_unit_zero h) (y := 1) fun h0 =>
      (hN.minimal e he).2.1 ?_
    change (1 : Level h 0) * 1 * e = 0 at h0
    rwa [mul_one, one_mul] at h0
  · rintro n ⟨e, he⟩ ⟨e', he'⟩
    change Level h n at e
    change Level h (n + 1) at e'
    have hi := (hf n e he).map (incl : Level h n →⋆ₐ[ℂ] Level h (n + 1))
    have key : mult (incl e) e' = mult (incl (f n e he)) (f _ e' he') :=
      mult_congr_of_absorb (by rw [← map_mul, hfe]) (by rw [← map_mul, hef]) (hfe _ e' he')
        (hef _ e' he')
    refine (adj_vertexMk h _ (hm n e he) _ (hm _ e' he')).trans (Eq.trans ?_ key.symm)
    exact mult_comm (hf _ e' he').isSelfAdjoint.star_eq hi.isSelfAdjoint.star_eq
  · intro v w hvw hwv
    show O.upEdges (Ψ v) (Ψ w) + O.upEdges (Ψ w) (Ψ v) = 0
    rw [upEdges_eq_zero (show (Ψ w).1 ≠ (Ψ v).1 + 1 from hwv),
      upEdges_eq_zero (show (Ψ v).1 ≠ (Ψ w).1 + 1 from hvw)]
  · rintro ⟨n, e, he⟩
    change Level h n at e
    refine Eq.trans ?_ (rightTrace_eq h e).symm
    refine (tr_rep (h := h) (Ψ ⟨n, e, he⟩).2).symm.trans ?_
    refine (tr_eq_of_mvNEquiv (mvNEquiv_rep_vertexMk (hm n e he))).symm.trans ?_
    conv_lhs => rw [← hef n e he, tr_mul_comm, hfe]
  · rintro n ⟨e, he⟩ hp
    change Level h n at e
    refine hΨ he hp (y := e) fun h0 => (hN.minimal e he).2.1 ?_
    have hee : e * e = e := (hN.minimal e he).1
    rwa [hee, hee] at h0

/-- **The vertices of depth `n`** of the principal graph are the minimal idempotents that Jones
chooses in `P (+, n)`, and a projection among them is in its class. -/
theorem IsVertexSystem.exists_equiv_vertex (h : IsSubfactor O δ) (n : ℕ) :
    ∃ e : N n ≃ O.Vertex n, ∀ (p : N n) (hp : O.IsMinimalProjection p.1 ∧ p.1 ∉ O.basicIdeal n),
      e p = Quot.mk _ ⟨p.1, hp⟩ := by
  obtain ⟨Φ, h1, -, -, -, -, h2⟩ := exists_equiv_graphVertex hN h
  have h3 (p : N n) : ∃ v : O.Vertex n, Φ ⟨n, p⟩ = ⟨n, v⟩ := by
    obtain ⟨v, hv⟩ : ∃ v, Φ ⟨n, p⟩ = v := ⟨_, rfl⟩
    obtain rfl : v.1 = n := hv ▸ h1 _
    exact ⟨v.2, hv⟩
  choose e he using h3
  refine ⟨.ofBijective e ⟨fun p q hpq => ?_, fun v => ?_⟩, fun p hp => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (Φ.injective ((he p).trans (hpq ▸ (he q).symm)))).2
  · obtain ⟨⟨m, p⟩, hp⟩ := Φ.surjective ⟨n, v⟩
    obtain rfl : n = m := (congrArg Sigma.fst hp).symm.trans (h1 _)
    exact ⟨p, eq_of_heq (Sigma.mk.inj_iff.1 ((he p).symm.trans hp)).2⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 ((he p).symm.trans (h2 n p hp))).2

end System

/-- The projections that represent the vertices of the principal graph of a subfactor planar algebra
have the properties that Jones asks for. -/
theorem isVertexSystem_rep (h : IsSubfactor O δ) :
    IsVertexSystem O fun n => Set.range (rep h : O.Vertex n → Level h n) where
  minimal := by
    rintro n _ ⟨a, rfl⟩
    exact isMinimalIdempotent_of_isMinimalProjection (isMinimalProjection_rep a)
  mul_jones := by
    rintro m _ ⟨a, rfl⟩ x
    change Level h (m + 2) at x
    have hj : jones h m * star x ∈ ideal h (m + 2) := by
      have := incl_mul_jones_mul_incl_mem (h := h) (m := m) 1 1
      rw [map_one, one_mul, mul_one] at this
      exact mul_mem_ideal_right this
    have h0 := congrArg star
      (mul_eq_zero_of_mem_ideal (isMinimalProjection_rep a) (rep_notMem_ideal a) hj)
    rwa [star_zero, star_mul, star_mul, star_star, star_jones,
      (isStarProjection_rep a).isSelfAdjoint.star_eq, ← mul_assoc] at h0
  mul_mul := by
    rintro n _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab x
    by_contra hx
    exact hab (congrArg (rep h) (eq_of_mvNEquiv_rep (mvNEquiv_symm (mvNEquiv_of_mul_mul_ne_zero
      (h := h) (isMinimalProjection_rep b) (isMinimalProjection_rep a) hx))))
  exists_mul_mul := by
    intro n x hx
    change Level h n at x
    obtain ⟨ι, _, e, he, -, hsum⟩ := exists_decomposition (IsStarProjection.one (Level h n))
    obtain ⟨i, hi⟩ : ∃ i, x * e i ∉ ideal h n := by
      by_contra! H
      refine hx ?_
      rw [← mul_one x, ← hsum, Finset.mul_sum]
      exact Submodule.sum_mem _ fun i _ => H i
    have hm := And.intro (he i) fun heI => hi (mul_mem_ideal_left heI)
    obtain ⟨b, hb⟩ : ∃ b : O.Vertex n, O.MvNEquiv (e i) (rep h b) := ⟨_, mvNEquiv_rep_vertexMk hm⟩
    obtain ⟨v, hv, -, hvs, -⟩ := exists_isometry (isMinimalProjection_iff.1 (he i)).1
      (isStarProjection_rep b) hb
    refine ⟨_, ⟨b, rfl⟩, show Level h n from star v, fun h0 => hi ?_⟩
    change x * star v * rep h b = 0 at h0
    rw [← hvs, ← mul_assoc]
    nth_rw 2 [← hv]
    rw [← mul_assoc, h0, zero_mul]
    exact Submodule.zero_mem _
  rightTrace := by
    rintro n _ ⟨a, rfl⟩ h0
    obtain ⟨hp, hp0, -⟩ := isMinimalProjection_iff.1 (isMinimalProjection_rep (h := h) a)
    obtain ⟨r, hr, hr'⟩ := exists_tr_star_mul_self hp0
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at hr'
    exact hr.ne' (Complex.ofReal_eq_zero.1 (hr'.symm.trans ((rightTrace_eq h _).symm.trans h0)))

end FurtherNotions.PrincipalGraph

end
