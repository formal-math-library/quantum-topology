import Canon.Lemmas.Links2.Proofs.Subfactor.PrincipalPart
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching
import Canon.Lemmas.Subfactor.ProjectionGraph

/-!
# The principal graph of a row of a λ-lattice

The row `i` of a λ-lattice is the tower `A i i ⊆ A i (i + 1) ⊆ ⋯` with the Jones projections
`e (i + 1), e (i + 2), …`.  The proofs describe its principal graph by hand: a finite graph without
multiple edges, with depths and weights, and for each vertex a minimal projection of the level of
its depth.  The official principal graph of a tower has the classes of new minimal projections as
vertices.  The description by hand says exactly that the given projections represent every new
class once, that the edges are those of the official graph, and that the weight of a vertex of depth
`k` is `d ^ k` times the trace of its projection, where `d` is the modulus.

## Main definitions

* `Published2.Links.SmallIndexSubfactors.row` and `Published2.Links.SmallIndexSubfactors.rowE`: the
  levels and the Jones projections of a row.

## Main results

* `Published2.Links.SmallIndexSubfactors.isRowShape_iff`: the two descriptions of the principal
  graph of a row agree.
* `Published2.Links.SmallIndexSubfactors.exists_lattice_row`: every row of a λ-lattice is the row
  `0` of a λ-lattice.
-/

open LambdaLattice SmallIndexSubfactors Subfactor Module

universe u

namespace Published2.Links.SmallIndexSubfactors

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

section Tower

variable {A : ℕ → StarSubalgebra ℂ 𝔄} {e : ℕ → 𝔄} {m n : ℕ} {p q : 𝔄}

/-- The vertex of a minimal projection outside the ideal of its level. -/
def vertexOf (A : ℕ → StarSubalgebra ℂ 𝔄) (e : ℕ → 𝔄) (n : ℕ) (p : 𝔄)
    (hp : IsMinimalProjection (A n) p ∧ p ∉ projectionIdeal A e n) : ProjectionVertex A e :=
  ⟨n, Quot.mk _ ⟨p, hp⟩⟩

/-- Every vertex comes from a minimal projection. -/
theorem exists_eq_vertexOf (v : ProjectionVertex A e) : ∃ p hp, v = vertexOf A e v.1 p hp :=
  ⟨v.2.out.1, v.2.out.2, congrArg (Sigma.mk v.1) v.2.out_eq.symm⟩

/-- The chosen representative of the vertex of a minimal projection is equivalent to it. -/
theorem projectionEquiv_out_vertexOf
    (hp : IsMinimalProjection (A n) p ∧ p ∉ projectionIdeal A e n) :
    ProjectionEquiv (A n) (vertexOf A e n p hp).2.out.1 p :=
  projectionEquiv_quot_out A e n ⟨p, hp⟩

/-- Two minimal projections give the same vertex when they are equivalent at the same level. -/
theorem vertexOf_eq_iff (hp : IsMinimalProjection (A m) p ∧ p ∉ projectionIdeal A e m)
    (hq : IsMinimalProjection (A n) q ∧ q ∉ projectionIdeal A e n) :
    vertexOf A e m p hp = vertexOf A e n q hq ↔ m = n ∧ ProjectionEquiv (A m) p q := by
  constructor
  · intro h
    obtain rfl : m = n := congrArg Sigma.fst h
    have h' := projectionEquiv_out_vertexOf hp
    rw [h] at h'
    exact ⟨rfl, h'.symm.trans hp.1.2.1.isIdempotentElem hq.1.2.1.isIdempotentElem
      (projectionEquiv_out_vertexOf hq)⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (Sigma.mk m) (Quot.sound h)

/-- The number of edges between two vertices is read off any minimal projections for them. -/
theorem adj_vertexOf (hA : Monotone A)
    (h : IsMinimalProjection (A 0) 1 ∧ (1 : 𝔄) ∉ projectionIdeal A e 0)
    (hp : IsMinimalProjection (A m) p ∧ p ∉ projectionIdeal A e m)
    (hq : IsMinimalProjection (A n) q ∧ q ∉ projectionIdeal A e n) :
    (projectionGraph A e h).adj (vertexOf A e m p hp) (vertexOf A e n q hq) =
      if n = m + 1 then finrank ℂ (projectionCorner A n p q)
      else if m = n + 1 then finrank ℂ (projectionCorner A m q p) else 0 := by
  have ho (v : ProjectionVertex A e) := v.2.out.2.1.2.1.isIdempotentElem
  refine if_ctx_congr Iff.rfl (fun h' => ?_) fun _ =>
    if_ctx_congr Iff.rfl (fun h' => ?_) fun _ => rfl
  · replace h' : n = m + 1 := h'
    exact finrank_projectionCorner_congr hA (show m ≤ n by omega) (ho _) hp.1.2.1.isIdempotentElem
      (ho _) hq.1.2.1.isIdempotentElem (projectionEquiv_out_vertexOf hp)
      (projectionEquiv_out_vertexOf hq)
  · replace h' : m = n + 1 := h'
    exact finrank_projectionCorner_congr hA (show n ≤ m by omega) (ho _) hq.1.2.1.isIdempotentElem
      (ho _) hp.1.2.1.isIdempotentElem (projectionEquiv_out_vertexOf hq)
      (projectionEquiv_out_vertexOf hp)

end Tower

/-- The levels of the row `i`. -/
abbrev row (L : LambdaLattice 𝔄) (i n : ℕ) : StarSubalgebra ℂ 𝔄 :=
  L.alg i (i + n)

/-- The Jones projections of the row `i`, with zero in front. -/
def rowE (L : LambdaLattice 𝔄) (i : ℕ) : ℕ → 𝔄
  | 0 => 0
  | n + 1 => L.e (i + n + 1)

variable {L : LambdaLattice 𝔄} {i : ℕ} {G : GradedShape} {p : G.V → 𝔄}

/-- The levels of a row increase. -/
theorem monotone_row (L : LambdaLattice 𝔄) (i : ℕ) : Monotone (row L i) :=
  fun _ _ h => L.alg_mono _ _ _ _ le_rfl (Nat.add_le_add_left h i)

/-- Every projection of a level meets the projection of a vertex that occurs there. -/
theorem exists_mul_mul_proj_ne_zero (F : RowFrame L i G) (n : ℕ) :
    ∀ x : 𝔄, x ≠ 0 → ∃ a, G.At a n ∧ ∃ y ∈ L.alg i (i + n), x * y * F.proj a n ≠ 0 := by
  induction n with
  | zero => exact fun x hx => ⟨G.base, GradedShape.at_base, 1, one_mem _, by
      rwa [F.proj_base, mul_one, mul_one]⟩
  | succ n ih =>
    intro x hx
    obtain ⟨a, ha, y, hy, h⟩ := ih x hx
    rw [← F.sum_hop a n ha, Finset.mul_sum] at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hab : G.adj a b := by
      by_contra h'
      exact hb (by rw [if_neg h', mul_zero])
    rw [if_pos hab, ← F.hop_mul_proj hab ha] at hb
    refine ⟨b, ha.succ hab, y * F.hop a b n,
      mul_mem (mem_row_of_le n.le_succ hy) (F.hop_mem a b n hab ha), fun h' => hb ?_⟩
    rw [star_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [← mul_assoc] at h'
    rw [h', zero_mul, zero_mul]

/-- The corner between two vertices of consecutive levels has dimension one along an edge, and
vanishes otherwise. -/
theorem finrank_projectionCorner_proj (F : RowFrame L i G) {a b : G.V} {n : ℕ} (ha : G.At a n)
    (hb : G.At b (n + 1)) :
    finrank ℂ (projectionCorner (row L i) (n + 1) (F.proj a n) (F.proj b (n + 1))) =
      if G.adj a b then 1 else 0 := by
  have hz (c : G.V) (hc : G.adj a c) (x : 𝔄) (hx : x ∈ L.alg i (i + (n + 1))) :
      star (F.hop a c n) * (x * F.proj b (n + 1)) ∈ L.alg i (i + (n + 1)) ∧
      F.proj c (n + 1) * (star (F.hop a c n) * (x * F.proj b (n + 1))) =
        star (F.hop a c n) * (x * F.proj b (n + 1)) ∧
      star (F.hop a c n) * (x * F.proj b (n + 1)) * F.proj b (n + 1) =
        star (F.hop a c n) * (x * F.proj b (n + 1)) :=
    ⟨mul_mem (star_mem (F.hop_mem a c n hc ha)) (mul_mem hx (F.proj_mem b _ hb)),
      by rw [← mul_assoc, F.proj_mul_star_hop hc ha], by
        rw [mul_assoc, mul_assoc, F.proj_mul_proj hb]⟩
  have hsum (x : 𝔄) : F.proj a n * (x * F.proj b (n + 1)) = ∑ c, if G.adj a c then
      F.hop a c n * (star (F.hop a c n) * (x * F.proj b (n + 1))) else 0 := by
    rw [← F.sum_hop a n ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp [mul_assoc]
  have h0 (c : G.V) (hcb : c ≠ b) (x : 𝔄) (hx : x ∈ L.alg i (i + (n + 1))) : (if G.adj a c then
      F.hop a c n * (star (F.hop a c n) * (x * F.proj b (n + 1))) else 0) = 0 := by
    split_ifs with hac
    · obtain ⟨h₁, h₂, h₃⟩ := hz c hac x hx
      rw [F.eq_zero_of_ne hcb (ha.succ hac) hb h₁ h₂ h₃, mul_zero]
    · rfl
  split_ifs with hab
  · have hne : F.hop a b n ≠ 0 := fun h => F.tr_proj_ne_zero hb (by
      rw [← F.star_hop_mul_hop a b n hab ha, h, mul_zero, map_zero])
    refine Eq.trans (congrArg (fun S : Submodule ℂ 𝔄 => finrank ℂ S) ?_)
      (finrank_span_singleton hne)
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2
      ⟨F.hop a b n, F.hop_mem a b n hab ha, ?_⟩)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := hz b hab x hx
      have h := hsum x
      rw [Finset.sum_eq_single b (fun c _ hcb => h0 c hcb x hx)
        fun h => absurd (Finset.mem_univ b) h, if_pos hab, F.eq_smul_proj hb h₁ h₂ h₃,
        mul_smul_comm, F.hop_mul_proj hab ha] at h
      exact Submodule.mem_span_singleton.2 ⟨_, h.symm⟩
    · show F.proj a n * (F.hop a b n * F.proj b (n + 1)) = F.hop a b n
      rw [F.hop_mul_proj hab ha, F.proj_mul_hop a b n hab ha]
  · refine Eq.trans (congrArg (fun S : Submodule ℂ 𝔄 => finrank ℂ S) (eq_bot_iff.2 ?_))
      (finrank_bot ℂ 𝔄)
    rintro _ ⟨x, hx, rfl⟩
    refine (hsum x).trans (Finset.sum_eq_zero fun c _ => ?_)
    by_cases hcb : c = b
    · rw [hcb, if_neg hab]
    · exact h0 c hcb x hx

section Forward

variable (H : IsRowShape L i G p)
include H

/-- The projections of a row shape are minimal and do not lie in the part that repeats earlier
levels. -/
theorem isMinimalProjection_and_notMem (a : G.V) : IsMinimalProjection (row L i (G.depth a)) (p a) ∧
    p a ∉ projectionIdeal (row L i) (rowE L i) (G.depth a) := by
  have h0 : p a ≠ 0 := fun h => by
    have h' := H.tr_proj a
    rw [h, map_zero, eq_comm, Complex.ofReal_eq_zero] at h'
    exact (div_pos (G.weight_pos a) (pow_pos L.modulus_pos _)).ne' h'
  refine ⟨⟨H.proj_mem a, H.isStarProjection_proj a, h0, H.sandwich a⟩, fun h => h0 ?_⟩
  have hle : projectionIdeal (row L i) (rowE L i) (G.depth a) ≤
      LinearMap.ker (LinearMap.mulLeft ℂ (p a)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, -, rfl⟩
    have h0 : p a * x * rowE L i (G.depth a - 1) = 0 := by
      replace hx : x ∈ L.alg i (i + G.depth a) := hx
      rcases hd : G.depth a with _ | _ | k
      · exact mul_zero _
      · exact mul_zero _
      · exact H.ortho_e a k hd x (hd ▸ hx)
    show p a * (x * rowE L i (G.depth a - 1) * y) = 0
    rw [← mul_assoc, ← mul_assoc, h0, zero_mul]
  exact (H.isStarProjection_proj a).isIdempotentElem.eq.symm.trans (hle h)

/-- A row shape is the principal graph of the row. -/
theorem exists_equiv_of_isRowShape
    (h : IsMinimalProjection (row L i 0) 1 ∧ (1 : 𝔄) ∉ projectionIdeal (row L i) (rowE L i) 0) :
    ∃ φ : G.V ≃ ProjectionVertex (row L i) (rowE L i),
      (∀ a, ∃ hp, φ a = vertexOf (row L i) (rowE L i) (G.depth a) (p a) hp) ∧
      ∀ a b, (projectionGraph (row L i) (rowE L i) h).adj (φ a) (φ b) =
        if G.adj a b then 1 else 0 := by
  obtain ⟨F, hF⟩ := exists_rowFrame H
  have hp := isMinimalProjection_and_notMem H
  have hinj : Function.Injective fun a => vertexOf (row L i) (rowE L i) _ (p a) (hp a) := by
    intro a b hab
    obtain ⟨hd, v, hv, h₁, h₂⟩ := (vertexOf_eq_iff (hp a) (hp b)).1 hab
    by_contra hne
    have he := (H.isStarProjection_proj b).isIdempotentElem.eq
    have h' : v * (p a * star v * p b) = p b := by
      rw [← h₁, show v * (star v * v * star v * p b) = v * star v * (v * star v) * p b by
        simp only [mul_assoc], h₂, he, he]
    rw [H.ortho a b hne hd (star v) (star_mem hv), mul_zero] at h'
    exact (hp b).1.2.2.1 h'.symm
  have hsurj : Function.Surjective fun a => vertexOf (row L i) (rowE L i) _ (p a) (hp a) := by
    intro w
    obtain ⟨q, hq, hw⟩ := exists_eq_vertexOf w
    obtain ⟨a, ha, y, hy, h'⟩ := exists_mul_mul_proj_ne_zero F w.1 q hq.1.2.2.1
    have hqa := L.projectionEquiv_of_mul_mul_ne_zero hq.1 ⟨F.proj_mem a _ ha,
      F.isStarProjection_proj a _ ha, fun h0 => h' (by rw [h0, mul_zero]), F.sandwich a _ ha⟩ hy h'
    by_cases hd : G.depth a = w.1
    · rw [← hd, hF] at hqa
      exact ⟨a, ((vertexOf_eq_iff (hp a) hq).2 ⟨hd, hqa⟩).trans hw.symm⟩
    · refine absurd ?_ hq.2
      generalize w.1 = n at ha hd hqa hq
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by obtain ⟨h₁, h₂⟩ := ha; omega⟩
      obtain ⟨v, hv, h₁, h₂⟩ := hqa
      have ha' := ha.of_add_two hd
      refine Submodule.subset_span ⟨v * F.proj a m, mul_mem hv
        (mem_row_of_le (Nat.le_add_right m 2) (F.proj_mem a m ha')), star v, star_mem hv, ?_⟩
      show q = v * F.proj a m * L.e (i + m + 1) * star v
      rw [mul_assoc v, ← F.proj_succ_succ a m ha', ← h₁, ← hq.1.2.1.isIdempotentElem.eq, ← h₂]
      simp only [mul_assoc]
  have key (a b : G.V) (hd : G.depth b = G.depth a + 1) :
      finrank ℂ (projectionCorner (row L i) (G.depth b) (p a) (p b)) =
        if G.adj a b then 1 else 0 := by
    have h' := finrank_projectionCorner_proj F (GradedShape.at_depth a)
      (hd ▸ GradedShape.at_depth b)
    rwa [← hd, hF, hF] at h'
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun a => ⟨hp a, rfl⟩, fun a b => ?_⟩
  refine (adj_vertexOf (monotone_row L i) h (hp a) (hp b)).trans ?_
  by_cases h₁ : G.depth b = G.depth a + 1
  · rw [if_pos h₁]
    exact key a b h₁
  · rw [if_neg h₁]
    by_cases h₂ : G.depth a = G.depth b + 1
    · rw [if_pos h₂]
      exact (key b a h₂).trans (if_congr ⟨G.adj_symm, G.adj_symm⟩ rfl rfl)
    · rw [if_neg h₂, if_neg fun hab => (G.depth_adj hab).elim h₁ h₂]

end Forward

/-- Every row of a λ-lattice is the row `0` of a λ-lattice, an iterated dual. -/
theorem exists_lattice_row (i : ℕ) {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) :
    ∃ (𝔅 : Type u) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
      (K : LambdaLattice 𝔅) (f : 𝔅 →⋆ₐ[ℂ] 𝔄), Function.Injective f ∧
      (∀ n, (K.alg 0 n).map f = row L i n) ∧ (∀ n, f (K.e n) = rowE L i n) ∧
      (∀ x, L.tr (f x) = K.tr x) ∧ K.modulus = L.modulus := by
  induction i generalizing 𝔄 with
  | zero =>
    refine ⟨𝔄, _, _, _, inferInstance, L, StarAlgHom.id ℂ 𝔄, fun _ _ h => h, fun n => ?_,
      fun n => ?_, fun _ => rfl, rfl⟩
    · rw [StarSubalgebra.map_id, row, Nat.zero_add]
    · cases n with
      | zero => exact L.e_zero
      | succ n => rw [rowE, Nat.zero_add]; rfl
  | succ i ih =>
    obtain ⟨𝔅, _, _, _, _, K, f, hf, hK, he, ht, hm⟩ := ih L.dual
    refine ⟨𝔅, _, _, _, inferInstance, K, L.dualCarrier.subtype.comp f,
      Subtype.val_injective.comp hf, fun n => ?_, fun n => ?_, fun x => ht x, hm⟩
    · rw [← StarSubalgebra.map_map, hK, row, row, Nat.add_right_comm i 1 n]
      refine le_antisymm ?_ fun x hx => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx
      · obtain ⟨y, hy, hyx⟩ := L.exists_dualCarrier_eq hx
        exact ⟨y, hy, hyx⟩
    · refine (congrArg Subtype.val (he n)).trans ?_
      cases n with
      | zero => rfl
      | succ n =>
        rw [rowE, rowE, L.dual_e (Nat.le_add_left 1 _), Nat.add_right_comm i 1 n]

section Backward

variable (htr : ∀ a, L.tr (p a) = ((G.weight a / L.modulus ^ G.depth a : ℝ) : ℂ))
  {h : IsMinimalProjection (row L i 0) 1 ∧ (1 : 𝔄) ∉ projectionIdeal (row L i) (rowE L i) 0}
  {φ : G.V ≃ ProjectionVertex (row L i) (rowE L i)}
  (hφ : ∀ a, ∃ hp, φ a = vertexOf (row L i) (rowE L i) (G.depth a) (p a) hp)
  (hadj : ∀ a b, (projectionGraph (row L i) (rowE L i) h).adj (φ a) (φ b) =
    if G.adj a b then 1 else 0)
include htr hφ hadj

/-- The eigenvector equation of the weights, from the principal graph of the row. -/
theorem sum_weight_of_equiv (a : G.V) :
    ∑ b, (if G.adj a b then G.weight b else 0) = L.modulus * G.weight a := by
  obtain ⟨𝔅, _, _, _, _, K, f, hf, hK, he, ht, hm⟩ := exists_lattice_row i L
  choose hp hφ using hφ
  have hq (a : G.V) : ∃ q ∈ K.alg 0 (G.depth a), f q = p a := by
    have h' := (hp a).1.1
    rwa [← hK] at h'
  choose q hqm hq using hq
  have hmin (n : ℕ) (r : 𝔅) (hr : r ∈ K.alg 0 n) :
      IsMinimalProjection (row L i n) (f r) ∧ f r ∉ projectionIdeal (row L i) (rowE L i) n ↔
        IsMinimalProjection (K.alg 0 n) r ∧ r ∉ projectionIdeal (K.alg 0) K.e n := by
    rw [← hK, isMinimalProjection_map_subalgebra_iff f hf hr, ← map_projectionIdeal f hK he]
    exact and_congr_right fun _ => not_congr (Function.Injective.mem_set_image (f := f) hf)
  have heq (n : ℕ) (r s : 𝔅) : ProjectionEquiv (row L i n) (f r) (f s) ↔
      ProjectionEquiv (K.alg 0 n) r s := by
    rw [← hK, projectionEquiv_map_subalgebra_iff f hf]
  have hcor (n : ℕ) (r s : 𝔅) : finrank ℂ (projectionCorner (row L i) n (f r) (f s)) =
      finrank ℂ (projectionCorner (K.alg 0) n r s) := by
    rw [← map_projectionCorner f hK]
    exact (Submodule.equivMapOfInjective _ hf _).finrank_eq.symm
  have hqp (a : G.V) := (hmin _ _ (hqm a)).1 ((hq a).symm ▸ hp a)
  have hinj : Function.Injective fun a => vertexOf (K.alg 0) K.e _ (q a) (hqp a) := by
    intro a b hab
    obtain ⟨hd, h'⟩ := (vertexOf_eq_iff (hqp a) (hqp b)).1 hab
    refine φ.injective ?_
    rw [hφ, hφ, vertexOf_eq_iff, ← hq, ← hq, heq]
    exact ⟨hd, h'⟩
  have hsurj : Function.Surjective fun a => vertexOf (K.alg 0) K.e _ (q a) (hqp a) := by
    intro w
    obtain ⟨r, hr, hw⟩ := exists_eq_vertexOf w
    obtain ⟨a, ha⟩ := φ.surjective
      (vertexOf (row L i) (rowE L i) w.1 (f r) ((hmin _ _ hr.1.1).2 hr))
    rw [hφ, vertexOf_eq_iff, ← hq, heq] at ha
    exact ⟨a, ((vertexOf_eq_iff (hqp a) hr).2 ha).trans hw.symm⟩
  rw [← hm]
  refine (isRowShape_zero (L := K) (Equiv.ofBijective _ ⟨hinj, hsurj⟩) (fun a => rfl)
    (fun a b => ?_) fun a => ?_).sum_weight a
  · refine (adj_vertexOf (fun m n h => K.alg_mono 0 m 0 n le_rfl h) K.isMinimalProjection_one
      (hqp a) (hqp b)).trans ?_
    have h' := hadj a b
    rw [hφ, hφ, adj_vertexOf (monotone_row L i)] at h'
    rw [← hcor, ← hcor, hq, hq]
    exact h'
  · show K.modulus ^ G.depth a * (K.tr (vertexOf (K.alg 0) K.e _ (q a) (hqp a)).2.out.1).re = _
    have hd := L.modulus_pos.ne'
    rw [(projectionEquiv_out_vertexOf (hqp a)).tr_eq K, ← ht, hq, htr, Complex.ofReal_re, hm]
    field_simp

/-- A graph with depths, weights and minimal projections that is the principal graph of the row is a
row shape. -/
theorem isRowShape_of_equiv : IsRowShape L i G p := by
  have hsum := sum_weight_of_equiv htr hφ hadj
  choose hp hφ using hφ
  refine
    { sum_weight := hsum
      proj_base := ?_
      proj_mem := fun a => (hp a).1.1
      isStarProjection_proj := fun a => (hp a).1.2.1
      sandwich := fun a => (hp a).1.2.2.2
      tr_proj := htr
      ortho := fun a b hab hd x hx => ?_
      ortho_e := fun a k hk x hx => ?_
      corner := fun a b hab hd => ?_ }
  · refine L.eq_one_of_isMinimalProjection_alg_zero_zero ?_
    have h' := (hp G.base).1
    rw [G.depth_base, row, L.alg_eq_bot i (i + 0) le_rfl] at h'
    rwa [L.alg_eq_bot 0 0 le_rfl]
  · by_contra h0
    refine hab (φ.injective ?_)
    rw [hφ, hφ, vertexOf_eq_iff]
    exact ⟨hd, (L.projectionEquiv_of_mul_mul_ne_zero (hp a).1 (hd ▸ (hp b).1) hx h0).symm⟩
  · by_contra h0
    have hpa := (hp a).1.2.1
    have he := L.e_isStarProjection (i + k + 1) (by omega)
    obtain ⟨c, hc⟩ := (hp a).1.2.2.2 (x * L.e (i + k + 1) * star x)
      (by rw [hk]; exact mul_mem (mul_mem hx (e_mem_row k)) (star_mem hx))
    have hz : p a * x * L.e (i + k + 1) * star (p a * x * L.e (i + k + 1)) = c • p a := by
      rw [← hc, star_mul, star_mul, he.isSelfAdjoint.star_eq, hpa.isSelfAdjoint.star_eq]
      simp only [mul_assoc]
      rw [← mul_assoc (L.e (i + k + 1)) (L.e (i + k + 1)), he.isIdempotentElem.eq]
    have hc0 : c ≠ 0 := fun hc0 => h0 (star_eq_zero.1 (L.star_mul_self_eq_zero_iff.1 (by
      rw [star_star, hz, hc0, zero_smul])))
    refine (hp a).2 ((Submodule.smul_mem_iff _ hc0).1 ?_)
    have hm : p a ∈ row L i (k + 2) := hk ▸ (hp a).1.1
    rw [← hc, hk]
    refine Submodule.subset_span
      ⟨p a * x, mul_mem hm hx, star x * p a, mul_mem (star_mem hx) hm, ?_⟩
    show p a * (x * L.e (i + k + 1) * star x) * p a = p a * x * L.e (i + k + 1) * (star x * p a)
    simp only [mul_assoc]
  · have h' := hadj a b
    rw [hφ, hφ, adj_vertexOf (monotone_row L i), if_pos hd, if_pos hab] at h'
    obtain ⟨y, ⟨x, hx, hy⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot =>
      zero_ne_one (((congrArg (fun S : Submodule ℂ 𝔄 => finrank ℂ S) hbot).trans
        (finrank_bot ℂ 𝔄)).symm.trans h')
    exact ⟨x, hx, fun h0 => hy0 (hy.symm.trans ((mul_assoc _ _ _).symm.trans h0))⟩

end Backward

variable [Nontrivial 𝔄]

/-- **The principal graph of a row.**  A graph `G` with projections `p` is the shape of the row `i`
when `p` gives a bijection from its vertices to the vertices of the official principal graph of the
row that keeps depths and edges, and the weights are the normalised traces of the projections. -/
theorem isRowShape_iff : IsRowShape L i G p ↔
    (∀ a, L.tr (p a) = ((G.weight a / L.modulus ^ G.depth a : ℝ) : ℂ)) ∧
    ∃ φ : G.V ≃ PrincipalPart.NewVertex (row L i) (rowE L i),
      (∀ a, ∃ hp, φ a = ⟨G.depth a, Quot.mk _ ⟨p a, hp⟩⟩) ∧
      ∀ a b, (PrincipalPart.principalGraph (row L i) (rowE L i) (L.alg_eq_bot i i le_rfl)).adj
        (φ a) (φ b) = if G.adj a b then 1 else 0 := by
  have key := Links.Subfactor.oldPart_eq_projectionIdeal (row L i) (e := rowE L i) rfl
  have h := PrincipalPart.isMinimalProjection_one (M := row L i) (L.alg_eq_bot i i le_rfl)
    (rowE L i)
  unfold PrincipalPart.principalGraph PrincipalPart.NewVertex
  generalize_proofs h₁
  generalize PrincipalPart.oldPart (row L i) (rowE L i) = I at key h h₁ ⊢
  subst key
  exact ⟨fun H => ⟨H.tr_proj, exists_equiv_of_isRowShape H h⟩,
    fun ⟨htr, φ, hφ, hadj⟩ => isRowShape_of_equiv (h := h) htr hφ hadj⟩

end Published2.Links.SmallIndexSubfactors
