import Canon.Lemmas.Checks.Proofs.AmenableSubfactor
import Canon.Lemmas.Graph.SmallNorm.Extended
import Canon.Lemmas.Subfactor.Gap.Graded
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport

/-!
# The dimension vector of a principal graph in index four

A subfactor of index `4` is amenable, because its principal graph has norm `2`, so it is extremal
and its standard invariant is a tracial λ-lattice of modulus `2`. The trace weights of the lattice
are a weight on the principal graph: a function on the vertices with eigenvalue `2`, everywhere at
least `1`, and equal to `1` at the base.

On a connected graph a weight that is not constant makes the base an end of the graph: a single
edge leaves it.

## Main results

* `FurtherTheorems.IndexFour.isAmenable_of_jonesIndex_eq_four`: subfactors of index `4` are amenable.
* `FurtherTheorems.IndexFour.exists_isWeight`: the principal graph in index `4` has a weight.
* `FurtherTheorems.IndexFour.IsWeight.isEnd_base`: the base of a graph with an end is an end.
-/

open scoped ENNReal
open Subfactor

namespace FurtherTheorems.IndexFour

/-! ### Weights with eigenvalue two -/

section Weight

variable {V W : Type*}

/-- A weight on a pointed graph: a real function on the vertices, equal to `1` at the base and at
least `1` everywhere, such that the weights of the neighbours of a vertex, counted with the numbers
of edges, add up to twice its own weight. -/
structure IsWeight (Γ : PointedGraph V) (f : V → ℝ) : Prop where
  /-- The base has weight `1`. -/
  base : f Γ.base = 1
  /-- Every weight is at least `1`. -/
  one_le : ∀ v, 1 ≤ f v
  /-- The weights of the neighbours of `v` add up to `2 f v`; the sum is over any finite set that
  contains all of them. -/
  eigen : ∀ (v : V) (u : Finset V), (∀ w, Γ.adj v w ≠ 0 → w ∈ u) →
    ∑ w ∈ u, (Γ.adj v w : ℝ) * f w = 2 * f v

/-- A weight goes along an isomorphism of the underlying graphs that fits the bases. -/
theorem IsWeight.map {Γ : PointedGraph V} {f : V → ℝ} (hf : IsWeight Γ f) {Δ : PointedGraph W}
    (e : V ≃ W) (hbase : e Γ.base = Δ.base) (he : ∀ v w, Δ.adj (e v) (e w) = Γ.adj v w) :
    IsWeight Δ fun w => f (e.symm w) where
  base := by rw [← hbase, e.symm_apply_apply, hf.base]
  one_le w := hf.one_le _
  eigen w u hu := by
    have h := hf.eigen (e.symm w) (u.map e.symm.toEmbedding) fun v hv => by
      refine Finset.mem_map.2 ⟨e v, hu _ ?_, e.symm_apply_apply v⟩
      rwa [← e.apply_symm_apply w, he]
    rw [Finset.sum_map] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_toEmbedding, ← he, e.apply_symm_apply, e.apply_symm_apply]

/-- The vertex `v` is an end of the graph: it has a single neighbour, joined to it by one edge. -/
def IsEnd (Γ : PointedGraph V) (v : V) : Prop :=
  ∃ w, Γ.adj v w = 1 ∧ ∀ x, x ≠ w → Γ.adj v x = 0

variable {Γ : PointedGraph V} {f : V → ℝ}

/-- Two neighbours of a vertex of weight `1` have weights of sum at most `2`. -/
theorem IsWeight.add_le (hf : IsWeight Γ f) (hfin : ∀ v, {w | Γ.adj v w ≠ 0}.Finite) {v x y : V}
    (hv : f v = 1) (hxy : x ≠ y) (hx : Γ.adj v x ≠ 0) (hy : Γ.adj v y ≠ 0) : f x + f y ≤ 2 := by
  classical
  have h := hf.eigen v (hfin v).toFinset fun w hw => (hfin v).mem_toFinset.2 hw
  have hle : ∑ w ∈ {x, y}, (Γ.adj v w : ℝ) * f w ≤
      ∑ w ∈ (hfin v).toFinset, (Γ.adj v w : ℝ) * f w := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hf.one_le w))
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact (hfin v).mem_toFinset.2 hx
    · exact (hfin v).mem_toFinset.2 (Finset.mem_singleton.1 hw ▸ hy)
  rw [Finset.sum_pair hxy, h, hv, mul_one] at hle
  have h1 : (1 : ℝ) ≤ Γ.adj v x := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hx)
  have h2 : (1 : ℝ) ≤ Γ.adj v y := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hy)
  have h3 := le_mul_of_one_le_left (zero_le_one.trans (hf.one_le x)) h1
  have h4 := le_mul_of_one_le_left (zero_le_one.trans (hf.one_le y)) h2
  linarith

/-- **The base is an end.** If a connected graph with a weight has an end, then its base is one. -/
theorem IsWeight.isEnd_base (hf : IsWeight Γ f) (hfin : ∀ v, {w | Γ.adj v w ≠ 0}.Finite)
    (hconn : (SmallNormGraph.support Γ.adj).Connected) {v₀ : V} (hv₀ : IsEnd Γ v₀) :
    IsEnd Γ Γ.base := by
  classical
  -- a neighbour of the base of weight one makes the weight constant
  have key : ∀ w, Γ.adj Γ.base w ≠ 0 → f w ≠ 1 := by
    intro w hw hfw
    have hall : ∀ v, f v = 1 ∧ ∃ x, Γ.adj v x ≠ 0 ∧ f x = 1 := by
      intro v
      obtain ⟨p⟩ := hconn.preconnected Γ.base v
      suffices h : ∀ {a b : V}, (SmallNormGraph.support Γ.adj).Walk a b →
          (f a = 1 ∧ ∃ x, Γ.adj a x ≠ 0 ∧ f x = 1) → f b = 1 ∧ ∃ x, Γ.adj b x ≠ 0 ∧ f x = 1 from
        h p ⟨hf.base, w, hw, hfw⟩
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b c hab _ ih =>
        rintro ⟨ha, x, hx, hfx⟩
        have hab' : Γ.adj a b ≠ 0 := by
          rcases ((SimpleGraph.fromRel_adj (fun v w => Γ.adj v w ≠ 0) a b).1 hab).2 with h | h
          · exact h
          · rwa [Γ.adj_comm]
        refine ih ⟨?_, a, by rwa [Γ.adj_comm], ha⟩
        by_cases hxb : x = b
        · rw [← hxb, hfx]
        · have := hf.add_le hfin ha hxb hx hab'
          have := hf.one_le b
          linarith
    obtain ⟨w₀, h1, h0⟩ := hv₀
    have h := hf.eigen v₀ {w₀} fun x hx => by
      rw [Finset.mem_singleton]
      by_contra hne
      exact hx (h0 x hne)
    rw [Finset.sum_singleton, h1, (hall v₀).1, (hall w₀).1] at h
    norm_num at h
  have hbase := hf.eigen Γ.base (hfin Γ.base).toFinset fun w hw => (hfin _).mem_toFinset.2 hw
  obtain ⟨w, hw⟩ : ∃ w, Γ.adj Γ.base w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun w _ => by rw [hcon w, Nat.cast_zero, zero_mul], hf.base] at hbase
    norm_num at hbase
  have hlt : ∀ w, Γ.adj Γ.base w ≠ 0 → 1 < f w := fun w hw =>
    lt_of_le_of_ne (hf.one_le w) (key w hw).symm
  have hother : ∀ x, x ≠ w → Γ.adj Γ.base x = 0 := by
    intro x hx
    by_contra h
    have := hf.add_le hfin hf.base hx h hw
    have := hlt x h
    have := hlt w hw
    linarith
  refine ⟨w, ?_, hother⟩
  have h := hf.eigen Γ.base {w} fun x hx => by
    rw [Finset.mem_singleton]
    by_contra hne
    exact hx (hother x hne)
  rw [Finset.sum_singleton, hf.base, mul_one] at h
  have h1 := hlt w hw
  have h2 : (Γ.adj Γ.base w : ℝ) < 2 := by
    have h0 : (0 : ℝ) < Γ.adj Γ.base w := Nat.cast_pos.2 (Nat.pos_of_ne_zero hw)
    nlinarith
  have h3 : Γ.adj Γ.base w < 2 := by exact_mod_cast h2
  omega

end Weight

/-! ### The weight of a principal graph -/

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- The principal graph of a subfactor of index `4` has norm `2`. -/
theorem graphNorm_eq_two (hΓ : N.IsPrincipalGraph M Γ)
    (h : VonNeumannAlgebra.jonesIndex N M = 4) : Γ.graphNorm = 2 := by
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · have hle := (sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1
      hΓ.2.2.2.2).1
    by_contra hlt
    refine absurd (hle.trans_eq h) (not_le.2 ?_)
    calc (4 : ℝ≥0∞) = 2 ^ 2 := by norm_num
      _ < _ := ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hlt)
  · obtain ⟨c, hc, hc2, hN⟩ := SmallNormGraph.exists_normLE_of_graphNorm_lt Γ hlt
    rcases isExtended_or_isInfinite_of_jonesIndex_eq_four hΓ h with he | hi
    · exact he.not_normLE hc hc2 hN
    · exact hi.not_normLE hc hc2 hN

/-- **A subfactor of index `4` is amenable.** -/
theorem isAmenable_of_jonesIndex_eq_four (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : VonNeumannAlgebra.jonesIndex N M = 4) : IsAmenable N M := by
  have htop : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := h ▸ by norm_num
  obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM htop
  exact ⟨hN, hM, hNM, htop, V, Γ, hΓ.2.2.2.2, by rw [graphNorm_eq_two hΓ h, h]; norm_num⟩

/-- The standard invariant of a subfactor of index `4` is a standard tracial λ-lattice of modulus
`2`. -/
theorem exists_lambdaLattice (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : VonNeumannAlgebra.jonesIndex N M = 4) :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (L : LambdaLattice 𝔄), L.IsStandard ∧ L.modulus = 2 ∧
        IsStandardInvariant N M L.toCommutingSquareLattice := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, hL, hidx⟩ :=
    SmallIndexSubfactors.exists_lambdaLattice_of_isExtremal
      (Checks.isExtremal_of_isAmenable (isAmenable_of_jonesIndex_eq_four hN hM hNM h))
  refine ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, ?_, hL⟩
  rw [h, show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) by norm_num,
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (sq_nonneg _)] at hidx
  exact ((sq_eq_sq₀ (by norm_num) L.modulus_pos.le).1 hidx).symm

/-- The trace weights of a standard λ-lattice of modulus `2` are a weight on its principal
graph. -/
theorem isWeight_traceWeight {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hd : L.modulus = 2) :
    IsWeight L.principalGraph L.traceWeight := by
  classical
  have h := L.isGraded_wgraph hst
  refine ⟨h.wt_base, h.one_le_wt, fun v u hu => ?_⟩
  have hfin : {w : L.PrincipalVertex | w.1 = v.1 + 1 ∨ v.1 = w.1 + 1}.Finite :=
    ((h.finite_depth (v.1 + 1)).union (h.finite_depth (v.1 - 1))).subset fun w hw => by
      rcases hw with hw | hw
      · exact .inl hw
      · exact .inr (show w.1 = v.1 - 1 by omega)
  have h1 := h.eigen v (u ∪ hfin.toFinset) fun w hw =>
    Finset.mem_union_right _ (hfin.mem_toFinset.2 hw)
  rw [hd] at h1
  refine (Finset.sum_subset Finset.subset_union_left fun w _ hw => ?_).trans h1
  have : L.principalGraph.adj v w = 0 := by
    by_contra hne
    exact hw (hu w hne)
  rw [this, Nat.cast_zero, zero_mul]

/-- **The dimension vector in index `4`**: the principal graph of a subfactor of index `4` has a
weight. -/
theorem exists_isWeight (hΓ : N.IsPrincipalGraph M Γ)
    (h : VonNeumannAlgebra.jonesIndex N M = 4) : ∃ f, IsWeight Γ f := by
  obtain ⟨𝔄, _, _, _, _, L, hst, hd, hL⟩ := exists_lambdaLattice hΓ.1 hΓ.2.1 hΓ.2.2.1 h
  obtain ⟨e, he, hadj⟩ := isomorphic_symm ((SmallIndexSubfactors.isPrincipalGraph_iff_lattice
    hL).1 hΓ)
  exact ⟨_, (isWeight_traceWeight hst hd).map e he hadj⟩

/-- In the principal graph of a subfactor of index `4` with an end the base is an end. -/
theorem isEnd_base_of_isPrincipalGraph (hΓ : N.IsPrincipalGraph M Γ)
    (h : VonNeumannAlgebra.jonesIndex N M = 4) {v : V} (hv : IsEnd Γ v) : IsEnd Γ Γ.base := by
  obtain ⟨f, hf⟩ := exists_isWeight hΓ h
  exact hf.isEnd_base (finite_neighbours_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1
    hΓ.2.2.2.2) (connected_support_of_isPrincipalGraph hΓ) hv

end FurtherTheorems.IndexFour
