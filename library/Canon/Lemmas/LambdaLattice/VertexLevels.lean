import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.Subfactor.Gap.LevelCount
import Canon.Lemmas.Subfactor.Gap.GradedFinite

/-!
# The vertices of the principal graph on the levels of a λ-lattice

A vertex of depth `a` appears on every level `a + 2 t`, through its representative multiplied by
`e (a + 1) e (a + 3) ⋯ e (a + 2 t - 1)`. These projections are the classes of minimal projections
of `A 0 k`, and the multiplicities between consecutive levels are the numbers of edges of the
principal graph: the Bratteli diagram of the tower `A 0 k` is the principal graph reflected.

## Main results

* `LambdaLattice.levelRep`: the representative of a vertex on a higher level.
* `LambdaLattice.exists_levelRep_projectionEquiv`, `LambdaLattice.eq_of_levelRep_projectionEquiv`:
  they list the classes of minimal projections of a level once each.
* `LambdaLattice.finrank_corner_levelRep`: multiplicities between consecutive levels.
* `LambdaLattice.levelVertices`: the finite set of the vertices that appear on a level.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The representative of the vertex `v` on the level `v.1 + 2 t`. -/
noncomputable def levelRep (v : L.PrincipalVertex) : ℕ → 𝔄
  | 0 => v.2.out.1
  | t + 1 => levelRep v t * L.e (v.1 + 2 * t + 1)

/-- The representative of a vertex on a level is a minimal projection of that level. -/
theorem isMinimalProjection_levelRep (v : L.PrincipalVertex) (t : ℕ) :
    IsMinimalProjection (L.alg 0 (v.1 + 2 * t)) (L.levelRep v t) := by
  induction t with
  | zero => exact v.2.out.2.1
  | succ t ih => exact L.isMinimalProjection_mul_e (v.1 + 2 * t) ih

/-- The representative of a vertex on a level, with the level named. -/
theorem isMinimalProjection_levelRep' (v : L.PrincipalVertex) {t k : ℕ} (h : v.1 + 2 * t = k) :
    IsMinimalProjection (L.alg 0 k) (L.levelRep v t) :=
  h ▸ L.isMinimalProjection_levelRep v t

/-- The step of the representative, with the level named. -/
theorem levelRep_succ (v : L.PrincipalVertex) {t k : ℕ} (h : v.1 + 2 * t = k) :
    L.levelRep v (t + 1) = L.levelRep v t * L.e (k + 1) :=
  h ▸ rfl

/-- Every minimal projection of a level is equivalent to the representative of a vertex. -/
theorem exists_levelRep_projectionEquiv {k : ℕ} {q : 𝔄}
    (hq : IsMinimalProjection (L.alg 0 k) q) : ∃ (v : L.PrincipalVertex) (t : ℕ),
      v.1 + 2 * t = k ∧ ProjectionEquiv (L.alg 0 k) q (L.levelRep v t) := by
  induction k using Nat.strong_induction_on generalizing q with
  | _ k ih =>
    by_cases hqJ : q ∈ L.basicIdeal k
    · rcases Nat.lt_or_ge k 2 with hk | hk
      · exfalso
        have h0 : L.basicIdeal k = ⊥ := by
          unfold basicIdeal
          rw [Submodule.span_eq_bot]
          rintro a ⟨x, -, y, -, rfl⟩
          rw [show k - 1 = 0 by omega, L.e_zero, mul_zero, zero_mul]
        rw [h0, Submodule.mem_bot] at hqJ
        exact hq.2.2.1 hqJ
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        obtain ⟨r, hr, hequiv⟩ := L.exists_projectionEquiv_mul_e j hq hqJ
        obtain ⟨v, t, hvt, hrv⟩ := ih j (by omega) hr
        refine ⟨v, t + 1, by omega, ?_⟩
        have hrep := L.isMinimalProjection_levelRep' v hvt
        rw [L.levelRep_succ v hvt]
        exact hequiv.trans hq.2.1.isIdempotentElem
          (L.isStarProjection_mul_e j hrep.1 hrep.2.1).isIdempotentElem (hrv.mul_e L j)
    · obtain ⟨v, hv, he⟩ := L.exists_vertex_projectionEquiv hq hqJ
      exact ⟨v, 0, by omega, he⟩

/-- On one level, different vertices have inequivalent representatives. -/
theorem eq_of_levelRep_projectionEquiv {v w : L.PrincipalVertex} {t s k : ℕ}
    (hv : v.1 + 2 * t = k) (hw : w.1 + 2 * s = k)
    (h : ProjectionEquiv (L.alg 0 k) (L.levelRep v t) (L.levelRep w s)) : v = w := by
  induction t generalizing s k with
  | zero =>
    rcases s with _ | s
    · exact L.eq_of_projectionEquiv_out (k := k) (by omega) (by omega) h
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hws : w.1 + 2 * s = j := by omega
      rw [L.levelRep_succ w hws] at h
      obtain ⟨h1, h2⟩ := L.isMinimalProjection_out v (k := j + 2) (by omega)
      exact absurd h (L.not_projectionEquiv_mul_e j h1.2.1.isIdempotentElem h2
        (L.isMinimalProjection_levelRep' w hws).1)
  | succ t ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hvt : v.1 + 2 * t = j := by omega
    rw [L.levelRep_succ v hvt] at h
    have hv' := L.isMinimalProjection_levelRep' v hvt
    rcases s with _ | s
    · obtain ⟨h1, h2⟩ := L.isMinimalProjection_out w (k := j + 2) (by omega)
      exact absurd h.symm (L.not_projectionEquiv_mul_e j h1.2.1.isIdempotentElem h2 hv'.1)
    · have hws : w.1 + 2 * s = j := by omega
      rw [L.levelRep_succ w hws] at h
      have hw' := L.isMinimalProjection_levelRep' w hws
      exact ih hvt hws
        (L.projectionEquiv_of_projectionEquiv_mul_e j hv'.1 hw'.1 hv'.2.1 hw'.2.1 h)

/-- Vertices whose depths do not differ by one are not joined. -/
theorem adj_eq_zero_of_fst {v w : L.PrincipalVertex} (h₁ : w.1 ≠ v.1 + 1) (h₂ : v.1 ≠ w.1 + 1) :
    L.principalGraph.adj v w = 0 := by
  show (if _ then _ else _) = _
  rw [if_neg h₁, if_neg h₂]

/-- The multiplicity of a vertex of one level in a vertex of the next is the number of edges. -/
theorem finrank_corner_levelRep {v u : L.PrincipalVertex} {t s k : ℕ} (hv : v.1 + 2 * t = k)
    (hu : u.1 + 2 * s = k + 1) :
    finrank ℂ (L.corner (k + 1) (L.levelRep v t) (L.levelRep u s)) =
      L.principalGraph.adj v u := by
  induction k using Nat.strong_induction_on generalizing v u t s with
  | _ k ih =>
    rcases s with _ | s
    · rcases t with _ | t
      · exact (L.adj_eq_finrank_corner (by omega) (by omega)).symm
      · rw [L.adj_eq_zero_of_fst (by omega) (by omega)]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hvt : v.1 + 2 * t = j := by omega
        have hvm := L.isMinimalProjection_levelRep' v hvt
        have hm := L.isMinimalProjection_mul_e j hvm
        obtain ⟨h1, h2⟩ := L.isMinimalProjection_out u (k := j + 2 + 1) (by omega)
        have hJ : L.levelRep v t * L.e (j + 1) ∈ L.basicIdeal (j + 2) :=
          Submodule.subset_span ⟨L.levelRep v t, L.mem_alg_zero_of_le (by omega) hvm.1, 1,
            one_mem _, by rw [mul_one]; rfl⟩
        have hbot : L.corner (j + 2 + 1) (L.levelRep v (t + 1)) (L.levelRep u 0) = ⊥ := by
          rw [L.levelRep_succ v hvt, eq_bot_iff]
          intro y hy
          obtain ⟨x, hx, rfl⟩ := (L.mem_corner (j + 2 + 1)).1 hy
          exact (Submodule.mem_bot ℂ).2
            (L.mul_mul_eq_zero_of_mem_basicIdeal (j + 2) hJ hm.1 h1 h2 hx)
        rw [hbot, finrank_bot]
    · rcases k with _ | k
      · omega
      · have hus : u.1 + 2 * s = k := by omega
        have hu' := L.isMinimalProjection_levelRep' u hus
        have hv' := L.isMinimalProjection_levelRep' v hv
        rw [L.levelRep_succ u hus, L.finrank_corner_mul_e k hv'.2.1.isSelfAdjoint.star_eq hv'.1
          hu'.1 hu'.2.1.isSelfAdjoint.star_eq, ih k (by omega) hus hv]
        exact L.principalGraph.adj_comm u v

/-- A vertex of level `k`: its depth is at most `k` and has the parity of `k`. -/
theorem finite_setOf_level (k : ℕ) :
    {v : L.PrincipalVertex | ∃ t, v.1 + 2 * t = k}.Finite := by
  have h : {v : L.PrincipalVertex | ∃ t, v.1 + 2 * t = k} ⊆
      ⋃ a ∈ Set.Iic k, {v : L.PrincipalVertex | v.1 = a} := by
    rintro v ⟨t, ht⟩
    exact Set.mem_biUnion (Set.mem_Iic.2 (show v.1 ≤ k by omega)) rfl
  exact ((Set.finite_Iic k).biUnion fun a _ => L.finite_setOf_fst_eq a).subset h

/-- The vertices of a level. -/
noncomputable def levelVertices (k : ℕ) : Finset L.PrincipalVertex :=
  (L.finite_setOf_level k).toFinset

/-- Membership in the vertices of a level. -/
theorem mem_levelVertices {k : ℕ} {v : L.PrincipalVertex} :
    v ∈ L.levelVertices k ↔ ∃ t, v.1 + 2 * t = k := by
  simp [levelVertices]

/-- The representative of a vertex of level `k` on that level. -/
noncomputable def repAt (k : ℕ) (v : L.PrincipalVertex) : 𝔄 :=
  L.levelRep v ((k - v.1) / 2)

/-- The representative on a named level. -/
theorem repAt_eq {k t : ℕ} {v : L.PrincipalVertex} (h : v.1 + 2 * t = k) :
    L.repAt k v = L.levelRep v t := by
  rw [repAt, show (k - v.1) / 2 = t by omega]

end LambdaLattice
