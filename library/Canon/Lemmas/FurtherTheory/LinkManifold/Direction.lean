/-
The direction of framed manifolds off a linear subspace, as a map to the link.
-/
import Canon.FurtherTheory.OverLink
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.FurtherTheory.CollarProduct
import Canon.Lemmas.FurtherNotions.OverLink.Approximation
import Mathlib.Topology.Homotopy.Basic

/-!
# Framed manifolds off `ℝ^d` over the link of `ℝ^d`

The link of `ℝ^d` in `ℝ^n` is a sphere of dimension `n - d - 1`.  A framed manifold in `ℝ^∞ × ℝ^n`
whose projection to `ℝ^n` does not meet `ℝ^d` has a map to the link, the direction from `ℝ^d`.

## Main definitions and results

* `FurtherTheory.LinkManifold.linkHomeomorph`: the link is a sphere.
* `FurtherTheory.LinkManifold.direction`: the direction from `ℝ^d` as a map to the link.
* `FurtherTheory.LinkManifold.offLinear`: a framed manifold off `ℝ^d` with its direction.
* `FurtherTheory.LinkManifold.exists_copy_homotopic`: up to homotopy every map to the link is the
  direction of a copy.
-/

open Topology FactorizationHomology ChainFactorization SliceExtension FurtherNotions
open scoped unitInterval

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ}

/-- The link of `ℝ^d` is the sphere of unit vectors normal to `ℝ^d`. -/
theorem mem_normalSphere_iff {v : Fin n → ℝ} :
    v ∈ Collar.normalSphere d n ↔ (∀ i : Fin n, (i : ℕ) < d → v i = 0) ∧ ∑ i, v i ^ 2 = 1 := by
  have h : rest d n v = v ↔ ∀ i : Fin n, (i : ℕ) < d → v i = 0 := by
    refine funext_iff.trans (forall_congr' fun i => ?_)
    rw [rest_apply]
    split_ifs with hi
    · exact ⟨fun h _ => h.symm, fun h => (h hi).symm⟩
    · exact iff_of_true rfl fun h => (hi h).elim
  refine (and_congr_left' h).trans (and_congr_right fun hv => ?_)
  rw [Collar.normalInner, h.2 hv]
  simp only [sq]

/-- The link of `ℝ^d` in `ℝ^n` is the sphere `S^(n-d-1)`. -/
def linkHomeomorph (h : d ≤ n) : Link d n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1 :=
  (Homeomorph.subtype (.refl _) fun _ => mem_normalSphere_iff.symm).trans
    (Collar.normalSphereHomeomorph h)

/-- The direction from `ℝ^d`, as a map to the link. -/
def direction (d n : ℕ) : C({x : Fin n → ℝ // rest d n x ≠ 0}, Link d n) :=
  ⟨fun x => ⟨Collar.direction d x.1, mem_normalSphere_iff.1 (Collar.direction_mem x.2)⟩,
    (Collar.continuousOn_direction.comp_continuous continuous_subtype_val
      fun x => x.2).subtype_mk _⟩

/-- The direction of a point of the link is the point itself. -/
theorem direction_link (v : Link d n) (hv : rest d n v.1 ≠ 0) : direction d n ⟨v.1, hv⟩ = v :=
  Subtype.ext (Collar.direction_of_mem (mem_normalSphere_iff.2 v.2)).2

/-- The piece `P` off `ℝ^d`, with the direction from `ℝ^d` as its map to the link. -/
def offLinear (P : Piece n) (hP : ∀ p, rest d n (P.incl p).2 ≠ 0) : LinkManifold d n :=
  .of P ((direction d n).comp ⟨fun p => ⟨(P.incl p).2, hP p⟩,
    (continuous_snd.comp (Piece.isEmbedding_incl P).continuous).subtype_mk _⟩)

/-- A vector that makes an acute angle with another in the normal directions does not lie in `ℝ^d`.
-/
theorem rest_ne_zero_of_normalInner_pos {v w : Fin n → ℝ} (h : 0 < Collar.normalInner d v w) :
    rest d n v ≠ 0 := fun h₀ => by
  simp [Collar.normalInner, h₀] at h

/-- A map to the link is homotopic to the direction of a map that makes acute angles with it. -/
theorem homotopic_direction {X : Type*} [TopologicalSpace X] (u : C(X, Fin n → ℝ))
    (g : C(X, Link d n)) (h : ∀ x, 0 < Collar.normalInner d (u x) (g x).1) :
    ((direction d n).comp ⟨fun x => ⟨u x, rest_ne_zero_of_normalInner_pos (h x)⟩,
      u.continuous.subtype_mk _⟩).Homotopic g := by
  let w : I × X → Fin n → ℝ := fun p => (1 - p.1 : ℝ) • u p.2 + (p.1 : ℝ) • (g p.2).1
  have hpos : ∀ p, 0 < Collar.normalInner d (w p) (g p.2).1 := fun p => by
    have h₁ : Collar.normalInner d (w p) (g p.2).1 =
        (1 - p.1) * Collar.normalInner d (u p.2) (g p.2).1 + p.1 := by
      simp only [Collar.normalInner, w, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show ∑ i, rest d n (g p.2).1 i * rest d n (g p.2).1 i = 1
        from (mem_normalSphere_iff.2 (g p.2).2).2, mul_one]
    rw [h₁]
    rcases (unitInterval.nonneg p.1).eq_or_lt with h₀ | h₀
    · simpa [← h₀] using h p.2
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 (unitInterval.le_one p.1)) (h p.2).le) h₀
  have hc : Continuous w := by fun_prop
  refine ⟨⟨(direction d n).comp ⟨fun p => ⟨w p, rest_ne_zero_of_normalInner_pos (hpos p)⟩,
    hc.subtype_mk _⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact congrArg (direction d n) (Subtype.ext (by simp [w]))
  · refine Eq.trans (congrArg (direction d n) (Subtype.ext ?_)) (direction_link (g x) ?_)
    · simp [w]
    · exact fun h₀ => by simpa [w, h₀] using rest_ne_zero_of_normalInner_pos (hpos (1, x))

/-- A vector near a point of the link makes an acute angle with it in the normal directions. -/
theorem normalInner_pos_of_dist_lt {u : Fin n → ℝ} {v : Link d n} (h : dist u v.1 < 1 / (n + 1)) :
    0 < Collar.normalInner d u v.1 := by
  have hv' := (mem_normalSphere_iff.2 v.2).2
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hv : ∀ i, |rest d n v.1 i| ≤ 1 := fun i => by
    refine abs_le_one_iff_mul_self_le_one.2 (le_trans ?_ hv'.le)
    exact Finset.single_le_sum (f := fun i => rest d n v.1 i * rest d n v.1 i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hu : ∀ i, |rest d n (v.1 - u) i| ≤ 1 / (n + 1) := fun i => by
    rw [rest_apply]
    split_ifs
    · simpa using (one_div_pos.2 hn).le
    · refine le_trans ?_ h.le
      rw [dist_comm, dist_eq_norm]
      exact norm_le_pi_norm (v.1 - u) i
  have h₁ : Collar.normalInner d (v.1 - u) v.1 ≤ n * (1 / (n + 1)) := by
    refine (Finset.sum_le_card_nsmul _ _ (1 / (n + 1) : ℝ) fun i _ => ?_).trans (by simp)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv i)).trans (hu i)
  have h₂ : Collar.normalInner d (v.1 - u) v.1 =
      Collar.normalInner d v.1 v.1 - Collar.normalInner d u v.1 := by
    simp only [Collar.normalInner, map_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have h₃ : (n : ℝ) * (1 / (n + 1)) < 1 := by
    rw [mul_one_div, div_lt_one hn]
    exact lt_add_one _
  linarith

/-- Every piece is isomorphic to a framed manifold. -/
theorem exists_manifold_copy (P : Piece n) :
    ∃ (M : FramedManifold n) (e : Emb1 P (Sum.inr M)) (e' : Emb1 (Sum.inr M) P),
      e'.comp e = Emb1.id _ ∧ e.comp e' = Emb1.id _ := by
  obtain ⟨M, e, he⟩ := exists_isUnion_inr P
  have hd : ∀ {Q : Piece n} (c : Emb1 P Q) (i j : Unit), i ≠ j →
      Disjoint (Set.range c.map) (Set.range c.map) := fun _ _ _ h => (h rfl).elim
  have h : (he.glue (fun _ => Emb1.id P) (hd _)).comp e = Emb1.id P := he.glue_comp _ (hd _) ()
  refine ⟨M, e, _, h, (he.eq_glue (fun _ => e) (hd _) _ fun _ => ?_).trans
    (he.eq_glue (fun _ => e) (hd _) _ fun _ => Emb1.id_comp _).symm⟩
  rw [Emb1.comp_assoc, h, Emb1.comp_id]

/-- Every framed manifold `M` over the link has a copy off `ℝ^d` whose direction from `ℝ^d` is
homotopic to the map of `M`. -/
theorem exists_copy_homotopic (M : LinkManifold d n) :
    ∃ (M' : FramedManifold n) (hM' : ∀ p, rest d n (Piece.incl (Sum.inr M') p).2 ≠ 0)
      (i : Emb1 (Sum.inr M') M.piece) (i' : Emb1 M.piece (Sum.inr M')),
        i'.comp i = Emb1.id _ ∧ i.comp i' = Emb1.id _ ∧
          (offLinear (Sum.inr M') hM').toLink.Homotopic (M.toLink.comp i.map) := by
  obtain ⟨N, c', c, hc, hc'⟩ := exists_manifold_copy M.piece
  let g : C(N.support, Link d n) := M.toLink.comp c.map
  obtain ⟨φ, hφ, hφg⟩ := exists_isSmoothMap_dist_lt N
    (⟨fun p => (g p).1, continuous_subtype_val.comp g.continuous⟩ : C(N.support, Fin n → ℝ))
    (ε := 1 / (n + 1)) (by positivity)
  obtain ⟨M', i', i, h₁, h₂, h⟩ := exists_copy N φ hφ
  have hi : ∀ q, i'.map (i.map q) = q := fun q => DFunLike.congr_fun (congrArg Emb1.map h₂) q
  have hpos : ∀ q, 0 < Collar.normalInner d (Piece.incl (Sum.inr M') q).2 (g (i.map q)).1 :=
    fun q => normalInner_pos_of_dist_lt (by
      rw [← hi q, h, hi]
      exact hφg _)
  refine ⟨M', fun q => rest_ne_zero_of_normalInner_pos (hpos q), c.comp i, i'.comp c', ?_, ?_,
    homotopic_direction ⟨fun q => (Piece.incl (Sum.inr M') q).2,
      continuous_snd.comp (Piece.isEmbedding_incl _).continuous⟩ (g.comp i.map) hpos⟩
  · rw [Emb1.comp_assoc, ← Emb1.comp_assoc c', hc', Emb1.id_comp, h₂]
  · rw [Emb1.comp_assoc, ← Emb1.comp_assoc i, h₁, Emb1.id_comp, hc]

end FurtherTheory.LinkManifold
