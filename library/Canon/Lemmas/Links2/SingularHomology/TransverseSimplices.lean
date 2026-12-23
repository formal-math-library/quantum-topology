import Canon.Lemmas.Links2.SingularHomology.DifferenceChain
import Canon.Lemmas.Links2.SingularHomology.SimplexAround
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Affine simplices of complementary dimension

Let `v₀, …, v_p` and `w₀, …, w_q` be points of `ℝᵖ⁺ᑫ` whose edge vectors `vᵢ - v₀`, `wₖ - w₀` form a
basis.  The difference `x - y` of a point `x` of the simplex `[v₀, …, v_p]` and a point `y` of
`[w₀, …, w_q]` determines both.

## Main results

* `Published2.SingularHomology.differenceChain_mem_of_pos`: the boundary of the difference chain of
  the two simplices misses the differences of interior points.
* `Published2.SingularHomology.eq_firstShuffle_of_map_eq`: a point near one corner of the product of
  the two simplices lies in one simplex only.
* `Published2.SingularHomology.det_firstShuffle`: the determinant of this simplex.
-/

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory Opposite Simplicial AlgebraicTopology Finset

section Path

variable {p q : ℕ}

/-- The shuffle which makes all steps in the first direction first. -/
def firstShuffle (p q : ℕ) : Shuffle p q :=
  ⟨fun t => (⟨min t p, by omega⟩, ⟨t - p, by omega⟩), fun s t h => by
    have h' : (s : ℕ) ≤ t := h
    exact ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_le_mk.2 (by omega)⟩, fun t => by
    change min (t : ℕ) p + (t - p) = t
    omega⟩

/-- Its sign is positive. -/
theorem sign_firstShuffle : (firstShuffle p q).sign = 1 := by
  rw [Shuffle.sign, sum_eq_zero, pow_zero]
  intro t _
  refine ite_eq_right_iff.2 fun h => ?_
  have h' : min (t : ℕ) p < min ((t : ℕ) + 1) p := h
  change (t : ℕ) - p = 0
  omega

/-- It is the only shuffle through the corner `(p, 0)`. -/
theorem eq_firstShuffle {s : Shuffle p q} {t : Fin (p + q + 1)}
    (h : s.1 t = (Fin.last p, 0)) : s = firstShuffle p q := by
  have ht : (t : ℕ) = p := by
    have := s.2.2 t
    rw [h] at this
    simpa using this.symm
  refine Subtype.ext (funext fun r => ?_)
  have hr := s.2.2 r
  have h1 : ((s.1 r).1 : ℕ) ≤ p := Nat.lt_succ_iff.1 (s.1 r).1.2
  suffices h2 : ((s.1 r).1 : ℕ) = min (r : ℕ) p ∧ ((s.1 r).2 : ℕ) = (r : ℕ) - p from
    Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
  rcases le_total r t with hrt | hrt
  · have h3 : ((s.1 r).2 : ℕ) ≤ 0 := by
      have := (s.2.1 hrt).2
      rw [h] at this
      exact this
    have h4 : (r : ℕ) ≤ t := hrt
    omega
  · have h3 : p ≤ ((s.1 r).1 : ℕ) := by
      have := (s.2.1 hrt).1
      rw [h] at this
      exact this
    have h4 : (t : ℕ) ≤ r := hrt
    omega

end Path

section Point

/-- The only shuffle of a simplex and a point. -/
theorem eq_firstShuffle_zero {p : ℕ} (s : Shuffle p 0) : s = firstShuffle p 0 := by
  refine eq_firstShuffle (t := Fin.last p)
    (Prod.ext (Fin.ext ?_) (Subsingleton.elim (α := Fin 1) _ _))
  have h := s.2.2 (Fin.last p)
  rw [Subsingleton.elim (α := Fin 1) (s.1 (Fin.last p)).2 0] at h
  exact h

/-- The difference chain of an affine simplex and a point is the translated simplex. -/
theorem differenceChain_affineSimplex_point {n p : ℕ} (v : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    differenceChain (q := 0) (Finsupp.single (affineSimplex v) (1 : ℤ))
        (Finsupp.single (affineSimplex ![a]) (1 : ℤ)) =
      Finsupp.single (affineSimplex fun j => v j - a) (1 : ℤ) := by
  have : Subsingleton (Shuffle p 0) :=
    ⟨fun s t => (eq_firstShuffle_zero s).trans (eq_firstShuffle_zero t).symm⟩
  refine (differenceChain_affineSimplex v ![a]).trans
    ((Fintype.sum_subsingleton _ (firstShuffle p 0)).trans ?_)
  refine congrArg₂ Finsupp.single (congrArg affineSimplex (funext fun j => ?_)) sign_firstShuffle
  have h : ((firstShuffle p 0).1 j).1 = j := Fin.ext (min_eq_left (Nat.lt_succ_iff.1 j.2))
  exact congrArg₂ (fun i k => v i - ![a] k) h (Subsingleton.elim (α := Fin 1) _ 0)

/-- The points of an affine simplex with barycentre `a`. -/
theorem affine_around {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (fun k => a + WithLp.toLp 2 fun i : Fin n =>
      (if k = i.succ then 1 else 0) - 1 / ((n : ℝ) + 1)) t =
        a + WithLp.toLp 2 fun i => t i.succ - 1 / ((n : ℝ) + 1) := by
  have ht : ∑ k, t k = 1 := t.2.2
  rw [SingularSimplex.affine_apply, sum_congr rfl fun k _ => smul_add (t k) _ _, sum_add_distrib,
    ← sum_smul, ht, one_smul]
  congr 1
  ext i
  simp [mul_sub, sum_sub_distrib, ← sum_mul, ht]

/-- The positive simplex around a point is an affine simplex. -/
theorem simplexAround_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    simplexAround a = Finsupp.single (affineSimplex fun k => a + WithLp.toLp 2 fun i =>
      (if k = i.succ then 1 else 0) - 1 / ((n : ℝ) + 1)) (1 : ℤ) :=
  congrArg (Finsupp.single · 1) ((TopCat.toSSetObjEquiv _ _).injective
    (ContinuousMap.ext fun t => (affine_around a t).symm))

end Point

section Crossing

variable {p q : ℕ} (v : Fin (p + 1) → EuclideanSpace ℝ (Fin (p + q)))
  (w : Fin (q + 1) → EuclideanSpace ℝ (Fin (p + q)))

/-- The edge vectors `v₁ - v₀, …, v_p - v₀, w₁ - w₀, …, w_q - w₀`, as the columns of a matrix. -/
def crossingMatrix : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.of fun i j =>
    (Fin.append (fun k => v k.succ - v 0) (fun k => w k.succ - w 0) j :
      EuclideanSpace ℝ (Fin (p + q))) i

/-- An affine simplex in terms of its edge vectors at the first vertex. -/
theorem affine_eq_add_sum {n m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (x : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.affine v x = v 0 + ∑ k : Fin m, x k.succ • (v k.succ - v 0) := by
  have h := x.2.2
  rw [Fin.sum_univ_succ] at h
  have h0 : x 0 = 1 - ∑ k : Fin m, x k.succ := eq_sub_of_add_eq h
  rw [SingularSimplex.affine_apply, Fin.sum_univ_succ, h0]
  simp only [smul_sub, sum_sub_distrib, sub_smul, one_smul, sum_smul]
  abel

/-- A point of the standard simplex is given by all its coordinates but the first. -/
theorem ext_succ {m : ℕ} {x x' : stdSimplex ℝ (Fin (m + 1))}
    (h : ∀ k : Fin m, x k.succ = x' k.succ) : x = x' := by
  refine stdSimplex.ext (funext fun k => ?_)
  have h1 := x.2.2
  have h2 := x'.2.2
  rw [Fin.sum_univ_succ] at h1 h2
  have e1 : x 0 = 1 - ∑ k : Fin m, x k.succ := eq_sub_of_add_eq h1
  have e2 : x' 0 = 1 - ∑ k : Fin m, x' k.succ := eq_sub_of_add_eq h2
  exact Fin.cases (by rw [e1, e2, sum_congr rfl fun k _ => h k]) h k

variable {v w}

/-- If the edge vectors are linearly independent, the difference of a point of one simplex and a
point of the other determines both. -/
theorem eq_and_eq_of_affine_sub_eq (h : (crossingMatrix v w).det ≠ 0)
    {x x' : stdSimplex ℝ (Fin (p + 1))} {y y' : stdSimplex ℝ (Fin (q + 1))}
    (hxy : SingularSimplex.affine v x - SingularSimplex.affine w y =
      SingularSimplex.affine v x' - SingularSimplex.affine w y') : x = x' ∧ y = y' := by
  have key := Matrix.eq_zero_of_mulVec_eq_zero h
    (v := Fin.append (fun k => x k.succ - x' k.succ) fun k => y' k.succ - y k.succ) (by
      ext i
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (p + q)) => z i) hxy
      simp only [affine_eq_add_sum] at h1
      simp only [Matrix.mulVec, dotProduct, crossingMatrix, Matrix.of_apply, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right]
      simp only [PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul] at h1 ⊢
      simp only [mul_sub, sum_sub_distrib, sub_mul] at h1 ⊢
      simp only [mul_comm] at h1 ⊢
      simp only [Pi.zero_apply]
      linarith)
  refine ⟨ext_succ fun k => ?_, ext_succ fun k => ?_⟩
  · have := congrFun key (Fin.castAdd q k)
    rw [Fin.append_left] at this
    exact sub_eq_zero.1 this
  · have := congrFun key (Fin.natAdd p k)
    rw [Fin.append_right] at this
    exact (sub_eq_zero.1 this).symm

/-- The boundary of an affine simplex lies in the image of the boundary of the standard simplex. -/
theorem single_affineSimplex_mem_relativeCycles {n m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    Finsupp.single (affineSimplex v) (1 : ℤ) ∈
      relativeCycles ℤ {a | ∃ x, (∃ i, x i = 0) ∧ SingularSimplex.affine v x = a} m := by
  cases m with
  | zero => exact mem_relativeCycles_int.2 (Submodule.zero_mem _)
  | succ m =>
    change (((TopCat.singularChainComplexOver ℤ).obj _).d (m + 1) m).hom _ ∈ subspaceChains ℤ _ m
    rw [d_single]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun z => ?_) _
    refine ⟨stdSimplex.map i.succAbove z, ⟨i, ?_⟩, rfl⟩
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact sum_eq_zero fun k hk => absurd (mem_filter.1 hk).2 (Fin.succAbove_ne i k)

/-- The simplices of the boundary of the difference chain miss the differences of interior points.
-/
theorem differenceChain_mem_of_pos (h : (crossingMatrix v w).det ≠ 0)
    {x : stdSimplex ℝ (Fin (p + 1))} {y : stdSimplex ℝ (Fin (q + 1))} (hx : ∀ i, 0 < x i)
    (hy : ∀ k, 0 < y k) :
    differenceChain (Finsupp.single (affineSimplex v) (1 : ℤ))
        (Finsupp.single (affineSimplex w) (1 : ℤ)) ∈
      relativeCycles ℤ {SingularSimplex.affine v x - SingularSimplex.affine w y}ᶜ (p + q) := by
  have e {n m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
      Finsupp.single (affineSimplex v) (1 : ℤ) ∈
        subspaceChains ℤ (Set.range (SingularSimplex.affine v)) m := by
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
    exact ⟨t, rfl⟩
  refine differenceChain_mem_relativeCycles (e v) (single_affineSimplex_mem_relativeCycles v) (e w)
    (single_affineSimplex_mem_relativeCycles w) ?_ ?_
  · rintro _ ⟨x', ⟨i, hi⟩, rfl⟩ _ ⟨y', rfl⟩ he
    exact (hx i).ne' ((eq_and_eq_of_affine_sub_eq h he).1 ▸ hi)
  · rintro _ ⟨x', rfl⟩ _ ⟨y', ⟨k, hk⟩, rfl⟩ he
    exact (hy k).ne' ((eq_and_eq_of_affine_sub_eq h he).2 ▸ hk)

/-- The differences of interior points form a connected set. -/
theorem isPreconnected_difference {n : ℕ} (v : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (w : Fin (q + 1) → EuclideanSpace ℝ (Fin n)) :
    IsPreconnected {a | ∃ (x : stdSimplex ℝ (Fin (p + 1))) (y : stdSimplex ℝ (Fin (q + 1))),
      (∀ i, 0 < x i) ∧ (∀ k, 0 < y k) ∧
        SingularSimplex.affine v x - SingularSimplex.affine w y = a} := by
  refine Convex.isPreconnected ?_
  rintro _ ⟨x, y, hx, hy, rfl⟩ _ ⟨x', y', hx', hy', rfl⟩ s t hs ht hst
  have pos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < s * a + t * b := fun {a b} ha hb => by
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simpa using hb
    · have := mul_pos hs ha
      have := mul_nonneg ht hb.le
      linarith
  refine ⟨⟨s • x.1 + t • x'.1, convex_stdSimplex ℝ _ x.2 x'.2 hs ht hst⟩,
    ⟨s • y.1 + t • y'.1, convex_stdSimplex ℝ _ y.2 y'.2 hs ht hst⟩, fun i => pos (hx i) (hx' i),
    fun k => pos (hy k) (hy' k), ?_⟩
  change ∑ i, (s * x i + t * x' i) • v i - ∑ k, (s * y k + t * y' k) • w k =
    s • (∑ i, x i • v i - ∑ k, y k • w k) + t • (∑ i, x' i • v i - ∑ k, y' k • w k)
  simp only [add_smul, mul_smul, sum_add_distrib, smul_sub, smul_sum]
  abel

/-- A coordinate of the image of a point under a map of vertices. -/
theorem map_apply {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (z : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (m + 1)) : stdSimplex.map f z i = ∑ t, if f t = i then z t else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, sum_filter]

/-- A simplex of another shuffle does not meet the interior of the simplex of `firstShuffle`. -/
theorem eq_firstShuffle_of_map_eq {s : Shuffle p q} {b z : stdSimplex ℝ (Fin (p + q + 1))}
    (hb : ∀ t, 0 < b t)
    (h1 : stdSimplex.map (Prod.fst ∘ s.1) z = stdSimplex.map (Prod.fst ∘ (firstShuffle p q).1) b)
    (h2 : stdSimplex.map (Prod.snd ∘ s.1) z = stdSimplex.map (Prod.snd ∘ (firstShuffle p q).1) b) :
    s = firstShuffle p q := by
  by_contra hs
  have hz := z.2.2
  have hb' := b.2.2
  have e1 := congrArg (fun x : stdSimplex ℝ (Fin (p + 1)) => x (Fin.last p)) h1
  have e2 := congrArg (fun x : stdSimplex ℝ (Fin (q + 1)) => x 0) h2
  simp only [map_apply, Function.comp_apply] at e1 e2
  have e3 : (∑ t, if (s.1 t).1 = Fin.last p then z t else 0) +
      (∑ t, if (s.1 t).2 = 0 then z t else 0) ≤ ∑ t, z t := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have := z.2.1 t
    split_ifs with h h'
    · exact (hs (eq_firstShuffle (Prod.ext h h'))).elim
    · rw [add_zero]
    · rw [zero_add]
    · rwa [add_zero]
  have e4 : ∑ t, b t < (∑ t, if ((firstShuffle p q).1 t).1 = Fin.last p then b t else 0) +
      (∑ t, if ((firstShuffle p q).1 t).2 = 0 then b t else 0) := by
    have f1 (t : Fin (p + q + 1)) (ht : p ≤ t) : ((firstShuffle p q).1 t).1 = Fin.last p :=
      Fin.ext (min_eq_right ht)
    have f2 (t : Fin (p + q + 1)) (ht : (t : ℕ) ≤ p) : ((firstShuffle p q).1 t).2 = 0 :=
      Fin.ext (Nat.sub_eq_zero_of_le ht)
    rw [← sum_add_distrib]
    refine sum_lt_sum (fun t _ => ?_) ⟨⟨p, by omega⟩, mem_univ _, ?_⟩
    · have := (hb t).le
      rcases le_total (t : ℕ) p with ht | ht
      · rw [if_pos (f2 t ht)]
        split_ifs <;> linarith
      · rw [if_pos (f1 t ht)]
        split_ifs <;> linarith
    · rw [if_pos (f1 _ le_rfl), if_pos (f2 _ le_rfl)]
      exact lt_add_of_pos_left _ (hb _)
  have e5 : ∑ t, z t = 1 := hz
  have e6 : ∑ t, b t = 1 := hb'
  linarith

/-- The coordinates of an interior point of the simplex of `firstShuffle` are positive. -/
theorem map_firstShuffle_pos {b : stdSimplex ℝ (Fin (p + q + 1))} (hb : ∀ t, 0 < b t) :
    (∀ i, 0 < stdSimplex.map (Prod.fst ∘ (firstShuffle p q).1) b i) ∧
      ∀ k, 0 < stdSimplex.map (Prod.snd ∘ (firstShuffle p q).1) b k := by
  have key {m : ℕ} (f : Fin (p + q + 1) → Fin (m + 1)) (i : Fin (m + 1)) (t : Fin (p + q + 1))
      (ht : f t = i) : 0 < stdSimplex.map f b i := by
    rw [map_apply]
    refine sum_pos' (fun t _ => ?_) ⟨t, mem_univ _, by rw [if_pos ht]; exact hb t⟩
    split_ifs
    exacts [(hb t).le, le_rfl]
  refine ⟨fun i => key _ i ⟨i, by omega⟩ (Fin.ext ?_),
    fun k => key _ k ⟨p + k, by omega⟩ (Fin.ext ?_)⟩
  · exact min_eq_left (Nat.lt_succ_iff.1 i.2)
  · exact Nat.add_sub_cancel_left _ _

/-- The determinant of the edge vectors of the simplex of `firstShuffle`. -/
theorem det_firstShuffle {u : Fin (p + q + 1) → EuclideanSpace ℝ (Fin (p + q))}
    (hu : ∀ j, u j = v ((firstShuffle p q).1 j).1 - w ((firstShuffle p q).1 j).2) :
    (Matrix.of fun i (j : Fin (p + q)) => u j.succ i - u 0 i).det =
      (-1) ^ q * (crossingMatrix v w).det := by
  obtain rfl := funext hu
  have hl (k : Fin p) : (firstShuffle p q).1 (Fin.castAdd q k).succ = (k.succ, 0) :=
    Prod.ext (Fin.ext (min_eq_left k.2)) (Fin.ext (Nat.sub_eq_zero_of_le k.2))
  have hr (k : Fin q) : (firstShuffle p q).1 (Fin.natAdd p k).succ = (Fin.last p, k.succ) :=
    Prod.ext (Fin.ext (min_eq_right (show p ≤ p + k + 1 by omega)))
      (Fin.ext (show p + (k : ℕ) + 1 - p = k + 1 by omega))
  have h0 : (firstShuffle p q).1 0 = (0, 0) :=
    Prod.ext (Fin.ext (min_eq_left (Nat.zero_le p))) (Fin.ext (Nat.zero_sub p))
  have hsign : ∏ j : Fin (p + q), (Fin.append (fun _ => 1) (fun _ => -1) j : ℝ) = (-1) ^ q := by
    rw [Fin.prod_univ_add]
    simp
  rw [← hsign, ← Matrix.det_transpose, ← Matrix.det_transpose (crossingMatrix v w),
    ← Matrix.det_mul_column]
  rcases p with _ | p
  · congr 1
    ext j i
    refine Fin.addCases (fun k => k.elim0) (fun k => ?_) j
    simp only [crossingMatrix, Matrix.transpose_apply, Matrix.of_apply,
      hr, h0, Fin.append_right, PiLp.sub_apply]
    rw [show Fin.last 0 = 0 from rfl]
    ring
  · refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (Fin.append (fun _ => 0) fun _ => 1) (Fin.castAdd q (Fin.last p)) (Fin.append_left _ _ _) ?_
    intro j i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [crossingMatrix, Matrix.transpose_apply,
        Matrix.of_apply, hl, h0, Fin.append_left, PiLp.sub_apply]
      ring
    · simp only [crossingMatrix, Matrix.transpose_apply,
        Matrix.of_apply, hr, h0, Fin.append_left, Fin.append_right, PiLp.sub_apply, Fin.succ_last]
      ring

/-- The boundary of the positive simplex around a point misses the point. -/
theorem simplexAround_mem_relativeCycles {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    simplexAround a ∈ relativeCycles ℤ {a}ᶜ n := by
  rw [simplexAround_eq]
  refine mem_relativeCycles_int.2 (singularChainsIn_mono ?_ _
    (mem_relativeCycles_int.1 (single_affineSimplex_mem_relativeCycles _)))
  rintro _ ⟨x, ⟨i, hi⟩, rfl⟩ h
  have h1 : ∑ k, x k = 1 := x.2.2
  have h2 : ∀ k : Fin n, x k.succ = 1 / ((n : ℝ) + 1) := fun k => by
    have h3 : a k + (x k.succ - 1 / ((n : ℝ) + 1)) = a k :=
      congrArg (fun z : EuclideanSpace ℝ (Fin n) => z k) ((affine_around a x).symm.trans h)
    linarith
  have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [Fin.sum_univ_succ, sum_congr rfl fun k _ => h2 k, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  refine Fin.cases (fun hi => ?_) (fun k hk => h4.ne' ((h2 k).symm.trans hk)) i hi
  rw [hi, zero_add, mul_one_div, div_eq_one_iff_eq (by positivity)] at h1
  linarith

end Crossing

end Published2.SingularHomology

end
