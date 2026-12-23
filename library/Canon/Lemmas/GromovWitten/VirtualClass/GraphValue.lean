/-
The value of the Euler class of a numbered graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.NormalBundle
import Canon.Lemmas.GromovWitten.VirtualClass.ChartEuler
import Canon.Lemmas.GromovWitten.VirtualClass.GraphEuler

/-!
# The value of the Euler class of a numbered graph

The Euler class of the residues and the branch points near the fixed maps with one numbered graph is
compared with the bundles over these maps.  It is the product of the weights of the branch points
with the classes of the dual Hodge bundle and of the infinitesimal automorphisms, over those of the
moving vector fields along the map and of the smoothings of the nodes.

## Main results

* `GromovWitten.FixedMaps.eval_evenEuler_vertexChart`: the chart at one vertex.
* `GromovWitten.FixedMaps.eval_sidesEuler_vertexChart_mul`: all vertices, in any charts.
* `GromovWitten.FixedMaps.eval_graphEuler_mul`: the Euler class of the graph.
-/

open Finset FurtherNotions Polynomial StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {v : Fin a ⊕ Fin b}

/-- The degree of the cover in its place. -/
theorem placeDegree_place {s : Fin e × Bool} (h : s ∈ coverEnds Γ ![] v) :
    placeDegree Γ v (place Γ ![] (.inl s)) = Γ.degree s.1 := by
  have h1 := getElem?_place Γ ![] (.inl s)
  rw [show slotVertex Γ ![] (.inl s) = v from (mem_filter.1 h).2] at h1
  rw [placeDegree, h1]

/-- The ends of the covers at a vertex and their places. -/
theorem map_coverEnds {M : Type*} (F : ℕ → ℕ → M) :
    (coverEnds Γ ![] v).val.map (fun s => F (Γ.degree s.1) (place Γ ![] (.inl s))) =
      (range (slots Γ ![] v).length).val.map fun i => F (placeDegree Γ v i) i := by
  have hs {s : Fin e × Bool} (h : s ∈ coverEnds Γ ![] v) : slotVertex Γ ![] (.inl s) = v :=
    (mem_filter.1 h).2
  have h0 {s : Fin e × Bool} (h : s ∈ coverEnds Γ ![] v) :
      (slots Γ ![] v)[place Γ ![] (.inl s)]? = some (.inl s) := by
    rw [← hs h]
    exact getElem?_place Γ ![] _
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (nodup _) (nodup _)
    (fun s _ => place Γ ![] (.inl s))
    (fun s h => mem_range.2 (List.getElem?_eq_some_iff.1 (h0 h)).1)
    (fun s h s' h' heq => ?_) (fun i hi => ?_) fun s h => by rw [placeDegree_place h]
  · have h1 := h0 h
    rw [heq, h0 h'] at h1
    exact (Sum.inl_injective (Option.some_injective _ h1)).symm
  · have h1 := List.getElem?_eq_getElem (mem_range.1 hi)
    rcases h2 : (slots Γ ![] v)[i]'(mem_range.1 hi) with s | s
    · rw [h2] at h1
      exact ⟨s, mem_filter.2 ⟨mem_univ _, slotVertex_of_getElem? h1⟩, place_eq Γ ![] h1⟩
    · exact s.elim0

/-- The product over the ends of the covers at a vertex, in their places. -/
theorem prod_coverEnds {M : Type*} [CommMonoid M] (F : ℕ → ℕ → M) :
    ∏ s ∈ coverEnds Γ ![] v, F (Γ.degree s.1) (place Γ ![] (.inl s)) =
      ∏ i ∈ range (slots Γ ![] v).length, F (placeDegree Γ v i) i :=
  congrArg Multiset.prod (map_coverEnds F)

/-- The sum over the ends of the covers at a vertex, in their places. -/
theorem sum_coverEnds {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∑ s ∈ coverEnds Γ ![] v, F (Γ.degree s.1) (place Γ ![] (.inl s)) =
      ∑ i ∈ range (slots Γ ![] v).length, F (placeDegree Γ v i) i :=
  congrArg Multiset.sum (map_coverEnds F)

/-- The weight of the torus at the end of a cover. -/
theorem endWeight_of_mem (t : ℂ) {s : Fin e × Bool} (h : s ∈ coverEnds Γ ![] v) :
    endWeight Γ t s = (if v.isRight then -t else t) / (Γ.degree s.1 : ℕ) := by
  rw [endWeight, ← (mem_filter.1 h).2, isRight_slotVertex]

section Vertex

variable (hd : 0 < d) {m : ℕ} (hm : 0 < m) (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m)
  {z : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v), Fin _ → C.carrier → ℂ}
  (hz : IsMarkCoordinates (m + 1) z)

open Classical in
/-- **The Euler class of the chart at a vertex**: with the weight of the infinitesimal automorphism
at the end of a cover that is not a node it is the weight on the tangent line of the sphere, times
those of the inner coefficients at the covers, times the class of the smoothings of the nodes. -/
theorem eval_evenEuler_vertexChart (t : ℂ) :
    let X := vertexChart hd hm hΓ hz
    let w : ℂ := if v.isRight then -t else t
    atVertex Γ ![] v ((X.bundle.evenEuler X.weight_pos (two_lt_numPoints Γ ![] v)).eval
        (algebraMap ℂ _ (w / m))) *
      algebraMap ℂ _ (if IsPoint Γ ![] v ∧ (slots Γ ![] v).length = 1 then
        ∑ s ∈ coverEnds Γ ![] v, endWeight Γ t s else 1) =
      algebraMap ℂ _ (w * ∏ s ∈ coverEnds Γ ![] v, coverFactor w (Γ.degree s.1)) *
        defTerm Γ ![] t v := by
  intro X w
  have hc : (coverEnds Γ ![] v).card = (slots Γ ![] v).length :=
    (card_eq_sum_ones _).trans ((sum_coverEnds fun _ _ => 1).trans (by simp))
  have hs : ∑ s ∈ coverEnds Γ ![] v, endWeight Γ t s =
      ∑ i ∈ range (slots Γ ![] v).length, w / placeDegree Γ v i :=
    (sum_congr rfl fun s h => endWeight_of_mem t h).trans (sum_coverEnds fun k _ => w / (k : ℂ))
  have hp : ∏ s ∈ coverEnds Γ ![] v, coverFactor w (Γ.degree s.1) =
      ∏ i ∈ range (slots Γ ![] v).length, coverFactor w (placeDegree Γ v i) :=
    prod_coverEnds fun k _ => coverFactor w k
  by_cases hv : IsPoint Γ ![] v
  · rw [defTerm, if_pos hv, hc, hs, hp]
    by_cases h1 : (slots Γ ![] v).length = 1
    · obtain ⟨hg, hn, hr, hX⟩ := vertexChart_of_length_eq_one hd hm hΓ hz hv h1
      have h2 := VertexChart.eval_evenEuler_ofCover (two_lt_numPoints Γ ![] v) hg hn hm
        (Nat.div_mul_cancel (placeDegree_dvd hΓ 0)) hr w
      rw [← hX] at h2
      rw [if_pos ⟨hv, h1⟩, if_neg (by omega), map_one, mul_one, h1, sum_range_one, prod_range_one,
        ← AlgHom.commutes (atVertex Γ ![] v), ← map_mul, ← AlgHom.commutes (atVertex Γ ![] v)]
      exact congrArg _ h2
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        have : 2 * (Γ.genus v : ℕ) + (slots Γ ![] v).length ≤ 2 := hv
        omega
      obtain ⟨hg, hn, hr, hX⟩ := vertexChart_of_length_eq_two hd hm hΓ hz hv h2
      have h3 := VertexChart.eval_evenEuler_ofNode (two_lt_numPoints Γ ![] v) hg hn hm
        (Nat.div_mul_cancel (placeDegree_dvd hΓ 0)) (Nat.div_mul_cancel (placeDegree_dvd hΓ 1)) hr w
      rw [← hX] at h3
      rw [if_neg fun h => h1 h.2, map_one, mul_one, h2, if_pos rfl, ← map_mul, sum_range_succ,
        sum_range_one, prod_range_succ, prod_range_one, ← AlgHom.commutes (atVertex Γ ![] v)]
      exact congrArg _ h3
  · obtain ⟨hg, hN, hr, hX⟩ := vertexChart_of_not_isPoint hd hm hΓ hz hv
    have h1 := eval_evenEuler_stableVertex hg hz hN (fun i => placeDegree_pos i) hm
      (fun i => Nat.div_mul_cancel (placeDegree_dvd hΓ i)) hr w
    rw [← hX] at h1
    have h2 : ∏ i : Fin (numPoints Γ ![] v), algebraMap ℂ _ (coverFactor w (placeDegree Γ v i)) *
        (algebraMap ℂ _ (w / placeDegree Γ v i) - cotangentClass i) =
          ∏ s ∈ coverEnds Γ ![] v, algebraMap ℂ _ (coverFactor w (Γ.degree s.1)) *
            (algebraMap ℂ _ (w / (Γ.degree s.1 : ℕ)) - slotClass Γ ![] v (.inl s)) := by
      refine Eq.trans ?_ (prod_coverEnds fun k i => algebraMap ℂ _ (coverFactor w k) *
        (algebraMap ℂ _ (w / k) - psiAt _ _ i)).symm
      rw [← show numPoints Γ ![] v = _ from if_neg hv, ← Fin.prod_univ_eq_prod_range]
      exact prod_congr rfl fun i _ => by rw [psiAt, dif_pos i.2]
    rw [if_neg fun h => hv h.1, map_one, mul_one, defTerm, if_neg hv]
    refine (congrArg (atVertex Γ ![] v) (h1.trans (congrArg _ h2))).trans ?_
    simp only [map_mul, map_prod, map_sub, AlgHom.commutes, prod_mul_distrib, mul_assoc]
    exact congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun s hs =>
      congrArg (algebraMap ℂ _ · - _) (endWeight_of_mem t hs).symm))

end Vertex

/-! ### The weights of the inner coefficients -/

/-- The product of the weights `j x` for `0 < j < k`. -/
theorem prod_Ico_mul (x : ℂ) {k : ℕ} (hk : 0 < k) :
    ∏ j ∈ Ico 1 k, (j : ℂ) * x = (k - 1)! * x ^ (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [prod_mul_distrib, prod_const, Nat.card_Ico, ← Nat.cast_prod, Nat.succ_eq_add_one,
    prod_Ico_id_eq_factorial, Nat.add_sub_cancel]

/-- The inner coefficients of the vector fields along a cover that the torus moves have the weights
of the inner coefficients of the charts at its two ends. -/
theorem prod_moving_weights {t : ℂ} (ht : t ≠ 0) {k : ℕ} (hk : 0 < k) :
    ∏ r ∈ (Ioo (0 : ℤ) (2 * k)).filter fun r : ℤ => t - (r : ℂ) * (t / k) ≠ 0,
      (t - r * (t / k)) = coverFactor t k * coverFactor (-t) k := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hx : t / k ≠ 0 := div_ne_zero ht hk'
  have h1 (s : ℤ) : t - ((k - s : ℤ) : ℂ) * (t / k) = s * (t / k) := by
    push_cast
    field_simp
    ring
  have h2 : (Ioo (0 : ℤ) (2 * k)).filter (fun r : ℤ => t - (r : ℂ) * (t / k) ≠ 0) =
      (Ico 1 k).image (fun s : ℕ => (k - s : ℤ)) ∪ (Ico 1 k).image fun s : ℕ => (k - -s : ℤ) := by
    ext r
    obtain ⟨s, rfl⟩ : ∃ s : ℤ, k - s = r := ⟨k - r, by ring⟩
    rw [mem_filter, h1, mem_union, mem_image, mem_image, mem_Ioo]
    simp only [ne_eq, mul_eq_zero, hx, or_false, Int.cast_eq_zero, mem_Ico]
    constructor
    · rintro ⟨h3, h4⟩
      obtain h5 | h5 := lt_or_gt_of_ne h4
      · exact .inr ⟨s.natAbs, by omega, by omega⟩
      · exact .inl ⟨s.natAbs, by omega, by omega⟩
    · rintro (⟨s, h3, h4⟩ | ⟨s, h3, h4⟩) <;> omega
  rw [h2, prod_union, prod_image, prod_image, coverFactor, coverFactor, ← prod_Ico_mul _ hk,
    ← prod_Ico_mul _ hk]
  · refine congrArg₂ (· * ·) (prod_congr rfl fun s _ => ?_) (prod_congr rfl fun s _ => ?_)
    · rw [h1, Int.cast_natCast]
    · rw [h1, Int.cast_neg, Int.cast_natCast, neg_div, neg_mul_comm]
  · exact fun _ _ _ _ h => by simpa using h
  · exact fun _ _ _ _ h => by simpa using h
  · refine disjoint_left.2 fun r h3 h4 => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 h3
    obtain ⟨s', hs', h5⟩ := mem_image.1 h4
    rw [mem_Ico] at hs hs'
    omega

/-! ### All vertices -/

variable (hd : 0 < d)

include hd in
/-- The curve at a vertex that is a point has no regular differentials. -/
theorem dualHodgeClass_of_isPoint (hv : IsPoint Γ ![] v) (w : ℂ) :
    dualHodgeClass (Γ.genus v) (numPoints Γ ![] v) w = 1 := by
  have h (g n : ℕ) (hg : g = 0) (hn : n = 3) : dualHodgeClass g n w = 1 := by
    subst hg hn
    exact FixedLocus.dualHodgeClass_zero (by norm_num) w
  have hl := length_slots_pos (Γ := Γ) (v := v) hd
  have hv' : 2 * (Γ.genus v : ℕ) + (slots Γ ![] v).length ≤ 2 := hv
  exact h _ _ (by omega) (if_pos hv)

variable {m : ℕ} (hm : 0 < m) (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m)
  {z : ∀ v, ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v), Fin _ → C.carrier → ℂ}
  (hz : ∀ v, IsMarkCoordinates (m + 1) (z v))

/-- **The Euler class of the charts at the vertices**, for any common multiple of the degrees and
any coordinates at the marked points: times the classes of the moving vector fields along the map
and of the smoothings of the nodes it is the product of the weights of the branch points and of the
classes of the dual Hodge bundle and of the infinitesimal automorphisms. -/
theorem eval_sidesEuler_vertexChart_mul {t : ℂ} (ht : t ≠ 0) :
    have hg := two_lt_numPoints Γ ![]
    (VertexChart.sidesEuler (fun v => vertexChart hd hm hΓ (hz v)) hg hm).eval (algebraMap ℂ _ t) *
        ((sectionBundle Γ ![] t t 2).moving.eulerClass hg * (defBundle Γ ![] t).eulerClass hg) =
      algebraMap ℂ _ ((∑ i, branchNumber Γ (.inl i))! * t ^ (∑ i, branchNumber Γ (.inl i)) *
        ((∑ i, branchNumber Γ (.inr i))! * (-t) ^ (∑ i, branchNumber Γ (.inr i)))) *
        ((tangentObstruction Γ ![] t).eulerClass hg * (autBundle Γ ![] t).eulerClass hg) := by
  classical
  intro hg
  let W (v : Fin a ⊕ Fin b) : ℂ := if v.isRight then -t else t
  have hW (v : Fin a ⊕ Fin b) : frameWeight t t 2 v.isRight = W v :=
    conifoldWeight_zero (α := ![t, 0, 0]) rfl v
  have hW0 (v : Fin a ⊕ Fin b) : frameWeight t t 2 v.isRight ≠ 0 := by
    rw [hW]
    dsimp only [W]
    split_ifs
    exacts [neg_ne_zero.2 ht, ht]
  have hpt (v : Fin a ⊕ Fin b) (_ : IsPoint Γ ![] v) : ∃ s, slotVertex Γ ![] (.inl s) = v := by
    obtain ⟨s | s, hs⟩ := List.exists_mem_of_length_pos (length_slots_pos (Γ := Γ) (v := v) hd)
    exacts [⟨s, mem_slots.1 hs⟩, s.elim0]
  have h1 := VertexChart.eval_sidesEuler_mul (fun v => vertexChart hd hm hΓ (hz v)) hg hm t
  have h2 := prod_congr (s₁ := univ) rfl fun v _ => eval_evenEuler_vertexChart hd hm hΓ (hz v) t
  have h3 : ∏ v, ∏ s ∈ coverEnds Γ ![] v, coverFactor (W v) (Γ.degree s.1) =
      ∏ k, coverFactor t (Γ.degree k) * coverFactor (-t) (Γ.degree k) := by
    have h (v : Fin a ⊕ Fin b) : ∏ s ∈ coverEnds Γ ![] v, coverFactor (W v) (Γ.degree s.1) =
        ∏ s with slotVertex Γ ![] (.inl s) = v,
          coverFactor (if s.2 then -t else t) (Γ.degree s.1) :=
      prod_congr rfl fun s hs => by rw [← isRight_slotVertex (Γ := Γ) (m := ![]) s,
        (mem_filter.1 hs).2]
    rw [prod_congr rfl fun v _ => h v, prod_fiberwise, Fintype.prod_prod_type]
    exact prod_congr rfl fun k _ => by rw [Fintype.prod_bool, mul_comm]; rfl
  have h4 : (tangentObstruction Γ ![] t).eulerClass hg =
      ∏ v, atVertex Γ ![] v (dualHodgeClass (Γ.genus v) (numPoints Γ ![] v) (W v)) := by
    rw [eulerClass_tangentObstruction]
    refine prod_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [dualHodgeClass_of_isPoint hd hv, map_one]
    · rw [hW]
  have h5 : (sectionBundle Γ ![] t t 2).moving.eulerClass hg =
      ∏ v, algebraMap ℂ _ (W v * ∏ s ∈ coverEnds Γ ![] v, coverFactor (W v) (Γ.degree s.1)) := by
    rw [eulerClass_moving_sectionBundle Γ ![] hW0, ← map_prod, ← map_prod, ← map_prod, ← map_mul,
      prod_mul_distrib, h3]
    exact congrArg (algebraMap ℂ _) (congrArg₂ (· * ·) (prod_congr rfl fun v _ => hW v)
      (prod_congr rfl fun k _ => prod_moving_weights ht (Γ.degree_pos k)))
  rw [prod_mul_distrib, prod_mul_distrib] at h2
  rw [h4, h5, eulerClass_defBundle, eulerClass_autBundle hpt]
  exact (congrArg (_ * ·) h2.symm).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) h1).trans (mul_assoc _ _ _)))

include hd in
/-- The number of all branch points. -/
theorem sum_branchNumber_add_two (Γ : FixedGraph g d 0 a b e) :
    ∑ v, branchNumber Γ v + 2 = 2 * g + 2 * d := by
  obtain ⟨D, h1, h2⟩ : ∃ D : Fin a ⊕ Fin b → ℕ,
      (∀ v, branchNumber Γ v + 2 = 2 * (Γ.genus v : ℕ) + D v) ∧ ∑ v, D v = 2 * d + 2 * e := by
    refine ⟨fun v => ∑ s ∈ coverEnds Γ ![] v, ((Γ.degree s.1 : ℕ) + 1), fun v => ?_,
      (sum_fiberwise _ _ _).trans ?_⟩
    · refine (branchNumber_add_two hd).trans (.trans ?_
        (congrArg _ (sum_coverEnds fun k _ => k + 1).symm))
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
      ring
    · simp [Fintype.sum_prod_type, ← mul_sum, sum_add_distrib, Γ.degree_sum, mul_comm]
  have h3 := sum_congr (s₁ := univ) rfl fun v _ => h1 v
  have h4 := Γ.genus_eq
  simp only [sum_add_distrib, h2, ← mul_sum, sum_const, card_univ, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul] at h3
  omega

/-- **The value of the Euler class of a numbered graph** with `j` of its `r` branch points at the
origin. -/
theorem eval_graphEuler_mul (Γ : FixedGraph g d 0 a b e) {t : ℂ} (ht : t ≠ 0) {r j : ℕ}
    (hr : r + 2 = 2 * g + 2 * d) (hj : ∑ i, branchNumber Γ (.inl i) = j) :
    have hg := two_lt_numPoints Γ ![]
    (graphEuler hd Γ).eval (algebraMap ℂ _ t) *
        ((sectionBundle Γ ![] t t 2).moving.eulerClass hg * (defBundle Γ ![] t).eulerClass hg) =
      ((-1) ^ (r - j) * j ! * (r - j)! * t ^ r : ℂ) •
        ((tangentObstruction Γ ![] t).eulerClass hg * (autBundle Γ ![] t).eulerClass hg) := by
  intro hg
  have h := sum_branchNumber_add_two hd Γ
  rw [Fintype.sum_sum_type, hj] at h
  obtain rfl : j + ∑ i, branchNumber Γ (.inr i) = r := by omega
  refine (eval_sidesEuler_vertexChart_mul hd _ _ _ ht).trans ?_
  rw [hj, Algebra.smul_def, Nat.add_sub_cancel_left, neg_pow t, pow_add]
  exact congrArg (algebraMap ℂ _ · * _) (by ring)

end GromovWitten.FixedMaps
