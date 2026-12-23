/-
Finitely many corners and cells over finitely many sides.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.FlagMaps

/-!
# Counting corners and cells

Two planes that are orthogonal have at most two common orthogonal planes, so have two tangent
ones, and at most two planes orthogonal to one of an orthogonal pair are tangent to the other.
Hence a corner has at most four planes and finitely many corners contain an orthogonal pair.  So
if the sides are finitely many up to symmetries, so are the triangles of the subdivision.

## Main results

* `Kleinian.Gluing.Pairing.IsCorner.card_le_four`: at most four planes.
* `Kleinian.Gluing.Pairing.finite_setOf_isCorner`: finitely many corners through a side.
* `Kleinian.Gluing.Pairing.exists_finite_midCells`: finitely many triangles up to symmetries.
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- Three pairwise orthogonal spacelike vectors leave only timelike vectors orthogonal to them,
and zero. -/
theorem eq_zero_of_orth_three {u v w x : Fin 4 → ℝ} (hu : lorentz u u = 1) (hv : lorentz v v = 1)
    (hw : lorentz w w = 1) (huv : lorentz u v = 0) (huw : lorentz u w = 0)
    (hvw : lorentz v w = 0) (hxu : lorentz u x = 0) (hxv : lorentz v x = 0)
    (hxw : lorentz w x = 0) (hx : 0 ≤ lorentz x x) : x = 0 := by
  have hc : ∀ a b : Fin 4 → ℝ, lorentz a b = lorentz b a := fun a b => by
    simp only [lorentz_apply]; ring
  have hexp : ∀ (a b c d : ℝ), lorentz (a • u + b • v + c • w + d • x)
      (a • u + b • v + c • w + d • x) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 * lorentz x x := by
    intro a b c d
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, hv,
      hw, huv, huw, hvw, hxu, hxv, hxw, hc v u, hc w u, hc w v, hc x u, hc x v, hc x w]
    ring
  have hdep : ¬ LinearIndependent ℝ ![u, v, w, x] := fun hli => by
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((hli.span_eq_top_of_card_eq_finrank (by simp)).symm ▸ Submodule.mem_top :
        (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ Submodule.span ℝ (range ![u, v, w, x]))
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc'
    have h := hexp (c 0) (c 1) (c 2) (c 3)
    rw [hc', lorentz_apply] at h
    simp at h
    nlinarith [mul_nonneg (sq_nonneg (c 3)) hx]
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have e0 := congrArg (lorentz u) hg
  have e1 := congrArg (lorentz v) hg
  have e2 := congrArg (lorentz w) hg
  simp only [map_add, map_smul, map_zero, smul_eq_mul, hu, hv, hw, huv, huw, hvw, hxu, hxv, hxw,
    hc v u, hc w u, hc w v] at e0 e1 e2
  simp only [mul_zero, mul_one, add_zero, zero_add] at e0 e1 e2
  rw [e0, e1, e2, zero_smul, zero_smul, zero_smul, add_zero, add_zero, zero_add] at hg
  refine (smul_eq_zero.1 hg).resolve_left fun h3 => hi ?_
  fin_cases i
  exacts [e0, e1, e2, h3]

/-- No three vectors orthogonal to `u` and `w`, of one square `0` or `1`, have pairwise products
negative and at most minus that square, if `u` is spacelike and `w` is orthogonal to it and
spacelike, or null and not zero. -/
theorem false_of_three {u w : Fin 4 → ℝ} {t : Fin 3 → Fin 4 → ℝ} {e : ℝ} (he : e = 0 ∨ e = 1)
    (hu : lorentz u u = 1) (huw : lorentz u w = 0)
    (hw : lorentz w w = 1 ∨ lorentz w w = 0 ∧ w ≠ 0) (hut : ∀ i, lorentz u (t i) = 0)
    (hwt : ∀ i, lorentz w (t i) = 0) (ht : ∀ i, lorentz (t i) (t i) = e)
    (hle : ∀ i j, i ≠ j → lorentz (t i) (t j) < 0 ∧ lorentz (t i) (t j) ≤ -e) : False := by
  have hc : ∀ a b : Fin 4 → ℝ, lorentz a b = lorentz b a := fun a b => by
    simp only [lorentz_apply]; ring
  have hdep : ¬ LinearIndependent ℝ ![u, w, t 0, t 1, t 2] := fun h => by
    simpa using h.fintype_card_le_finrank
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have eu := congrArg (lorentz u) hg
  have ew := congrArg (lorentz w) hg
  have e0 := congrArg (lorentz (t 0)) hg
  have e1 := congrArg (lorentz (t 1)) hg
  have e2 := congrArg (lorentz (t 2)) hg
  simp only [map_add, map_smul, map_zero, smul_eq_mul, hu, huw, hut, hwt, ht, hc w u,
    hc (t _) u, hc (t _) w, hc (t 1) (t 0), hc (t 2) (t 0), hc (t 2) (t 1)] at eu ew e0 e1 e2
  obtain ⟨hx0, hxe⟩ := hle 0 1 (by decide)
  obtain ⟨hy0, hye⟩ := hle 0 2 (by decide)
  obtain ⟨hz0, hze⟩ := hle 1 2 (by decide)
  set x := lorentz (t 0) (t 1)
  set y := lorentz (t 0) (t 2)
  set z := lorentz (t 1) (t 2)
  have hD : e * (e * e - z * z) - x * (x * e - z * y) + y * (x * z - e * y) < 0 := by
    have hxyz : x * y * z < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx0 hy0) hz0
    rcases he with rfl | rfl <;> nlinarith
  have g2 : g 2 = 0 := (mul_eq_zero.1 (show g 2 *
      (e * (e * e - z * z) - x * (x * e - z * y) + y * (x * z - e * y)) = 0 by
    linear_combination (e * e - z * z) * e0 + (y * z - x * e) * e1 + (x * z - y * e) * e2)).resolve_right
      hD.ne
  have g3 : g 3 = 0 := (mul_eq_zero.1 (show g 3 *
      (e * (e * e - z * z) - x * (x * e - z * y) + y * (x * z - e * y)) = 0 by
    linear_combination (y * z - x * e) * e0 + (e * e - y * y) * e1 + (x * y - z * e) * e2)).resolve_right
      hD.ne
  have g4 : g 4 = 0 := (mul_eq_zero.1 (show g 4 *
      (e * (e * e - z * z) - x * (x * e - z * y) + y * (x * z - e * y)) = 0 by
    linear_combination (x * z - y * e) * e0 + (x * y - z * e) * e1 + (e * e - x * x) * e2)).resolve_right
      hD.ne
  have g0 : g 0 = 0 := by simpa [g2, g3, g4] using eu
  rw [g0, g2, g3, g4] at hg
  simp only [zero_smul, zero_add, add_zero] at hg
  have g1 : g 1 = 0 := by
    rcases hw with h | ⟨-, h⟩
    · simpa [g2, g3, g4, h] using ew
    · exact (smul_eq_zero.1 hg).resolve_right h
  fin_cases i
  exacts [hi g0, hi g1, hi g2, hi g3, hi g4]

variable {ι : Type*} {P : RightAngledWalls ι} {A : Set ι}

/-- Two planes do not have opposite vectors. -/
theorem normalVector_add_ne_zero (a b : ι) :
    (P.wall a).normalVector + (P.wall b).normalVector ≠ 0 := fun h => by
  have h' : lorentz (P.wall a).normalVector (toHyperboloid P.base) +
      lorentz (P.wall b).normalVector (toHyperboloid P.base) = 0 := by
    rw [← LinearMap.add_apply, ← map_add, h, map_zero, LinearMap.zero_apply]
  linarith [(P.wall a).value_eq_lorentz P.base, (P.wall b).value_eq_lorentz P.base,
    P.value_base_pos a, P.value_base_pos b]

open Classical in
/-- Having no three elements makes a set finite. -/
theorem encard_le_two_of_forall {α : Type*} {s : Set α}
    (h : ∀ t : Fin 3 → α, t.Injective → (∀ i, t i ∈ s) → False) : s.encard ≤ 2 := by
  by_contra hs
  obtain ⟨u, hu, hu3⟩ := exists_subset_encard_eq (k := 3)
    (by simpa [one_add_one_eq_two, two_add_one_eq_three] using
      Order.add_one_le_of_lt (not_le.1 hs))
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 hu3
  obtain ⟨hx, hy, hz⟩ : x ∈ s ∧ y ∈ s ∧ z ∈ s := ⟨hu (by simp), hu (by simp), hu (by simp)⟩
  refine h ![x, y, z] (fun i j hij => ?_) fun i => by fin_cases i <;> assumption
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›

/-- At most two planes are orthogonal to both of an orthogonal or tangent pair. -/
theorem encard_commonOrth_le {a b : ι}
    (hab : IsOrth P a b ∨ (P.wall a).inner (P.wall b) = -1) :
    {i | IsOrth P i a ∧ IsOrth P i b}.encard ≤ 2 := by
  refine encard_le_two_of_forall fun t hinj ht => ?_
  have hl : ∀ i j, IsOrth P i j →
      lorentz (P.wall i).normalVector (P.wall j).normalVector = 0 :=
    fun i j h => (Wall.inner_eq_lorentz _ _).symm.trans h
  have hs := fun i => (P.wall i).lorentz_normalVector_self
  have hne : ∀ i j, i ≠ j → ¬ IsOrth P (t i) (t j) := by
    intro i j hij h
    rcases hab with hab | hab
    · have h0 := eq_zero_of_orth_three (hs a) (hs b) (hs (t i)) (hl _ _ hab)
        (hl _ _ (ht i).1.symm) (hl _ _ (ht i).2.symm) (hl _ _ (ht j).1.symm)
        (hl _ _ (ht j).2.symm) (hl _ _ h) (by rw [hs]; exact zero_le_one)
      simpa [h0] using hs (t j)
    · rw [Wall.inner_eq_lorentz] at hab
      have hba : lorentz (P.wall b).normalVector (P.wall a).normalVector = -1 := by
        rw [← Wall.inner_eq_lorentz, Wall.inner_comm, Wall.inner_eq_lorentz, hab]
      refine normalVector_add_ne_zero (P := P) a b (eq_zero_of_orth_three (hs a) (hs (t i))
        (hs (t j)) (hl _ _ (ht i).1.symm) (hl _ _ (ht j).1.symm) (hl _ _ h) ?_ ?_ ?_ ?_)
      · rw [map_add, hs, hab, add_neg_cancel]
      · rw [map_add, hl _ _ (ht i).1, hl _ _ (ht i).2, add_zero]
      · rw [map_add, hl _ _ (ht j).1, hl _ _ (ht j).2, add_zero]
      · simp only [map_add, LinearMap.add_apply, hs, hab, hba]
        norm_num
  have hle : ∀ i j, i ≠ j →
      lorentz (P.wall (t i)).normalVector (P.wall (t j)).normalVector ≤ -1 := fun i j hij => by
    rw [← Wall.inner_eq_lorentz]
    exact (P.inner_eq_zero_or_le _ _ (hinj.ne hij)).resolve_left (hne i j hij)
  have hle' : ∀ i j, i ≠ j → lorentz (P.wall (t i)).normalVector (P.wall (t j)).normalVector < 0 ∧
      lorentz (P.wall (t i)).normalVector (P.wall (t j)).normalVector ≤ -1 := fun i j hij =>
    ⟨(hle i j hij).trans_lt (by norm_num), hle i j hij⟩
  rcases hab with hab | hab
  · exact false_of_three (u := (P.wall a).normalVector) (w := (P.wall b).normalVector)
      (t := fun i => (P.wall (t i)).normalVector) (Or.inr rfl) (hs a) (hl _ _ hab) (Or.inl (hs b))
      (fun i => hl _ _ (ht i).1.symm) (fun i => hl _ _ (ht i).2.symm) (fun i => hs _) hle'
  · rw [Wall.inner_eq_lorentz] at hab
    refine false_of_three (u := (P.wall a).normalVector)
      (w := (P.wall a).normalVector + (P.wall b).normalVector)
      (t := fun i => (P.wall (t i)).normalVector) (Or.inr rfl) (hs a) ?_
      (Or.inr ⟨?_, normalVector_add_ne_zero a b⟩) (fun i => hl _ _ (ht i).1.symm) (fun i => ?_)
      (fun i => hs _) hle'
    · rw [map_add, hs, hab, add_neg_cancel]
    · have hba : lorentz (P.wall b).normalVector (P.wall a).normalVector = -1 := by
        rw [← Wall.inner_eq_lorentz, Wall.inner_comm, Wall.inner_eq_lorentz, hab]
      simp only [map_add, LinearMap.add_apply, hs, hab, hba]
      norm_num
    · rw [map_add, LinearMap.add_apply, hl _ _ (ht i).1.symm, hl _ _ (ht i).2.symm, add_zero]

/-- At most two planes are orthogonal to one plane of an orthogonal pair and tangent to the
other. -/
theorem encard_tangentOrth_le {n m : ι} (h : IsOrth P n m) :
    {b | IsOrth P b m ∧ (P.wall n).inner (P.wall b) = -1}.encard ≤ 2 := by
  refine encard_le_two_of_forall fun t hinj ht => ?_
  set v : ι → Fin 4 → ℝ := fun i => (P.wall i).normalVector
  have hs : ∀ i, lorentz (v i) (v i) = 1 := fun i => (P.wall i).lorentz_normalVector_self
  have hl : ∀ i j, lorentz (v i) (v j) = (P.wall i).inner (P.wall j) :=
    fun i j => (Wall.inner_eq_lorentz _ _).symm
  have hnm : (P.wall n).inner (P.wall m) = 0 := h
  have hm : ∀ i, (P.wall m).inner (P.wall (t i)) = 0 := fun i => (ht i).1.symm
  have hbn : ∀ i, (P.wall (t i)).inner (P.wall n) = -1 := fun i => by
    rw [Wall.inner_comm]
    exact (ht i).2
  refine false_of_three (u := v n) (w := v m) (t := fun i => v (t i) + v n) (e := 0) (Or.inl rfl)
    (hs n) ((hl _ _).trans hnm) (Or.inl (hs m)) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    fun i j hij => ?_
  · rw [map_add, hl, hs, (ht i).2, neg_add_cancel]
  · rw [map_add, hl, hl, hm, Wall.inner_comm (P.wall m), hnm, add_zero]
  · simp only [map_add, LinearMap.add_apply]
    rw [hs, hs, hl, hl, (ht i).2, hbn]
    norm_num
  · simp only [map_add, LinearMap.add_apply]
    rw [hs, hl, hl, hl, (ht j).2, hbn]
    rcases P.inner_eq_zero_or_le _ _ (hinj.ne hij) with e | e <;> constructor <;> linarith

/-- The planes of a corner are the tangent or orthogonal pair and planes orthogonal to both. -/
theorem IsCorner.exists_subset {s : Finset ι} (hs : IsCorner P A s) :
    ∃ a b, a ≠ b ∧ (IsOrth P a b ∨ (P.wall a).inner (P.wall b) = -1) ∧
      ∀ i ∈ s, i = a ∨ i = b ∨ IsOrth P i a ∧ IsOrth P i b := by
  obtain ⟨n, -, a, b, hab, hna, hnb, hor, hiff⟩ := hs
  refine ⟨a, b, hab, hor, fun i hi => ?_⟩
  rcases (hiff i).1 hi with rfl | rfl | rfl | ⟨-, h⟩
  exacts [Or.inr (Or.inr ⟨hna, hnb⟩), Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr h)]

/-- **A corner has at most four planes.** -/
theorem IsCorner.card_le_four {s : Finset ι} (hs : IsCorner P A s) : s.card ≤ 4 := by
  obtain ⟨a, b, -, hor, hsub⟩ := hs.exists_subset
  have h : (s : Set ι).encard ≤ 2 + 2 :=
    (encard_le_encard (show (s : Set ι) ⊆ {a, b} ∪ {i | IsOrth P i a ∧ IsOrth P i b} from
      fun i hi => by
        rcases hsub i hi with e | e | h
        exacts [Or.inl (Or.inl e), Or.inl (Or.inr e), Or.inr h])).trans
      ((encard_union_le _ _).trans (add_le_add ((encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two])) (encard_commonOrth_le hor)))
  rw [encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- **Finitely many corners contain an orthogonal pair.** -/
theorem finite_setOf_isCorner {n m : ι} (h : IsOrth P n m) :
    {s | IsCorner P A s ∧ n ∈ s ∧ m ∈ s}.Finite := by
  classical
  have hX : ∀ {a b : ι}, IsOrth P a b ∨ (P.wall a).inner (P.wall b) = -1 →
      {i | IsOrth P i a ∧ IsOrth P i b}.Finite := fun hor =>
    finite_of_encard_le_coe (encard_commonOrth_le hor)
  have hY : ∀ {a b : ι}, IsOrth P a b → {c | IsOrth P c b ∧ (P.wall a).inner (P.wall c) = -1}.Finite :=
    fun hab => finite_of_encard_le_coe (encard_tangentOrth_le hab)
  let Z : ι → ι → Set ι := fun a b => ⋃ c ∈ {c | IsOrth P c b ∧ (P.wall a).inner (P.wall c) = -1},
    {c} ∪ {i | IsOrth P i a ∧ IsOrth P i c}
  have hZ : ∀ {a b : ι}, IsOrth P a b → (Z a b).Finite := fun hab =>
    (hY hab).biUnion fun c hc => (finite_singleton c).union (hX (Or.inr hc.2))
  set S := ({n, m} : Set ι) ∪ {i | IsOrth P i n ∧ IsOrth P i m} ∪ (Z n m ∪ Z m n)
  have hS : S.Finite := ((toFinite _).union (hX (Or.inl h))).union ((hZ h).union (hZ h.symm))
  refine (hS.toFinset.powerset.finite_toSet).subset fun s ⟨hs, hn, hm⟩ => ?_
  simp only [Finset.coe_powerset, mem_preimage, mem_powerset_iff]
  intro i hi
  simp only [Finite.coe_toFinset]
  obtain ⟨n', -, a, b, hab, hna, hnb, hor, hiff⟩ := hs
  obtain hor | hor := hor
  · -- three orthogonal planes
    have hmem : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → IsOrth P j k := by
      intro j hj k hk hjk
      rcases (hiff j).1 hj with rfl | rfl | rfl | ⟨h', -⟩ <;>
        rcases (hiff k).1 hk with rfl | rfl | rfl | ⟨h'', -⟩ <;>
        first
        | exact absurd rfl hjk
        | exact absurd hor ‹¬ IsOrth P _ _›
        | assumption
        | exact IsOrth.symm ‹IsOrth P k j›
    by_cases hin : i = n
    · exact Or.inl (Or.inl (Or.inl hin))
    by_cases him : i = m
    · exact Or.inl (Or.inl (Or.inr him))
    exact Or.inl (Or.inr ⟨hmem i hi n hn hin, hmem i hi m hm him⟩)
  · have hab0 : ¬ IsOrth P a b := fun h' => by
      rw [IsOrth, hor] at h'
      norm_num at h'
    have hmem : ∀ j ∈ s, j = a ∨ j = b ∨ IsOrth P j a ∧ IsOrth P j b := fun j hj => by
      rcases (hiff j).1 hj with rfl | rfl | rfl | ⟨-, h'⟩
      exacts [Or.inr (Or.inr ⟨hna, hnb⟩), Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr h')]
    have hba : (P.wall b).inner (P.wall a) = -1 := by rw [Wall.inner_comm]; exact hor
    -- one of the pair is one of the tangent planes
    have key : ∀ p q, q ∈ s → IsOrth P p q → (p = a ∨ p = b) → i ∈ {p} ∪ Z p q := by
      intro p q hq hpq hp
      rcases hp with rfl | rfl
      · rcases hmem q hq with rfl | rfl | hq'
        · exact absurd rfl hpq.ne
        · exact absurd hpq hab0
        rcases hmem i hi with rfl | rfl | hi'
        · exact Or.inl rfl
        · exact Or.inr (mem_iUnion₂.2 ⟨_, ⟨hq'.2.symm, hor⟩, Or.inl rfl⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨b, ⟨hq'.2.symm, hor⟩, Or.inr hi'⟩)
      · rcases hmem q hq with rfl | rfl | hq'
        · exact absurd hpq.symm hab0
        · exact absurd rfl hpq.ne
        rcases hmem i hi with rfl | rfl | hi'
        · exact Or.inr (mem_iUnion₂.2 ⟨_, ⟨hq'.1.symm, hba⟩, Or.inl rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (mem_iUnion₂.2 ⟨a, ⟨hq'.1.symm, hba⟩, Or.inr ⟨hi'.2, hi'.1⟩⟩)
    rcases hmem n hn with h' | h' | hn'
    · rcases key n m hm h (Or.inl h') with e | e
      exacts [Or.inl (Or.inl (Or.inl e)), Or.inr (Or.inl e)]
    · rcases key n m hm h (Or.inr h') with e | e
      exacts [Or.inl (Or.inl (Or.inl e)), Or.inr (Or.inl e)]
    · have hm' : m = a ∨ m = b := by
        rcases hmem m hm with e | e | hm'
        · exact Or.inl e
        · exact Or.inr e
        -- two orthogonal planes and two tangent ones cannot all be orthogonal
        exfalso
        refine normalVector_add_ne_zero (P := P) a b (eq_zero_of_orth_three
          (P.wall a).lorentz_normalVector_self (P.wall n).lorentz_normalVector_self
          (P.wall m).lorentz_normalVector_self ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
          simp only [map_add, LinearMap.add_apply, ← Wall.inner_eq_lorentz, Wall.inner_self]
        · exact hn'.1.symm
        · exact hm'.1.symm
        · exact h
        · rw [hor]; norm_num
        · rw [show _ = (0 : ℝ) from hn'.1, show _ = (0 : ℝ) from hn'.2, add_zero]
        · rw [show _ = (0 : ℝ) from hm'.1, show _ = (0 : ℝ) from hm'.2, add_zero]
        · rw [hor, hba]; norm_num
      rcases key m n hn h.symm hm' with e | e
      exacts [Or.inl (Or.inl (Or.inr e)), Or.inr (Or.inr e)]

/-- **Finitely many triangles up to symmetries**, if the sides are finitely many up to them. -/
theorem exists_finite_midCells {Γ : Set (ι ≃ ι)}
    (hσ : ∀ σ ∈ Γ, ∀ i j, (P.wall (σ i)).inner (P.wall (σ j)) = (P.wall i).inner (P.wall j))
    (hA : ∀ σ ∈ Γ, ∀ i, σ i ∈ A ↔ i ∈ A) {E : Set (ι × ι)} (hE : E.Finite)
    (hrep : ∀ n ∈ A, ∀ m, IsOrth P n m → ∃ σ ∈ Γ, (σ n, σ m) ∈ E) :
    ∃ Q ⊆ midCells P A, Q.Finite ∧ ∀ c ∈ midCells P A, ∃ σ ∈ Γ,
      c.map (Equiv.sumCongr σ σ.finsetCongr).finsetCongr.toEmbedding ∈ Q := by
  classical
  set E' := E ∩ {e | IsOrth P e.1 e.2}
  let U : ι × ι → Set (Finset ι) := fun e => {s | IsCorner P A s ∧ e.1 ∈ s ∧ e.2 ∈ s}
  set T : Set (ι × Finset ι × Finset ι) := ⋃ e ∈ E', {e.1} ×ˢ (U e ×ˢ U e)
  have hT : T.Finite := (hE.inter_of_left _).biUnion fun e he =>
    (finite_singleton _).prod ((finite_setOf_isCorner he.2).prod (finite_setOf_isCorner he.2))
  let cells : ι × Finset ι × Finset ι → Set (Finset (Finset (ι ⊕ Finset ι))) := fun p =>
    {{{Sum.inl p.1}, {Sum.inl p.1, Sum.inr p.2.1, Sum.inr p.2.2}, {Sum.inl p.1, Sum.inr p.2.1}},
      {{Sum.inl p.1, Sum.inr p.2.1}, {Sum.inl p.1, Sum.inr p.2.1, Sum.inr p.2.2},
        {Sum.inr p.2.1, Sum.inr p.2.2}},
      {{Sum.inl p.1, Sum.inr p.2.1}, {Sum.inr p.2.1, Sum.inr p.2.2}, {Sum.inr p.2.1}}}
  refine ⟨(⋃ p ∈ T, cells p) ∩ midCells P A, inter_subset_right,
    (hT.biUnion fun p _ => toFinite _).inter_of_left _, fun c hc => ?_⟩
  obtain ⟨n, s, t, hf, hcc⟩ := hc
  obtain ⟨hn, -, -, -, hns, hnt, m, hms, hmt, hnm⟩ := id hf
  obtain ⟨σ, hσΓ, hσE⟩ := hrep n hn m hnm
  have hf' := isFlag_map (hσ σ hσΓ) (hA σ hσΓ) hf
  refine ⟨σ, hσΓ, ?_, map_mem_midCells (hσ σ hσΓ) (hA σ hσΓ) ⟨n, s, t, hf, hcc⟩⟩
  refine mem_iUnion₂.2 ⟨(σ n, s.map σ.toEmbedding, t.map σ.toEmbedding),
    mem_iUnion₂.2 ⟨(σ n, σ m), ⟨hσE, ?_⟩, rfl,
      ⟨hf'.2.1, Finset.mem_map_of_mem _ hns, Finset.mem_map_of_mem _ hms⟩,
      ⟨hf'.2.2.1, Finset.mem_map_of_mem _ hnt, Finset.mem_map_of_mem _ hmt⟩⟩, ?_⟩
  · show IsOrth P (σ n) (σ m)
    rw [IsOrth, hσ σ hσΓ]
    exact hnm
  · rcases hcc with rfl | rfl | rfl <;> simp [cells, Finset.map_insert]

end Kleinian.Gluing.Pairing
