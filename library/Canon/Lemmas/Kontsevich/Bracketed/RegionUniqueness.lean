/-
Labels of the regions of a q-tangle diagram are determined by those on the top line.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks
import Canon.Lemmas.Kontsevich.Bracketed.RegionLabelling
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# Labels of the regions are determined on the top line

The meridian of a strand is the label of the gap on its left times the inverse of the label on its
right.  Along a strand the meridian changes at the crossings at which the strand runs behind, where
it is conjugated by another meridian.  Two labellings whose quotients commute with all labels change
meridians in the same way.  So they agree when every strand begins on the top line and the labels
there agree.

Labels that are `1` modulo a central element `T` of a ring are compared modulo the powers of `T`,
one after the other.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsRegionLabelling.eq_of_commute`
* `FiniteTypeFoundations.QTangleDecomposition.IsRegionLabelling.pow_dvd_sub`
-/

namespace FiniteTypeFoundations

open Diagram Kontsevich

variable {G : Type*} [Group G] {X : Type} {D : QTangleDecomposition X}

/-- The meridian of the strand at the place `p` of a cut with labels `g`. -/
def meridian (g : ℕ → G) (p : ℕ) : G := g p * (g (p + 1))⁻¹

variable {l : Level.Shape} {g g' h h' : ℕ → G} {n : ℕ}

/-- The labels `g` and `g'` of the gaps `0`, …, `n` differ by elements that commute with them. -/
def CommonCentral (g g' : ℕ → G) (n : ℕ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, Commute ((g i)⁻¹ * g' i) (g j) ∧ Commute ((g i)⁻¹ * g' i) (g' j)

/-- Such labels have meridians that differ by an element that commutes with all meridians. -/
theorem CommonCentral.exists_meridian_eq_mul (hc : CommonCentral g g' n) {q : ℕ} (hq : q < n) :
    ∃ c, meridian g' q = meridian g q * c ∧
      ∀ p < n, Commute c (meridian g p) ∧ Commute c (meridian g' p) := by
  have hcc : ∀ j ≤ n, Commute ((g q)⁻¹ * g' q * ((g (q + 1))⁻¹ * g' (q + 1))⁻¹) (g j) ∧
      Commute ((g q)⁻¹ * g' q * ((g (q + 1))⁻¹ * g' (q + 1))⁻¹) (g' j) := fun j hj =>
    ⟨(hc q hq.le j hj).1.mul_left (hc (q + 1) hq j hj).1.inv_left,
      (hc q hq.le j hj).2.mul_left (hc (q + 1) hq j hj).2.inv_left⟩
  refine ⟨_, ?_, fun p hp => ⟨(hcc p hp.le).1.mul_right (hcc (p + 1) hp).1.inv_right,
    (hcc p hp.le).2.mul_right (hcc (p + 1) hp).2.inv_right⟩⟩
  rw [meridian, meridian, mul_assoc, ((hcc (q + 1) hq).1.inv_right).symm.eq]
  group

/-- Such labels have the same meridian at `p` when this holds for the conjugates of it by the
meridian at `q`. -/
theorem CommonCentral.conj_meridian_eq_iff (hc : CommonCentral g g' n) {p q : ℕ} (hp : p < n)
    (hq : q < n) :
    ((meridian g q)⁻¹ * meridian g p * meridian g q =
      (meridian g' q)⁻¹ * meridian g' p * meridian g' q ↔ meridian g p = meridian g' p) ∧
    (meridian g q * meridian g p * (meridian g q)⁻¹ =
      meridian g' q * meridian g' p * (meridian g' q)⁻¹ ↔ meridian g p = meridian g' p) := by
  obtain ⟨c, hqc, hcm⟩ := hc.exists_meridian_eq_mul hq
  constructor
  · have h1 : (meridian g' q)⁻¹ * meridian g' p * meridian g' q =
        (meridian g q)⁻¹ * meridian g' p * meridian g q := by
      rw [hqc, mul_inv_rev]
      have h2 : Commute c ((meridian g q)⁻¹ * meridian g' p * meridian g q) :=
        (((hcm q hq).1.inv_right).mul_right (hcm p hp).2).mul_right (hcm q hq).1
      rw [show c⁻¹ * (meridian g q)⁻¹ * meridian g' p * (meridian g q * c) =
        c⁻¹ * ((meridian g q)⁻¹ * meridian g' p * meridian g q * c) by group, ← h2.eq,
        inv_mul_cancel_left]
    rw [h1]
    simp
  · have h1 : meridian g' q * meridian g' p * (meridian g' q)⁻¹ =
        meridian g q * meridian g' p * (meridian g q)⁻¹ := by
      rw [hqc, mul_inv_rev, mul_assoc (meridian g q) c, (hcm p hp).2.eq]
      group
    rw [h1]
    simp

/-- The meridians of a strand that runs through a level agree above it when they agree below. -/
theorem IsRegionStep.meridian_thru_iff (hg : IsRegionStep l g h) (hg' : IsRegionStep l g' h')
    (hc : CommonCentral g g' l.above.length) {p : ℕ} (hpl : p < l.above.length)
    (hp : ¬ l.IsCupEnd p) :
    meridian h (l.thru p) = meridian h' (l.thru p) ↔ meridian g p = meridian g' p := by
  cases l with
  | @crossing pos t i hi =>
    have hw := (Level.Shape.width_crossing pos t i hi).1
    have hi' : i < t.length := hi
    have hk : ∀ {u v : ℕ → G}, IsRegionStep (.crossing pos t i (hi := hi)) u v → p ≠ i →
        p ≠ i + 1 → meridian v p = meridian u p := fun {u v} huv h1 h2 => by
      rw [meridian, huv.1 p (by omega), huv.1 (p + 1) (by omega)]
      rfl
    simp only [Level.Shape.thru]
    split_ifs with h1 h2
    · subst h1
      cases pos with
      | true =>
        have e : ∀ {u v : ℕ → G}, IsRegionStep (.crossing true t p (hi := hi)) u v →
            meridian v (p + 1) = (meridian u (p + 1))⁻¹ * meridian u p * meridian u (p + 1) :=
          fun {u v} huv => by
            have h2 := huv.2
            rw [if_pos rfl, huv.1 p (by omega)] at h2
            have h3 : v (p + 1) = (u (p + 1) * (u (p + 2))⁻¹)⁻¹ * u p := by rw [← h2]; group
            rw [meridian, huv.1 (p + 1 + 1) (by omega), h3, meridian, meridian]
            group
        rw [e hg, e hg', (hc.conj_meridian_eq_iff hpl (by omega)).1]
      | false =>
        have h2 := hg.2
        have h3 := hg'.2
        rw [if_neg Bool.false_ne_true] at h2 h3
        rw [meridian, meridian, h2, h3]
        rfl
    · subst h2
      cases pos with
      | true =>
        have h2 := hg.2
        have h3 := hg'.2
        rw [if_pos rfl] at h2 h3
        rw [meridian, meridian, h2, h3]
        rfl
      | false =>
        have e : ∀ {u v : ℕ → G}, IsRegionStep (.crossing false t i (hi := hi)) u v →
            meridian v i = meridian u i * meridian u (i + 1) * (meridian u i)⁻¹ :=
          fun {u v} huv => by
            have h2 := huv.2
            rw [if_neg Bool.false_ne_true, huv.1 (i + 2) (by omega), mul_inv_eq_iff_eq_mul] at h2
            rw [meridian, huv.1 i (by omega), h2, meridian, meridian]
            group
        rw [e hg, e hg', (hc.conj_meridian_eq_iff hpl (by omega)).2]
    · rw [hk hg h1 h2, hk hg' h1 h2]
  | @cap t i hi =>
    simp only [Level.Shape.thru]
    split_ifs with hpi
    · rw [meridian, meridian, hg.1 p hpi.le, hg.1 (p + 1) hpi, hg'.1 p hpi.le, hg'.1 (p + 1) hpi]
      rfl
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hpi)
      have e : ∀ {u v : ℕ → G}, IsRegionStep (.cap t i (hi := hi)) u v →
          meridian v (i + r + 2) = meridian u (i + r) := fun {u v} huv => by
        have h1 := huv.2 r
        have h2 := huv.2 (r + 1)
        rw [show i + 2 + r = i + r + 2 by omega] at h1
        rw [show i + 2 + (r + 1) = i + r + 2 + 1 by omega] at h2
        rw [meridian, h1, h2]
        rfl
      rw [e hg, e hg']
  | @cup t i hi =>
    simp only [Level.Shape.thru]
    split_ifs with hpi
    · rw [meridian, meridian, hg.1 p hpi.le, hg.1 (p + 1) hpi, hg'.1 p hpi.le, hg'.1 (p + 1) hpi]
      rfl
    · simp only [Level.Shape.IsCupEnd] at hp
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ p by omega)
      have e : ∀ {u v : ℕ → G}, IsRegionStep (.cup t i (hi := hi)) u v →
          meridian v (i + 2 + r - 2) = meridian u (i + 2 + r) := fun {u v} huv => by
        have h1 := huv.2 r
        have h2 := huv.2 (r + 1)
        rw [show i + 2 + r - 2 = i + r by omega, meridian, h1,
          show i + r + 1 = i + (r + 1) by omega, h2]
        rfl
      rw [e hg, e hg']
  | move =>
    simp only [Level.Shape.thru]
    rw [meridian, meridian, hg, hg, hg', hg']
    rfl

/-- At an extremum, where the gaps on its two sides have one label, the meridians of its legs are
inverse to each other. -/
theorem meridian_succ_eq_inv {i : ℕ} (hi : g (i + 2) = g i) :
    meridian g (i + 1) = (meridian g i)⁻¹ := by
  rw [meridian, meridian, hi]
  group

/-- The meridians at the two ends of a strand of a level agree together. -/
theorem IsRegionStep.meridian_through_iff (hg : IsRegionStep l g h) (hg' : IsRegionStep l g' h')
    (hc : CommonCentral g g' l.above.length) {x : Bool × ℕ} (hx : x.2 < simpleEnds l.row x.1) :
    meridian (if x.1 then g else h) x.2 = meridian (if x.1 then g' else h') x.2 ↔
      meridian (if (simpleThrough l.row x).1 then g else h) (simpleThrough l.row x).2 =
        meridian (if (simpleThrough l.row x).1 then g' else h') (simpleThrough l.row x).2 := by
  obtain ⟨b, q⟩ := x
  cases b with
  | true =>
    rw [Level.Shape.simpleEnds_row.1] at hx
    by_cases hp : l.IsCupEnd q
    · cases l with
      | @cup t i hi =>
        have e : ∀ {u v : ℕ → G}, IsRegionStep (.cup t i (hi := hi)) u v → u (i + 2) = u i :=
          fun {u v} huv => (huv.2 0).symm.trans (huv.1 i le_rfl)
        obtain rfl | rfl := hp
        · rw [(Level.Shape.simpleThrough_row_cup t q).1]
          simp only [if_true, meridian_succ_eq_inv (e hg), meridian_succ_eq_inv (e hg'), inv_inj]
        · rw [(Level.Shape.simpleThrough_row_cup t i).2]
          simp only [if_true, meridian_succ_eq_inv (e hg), meridian_succ_eq_inv (e hg'), inv_inj]
      | _ => exact hp.elim
    · rw [(Level.Shape.simpleThrough_row hx hp).1]
      exact (hg.meridian_thru_iff hg' hc hx hp).symm
  | false =>
    rw [Level.Shape.simpleEnds_row.2] at hx
    by_cases hp : l.IsCapEnd q
    · cases l with
      | @cap t i hi =>
        have e : ∀ {u v : ℕ → G}, IsRegionStep (.cap t i (hi := hi)) u v → v (i + 2) = v i :=
          fun {u v} huv => (huv.2 0).trans (huv.1 i le_rfl).symm
        obtain rfl | rfl := hp
        · rw [(Level.Shape.simpleThrough_row_cap t q).1]
          simp only [Bool.false_eq_true, if_false, meridian_succ_eq_inv (e hg),
            meridian_succ_eq_inv (e hg'), inv_inj]
        · rw [(Level.Shape.simpleThrough_row_cap t i).2]
          simp only [Bool.false_eq_true, if_false, meridian_succ_eq_inv (e hg),
            meridian_succ_eq_inv (e hg'), inv_inj]
      | _ => exact hp.elim
    · obtain ⟨p, hpl, hpc, rfl⟩ := Level.Shape.exists_thru_eq hx hp
      have h1 := (Level.Shape.simpleThrough_row hpl hpc).1
      rw [← h1, simpleThrough_simpleThrough_of_lt (by rwa [Level.Shape.simpleEnds_row.1]), h1]
      exact hg.meridian_thru_iff hg' hc hpl hpc

namespace QTangleDecomposition.IsRegionLabelling

variable {g g' : ℕ → ℕ → G}

/-- The meridians at a point of a cut and at the next point of its strand agree together. -/
theorem meridian_next (hg : D.IsRegionLabelling g) (hg' : D.IsRegionLabelling g')
    (hc : ∀ j : Fin D.levels.length, CommonCentral (g j) (g' j) D.levels[j].shape.above.length)
    {s u : ℕ × ℕ} (hs : s ∈ QTangle.points D.top D.levels)
    (h : QTangle.next? D.top D.levels s = some u)
    (e : meridian (g s.1) s.2 = meridian (g' s.1) s.2) :
    meridian (g u.1) u.2 = meridian (g' u.1) u.2 := by
  obtain ⟨j, hj, x, hx, -, rfl, rfl⟩ := QTangle.exists_end_of_next? D.joins hs h
  have key := (hg.step ⟨j, hj⟩).meridian_through_iff (hg'.step ⟨j, hj⟩) (hc ⟨j, hj⟩) hx
  have h1 : ∀ (f : ℕ → ℕ → G) (y : Bool × ℕ), f (QTangle.exitPoint j y).1 =
      if y.1 then f j else f (j + 1) := fun f y => by
    unfold QTangle.exitPoint
    split_ifs <;> rfl
  rw [h1 g, h1 g'] at e ⊢
  exact key.1 e

/-- **Labels are determined on the top line.** Two labellings that differ on every cut by elements
that commute with the labels there agree when the meridians at the first points of all components
agree. -/
theorem eq_of_commute (hg : D.IsRegionLabelling g) (hg' : D.IsRegionLabelling g')
    (hc : ∀ j : Fin D.levels.length, CommonCentral (g j) (g' j) D.levels[j].shape.above.length)
    (h0 : ∀ x s, (D.walk x).head? = some s → meridian (g s.1) s.2 = meridian (g' s.1) s.2)
    {j : ℕ} (hj : j ≤ D.levels.length) {i : ℕ}
    (hi : i ≤ ((QTangle.dirs D.top D.levels).getD j []).length) : g j i = g' j i := by
  have hw : ∀ x, ∀ s ∈ D.walk x, meridian (g s.1) s.2 = meridian (g' s.1) s.2 := by
    intro x s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    induction k with
    | zero => exact h0 x _ (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem])
    | succ k ih =>
      exact hg.meridian_next hg' hc ((D.walk_nodup x).2 _ (List.getElem_mem _))
        ((D.isOrbit_walk x).map_getElem k hk) (ih (by omega) (List.getElem_mem _))
  induction i with
  | zero => rw [hg.zero j hj, hg'.zero j hj]
  | succ i ih =>
    obtain ⟨x, hx, -⟩ := D.covers (j, i) (QTangle.mem_points.2 ⟨hj, hi⟩)
    have h1 := hw x _ hx
    simp only [meridian, ih (by omega), mul_right_inj, inv_inj] at h1
    exact h1

end QTangleDecomposition.IsRegionLabelling

section Ring

variable {R : Type*} [Ring R] {T : R}

/-- The units that are `1` modulo the `k`-th power of an element `T`. -/
def oneModPow (T : R) (k : ℕ) : Subgroup Rˣ where
  carrier := {u | T ^ k ∣ (u : R) - 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have e : ((u * v : Rˣ) : R) - 1 = (u - 1) * v + (v - 1) := by push_cast; noncomm_ring
    exact (e ▸ dvd_add (hu.mul_right _) hv : T ^ k ∣ ((u * v : Rˣ) : R) - 1)
  inv_mem' {u} hu := by
    have e : ((u⁻¹ : Rˣ) : R) - 1 = -((u - 1) * (u⁻¹ : Rˣ)) := by
      rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
    exact (e ▸ dvd_neg.2 (hu.mul_right _) : T ^ k ∣ ((u⁻¹ : Rˣ) : R) - 1)

variable (hT : ∀ a, Commute T a)
include hT

theorem pow_dvd_mul_left {k : ℕ} {a : R} (h : T ^ k ∣ a) (b : R) : T ^ k ∣ b * a := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨b * c, by rw [← mul_assoc, ← ((hT b).pow_left k).eq, mul_assoc]⟩

theorem normal_oneModPow (k : ℕ) : (oneModPow T k).Normal where
  conj_mem u hu v := by
    have e : ((v * u * v⁻¹ : Rˣ) : R) - 1 = v * (u - 1) * (v⁻¹ : Rˣ) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
      push_cast
      rfl
    exact (e ▸ (pow_dvd_mul_left hT hu _).mul_right _ : T ^ k ∣ ((v * u * v⁻¹ : Rˣ) : R) - 1)

theorem inv_mul_mem_oneModPow_iff {k : ℕ} {u v : Rˣ} :
    u⁻¹ * v ∈ oneModPow T k ↔ T ^ k ∣ (v : R) - u := by
  have e : ((u⁻¹ * v : Rˣ) : R) - 1 = (u⁻¹ : Rˣ) * (v - u) := by
    rw [mul_sub, Units.inv_mul]
    push_cast
    rfl
  have e' : (v : R) - u = u * (((u⁻¹ * v : Rˣ) : R) - 1) := by
    rw [e, ← mul_assoc, Units.mul_inv, one_mul]
  exact ⟨fun h => e' ▸ pow_dvd_mul_left hT h _, fun h => (e ▸ pow_dvd_mul_left hT h _ :)⟩

theorem pow_succ_dvd_commutator {k : ℕ} {a b : R} (ha : T ^ k ∣ a - 1) (hb : T ∣ b - 1) :
    T ^ (k + 1) ∣ b * a - a * b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have e : b * a - a * b = (b - 1) * (a - 1) - (a - 1) * (b - 1) := by noncomm_ring
  refine ⟨d * c - c * d, ?_⟩
  have e1 : T * d * (T ^ k * c) = T ^ (k + 1) * (d * c) := by
    rw [mul_assoc T, ← mul_assoc d, ← ((hT d).pow_left k).eq, pow_succ']
    simp only [mul_assoc]
  have e2 : T ^ k * c * (T * d) = T ^ (k + 1) * (c * d) := by
    rw [mul_assoc (T ^ k), ← mul_assoc c, ← (hT c).eq, pow_succ]
    simp only [mul_assoc]
  rw [e, hc, hd, e1, e2, mul_sub]

/-- **Labels are determined on the top line**, modulo all powers of a central element modulo which
they are `1`. -/
theorem QTangleDecomposition.IsRegionLabelling.pow_dvd_sub {g g' : ℕ → ℕ → Rˣ}
    (hg : D.IsRegionLabelling g) (hg' : D.IsRegionLabelling g')
    (h1 : ∀ j i, T ∣ (g j i : R) - 1) (h1' : ∀ j i, T ∣ (g' j i : R) - 1)
    (h0 : ∀ x s, (D.walk x).head? = some s → meridian (g s.1) s.2 = meridian (g' s.1) s.2)
    (k : ℕ) {j : ℕ} (hj : j ≤ D.levels.length) {i : ℕ}
    (hi : i ≤ ((QTangle.dirs D.top D.levels).getD j []).length) :
    T ^ k ∣ (g' j i : R) - g j i := by
  induction k generalizing j i with
  | zero => simp
  | succ k ih =>
    have hN := normal_oneModPow hT (k + 1)
    have hcomm : ∀ {u v : Rˣ}, T ^ k ∣ (u : R) - 1 → T ∣ (v : R) - 1 →
        Commute (QuotientGroup.mk' (oneModPow T (k + 1)) u) (QuotientGroup.mk' _ v) :=
      fun {u v} hu hv => by
        rw [commute_iff_eq, ← map_mul, ← map_mul]
        refine QuotientGroup.eq.2 ((inv_mul_mem_oneModPow_iff hT).2 ?_)
        simpa using pow_succ_dvd_commutator hT hu hv
    have key := (hg.map (QuotientGroup.mk' (oneModPow T (k + 1)))).eq_of_commute
      (hg'.map (QuotientGroup.mk' (oneModPow T (k + 1)))) (fun j p hp q hq => ?_) (fun x s hs => ?_)
      hj hi
    · exact (inv_mul_mem_oneModPow_iff hT).1 (QuotientGroup.eq.1 key)
    · have hw : D.levels[j].shape.above.length =
          ((QTangle.dirs D.top D.levels).getD j []).length := by
        rw [QTangle.getD_dirs_top D.joins j.2, (orientedRow_through D.levels[(j : ℕ)].oriented).1.1,
          Level.Shape.simpleEnds_row.1]
        rfl
      have h2 := (inv_mul_mem_oneModPow_iff hT).2 (ih j.2.le (hw ▸ hp))
      exact ⟨hcomm h2 (h1 j q), hcomm h2 (h1' j q)⟩
    · simpa only [meridian, map_mul, map_inv] using
        congrArg (QuotientGroup.mk' (oneModPow T (k + 1))) (h0 x s hs)

end Ring

end FiniteTypeFoundations
