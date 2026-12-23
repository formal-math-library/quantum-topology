/-
The Nahm sums of the smallest reduced diagrams.
-/
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.FurtherTheory.NahmSum.Fibre
import Canon.Lemmas.FurtherTheory.NahmSum.QSeries

/-!
# Nahm sums of small diagrams

A diagram whose Tait graph has two vertices joined by parallel edges has the Nahm sum
`1 / (1 - q)`; one whose Tait graph is a triangle, as for the left-handed trefoil, or a triangle
with one edge doubled, as for the figure-eight diagram, has `(q; q)_∞ / (1 - q)`.  In each case
the labellings with the value `0` on one arc are summed and
`FurtherTheory.NahmSum.sum_fibre_nahmTerm` gives the whole sum.

## Main results

* `FurtherTheory.NahmSum.nahmSumCoeff_of_card_circle_eq_two`: two vertices.
* `FurtherTheory.NahmSum.nahmSumCoeff_of_triangle`: a triangle.
* `FurtherTheory.NahmSum.nahmSumCoeff_of_doubledTriangle`: a triangle with one edge doubled.
-/

open Finset PowerSeries
open ColoredJones.Tail
open Diagram

namespace FurtherTheory

namespace NahmSum

variable {D : PD}

/-- If the labellings with the value `0` on one arc sum to `K` up to every order, then every
Nahm sum of the code is `K / (1 - q)`. -/
theorem nahmSumCoeff_eq_of_fibre (h : D.IsAlternating) (hA : D.IsAAdequate)
    (hP : D.numPieces = 1) (hl : D.loops = 0) (a : D.Dart) (ha : D.isOver a = false)
    (K : PowerSeries ℤ)
    (hK : ∀ d : ℕ, ∃ F : Finset ((D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ),
      (∀ l ∈ F, l ∈ D.nahmLattice (D.incidenceFace ⟨a, ha⟩) ∧
        l (Sum.inl (D.dartCircle (fun _ => false) a)) = 0) ∧
      (∀ l ∈ D.nahmLattice (D.incidenceFace ⟨a, ha⟩),
        l (Sum.inl (D.dartCircle (fun _ => false) a)) = 0 → D.nahmExponent l ≤ d → l ∈ F) ∧
      modX (d + 1) (∑ l ∈ F, nahmTerm D l) = modX (d + 1) K)
    (p₀ : D.TaitFace) :
    (∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0) ∧
      ∀ d : ℕ, D.nahmSumCoeff p₀ d = coeff d (PowerSeries.mk 1 * K) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_series h hA hP hl
  have hfib : (1 - X) * Φ = K := by
    ext d
    obtain ⟨F, hF, hd, hsum⟩ := hK d
    have h1 := sum_fibre_nahmTerm h hA hP hl a ha Φ (hΦ _).1 0 d F hF hd
    rw [pow_zero, one_mul] at h1
    rw [← h1, ← map_sum]
    exact coeff_eq_of_modX_eq hsum d.lt_succ_self
  refine ⟨(hΦ p₀).2, fun d => ?_⟩
  rw [(hΦ p₀).1, ← hfib, ← mul_assoc, mk_one_mul_one_sub_eq_one, one_mul]

/-- The sign of an even power is `1`. -/
theorem units_neg_one_zpow_two_mul_add (m : ℤ) (n : ℕ) :
    (((-1 : ℤˣ) ^ (2 * m + n) : ℤˣ) : ℤ) = (-1) ^ n := by
  rw [zpow_add, zpow_mul, zpow_natCast]
  simp

/-- The inverse of the symbol of a label that is a natural number. -/
theorem invOfUnit_eq_qInv {z : ℤ} {n : ℕ} (hz : z = n) :
    invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) z.toNat) 1 = qInv n := by
  rw [hz, Int.toNat_natCast]
  rfl

/-! ### Two vertices -/

/-- **Two vertices joined by parallel edges**: every coefficient is `1`, as for
`1 / (1 - q)`. -/
theorem nahmSumCoeff_of_card_circle_eq_two (h : D.IsAlternating) (hA : D.IsAAdequate)
    (hP : D.numPieces = 1) (hl : D.loops = 0)
    (hc : Fintype.card (D.Circle fun _ : Fin D.numCrossings => false) = 2)
    (hm : ∀ v p, D.incidenceMult v p = 1) (p₀ : D.TaitFace) :
    (∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0) ∧ ∀ d : ℕ, D.nahmSumCoeff p₀ d = 1 := by
  classical
  obtain ⟨⟨a, ha⟩⟩ : Nonempty D.TaitIncidence :=
    ⟨D.underEquiv (⟨0, numCrossings_pos hP⟩, 0)⟩
  suffices hK : _ from
    ⟨(nahmSumCoeff_eq_of_fibre h hA hP hl a ha 1 hK p₀).1, fun d => by
      rw [(nahmSumCoeff_eq_of_fibre h hA hP hl a ha 1 hK p₀).2, mul_one, coeff_mk]
      rfl⟩
  intro deg
  set v := D.dartCircle (fun _ : Fin D.numCrossings => false) a
  set q := D.incidenceFace ⟨a, ha⟩
  obtain ⟨w, hw, -⟩ : ∃! w, w ≠ v := by
    obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.1 (card_univ.trans hc)
    have hxy' : ∀ z, z = x ∨ z = y := fun z => by
      have := mem_univ z
      rw [hu] at this
      simpa using this
    rcases hxy' v with hv | hv
    · exact ⟨y, hv ▸ hxy.symm, fun z hz => (hxy' z).resolve_left fun e => hz (e.trans hv.symm)⟩
    · exact ⟨x, hv ▸ hxy, fun z hz => (hxy' z).resolve_right fun e => hz (e.trans hv.symm)⟩
  have huniv : (univ : Finset (D.Circle fun _ : Fin D.numCrossings => false)) = {v, w} :=
    (eq_univ_of_card _ (by rw [card_pair hw.symm, hc])).symm
  have hcases : ∀ z, z = v ∨ z = w := fun z => by
    have := mem_univ z
    rw [huniv] at this
    simpa using this
  have hS : ∀ f : (D.Circle fun _ : Fin D.numCrossings => false) → ℤ, ∑ u, f u = f v + f w :=
    fun f => by rw [huniv, sum_pair hw.symm]
  have hn : Fintype.card D.TaitFace = D.numCrossings := by
    have h1 := PD.sum_mult (D := D) fun _ _ => 1
    simp [hm, hS, Fintype.card_prod, PD.Crossing] at h1
    omega
  have hp : ∀ p, D.incidenceDegree (Sum.inr p) = 2 := fun p => by
    show (univ.filter fun e => D.incidenceFace e = p).card = 2
    rw [card_eq_sum_card_fiberwise (f := D.incidenceVertex) (t := univ) fun e _ => mem_univ _,
      ← hc, ← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun u _ => ?_
    rw [filter_filter, ← hm u p, PD.incidenceMult]
    exact congrArg card (filter_congr fun e _ => and_comm)
  have hv : ∀ u, D.incidenceDegree (Sum.inl u) = D.numCrossings := fun u => by
    show (univ.filter fun e => D.incidenceVertex e = u).card = _
    rw [card_eq_sum_card_fiberwise (f := D.incidenceFace) (t := univ) fun e _ => mem_univ _]
    refine Eq.trans ?_ hn
    rw [← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun p _ => ?_
    rw [filter_filter, ← hm u p, PD.incidenceMult]
  have hforms : ∀ l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ,
      l (Sum.inl v) = 0 → D.nahmTwiceB l = 2 * l (Sum.inl w) ∧
      D.nahmExponent l = l (Sum.inl w) +
        ∑ p, l (Sum.inr p) * (l (Sum.inr p) + l (Sum.inl w)) := by
    intro l h0
    have hB : D.nahmTwiceB l = 2 * l (Sum.inl w) := by
      unfold PD.nahmTwiceB
      simp [hS, h0, hp]
    refine ⟨hB, ?_⟩
    have hlap : ∀ c : D.Crossing,
        (l (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
          l (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2 = l (Sum.inl w) ^ 2 := by
      intro c
      have hne := D.isAAdequate_iff_dartCircle_ne.1 hA c
      rcases hcases (D.dartCircle (fun _ => false) (c, 0)) with e | e <;>
        rcases hcases (D.dartCircle (fun _ => false) (c, 2)) with e' | e' <;>
          simp_all
    have hA2 : D.nahmA l =
        2 * ∑ p, l (Sum.inr p) * (l (Sum.inr p) + l (Sum.inl w)) := by
      unfold PD.nahmA
      rw [Fintype.sum_sum_type, sum_congr rfl fun c _ => hlap c, hS, hS]
      simp only [hv, hp, hm, h0, Nat.cast_one, one_mul, mul_zero, zero_mul, sum_const_zero,
        zero_add, sum_const, card_univ, PD.Crossing, Fintype.card_fin, nsmul_eq_mul,
        mul_sum]
      have hpt : ∀ p, 2 * (l (Sum.inr p) * (l (Sum.inr p) + l (Sum.inl w))) =
          (2 : ℕ) * l (Sum.inr p) ^ 2 + 2 * (l (Sum.inl w) * l (Sum.inr p)) := fun p => by
        push_cast
        ring
      simp only [hpt, sum_add_distrib]
      ring
    rw [PD.nahmExponent, hA2, hB, ← mul_add, Int.mul_ediv_cancel_left _ two_ne_zero, add_comm]
  set N := deg + 2
  set t : D.TaitFace → Finset ℕ := fun p => if p = q then {0} else range N
  set lab : ℕ × (D.TaitFace → ℕ) →
      (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ :=
    fun z => Sum.elim (fun u => if u = v then 0 else (z.1 : ℤ)) fun p => (z.2 p : ℤ)
  have hlabv : ∀ z, lab z (Sum.inl v) = 0 := fun z => if_pos rfl
  have hlabw : ∀ z, lab z (Sum.inl w) = (z.1 : ℤ) := fun z => if_neg hw
  have hinj : Function.Injective lab := fun x y hxy => by
    refine Prod.ext ?_ (funext fun p => ?_)
    · have := congrFun hxy (Sum.inl w)
      rw [hlabw, hlabw] at this
      omega
    · have := congrFun hxy (Sum.inr p)
      simpa [lab] using this
  refine ⟨(range N ×ˢ Fintype.piFinset t).image lab, fun l hl' => ?_, fun l hlat h0 hle => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hl'
    have hz' := Fintype.mem_piFinset.1 (mem_product.1 hz).2 q
    simp only [t, if_true, mem_singleton] at hz'
    refine ⟨⟨by simp [lab, hz'], fun u p _ => ?_⟩, hlabv z⟩
    simp only [lab, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> omega
  · have hpos : ∀ p, 0 ≤ l (Sum.inr p) := fun p => by
      have := hlat.2 v p (by rw [hm]; exact one_pos)
      omega
    have hbnd : ∀ e, (D.labelState l e : ℤ) ≤ deg := fun e =>
      ((labelState_le_exponent h hA hP hl q hlat).2.2 e).trans hle
    have hinc : ∀ u p, l (Sum.inl u) + l (Sum.inr p) ≤ deg := fun u p => by
      obtain ⟨i, hi⟩ := card_pos.1 ((hm u p).symm ▸ one_pos : 0 < D.incidenceMult u p)
      obtain ⟨e, rfl⟩ := D.underEquiv.surjective i
      have := hbnd e
      rw [PD.cast_labelState hlat, (mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2] at this
      exact this
    have hb := hlat.2 w q (by rw [hm]; exact one_pos)
    have hbN := hinc w q
    rw [hlat.1, add_zero] at hb hbN
    refine mem_image.2 ⟨((l (Sum.inl w)).toNat, fun p => (l (Sum.inr p)).toNat),
      mem_product.2 ⟨mem_range.2 (by omega), Fintype.mem_piFinset.2 fun p => ?_⟩,
      funext fun u => ?_⟩
    · simp only [t]
      split_ifs with hpq
      · simp [hpq, hlat.1]
      · have := hinc v p
        have := hpos p
        simp only [mem_range]
        omega
    · rcases u with u | p
      · rcases hcases u with rfl | rfl
        · simp [lab, h0]
        · rw [hlabw]
          exact Int.toNat_of_nonneg hb
      · exact Int.toNat_of_nonneg (hpos p)
  · rw [sum_image hinj.injOn, sum_product]
    have hterm : ∀ z : ℕ × (D.TaitFace → ℕ), nahmTerm D (lab z) =
        qPochhammerInfty X ^ D.numCrossings * X ^ z.1 *
          ∏ p, (X ^ (z.2 p * (z.2 p + z.1)) * qInv (z.2 p) * qInv (z.2 p + z.1)) := by
      intro z
      obtain ⟨hB, he⟩ := hforms (lab z) (hlabv z)
      rw [hlabw] at hB he
      have he' : D.nahmExponent (lab z) = ((z.1 + ∑ p, z.2 p * (z.2 p + z.1) : ℕ) : ℤ) := by
        rw [he]
        simp [lab]
      have hden : D.nahmDenominatorInv (lab z) =
          ∏ p, (qInv (z.2 p) * qInv (z.2 p + z.1)) := by
        unfold PD.nahmDenominatorInv
        rw [huniv, prod_pair hw.symm, ← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        rw [hm, hm, pow_one, pow_one, invOfUnit_eq_qInv (n := z.2 p) (by rw [hlabv]; simp [lab]),
          invOfUnit_eq_qInv (n := z.2 p + z.1) (by rw [hlabw]; simp [lab]; ring)]
      rw [nahmTerm, hB, he', Int.toNat_natCast, zpow_mul, hden]
      simp only [zpow_ofNat, Int.units_sq, one_zpow, Units.val_one, map_one, one_mul, pow_add,
        ← prod_pow_eq_pow_sum, prod_mul_distrib]
      ring
    simp only [hterm, ← mul_sum]
    set Q := qPochhammerInfty (X : PowerSeries ℤ)
    have hfac : ∀ b, modX (deg + 1) (Q ^ (D.numCrossings - 1) *
        ∑ x ∈ Fintype.piFinset t, ∏ p, X ^ (x p * (x p + b)) * qInv (x p) * qInv (x p + b)) =
        modX (deg + 1) (qInv b) := by
      intro b
      rw [← prod_univ_sum t fun p n => X ^ (n * (n + b)) * qInv n * qInv (n + b),
        ← mul_prod_erase univ _ (mem_univ q)]
      simp only [t, if_true, sum_singleton, zero_mul, pow_zero, one_mul, qInv_zero, zero_add]
      rw [show D.numCrossings - 1 = (univ.erase q).card by
          rw [card_erase_of_mem (mem_univ q), card_univ, hn],
        ← prod_const Q, mul_left_comm, ← prod_mul_distrib, map_mul, map_prod,
        prod_eq_one fun p hp => ?_, mul_one]
      rw [if_neg (ne_of_mem_erase hp)]
      exact sum_durfee (by omega) b
    calc modX (deg + 1) (∑ b ∈ range N, Q ^ D.numCrossings * X ^ b *
            ∑ x ∈ Fintype.piFinset t, ∏ p, X ^ (x p * (x p + b)) * qInv (x p) * qInv (x p + b))
        = ∑ b ∈ range N, modX (deg + 1) (Q * X ^ b) * modX (deg + 1) (Q ^ (D.numCrossings - 1) *
            ∑ x ∈ Fintype.piFinset t,
              ∏ p, X ^ (x p * (x p + b)) * qInv (x p) * qInv (x p + b)) := by
          rw [map_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [← map_mul, show Q ^ D.numCrossings = Q * Q ^ (D.numCrossings - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (numCrossings_pos hP)]]
          exact congrArg _ (by ring)
      _ = modX (deg + 1) (Q * ∑ b ∈ range N, X ^ (b * (0 + 1)) * qInv b) := by
          rw [mul_sum, map_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [hfac, ← map_mul, mul_assoc, zero_add, mul_one]
      _ = modX (deg + 1) 1 := by
          rw [sum_geometric_qInv (by omega)]
          simp [qPochhammerSelf]

/-! ### The triangle -/

/-- The labels `b`, `c` on two circles and `d` on one face, `0` elsewhere. -/
def triangleLabel {V P : Type*} [DecidableEq V] [DecidableEq P] (w u : V) (p : P) (b c d : ℤ) :
    V ⊕ P → ℤ :=
  Sum.elim (fun z => if z = w then b else if z = u then c else 0) fun r => if r = p then d else 0

/-- **A triangle**: if the Tait graph has three vertices `v`, `w`, `u` joined by three edges in a
circuit and two faces incident once with each vertex, the Nahm sum is `(q; q)_∞ / (1 - q)`. -/
theorem nahmSumCoeff_of_triangle (h : D.IsAlternating) (hA : D.IsAAdequate)
    (hP : D.numPieces = 1) (hl : D.loops = 0) (a : D.Dart) (ha : D.isOver a = false)
    (v w u : D.Circle fun _ : Fin D.numCrossings => false) (q p : D.TaitFace)
    (hv₀ : D.incidenceVertex ⟨a, ha⟩ = v) (hq₀ : D.incidenceFace ⟨a, ha⟩ = q)
    (hV : univ = {v, w, u} ∧ v ≠ w ∧ v ≠ u ∧ w ≠ u) (hF : univ = {q, p} ∧ q ≠ p)
    (hdv : ∀ z, D.incidenceDegree (Sum.inl z) = 2)
    (hdp : ∀ r, D.incidenceDegree (Sum.inr r) = 3) (hm : ∀ z r, D.incidenceMult z r = 1)
    (hedge : Multiset.map (fun c => s(D.dartCircle (fun _ => false) (c, 0),
      D.dartCircle (fun _ => false) (c, 2))) univ.val = {s(v, w), s(v, u), s(w, u)})
    (p₀ : D.TaitFace) :
    (∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0) ∧
      ∀ d : ℕ, D.nahmSumCoeff p₀ d =
        coeff d (PowerSeries.mk 1 * qPochhammerInfty (X : PowerSeries ℤ)) := by
  classical
  obtain ⟨hV, hvw, hvu, hwu⟩ := hV
  obtain ⟨hPu, hqp⟩ := hF
  have hnum : D.numCrossings = 3 := by
    simpa [PD.Crossing] using congrArg Multiset.card hedge
  subst hv₀ hq₀
  refine nahmSumCoeff_eq_of_fibre h hA hP hl a ha _ (fun deg => ?_) p₀
  set v := D.incidenceVertex ⟨a, ha⟩
  set q := D.incidenceFace ⟨a, ha⟩
  have hS : ∀ f : (D.Circle fun _ : Fin D.numCrossings => false) → ℤ,
      ∑ z, f z = f v + f w + f u := fun f => by
    rw [hV, sum_insert (by simp [hvw, hvu]), sum_pair hwu, add_assoc]
  have hT : ∀ f : D.TaitFace → ℤ, ∑ r, f r = f q + f p := fun f => by
    rw [hPu, sum_pair hqp]
  have hVc : ∀ z, z = v ∨ z = w ∨ z = u := fun z => by
    have := mem_univ z
    rw [hV] at this
    simpa using this
  have hPc : ∀ r, r = q ∨ r = p := fun r => by
    have := mem_univ r
    rw [hPu] at this
    simpa using this
  set lab : ℕ × ℕ × ℕ → (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ :=
    fun z => triangleLabel w u p z.1 z.2.1 z.2.2
  have hlab : ∀ z, lab z (Sum.inl v) = 0 ∧ lab z (Sum.inl w) = z.1 ∧
      lab z (Sum.inl u) = z.2.1 ∧ lab z (Sum.inr q) = 0 ∧ lab z (Sum.inr p) = z.2.2 := fun z => by
    simp [lab, triangleLabel, hvw, hvu, hwu.symm, hqp]
  have hinj : Function.Injective lab := fun x y hxy => by
    obtain ⟨-, hw, hu, -, hp⟩ := hlab x
    obtain ⟨-, hw', hu', -, hp'⟩ := hlab y
    rw [hxy] at hw hu hp
    exact Prod.ext (Int.ofNat_inj.1 (hw.symm.trans hw'))
      (Prod.ext (Int.ofNat_inj.1 (hu.symm.trans hu')) (Int.ofNat_inj.1 (hp.symm.trans hp')))
  have hval : ∀ z : ℕ × ℕ × ℕ,
      D.nahmExponent (lab z) = (triangleExponent z.1 z.2.1 z.2.2 : ℕ) ∧
      D.nahmTwiceB (lab z) = 2 * (z.1 + z.2.1 : ℤ) + z.2.2 := by
    intro z
    obtain ⟨hv, hw, hu, hq, hp⟩ := hlab z
    have hB : D.nahmTwiceB (lab z) = 2 * (z.1 + z.2.1 : ℤ) + z.2.2 := by
      unfold PD.nahmTwiceB
      rw [hS, hT, hdp, hdp, hv, hw, hu, hq, hp]
      push_cast
      ring
    refine ⟨?_, hB⟩
    have hlap : ∑ c : D.Crossing, (lab z (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
        lab z (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2 =
        (z.1 : ℤ) ^ 2 + (z.2.1 : ℤ) ^ 2 + ((z.1 : ℤ) - z.2.1) ^ 2 := by
      let f : Sym2 (D.Circle fun _ : Fin D.numCrossings => false) → ℤ :=
        Sym2.lift ⟨fun x y => (lab z (Sum.inl x) - lab z (Sum.inl y)) ^ 2, fun x y => by ring⟩
      have := congrArg (fun m => (Multiset.map f m).sum) hedge
      simp only [Multiset.map_map, Function.comp_def, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, f, Sym2.lift_mk] at this
      refine this.trans ?_
      rw [hv, hw, hu]
      ring
    have hch : 2 * ((z.2.2 + 1).choose 2 : ℤ) = (z.2.2 : ℤ) * (z.2.2 + 1) := by
      rw [mul_comm (2 : ℤ)]
      exact_mod_cast (show (z.2.2 + 1).choose 2 * 2 = z.2.2 * (z.2.2 + 1) by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (z.2.2 + 1),
          Nat.div_mul_cancel (Nat.even_mul_succ_self _).two_dvd])
    unfold PD.nahmExponent PD.nahmA
    rw [hB, Fintype.sum_sum_type, hS, hS, hT, hT, hT, hT, hlap]
    simp only [hdv, hdp, hm, hv, hw, hu, hq, hp]
    refine Int.ediv_eq_of_eq_mul_left two_ne_zero ?_
    rw [triangleExponent]
    push_cast
    linear_combination (-1 : ℤ) * hch
  refine ⟨(range (deg + 2) ×ˢ range (deg + 2) ×ˢ range (deg + 2)).image lab,
    fun l hl => ?_, fun l hlat h0 hle => ?_, ?_⟩
  · obtain ⟨z, -, rfl⟩ := mem_image.1 hl
    obtain ⟨hv, hw, hu, hq, hp⟩ := hlab z
    refine ⟨⟨hq, fun x r _ => ?_⟩, hv⟩
    rcases hVc x with rfl | rfl | rfl <;> rcases hPc r with rfl | rfl <;>
      simp only [hv, hw, hu, hq, hp] <;> omega
  · have hpos : ∀ x r, 0 ≤ l (Sum.inl x) + l (Sum.inr r) := fun x r =>
      hlat.2 x r (by rw [hm]; exact one_pos)
    have h0' : l (Sum.inl v) = 0 := h0
    have h1 := hpos v p
    have h2 := hpos w q
    have h3 := hpos u q
    have hq : l (Sum.inr q) = 0 := hlat.1
    have hl' : lab ((l (Sum.inl w)).toNat, (l (Sum.inl u)).toNat, (l (Sum.inr p)).toNat) = l := by
      funext x
      rcases x with x | r
      · rcases hVc x with rfl | rfl | rfl <;> simp only [hlab] <;> omega
      · rcases hPc r with rfl | rfl <;> simp only [hlab] <;> omega
    rw [← hl'] at hle ⊢
    refine mem_image_of_mem _ ?_
    rw [(hval _).1] at hle
    have hle' : triangleExponent (l (Sum.inl w)).toNat (l (Sum.inl u)).toNat
        (l (Sum.inr p)).toNat ≤ deg := by exact_mod_cast hle
    have := Nat.le_mul_self (l (Sum.inr p)).toNat
    unfold triangleExponent at hle'
    simp only [mem_product, mem_range]
    omega
  · rw [sum_image hinj.injOn]
    simp only [sum_product]
    have hterm : ∀ z, nahmTerm D (lab z) = qPochhammerInfty X ^ 3 * ((-1) ^ z.2.2 *
        X ^ triangleExponent z.1 z.2.1 z.2.2 * (qInv z.1 * qInv z.2.1 * qInv z.2.2 *
          qInv (z.1 + z.2.2) * qInv (z.2.1 + z.2.2))) := by
      intro z
      obtain ⟨hv, hw, hu, hq, hp⟩ := hlab z
      have hden : D.nahmDenominatorInv (lab z) = qInv z.1 * qInv z.2.1 * qInv z.2.2 *
          qInv (z.1 + z.2.2) * qInv (z.2.1 + z.2.2) := by
        unfold PD.nahmDenominatorInv
        rw [hV, prod_insert (by simp [hvw, hvu]), prod_pair hwu, hPu, prod_pair hqp,
          prod_pair hqp, prod_pair hqp]
        simp only [hm, pow_one, hv, hw, hu, hq, hp, add_zero, zero_add, Int.toNat_zero,
          ← Nat.cast_add, Int.toNat_natCast, invOfUnit_qPochhammerSelf_zero, qInv]
        ring
      rw [nahmTerm, (hval z).2, units_neg_one_zpow_two_mul_add, (hval z).1, Int.toNat_natCast,
        hden, map_pow, map_neg, map_one, hnum]
      ring
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => hterm (x, y, z)]
    simp only [← mul_sum]
    rw [pow_succ' (qPochhammerInfty (X : PowerSeries ℤ)) 2, mul_assoc, map_mul,
      sum_triangle (by omega), mul_one]

/-! ### The triangle with one edge doubled -/

/-- **A triangle with one edge doubled**: if the Tait graph has vertices `v`, `w`, `u`, single
edges from `v` to `w` and `u`, two edges between `w` and `u`, and three faces of which `r` lies
between the two, the Nahm sum is `(q; q)_∞ / (1 - q)`. -/
theorem nahmSumCoeff_of_doubledTriangle (h : D.IsAlternating) (hA : D.IsAAdequate)
    (hP : D.numPieces = 1) (hl : D.loops = 0) (a : D.Dart) (ha : D.isOver a = false)
    (v w u : D.Circle fun _ : Fin D.numCrossings => false) (q p r : D.TaitFace)
    (hv₀ : D.incidenceVertex ⟨a, ha⟩ = v) (hq₀ : D.incidenceFace ⟨a, ha⟩ = q)
    (hV : univ = {v, w, u} ∧ v ≠ w ∧ v ≠ u ∧ w ≠ u)
    (hF : univ = {q, p, r} ∧ q ≠ p ∧ q ≠ r ∧ p ≠ r)
    (hdeg : [Sum.inl v, Sum.inl w, Sum.inl u, Sum.inr q, Sum.inr p, Sum.inr r].map
      D.incidenceDegree = [2, 3, 3, 3, 3, 2])
    (hm : [v, w, u].map (fun z => [q, p, r].map (D.incidenceMult z)) =
      [[1, 1, 0], [1, 1, 1], [1, 1, 1]])
    (hedge : Multiset.map (fun c => s(D.dartCircle (fun _ => false) (c, 0),
      D.dartCircle (fun _ => false) (c, 2))) univ.val = {s(v, w), s(v, u), s(w, u), s(w, u)})
    (p₀ : D.TaitFace) :
    (∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0) ∧
      ∀ d : ℕ, D.nahmSumCoeff p₀ d =
        coeff d (PowerSeries.mk 1 * qPochhammerInfty (X : PowerSeries ℤ)) := by
  classical
  obtain ⟨hV, hvw, hvu, hwu⟩ := hV
  obtain ⟨hPu, hqp, hqr, hpr⟩ := hF
  have hnum : D.numCrossings = 4 := by
    simpa [PD.Crossing] using congrArg Multiset.card hedge
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdeg hm
  obtain ⟨dv, dw, du, dq, dp, dr⟩ := hdeg
  obtain ⟨⟨mvq, mvp, mvr⟩, ⟨mwq, mwp, mwr⟩, muq, mup, mur⟩ := hm
  subst hv₀ hq₀
  refine nahmSumCoeff_eq_of_fibre h hA hP hl a ha _ (fun deg => ?_) p₀
  set v := D.incidenceVertex ⟨a, ha⟩
  set q := D.incidenceFace ⟨a, ha⟩
  have hS : ∀ f : (D.Circle fun _ => false) → ℤ,
      ∑ z, f z = f v + f w + f u := fun f => by
    rw [hV, sum_insert (by simp [hvw, hvu]), sum_pair hwu, add_assoc]
  have hT : ∀ f : D.TaitFace → ℤ, ∑ x, f x = f q + f p + f r := fun f => by
    rw [hPu, sum_insert (by simp [hqp, hqr]), sum_pair hpr, add_assoc]
  have hVc : ∀ z, z = v ∨ z = w ∨ z = u := fun z => by
    have := mem_univ z
    rw [hV] at this
    simpa using this
  have hPc : ∀ x, x = q ∨ x = p ∨ x = r := fun x => by
    have := mem_univ x
    rw [hPu] at this
    simpa using this
  set lab : (ℕ × ℕ × ℕ) × ℕ →
      (D.Circle fun _ => false) ⊕ D.TaitFace → ℤ := fun z =>
    Sum.elim (triangleLabel w u p z.1.1 z.1.2.1 z.1.2.2 ∘ Sum.inl) fun x =>
      if x = r then (z.2 : ℤ) - min z.1.1 z.1.2.1 else
        triangleLabel w u p z.1.1 z.1.2.1 z.1.2.2 (Sum.inr x)
  have hlab : ∀ z, lab z (Sum.inl v) = 0 ∧ lab z (Sum.inl w) = z.1.1 ∧
      lab z (Sum.inl u) = z.1.2.1 ∧ lab z (Sum.inr q) = 0 ∧ lab z (Sum.inr p) = z.1.2.2 ∧
      lab z (Sum.inr r) = (z.2 : ℤ) - min z.1.1 z.1.2.1 := fun z => by
    simp [lab, triangleLabel, hvw, hvu, hwu.symm, hqp, hqr, hpr]
  have hinj : Function.Injective lab := fun x y hxy => by
    obtain ⟨-, hw, hu, -, hp, hr⟩ := hlab x
    obtain ⟨-, hw', hu', -, hp', hr'⟩ := hlab y
    rw [hxy] at hw hu hp hr
    have e1 := Int.ofNat_inj.1 (hw.symm.trans hw')
    have e2 := Int.ofNat_inj.1 (hu.symm.trans hu')
    have e3 := hr.symm.trans hr'
    rw [e1, e2, sub_left_inj] at e3
    exact Prod.ext (Prod.ext e1 (Prod.ext e2 (Int.ofNat_inj.1 (hp.symm.trans hp'))))
      (Int.ofNat_inj.1 e3)
  set gap : ℕ × ℕ × ℕ → ℕ := fun z => max z.1 z.2.1 - min z.1 z.2.1 with hgap
  have hval : ∀ z : (ℕ × ℕ × ℕ) × ℕ, D.nahmExponent (lab z) =
        (triangleExponent z.1.1 z.1.2.1 z.1.2.2 + z.2 * (z.2 + gap z.1) : ℕ) ∧
      D.nahmTwiceB (lab z) = 2 * (z.1.1 + z.1.2.1 : ℤ) + z.1.2.2 := by
    intro z
    obtain ⟨hv, hw, hu, hq, hp, hr⟩ := hlab z
    have hB : D.nahmTwiceB (lab z) = 2 * (z.1.1 + z.1.2.1 : ℤ) + z.1.2.2 := by
      unfold PD.nahmTwiceB
      rw [hS, hT, dq, dp, dr, hv, hw, hu, hq, hp]
      push_cast
      ring
    refine ⟨?_, hB⟩
    have hlap : ∑ c : D.Crossing,
        (lab z (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
        lab z (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2 =
        (z.1.1 : ℤ) ^ 2 + (z.1.2.1 : ℤ) ^ 2 + 2 * ((z.1.1 : ℤ) - z.1.2.1) ^ 2 := by
      let f : Sym2 (D.Circle fun _ => false) → ℤ :=
        Sym2.lift ⟨fun x y => (lab z (Sum.inl x) - lab z (Sum.inl y)) ^ 2, fun x y => by ring⟩
      have := congrArg (fun m => (Multiset.map f m).sum) hedge
      simp only [Multiset.map_map, Function.comp_def, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, f, Sym2.lift_mk] at this
      refine this.trans ?_
      rw [hv, hw, hu]
      ring
    have hch : 2 * ((z.1.2.2 + 1).choose 2 : ℤ) = (z.1.2.2 : ℤ) * (z.1.2.2 + 1) := by
      rw [mul_comm (2 : ℤ)]
      exact_mod_cast (show (z.1.2.2 + 1).choose 2 * 2 = z.1.2.2 * (z.1.2.2 + 1) by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (z.1.2.2 + 1),
          Nat.div_mul_cancel (Nat.even_mul_succ_self _).two_dvd])
    have he : ((z.2 : ℤ) - (min z.1.1 z.1.2.1 : ℕ) + z.1.1) *
        ((z.2 : ℤ) - (min z.1.1 z.1.2.1 : ℕ) + z.1.2.1) = (z.2 * (z.2 + gap z.1) : ℕ) := by
      rcases le_total z.1.1 z.1.2.1 with hle | hle
      · simp only [hgap, max_eq_right hle, min_eq_left hle]
        push_cast [hle]
        ring
      · simp only [hgap, max_eq_left hle, min_eq_right hle]
        push_cast [hle]
        ring
    unfold PD.nahmExponent PD.nahmA
    rw [hB, Fintype.sum_sum_type, hS, hS, hT, hT, hT, hT, hlap]
    simp only [dv, dw, du, dq, dp, dr, mvq, mvp, mvr, mwq, mwp, mwr, muq, mup, mur,
      hv, hw, hu, hq, hp, hr]
    refine Int.ediv_eq_of_eq_mul_left two_ne_zero ?_
    rw [Nat.cast_add, ← he, triangleExponent]
    push_cast
    linear_combination (-1 : ℤ) * hch
  refine ⟨((range (deg + 2) ×ˢ range (deg + 2) ×ˢ range (deg + 2)) ×ˢ range (deg + 2)).image lab,
    fun l hl => ?_, fun l hlat h0 hle => ?_, ?_⟩
  · obtain ⟨z, -, rfl⟩ := mem_image.1 hl
    obtain ⟨hv, hw, hu, hq, hp, hr⟩ := hlab z
    refine ⟨⟨hq, fun x y hxy => ?_⟩, hv⟩
    rcases hVc x with rfl | rfl | rfl <;> rcases hPc y with rfl | rfl | rfl <;>
      first
        | exact absurd hxy (by rw [mvr]; exact lt_irrefl 0)
        | (simp only [hv, hw, hu, hq, hp, hr]; omega)
  · have hv : l (Sum.inl v) = 0 := h0
    have hq : l (Sum.inr q) = 0 := hlat.1
    have h1 := hlat.2 v p (by rw [mvp]; exact one_pos)
    have h2 := hlat.2 w q (by rw [mwq]; exact one_pos)
    have h3 := hlat.2 u q (by rw [muq]; exact one_pos)
    have h4 := hlat.2 w r (by rw [mwr]; exact one_pos)
    have h5 := hlat.2 u r (by rw [mur]; exact one_pos)
    obtain ⟨z, rfl⟩ : ∃ z, lab z = l := by
      refine ⟨(((l (Sum.inl w)).toNat, (l (Sum.inl u)).toNat, (l (Sum.inr p)).toNat),
        (l (Sum.inr r) + min (l (Sum.inl w)) (l (Sum.inl u))).toNat), funext fun x => ?_⟩
      rcases x with x | x
      · rcases hVc x with rfl | rfl | rfl <;> simp only [hlab] <;> omega
      · rcases hPc x with rfl | rfl | rfl <;> simp only [hlab] <;> omega
    refine mem_image_of_mem _ ?_
    rw [(hval z).1] at hle
    have hle' : triangleExponent z.1.1 z.1.2.1 z.1.2.2 + z.2 * (z.2 + gap z.1) ≤ deg := by
      exact_mod_cast hle
    have := Nat.le_mul_self z.1.2.2
    have : z.2 ≤ z.2 * (z.2 + gap z.1) :=
      (Nat.le_mul_self _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    unfold triangleExponent at hle'
    simp only [mem_product, mem_range]
    omega
  · rw [sum_image hinj.injOn]
    simp only [sum_product]
    set Q := qPochhammerInfty (X : PowerSeries ℤ) with hQ
    have hterm : ∀ z, nahmTerm D (lab z) = Q ^ 3 * ((-1) ^ z.1.2.2 *
          X ^ triangleExponent z.1.1 z.1.2.1 z.1.2.2 *
            (qInv z.1.1 * qInv z.1.2.1 * qInv z.1.2.2 * qInv (z.1.1 + z.1.2.2) *
              qInv (z.1.2.1 + z.1.2.2))) *
        (Q * (X ^ (z.2 * (z.2 + gap z.1)) * qInv z.2 * qInv (z.2 + gap z.1))) := by
      intro z
      obtain ⟨hv, hw, hu, hq, hp, hr⟩ := hlab z
      have hden : D.nahmDenominatorInv (lab z) =
          qInv z.1.1 * qInv z.1.2.1 * qInv z.1.2.2 *
          qInv (z.1.1 + z.1.2.2) * qInv (z.1.2.1 + z.1.2.2) *
          (qInv z.2 * qInv (z.2 + gap z.1)) := by
        have hwr : ((z.1.1 : ℤ) + ((z.2 : ℤ) - (min z.1.1 z.1.2.1 : ℕ))).toNat =
            z.2 + (z.1.1 - min z.1.1 z.1.2.1) := by omega
        have hur : ((z.1.2.1 : ℤ) + ((z.2 : ℤ) - (min z.1.1 z.1.2.1 : ℕ))).toNat =
            z.2 + (z.1.2.1 - min z.1.1 z.1.2.1) := by omega
        unfold PD.nahmDenominatorInv
        rw [hV, prod_insert (by simp [hvw, hvu]), prod_pair hwu, hPu,
          prod_insert (by simp [hqp, hqr]), prod_pair hpr, prod_insert (by simp [hqp, hqr]),
          prod_pair hpr, prod_insert (by simp [hqp, hqr]), prod_pair hpr]
        simp only [mvq, mvp, mvr, mwq, mwp, mwr, muq, mup, mur, pow_one, pow_zero, mul_one,
          hv, hw, hu, hq, hp, hr, hwr, hur, add_zero, zero_add, Int.toNat_zero,
          ← Nat.cast_add, Int.toNat_natCast, invOfUnit_qPochhammerSelf_zero, qInv, hgap]
        rcases le_total z.1.1 z.1.2.1 with hle | hle
        · simp only [max_eq_right hle, min_eq_left hle, Nat.sub_self, add_zero]
          ring
        · simp only [max_eq_left hle, min_eq_right hle, Nat.sub_self, add_zero]
          ring
      rw [nahmTerm, (hval z).2, units_neg_one_zpow_two_mul_add, (hval z).1, Int.toNat_natCast,
        hden, map_pow, map_neg, map_one, hnum, pow_add, ← hQ]
      ring
    rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun y _ => hterm ((a, b, c), y)]
    simp only [← mul_sum]
    rw [map_sum]
    simp only [map_sum, map_mul]
    have hdur : ∀ z : ℕ × ℕ × ℕ, modX (deg + 1) Q *
        ∑ y ∈ range (deg + 2), modX (deg + 1) (X ^ (y * (y + gap z))) * modX (deg + 1) (qInv y) *
          modX (deg + 1) (qInv (y + gap z)) = 1 := fun z => by
      simp only [← map_mul, ← map_sum]
      exact sum_durfee (by omega) _
    simp only [hdur, mul_one]
    simp only [← map_mul, ← map_sum, ← mul_sum]
    rw [pow_succ' Q 2, mul_assoc, map_mul, sum_triangle (by omega), mul_one]

end NahmSum

end FurtherTheory
