/-
The labellings with a given value on an arc at the chosen face.
-/
import Canon.Lemmas.FurtherTheory.NahmSum.Regular
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The labellings with a given value on an arc

Let `a` be an under dart of a connected `A`-adequate alternating code, `p` the face of the Tait
graph at `a` and `v` the circle through `a`.  The part of the Nahm sum at `p` given by the
labellings with value `x` on `v` is `q ^ x` times the part with value `0`, and this part is `1 - q`
times the whole sum (`FurtherTheory.NahmSum.sum_fibre_nahmTerm`).  This is the state sum of a code
cut open at an arc next to the outer face, in the limit of large colours.

## Main results

* `FurtherTheory.NahmSum.sum_fibre_weightPowerSeries`: the identity for one colour.
* `FurtherTheory.NahmSum.sum_fibre_nahmTerm`: its limit.
-/

open Finset PowerSeries CombinatorialMapB
open ColoredJones.Tail
open Diagram

namespace FurtherTheory

namespace NahmSum

variable {D : PD} (h : D.IsAlternating) (hA : D.IsAAdequate)
include h hA

/-- The term of the vertex sum of a centred state is the term of the centred sum. -/
theorem vertexTerm_centredDarts {τ : D.Dart → ℤ} (hτ : D.IsCentredTurning τ) (N : ℕ)
    {u : D.Crossing × Fin 2 → ℕ} (hu : u ∈ Centred.box (PD.centredSucc h) N) :
    PD.vertexTerm τ N (D.centredDarts N u) = C (D.centredSign τ u) *
      (X ^ (D.centredWeight h τ u).toNat * Centred.weightPowerSeries N u) := by
  have hle := PD.le_of_mem_box hu
  obtain ⟨w, hw⟩ := (PD.weight_dvd_and_load_le h hτ hA (Centred.mem_box.1 hu).1).1
  have hE : PD.vertexExcess τ N (D.centredDarts N u) = (D.centredWeight h τ u).toNat := by
    rw [PD.vertexExcess, PD.vertexDrop_centredDarts h hτ hle, PD.four_mul_groundCircles h hτ hA,
      PD.centredWeight, hw]
    refine congrArg Int.toNat ?_
    rw [add_sub_cancel_left, sub_self, mul_zero, zero_add]
    omega
  obtain ⟨k, hk⟩ : ∃ k, D.centredLinear τ u = 2 * k :=
    ⟨2 * w - (Centred.pairing (PD.centredSucc h) u : ℤ), by omega⟩
  have hs : ((-1 : PowerSeries ℤ) ^ Centred.pairing (PD.centredSucc h) u) =
      C (D.centredSign τ u) := by
    rw [PD.centredSign, hk, Int.mul_ediv_cancel_left _ two_ne_zero,
      show k = 2 * w - (Centred.pairing (PD.centredSucc h) u : ℤ) by omega, zpow_sub, zpow_mul]
    rcases Nat.even_or_odd (Centred.pairing (PD.centredSucc h) u) with he | he <;>
      simp [he.neg_one_pow]
  rw [PD.vertexTerm, PD.cornerForm_centredDarts h hle, Int.natAbs_natCast,
    PD.vertexSeries_centredDarts h hu, hE, hs, mul_assoc]

/-- **One colour**: the centred states with value `x` at an end next to the outer face sum to
`q ^ x` times those with value `0`. -/
theorem sum_fibre_weightPowerSeries {τ : D.Dart → ℤ} (hτ : D.IsCentredTurning τ)
    {e₀ : D.Crossing × Fin 2}
    (hout : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ)
      (D.underEnd e₀) = 4) {N x : ℕ} (hx : x ≤ N) :
    ∑ u ∈ (Centred.box (PD.centredSucc h) N).filter (fun u => u e₀ = x), C (D.centredSign τ u) *
        (X ^ (D.centredWeight h τ u).toNat * Centred.weightPowerSeries N u) =
      X ^ x * ∑ u ∈ (Centred.box (PD.centredSucc h) N).filter (fun u => u e₀ = 0),
        C (D.centredSign τ u) *
          (X ^ (D.centredWeight h τ u).toNat * Centred.weightPowerSeries N u) := by
  classical
  set a := D.underEnd e₀
  have hconv : ∀ y, y ≤ N → ∑ m ∈ (D.vertexStates N).filter (fun m => m a = N - y),
      PD.vertexTerm τ N m =
      ∑ u ∈ (Centred.box (PD.centredSucc h) N).filter (fun u => u e₀ = y), C (D.centredSign τ u) *
        (X ^ (D.centredWeight h τ u).toNat * Centred.weightPowerSeries N u) := by
    intro y hy
    rw [sum_filter, PD.sum_vertexStates h, sum_filter]
    refine sum_congr rfl fun u hu => ?_
    have := PD.le_of_mem_box hu e₀
    simp only [a, PD.centredDarts_underEnd, show N - u e₀ = N - y ↔ u e₀ = y by omega,
      vertexTerm_centredDarts h hA hτ N hu]
  rw [← hconv x hx, ← hconv 0 (Nat.zero_le _), Nat.sub_zero]
  obtain ⟨η, A, φ, hη, hφ, -, hφt⟩ := LinkPoly.exists_turn_data
  have hφinj : Function.Injective φ := fun x y hxy => by
    rw [hφt, hφt] at hxy
    have h1 := PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (HahnSeries.ofPowerSeries_injective hxy)
    ext n
    have h2 := congrArg (coeff (8 * n)) h1
    rwa [coeff_expand_mul, coeff_expand_mul] at h2
  have hη' : (η : LaurentSeries ℂ) ^ 4 = -(A : LaurentSeries ℂ) ^ 2 := by
    simpa using congrArg Units.val hη
  have hf : ∀ y, y ≤ N → ∑ m ∈ (D.vertexStates N).filter (fun m => m a = y),
      D.vertexWeight η A φ τ N m = ((η ^ (8 * (y : ℤ)) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) *
        ∑ m ∈ (D.vertexStates N).filter (fun m => m a = 0), D.vertexWeight η A φ τ N m :=
    fun y hy => PD.sum_vertexWeight_fibre η A φ N hη' hφ hτ.1 hout hy
  have hw : ∀ y, ∑ m ∈ (D.vertexStates N).filter (fun m => m a = y),
      D.vertexWeight η A φ τ N m =
      ((A ^ ((D.numCrossings : ℤ) * N ^ 2) * η ^ (4 * ((N : ℤ) * D.groundCircles)) :
        (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) *
        φ (∑ m ∈ (D.vertexStates N).filter (fun m => m a = y), PD.vertexTerm τ N m) := fun y => by
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun m hm => PD.vertexWeight_eq_mul_vertexTerm hτ.isStateTurning hA η A φ
      hη hφ (mem_filter.1 hm).1
  refine hφinj ?_
  set U : (LaurentSeries ℂ)ˣ := A ^ ((D.numCrossings : ℤ) * N ^ 2) *
    η ^ (4 * ((N : ℤ) * D.groundCircles))
  refine (Units.mul_right_inj U).1 ?_
  rw [map_mul, mul_left_comm (U : LaurentSeries ℂ), ← hw, ← hw, hf _ (Nat.sub_le N x),
    hf N le_rfl, map_pow,
    PD.map_X_pow_eq_zpow η A φ hη hφ, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3
  push_cast [hx]
  ring

variable (hP : D.numPieces = 1) (hl : D.loops = 0)
include hP hl

/-- **The labellings with a given value on an arc**: those with value `x` on the circle of the
under dart `a` have the series `q ^ x * K`, and `K` is `1 - q` times the Nahm sum. -/
theorem sum_fibre_nahmTerm (a : D.Dart) (ha : D.isOver a = false) (Φ : PowerSeries ℤ)
    (hΦ : ∀ d : ℕ, D.nahmSumCoeff (D.incidenceFace ⟨a, ha⟩) d = coeff d Φ) (x d : ℕ)
    (F : Finset ((D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ))
    (hF : ∀ l ∈ F, l ∈ D.nahmLattice (D.incidenceFace ⟨a, ha⟩) ∧
      l (Sum.inl (D.dartCircle (fun _ => false) a)) = x)
    (hd : ∀ l ∈ D.nahmLattice (D.incidenceFace ⟨a, ha⟩),
      l (Sum.inl (D.dartCircle (fun _ => false) a)) = x → D.nahmExponent l ≤ d → l ∈ F) :
    ∑ l ∈ F, coeff d (nahmTerm D l) = coeff d (X ^ x * ((1 - X) * Φ)) := by
  classical
  set p := D.incidenceFace ⟨a, ha⟩
  set v := D.dartCircle (fun _ : Fin D.numCrossings => false) a
  set e₀ := D.endAt a
  obtain ⟨τ, hτ, hout, hdata⟩ := exists_outerTurning h hP hl a ha
  rw [← PD.underEnd_endAt ha] at hout
  have hval : ∀ l ∈ D.nahmLattice p, (D.labelState l e₀ : ℤ) = l (Sum.inl v) := by
    intro l hlat
    have he : D.underEquiv e₀ = ⟨a, ha⟩ := Subtype.ext (PD.underEnd_endAt ha)
    rw [PD.cast_labelState hlat, he]
    show l (Sum.inl v) + l (Sum.inr p) = _
    rw [hlat.1, add_zero]
  have hle : ∀ l ∈ D.nahmLattice p, ∀ e, (D.labelState l e : ℤ) ≤ D.nahmExponent l :=
    fun l hlat => (labelState_le_exponent h hA hP hl p hlat).2.2
  have hzero : ∀ l ∈ D.nahmLattice p, ∀ k : ℕ, (k : ℤ) < D.nahmExponent l →
      coeff k (nahmTerm D l) = 0 := fun l hlat k hk => by
    rw [nahmTerm, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  have hfin : ∀ y : ℕ, ∀ k : ℕ, {l | (l ∈ D.nahmLattice p ∧ l (Sum.inl v) = (y : ℤ)) ∧
      D.nahmExponent l ≤ k}.Finite := fun y k =>
    (finite_exponent_le h hA hP hl p k).subset fun l hl' => ⟨hl'.1.1, hl'.2⟩
  set G : ℕ → ℕ → ℤ := fun y k => ∑ l ∈ (hfin y k).toFinset, coeff k (nahmTerm D l)
  have hG : ∀ (y k : ℕ)
      (E : Finset ((D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ)),
      (∀ l ∈ E, l ∈ D.nahmLattice p ∧ l (Sum.inl v) = (y : ℤ)) →
      (∀ l ∈ D.nahmLattice p, l (Sum.inl v) = (y : ℤ) → D.nahmExponent l ≤ k → l ∈ E) →
      ∑ l ∈ E, coeff k (nahmTerm D l) = G y k := by
    intro y k E hE hEd
    symm
    refine sum_subset (fun l hl' => ?_) fun l hl' hnot => ?_
    · rw [Set.Finite.mem_toFinset] at hl'
      exact hEd l hl'.1.1 hl'.1.2 hl'.2
    · refine hzero l (hE l hl').1 k ?_
      by_contra hc
      exact hnot ((Set.Finite.mem_toFinset _).2 ⟨hE l hl', by omega⟩)
  set Q : PowerSeries ℤ := qPochhammerInfty X ^ D.numCrossings
  set Z : ℕ → ℕ → PowerSeries ℤ := fun N y =>
    ∑ u ∈ (Centred.box (PD.centredSucc h) N).filter (fun u => u e₀ = y),
      Q * Centred.limitTerm (D.centredSign τ) (D.centredWeight h τ) u with hZ_def
  have hterm : ∀ l ∈ D.nahmLattice p, nahmTerm D l =
      Q * Centred.limitTerm (D.centredSign τ) (D.centredWeight h τ) (D.labelState l) := by
    intro l hlat
    obtain ⟨hL, he, -⟩ := hdata l hlat
    rw [nahmTerm, Centred.limitTerm, ← he, PD.centredSign, hL,
      Int.mul_ediv_cancel_left _ two_ne_zero, PD.nahmDenominatorInv_eq]
    ring
  have hZG : ∀ N y k, k ≤ N → coeff k (Z N y) = G y k := by
    intro N y k hk
    have hf : {l | (l ∈ D.nahmLattice p ∧ l (Sum.inl v) = (y : ℤ)) ∧
        D.labelState l ∈ Centred.box (PD.centredSucc h) N}.Finite :=
      Set.Finite.of_finite_image ((Centred.box (PD.centredSucc h) N).finite_toSet.subset
        (by rintro u ⟨l, hl', rfl⟩; exact hl'.2))
        ((PD.labelState_injOn h hP hl p).mono fun l hl' => hl'.1.1)
    rw [← hG y k hf.toFinset (fun l hl' => ((Set.Finite.mem_toFinset _).1 hl').1)
      fun l hlat hly hle' => (Set.Finite.mem_toFinset _).2 ⟨⟨hlat, hly⟩,
        Centred.mem_box.2 ⟨PD.isState_labelState h hlat, fun c => ?_⟩⟩]
    swap
    · obtain ⟨-, hload⟩ := PD.weight_dvd_and_load_le h hτ hA (PD.isState_labelState h hlat)
      have := hload c
      rw [← (hdata l hlat).2.1] at this
      omega
    have himg : hf.toFinset.image D.labelState =
        (Centred.box (PD.centredSucc h) N).filter (fun u => u e₀ = y) := by
      ext u
      simp only [mem_image, Set.Finite.mem_toFinset, mem_filter]
      constructor
      · rintro ⟨l, ⟨⟨hlat, hly⟩, hbox⟩, rfl⟩
        exact ⟨hbox, by have := hval l hlat; omega⟩
      · rintro ⟨hbox, hue⟩
        obtain ⟨l, hlat, rfl⟩ := PD.exists_labelState h hl p (Centred.mem_box.1 hbox).1
        exact ⟨l, ⟨⟨hlat, by rw [← hval l hlat, hue]⟩, hbox⟩, rfl⟩
    rw [hZ_def, map_sum, ← himg, sum_image ((PD.labelState_injOn h hP hl p).mono fun l hl' =>
      ((Set.Finite.mem_toFinset _).1 hl').1.1)]
    exact sum_congr rfl fun l hl' => by rw [← hterm l ((Set.Finite.mem_toFinset _).1 hl').1.1]
  have hdvd : ∀ N y, X ^ (N + 1) ∣ (∑ u ∈ (Centred.box (PD.centredSucc h) N).filter
      (fun u => u e₀ = y), C (D.centredSign τ u) *
        (X ^ (D.centredWeight h τ u).toNat * Centred.weightPowerSeries N u)) - Z N y := by
    intro N y
    rw [hZ_def, ← sum_sub_distrib]
    refine dvd_sum fun u hu => ?_
    obtain ⟨hus, -⟩ := Centred.mem_box.1 (mem_filter.1 hu).1
    have hload : ∀ c, Centred.load u c ≤ (D.centredWeight h τ u).toNat := fun c => by
      have := (PD.weight_dvd_and_load_le h hτ hA hus).2 c
      omega
    have hcard : Fintype.card D.Crossing = D.numCrossings := Fintype.card_fin _
    rw [Centred.limitTerm, show C (D.centredSign τ u) *
          (X ^ (D.centredWeight h τ u).toNat * Centred.weightPowerSeries N u) -
        Q * (C (D.centredSign τ u) * (X ^ (D.centredWeight h τ u).toNat *
          ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1)) =
        C (D.centredSign τ u) * (X ^ (D.centredWeight h τ u).toNat *
          (Centred.weightPowerSeries N u - Q * ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1)) by ring]
    refine Dvd.dvd.mul_left ?_ _
    refine (pow_dvd_pow X (show N + 1 ≤ (D.centredWeight h τ u).toNat +
      (N + 1 - (D.centredWeight h τ u).toNat) by omega)).trans ?_
    rw [pow_add]
    refine mul_dvd_mul_left _ ?_
    have h1 := Centred.dvd_weightPowerSeries_sub X_pow_dvd_qPochhammerInfty_sub (n := N) hload
    rwa [hcard] at h1
  have hshift : ∀ y k, G y k = if y ≤ k then G 0 (k - y) else 0 := by
    intro y k
    split_ifs with hy
    · have h1 := dvd_sub (hdvd k y) ((hdvd k 0).mul_left (X ^ y))
      rw [mul_sub, sum_fibre_weightPowerSeries h hA hτ hout hy, sub_sub_sub_cancel_left] at h1
      have h2 := X_pow_dvd_iff.1 h1 k k.lt_succ_self
      rw [map_sub, coeff_X_pow_mul', if_pos hy, hZG k 0 _ (Nat.sub_le k y), hZG k y k le_rfl,
        sub_eq_zero] at h2
      exact h2.symm
    · refine sum_eq_zero fun l hl' => ?_
      obtain ⟨⟨hlat, hly⟩, hle'⟩ := (Set.Finite.mem_toFinset _).1 hl'
      have h1 := hle l hlat e₀
      rw [hval l hlat, hly] at h1
      omega
  set K : PowerSeries ℤ := mk fun k => G 0 k
  have hK : ∀ y k, G y k = coeff k (X ^ y * K) := fun y k => by
    rw [hshift, coeff_X_pow_mul', coeff_mk]
  have hsum : ∀ k, coeff k Φ = ∑ y ∈ range (k + 1), G y k := by
    intro k
    have hf := finite_exponent_le h hA hP hl p (k : ℤ)
    rw [← hΦ k, nahmSumCoeff_eq_sum_nahmTerm h hA hP hl p k hf.toFinset
      (fun l hl' => ((Set.Finite.mem_toFinset _).1 hl').1)
      fun l hlat hle' => (Set.Finite.mem_toFinset _).2 ⟨hlat, hle'⟩]
    have hmaps : ∀ l ∈ hf.toFinset, D.labelState l e₀ ∈ range (k + 1) := fun l hl' => by
      obtain ⟨hlat, hle'⟩ := (Set.Finite.mem_toFinset _).1 hl'
      have := hle l hlat e₀
      simp only [mem_range]
      omega
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun y _ => hG y k _ (fun l hl' => ?_) fun l hlat hly hle' => ?_
    · obtain ⟨hl', hy⟩ := mem_filter.1 hl'
      obtain ⟨hlat, -⟩ := (Set.Finite.mem_toFinset _).1 hl'
      exact ⟨hlat, by rw [← hval l hlat, hy]⟩
    · refine mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨hlat, hle'⟩, ?_⟩
      have := hval l hlat
      omega
  have hKΦ : (1 - X) * Φ = K := by
    have hgeo : Φ = (mk fun _ : ℕ => (1 : ℤ)) * K := by
      ext k
      rw [hsum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun y hy => ?_
      rw [hshift, if_pos (Nat.lt_succ_iff.1 (mem_range.1 hy)), coeff_mk, coeff_mk, one_mul]
    rw [hgeo, ← mul_assoc, mul_comm (1 - X : PowerSeries ℤ),
      show (fun _ : ℕ => (1 : ℤ)) = 1 from rfl, mk_one_mul_one_sub_eq_one, one_mul]
  rw [hKΦ, hG x d F hF hd, hK]

end NahmSum

end FurtherTheory
