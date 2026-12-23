/-
The cut determinant of an oriented planar code is its Conway polynomial up to a unit.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.Code
import Canon.Lemmas.Knot.CrowellMurasugi.CutDeterminant
import Canon.Lemmas.Knot.CrowellMurasugi.Writhe
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.LinkPoly.SymmetrizedAlexander

/-!
# The cut determinant of an oriented code

For a planar code with a crossing and no component without crossings, the determinant of the cut
colouring matrix of the state of the code, at `t = T ^ 2`, is a power of `T` times the
symmetrised Alexander polynomial
(`Knot.CrowellMurasugi.exists_det_cutMatrix_eq_symmetrizedAlexander`): the ascending smoothings
of the state are the states of `LinkPoly.conway`.
-/

open scoped LaurentPolynomial
open Diagram Diagram.PD LinkPoly LinkPoly.Descent

namespace Knot.CrowellMurasugi

variable {D : PD} (o : D.Orientation)

/-- The variable as a unit. -/
noncomputable def tUnit : (ℤ[T;T⁻¹])ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero,
    by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero⟩

/-- The powers of the variable. -/
theorem tUnit_zpow (k : ℤ) : ((tUnit ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, Units.val_mul, ih, zpow_one, LaurentPolynomial.T_add]
    rfl
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, Units.val_mul, ih, zpow_neg_one, LaurentPolynomial.T_add]
    rfl

/-- The ascending states of the code are the ascending smoothings of its state. -/
theorem asc_arrival_iff (S : Finset D.Crossing) (v₀ : D.Crossing × Bool) :
    Asc ⟨D, o⟩ S (arrival o v₀) ↔ ∃ T, IsTour (succPerm o) S v₀ T ∧
      ∀ x ∈ S, T (x, upperNorth o x) < T (x, !upperNorth o x) := by
  set f := succ (succPerm o) S
  have hI : ∀ a : D.Dart, o.out a = false → o.out (walk o S a) = false :=
    fun a ha => (out_walk o S a).trans ha
  have htime : ∀ T, IsTour (succPerm o) S v₀ T →
      IsTime (walk o S) (fun d => o.out d = false) (arrival o v₀) (T ∘ toVisit o) := by
    intro T hT
    refine ⟨fun a b ha hb e => ?_, fun a ha hne => ?_⟩
    · rw [← arrival_toVisit o ha, ← arrival_toVisit o hb, hT.injective e]
    · rw [← arrival_toVisit o ha, walk_arrival] at hne
      have h1 := hT.step (toVisit o a) fun e => hne (congrArg (arrival o) e)
      conv_rhs => rw [← arrival_toVisit o ha]
      simp only [Function.comp_apply, walk_arrival, toVisit_arrival]
      omega
  constructor
  · rintro ⟨U, hU, hov⟩
    obtain ⟨T, hT⟩ := exists_isListing v₀ (succPerm o) S
    have htour : IsTour (succPerm o) S v₀ T := by
      refine hT.isTour fun v => ?_
      obtain ⟨k, hk⟩ := hU.exists_iterate (walk o S).injective hI (out_arrival o v)
      refine ⟨(k : ℤ), arrival_injective o ?_⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow, ← hk]
      have hsemi : Function.Semiconj (arrival o) f (walk o S) :=
        fun v => (walk_arrival o S v).symm
      exact (hsemi.iterate_right k).eq v₀
    refine ⟨T, htour, fun x hx => ?_⟩
    have h1 := hov (arrival o (x, upperNorth o x)) (out_arrival o _)
      (by rwa [arrival_fst]) (by simp [isOver_arrival])
    rw [partner_arrival, hU.lt_iff (htime T htour) (walk o S).injective hI (out_arrival o v₀)
      (out_arrival o _) (out_arrival o _)] at h1
    simpa [toVisit_arrival] using h1
  · rintro ⟨T, hT, hov⟩
    refine ⟨T ∘ toVisit o, htime T hT, fun i hi hiS hio => ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v, arrival o v = i := ⟨_, arrival_toVisit o hi⟩
    obtain ⟨x, b⟩ := v
    simp only [isOver_arrival, decide_eq_true_eq] at hio
    subst hio
    rw [partner_arrival]
    simpa [toVisit_arrival] using hov x (by simpa [arrival_fst] using hiS)

/-- The smoothing sum of the state of a code is the state sum of its Conway polynomial. -/
theorem smoothingSum_eq_stateSum {R : Type*} [CommRing R] (z : R) (v₀ : D.Crossing × Bool) :
    smoothingSum v₀ z (succPerm o) ∅ (upperNorth o) =
      conway.stateSum z ⟨D, o⟩ (D.edge (arrival o v₀)) := by
  classical
  rw [smoothingSum, conway.stateSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine if_congr ?_ ?_ rfl
  · rw [isAscending_iff_asc o S (by rw [o.out_edge, out_arrival]; rfl), D.edge_edge,
      asc_arrival_iff]
    simp
  · rw [Finset.sdiff_empty]
    congr 2
    exact Finset.prod_congr rfl fun x _ => (sign_eq_crossingSign o x).symm

/-- **The cut determinant of a planar code.**  At `t = T ^ 2` it is a power of `T` times the
symmetrised Alexander polynomial, whichever edge is cut. -/
theorem exists_det_cutMatrix_eq_symmetrizedAlexander (h : D.IsPlanar) (hl : D.loops = 0)
    (v₀ : D.Crossing × Bool) :
    ∃ k : ℤ, (cutMatrix (tUnit ^ 2) v₀ (succPerm o) ∅ (upperNorth o)).det =
      LaurentPolynomial.T k * symmetrizedAlexander D o := by
  classical
  have hflat := isFlat_succPerm o h
  obtain ⟨k, hk⟩ : ∃ k, ∀ S T, IsTour (succPerm o) S v₀ T → climbingWrithe S T = k := by
    by_cases hex : ∃ S T, IsTour (succPerm o) S v₀ T
    · obtain ⟨S, T, hT⟩ := hex
      exact ⟨_, fun S' T' hT' => climbingWrithe_eq hflat hT' hT⟩
    · exact ⟨0, fun S T hT => absurd ⟨S, T, hT⟩ hex⟩
  have hn : 0 < D.numCrossings := lt_of_le_of_lt (Nat.zero_le _) v₀.1.isLt
  have hb : o.out (D.edge (arrival o v₀)) = true := by rw [o.out_edge, out_arrival]; rfl
  have hsym : symmetrizedAlexander D o =
      conway.stateSum ((tUnit : ℤ[T;T⁻¹]) - ↑tUnit⁻¹) ⟨D, o⟩ (D.edge (arrival o v₀)) := by
    rw [conway.stateSum_eq_stateSum _ ⟨D, o⟩ h hl _ _ hb (conway.out_start D o hn),
      ← conway.eval₂_conway _ D o hn hl]
    rfl
  have hmain := writhe_mul_det_cutMatrix tUnit hk ∅ (upperNorth o)
  rw [normalisedDet, smoothingSum_eq_stateSum, ← hsym, tUnit_zpow, tUnit_zpow] at hmain
  refine ⟨k - writheOff ∅ (upperNorth o), ?_⟩
  rw [LaurentPolynomial.T_sub, mul_comm (LaurentPolynomial.T k), mul_assoc, ← hmain, ← mul_assoc,
    ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]

end Knot.CrowellMurasugi
