/-
An alternating diagram with monic Alexander polynomial has a tree of Seifert circles.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Lemmas.Combinatorics.CircleTree
import Canon.Lemmas.Knot.CrowellMurasugi.Coefficients

/-!
# The circle tree of an alternating diagram with monic Alexander polynomial

The extreme coefficients of the cut determinants of a connected flat alternating state count, up
to sign, the extreme in-trees at the crossing cut.  When they are units, the Seifert circles,
parallel crossings merged, form a tree
(`Knot.CrowellMurasugi.isTree_of_isUnit_coeff_cutMatrix`).  For a connected alternating diagram
of a link this holds as soon as `det (V - t Vᵀ)` is monic for a Seifert matrix `V`, since that
polynomial is symmetric up to sign and agrees with every cut determinant up to a power of `t`
(`Knot.CrowellMurasugi.isTree_circleAdj_of_isMonic`).
-/

open scoped LaurentPolynomial Manifold
open LaurentPolynomial Diagram Diagram.PD LinkPoly.Descent

namespace Knot.CrowellMurasugi

/-- Units at both ends pass to a polynomial that differs by a unit factor and a shift. -/
theorem isUnit_coeff_extreme_of_shift {f g : ℤ[T;T⁻¹]} {s q : ℤ} (hs : IsUnit s)
    (h : ∀ m, f.coeff m = s * g.coeff (m - q))
    (hf : ∀ k, f.coeff k ≠ 0 → (∀ j < k, f.coeff j = 0) ∨ (∀ j, k < j → f.coeff j = 0) →
      IsUnit (f.coeff k))
    (k : ℤ) (hk : g.coeff k ≠ 0)
    (hext : (∀ j < k, g.coeff j = 0) ∨ ∀ j, k < j → g.coeff j = 0) : IsUnit (g.coeff k) := by
  have h1 := hf (k + q) (by rw [h, add_sub_cancel_right]; exact mul_ne_zero hs.ne_zero hk)
    (hext.imp (fun he j hj => by rw [h, he _ (by omega), mul_zero])
      fun he j hj => by rw [h, he _ (by omega), mul_zero])
  rw [h, add_sub_cancel_right] at h1
  exact isUnit_of_mul_isUnit_right h1

/-- **Units at both ends give a tree of circles.** -/
theorem isTree_of_isUnit_coeff_cutMatrix {X : Type*} [DecidableEq X] [Fintype X] [Nonempty X]
    {σ : Equiv.Perm (X × Bool)} {o : X → Bool} (halt : IsAlternatingState σ o) (hflat : IsFlat σ)
    (hconn : ∀ v w, Relation.EqvGen (fun a b => b = σ a ∨ b.1 = a.1) v w)
    {t : (LaurentPolynomial ℤ)ˣ} (ht : (t : LaurentPolynomial ℤ) = T 1)
    (hunit : ∀ (y₀ : X) (k : ℤ),
      let P : LaurentPolynomial ℤ := (cutMatrix t (y₀, !o y₀) σ ∅ o).det
      P.coeff k ≠ 0 → (∀ j < k, P.coeff j = 0) ∨ (∀ j, k < j → P.coeff j = 0) →
        IsUnit (P.coeff k)) :
    (SimpleGraph.fromRel (OutTree.CircleAdj (cycleEnd σ))).IsTree := by
  classical
  refine OutTree.isTree_of_isUnit_coeff (isCircleSystem halt hflat hconn) fun r k => ?_
  obtain ⟨s, q, hs, hdet⟩ := exists_det_cutMatrix halt ht r
  exact isUnit_coeff_extreme_of_shift (Int.isUnit_iff.2 hs)
    (fun m => by rw [hdet, coeff_C_mul_T_mul]) (hunit r) k

/-- A monic `det (V - t Vᵀ)` has units at both ends. -/
theorem isUnit_coeff_seifertAlexander_extreme {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hmon : IsMonic V.seifertAlexander) (k : ℤ)
    (hk : V.seifertAlexander.coeff k ≠ 0)
    (hext : (∀ j < k, V.seifertAlexander.coeff j = 0) ∨
      ∀ j, k < j → V.seifertAlexander.coeff j = 0) :
    IsUnit (V.seifertAlexander.coeff k) := by
  obtain ⟨N, hN, hu⟩ := hmon
  have htop : ∀ j, V.seifertAlexander.coeff j ≠ 0 → j ≤ N := fun j hj =>
    WithBot.coe_le_coe.1 (hN ▸ Finset.le_max (Finsupp.mem_support_iff.2 hj))
  rcases hext with h | h
  · have h1 := coeff_seifertAlexander_reflect V k
    have hs : ((-1 : ℤ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by decide)
    have hkN : (Fintype.card ι : ℤ) - k = N := by
      refine le_antisymm (htop _ (h1 ▸ mul_ne_zero hs hk)) (not_lt.1 fun hlt => hu.ne_zero ?_)
      have h2 := coeff_seifertAlexander_reflect V ((Fintype.card ι : ℤ) - N)
      rw [sub_sub_cancel, h ((Fintype.card ι : ℤ) - N) (by omega), mul_zero] at h2
      exact h2
    rw [hkN] at h1
    exact isUnit_of_mul_isUnit_right (h1 ▸ hu)
  · have hkN : k = N :=
      le_antisymm (htop k hk) (not_lt.1 fun hlt => hu.ne_zero (h N hlt))
    exact hkN ▸ hu

/-- **A monic Alexander polynomial gives a tree of Seifert circles.**  For a connected
alternating diagram with a crossing of a link with a Seifert matrix whose `det (V - t Vᵀ)` is
monic, the Seifert circles with parallel crossings merged form a tree. -/
theorem isTree_circleAdj_of_isMonic {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (hV : IsSeifertMatrix L V) (hmon : IsMonic V.seifertAlexander) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o L) (halt : D.IsAlternating) (hconn : D.IsConnected)
    (hc : 0 < D.numCrossings) :
    (SimpleGraph.fromRel (OutTree.CircleAdj (cycleEnd (succPerm o)))).IsTree := by
  have hloops : D.loops = 0 := by
    rcases hconn with ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · exact h
  have : Nonempty D.Crossing := ⟨⟨0, hc⟩⟩
  refine isTree_of_isUnit_coeff_cutMatrix (upper_succPerm_iff o halt)
    (isFlat_succPerm o D.isPlanar) (eqvGen_succPerm o hconn hc) (t := tUnit) rfl fun y₀ => ?_
  obtain ⟨k, hk⟩ := exists_det_cutMatrix_eq_symmetrizedAlexander o D.isPlanar hloops
    (y₀, !upperNorth o y₀)
  obtain ⟨a, _, -, ha, -⟩ :=
    exists_coeff_det_cutMatrix_code o halt D.isPlanar hconn hc (t := tUnit) rfl y₀
  -- doubling the exponents turns the cut matrix at `T` into that at `T ^ 2`
  set φ := AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
  have hmap : Units.map (φ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) tUnit = tUnit ^ 2 := by
    refine Units.ext ?_
    show φ (T 1) = ((tUnit ^ 2 : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])
    rw [← zpow_natCast, tUnit_zpow]
    exact AddMonoidAlgebra.mapDomain_single
  have heq : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) V.seifertAlexander =
      T ((r : ℤ) - k) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
        (cutMatrix tUnit (y₀, !upperNorth o y₀) (succPerm o) ∅ (upperNorth o)).det := by
    rw [← mapDomainRingHom_mulLeft_two_apply
      (cutMatrix tUnit (y₀, !upperNorth o y₀) (succPerm o) ∅ (upperNorth o)).det,
      RingHom.map_det, RingHom.mapMatrix_apply, map_cutMatrix, hmap, hk,
      hV.mapDomain_seifertAlexander hn hD, ← mul_assoc, ← T_add, sub_add_cancel]
  obtain ⟨q, hq⟩ := exists_shift_of_double_eq ha heq
  exact isUnit_coeff_extreme_of_shift (s := 1) isUnit_one (fun m => by rw [one_mul, hq])
    (isUnit_coeff_seifertAlexander_extreme hmon)

end Knot.CrowellMurasugi
