/-
The coefficients of the Alexander polynomial of a link with a connected alternating diagram.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.Conway
import Canon.Lemmas.Knot.CrowellMurasugi.CrowellCode
import Canon.Lemmas.Knot.CrowellMurasugi.DegreeBound
import Canon.Lemmas.Knot.CrowellMurasugi.SeifertConway

/-!
# The coefficients of the Alexander polynomial of an alternating link

For every Seifert matrix `V` of a link with a connected alternating diagram of `c` crossings and
`s` Seifert circles the coefficients of `det (V - t Vᵀ)` alternate in sign on an interval of
length `c - s + 1` and vanish outside it
(`Knot.CrowellMurasugi.exists_coeff_seifertAlexander`): by the bridge between Seifert matrices and
the Conway polynomial, the Conway polynomial of the code as its cut determinant, and Crowell's
reduction of that determinant.
-/

open scoped LaurentPolynomial Manifold
open LaurentPolynomial Diagram

namespace Knot.CrowellMurasugi

/-- Doubling all exponents, read on coefficients. -/
theorem coeff_double (f : ℤ[T;T⁻¹]) (m : ℤ) :
    (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) f).coeff (2 * m) = f.coeff m :=
  Finsupp.mapDomain_apply (fun a b h => by omega) f.coeff m

/-- A doubled polynomial has no odd exponent. -/
theorem coeff_double_eq_zero (f : ℤ[T;T⁻¹]) {n : ℤ} (hn : Odd n) :
    (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) f).coeff n = 0 :=
  Finsupp.mapDomain_of_notMem_range f.coeff n fun ⟨m, hm⟩ => by
    obtain ⟨q, rfl⟩ := hn
    simp only at hm
    omega

/-- A nonzero doubled polynomial times a power of the variable that is doubled again is moved by
an even amount. -/
theorem exists_shift_of_double_eq {f g : ℤ[T;T⁻¹]} {j a : ℤ} (ha : g.coeff a ≠ 0)
    (h : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) f =
      T j * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) g) :
    ∃ q : ℤ, ∀ m, f.coeff m = g.coeff (m - q) := by
  have hmul : ∀ n, (T j * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) g).coeff n =
      (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) g).coeff (n - j) := fun n => by
    have := coeff_C_mul_T_mul 1 j (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) g) n
    simpa using this
  rcases Int.even_or_odd j with ⟨q, rfl⟩ | hodd
  · refine ⟨q, fun m => ?_⟩
    rw [← coeff_double f, h, hmul, show 2 * m - (q + q) = 2 * (m - q) by ring, coeff_double]
  · exfalso
    apply ha
    rw [← coeff_double g, show 2 * a = (2 * a + j) - j by ring, ← hmul, ← h]
    exact coeff_double_eq_zero f ((even_two_mul a).add_odd hodd)

/-- **The Alexander polynomial of a link with a connected alternating diagram.** -/
theorem exists_coeff_seifertAlexander {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (hV : IsSeifertMatrix L V) {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o L)
    (halt : D.IsAlternating) (hconn : D.IsConnected) :
    ∃ (a : ℤ) (d : ℕ),
      d + Fintype.card (D.Circle (D.seifertResolution o)) = D.numCrossings + 1 ∧
      V.seifertAlexander.coeff a ≠ 0 ∧ V.seifertAlexander.coeff (a + d) ≠ 0 ∧
      (∀ k : ℤ, k < a ∨ a + d < k → V.seifertAlexander.coeff k = 0) ∧
      ∀ i : ℕ, i < d →
        V.seifertAlexander.coeff (a + i) * V.seifertAlexander.coeff (a + i + 1) < 0 := by
  have hdom := hV.mapDomain_seifertAlexander hn hD
  -- it suffices to have the same for some polynomial that differs by an even shift
  suffices key : ∃ (P : ℤ[T;T⁻¹]) (j : ℤ) (a : ℤ) (d : ℕ),
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) V.seifertAlexander =
        T j * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) P ∧
      d + Fintype.card (D.Circle (D.seifertResolution o)) = D.numCrossings + 1 ∧
      P.coeff a ≠ 0 ∧ P.coeff (a + d) ≠ 0 ∧ (∀ k : ℤ, k < a ∨ a + d < k → P.coeff k = 0) ∧
      ∀ i : ℕ, i < d → P.coeff (a + i) * P.coeff (a + i + 1) < 0 by
    obtain ⟨P, j, a, d, heq, hd, h1, h2, h3, h4⟩ := key
    obtain ⟨q, hq⟩ := exists_shift_of_double_eq h1 heq
    refine ⟨a + q, d, hd, ?_, ?_, fun k hk => ?_, fun i hi => ?_⟩ <;> simp only [hq]
    · rwa [add_sub_cancel_right]
    · rwa [show a + q + d - q = a + d by ring]
    · exact h3 _ (by omega)
    · rw [show a + q + i - q = a + i by ring, show a + q + i + 1 - q = a + i + 1 by ring]
      exact h4 i hi
  rcases Nat.eq_zero_or_pos D.numCrossings with hc | hc
  · -- the round circle
    have hloops : D.loops = 1 := by
      rcases hconn with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · obtain ⟨x⟩ := h.nonempty
        exact absurd x.isLt (by omega)
    have hsym : LinkPoly.symmetrizedAlexander D o = 1 := by
      rw [LinkPoly.symmetrizedAlexander, LinkPoly.conway.conway_of_numCrossings_eq_zero D o hc,
        if_pos hloops.le, map_one]
    have hcirc : Fintype.card (D.Circle (D.seifertResolution o)) = 1 := by
      have : IsEmpty D.Dart := ⟨fun x => absurd x.1.isLt (by omega)⟩
      rw [Fintype.card_congr (D.circleEquivQuotient _), Fintype.card_sum, Fintype.card_fin, hloops,
        Fintype.card_eq_zero, zero_add]
    have hone : ∀ k, (1 : ℤ[T;T⁻¹]).coeff k = if 0 = k then 1 else 0 := fun k => by
      rw [← T_zero]
      exact Finsupp.single_apply
    refine ⟨1, r, 0, 0, ?_, by omega, ?_, ?_, fun k hk => ?_, fun i hi => absurd hi (by omega)⟩
    · rw [hdom, hsym, ← mapDomainRingHom_mulLeft_two_apply, map_one]
    · rw [hone, if_pos rfl]
      exact one_ne_zero
    · rw [hone, if_pos (by simp)]
      exact one_ne_zero
    · rw [hone, if_neg (by omega)]
  · have hloops : D.loops = 0 := by
      rcases hconn with ⟨h, -⟩ | ⟨h, -⟩
      · omega
      · exact h
    set y₀ : D.Crossing := ⟨0, hc⟩
    obtain ⟨k, hk⟩ := exists_det_cutMatrix_eq_symmetrizedAlexander o D.isPlanar hloops
      (y₀, !upperNorth o y₀)
    obtain ⟨a, d, hd, h1, h2, h3, h4⟩ :=
      exists_coeff_det_cutMatrix_code o halt D.isPlanar hconn hc (t := tUnit) rfl y₀
    refine ⟨_, (r : ℤ) - k, a, d, ?_, hd, h1, h2, h3, h4⟩
    -- doubling the exponents turns the cut matrix at `T` into that at `T ^ 2`
    set φ := AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
    have hmap : Units.map (φ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) tUnit = tUnit ^ 2 := by
      refine Units.ext ?_
      show φ (T 1) = ((tUnit ^ 2 : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])
      rw [← zpow_natCast, tUnit_zpow]
      exact AddMonoidAlgebra.mapDomain_single
    rw [← mapDomainRingHom_mulLeft_two_apply
      (cutMatrix tUnit (y₀, !upperNorth o y₀) (succPerm o) ∅ (upperNorth o)).det,
      RingHom.map_det, RingHom.mapMatrix_apply, map_cutMatrix, hmap, hk, hdom, ← mul_assoc,
      ← T_add, sub_add_cancel]

end Knot.CrowellMurasugi
