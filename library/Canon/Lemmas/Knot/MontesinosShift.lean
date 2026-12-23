import Canon.Knot.MontesinosLink
import Canon.Lemmas.Diagram.ClosedRowCycle
import Canon.Lemmas.Diagram.PresentsIso
import Mathlib.Data.Rat.Lemmas

/-!
# Cyclic order and integral parts of Montesinos links

The fractions of a Montesinos link without band may be rotated, and an integer passes from the
last fraction to the band when the signs agree: `M(e; …, r + 1) = M(e + 1; …, r)` for `e ≥ 0` and
`r ≥ 0`.

## Main results

* `Diagram.montesinosOfRat_zero_iso`, `Knot.isMontesinosLink_zero_of_isRotated`
* `Diagram.montesinosOfRat_add_one`, `Knot.isMontesinosLink_shift`
-/

open scoped Manifold

namespace Diagram

/-- The continued fraction of `x + 1` for `x ≥ 0`: the first entry grows by one. -/
theorem exists_continuedFraction_add_one {x : ℚ} (hx : 0 ≤ x) :
    ∃ (a : ℤ) (t : List ℤ), 0 ≤ a ∧ continuedFraction x = a :: t ∧
      continuedFraction (x + 1) = (a + 1) :: t := by
  have hq : x.den ≠ 0 := x.den_nz
  have hden : (x + 1).den = x.den := by simp
  have hnum : (x + 1).num = x.num + x.den := by
    have h1 := Rat.mul_den_eq_num (x + 1)
    rw [hden, add_mul, Rat.mul_den_eq_num, one_mul] at h1
    exact_mod_cast h1.symm
  have h0 : 0 ≤ x.num := Rat.num_nonneg.2 hx
  have habs : (x + 1).num.natAbs = x.num.natAbs + x.den := by rw [hnum]; omega
  refine ⟨((x.num.natAbs / x.den : ℕ) : ℤ),
    (partialQuotients x.den x.den (x.num.natAbs % x.den)).map fun a : ℕ => (a : ℤ),
    Int.natCast_nonneg _, ?_, ?_⟩
  · simp only [continuedFraction, partialQuotients, hx, hq, if_true, if_false, List.map_cons]
  · simp only [continuedFraction, hden, habs, partialQuotients, hq, add_nonneg hx zero_le_one,
      if_true, if_false, List.map_cons, Nat.add_div_right _ (Nat.pos_of_ne_zero hq),
      Nat.add_mod_right]
    push_cast
    rfl

/-- Without band the fractions may be rotated. -/
theorem montesinosOfRat_zero_iso {r r' : List ℚ} (h : r.IsRotated r') :
    (montesinosOfRat 0 r).Iso (montesinosOfRat 0 r') := by
  rw [montesinosOfRat, montesinosOfRat, closedRow_append_zero, closedRow_append_zero]
  exact closedRow_iso_of_isRotated (h.map _)

/-- An integer passes from the last fraction to the band when the signs agree. -/
theorem montesinosOfRat_add_one {e : ℤ} (he : 0 ≤ e) (r : List ℚ) {x : ℚ} (hx : 0 ≤ x) :
    montesinosOfRat e (r ++ [x + 1]) = montesinosOfRat (e + 1) (r ++ [x]) := by
  obtain ⟨a, t, ha, h1, h2⟩ := exists_continuedFraction_add_one hx
  simp only [montesinosOfRat, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append, h1, h2]
  exact closedRow_band_slide _ ha he t

/-- A relabelled code is a diagram of the same link of the sphere, for some directions. -/
theorem PD.IsDiagramOfSphere.exists_of_iso {k : ℕ} {P P' : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hi : P.Iso P') :
    ∃ o' : P'.Orientation, P'.IsDiagramOfSphere o' K := by
  obtain ⟨L, hK, D, hp, hD⟩ := h
  obtain ⟨o', hp'⟩ := hp.of_iso hi
  exact ⟨o', L, hK, D, hp', hD⟩

end Diagram

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- `M(0; r₁, …, rₖ)` is unchanged by a cyclic permutation of the fractions. -/
theorem isMontesinosLink_zero_of_isRotated {r r' : List ℚ} (h : r.IsRotated r') :
    IsMontesinosLink 0 r L ↔ IsMontesinosLink 0 r' L := by
  suffices H : ∀ {r r' : List ℚ}, r.IsRotated r' → IsMontesinosLink 0 r L →
      IsMontesinosLink 0 r' L from ⟨H h, H h.symm⟩
  rintro r r' h ⟨h0, hden, o, ho⟩
  exact ⟨fun hr => h0 (List.isRotated_nil_iff.1 (hr ▸ h)), fun x hx => hden x (h.mem_iff.2 hx),
    ho.exists_of_iso (Diagram.montesinosOfRat_zero_iso h)⟩

/-- `M(e; …, x + 1) = M(e + 1; …, x)` for `e ≥ 0` and `x ≥ 0`. -/
theorem isMontesinosLink_shift {e : ℤ} (he : 0 ≤ e) (r : List ℚ) {x : ℚ} (hx : 0 ≤ x) :
    IsMontesinosLink e (r ++ [x + 1]) L ↔ IsMontesinosLink (e + 1) (r ++ [x]) L := by
  have hden : (x + 1).den = x.den := by simp
  simp only [IsMontesinosLink, ne_eq, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
    not_false_eq_true, true_and, List.forall_mem_append, List.forall_mem_singleton, hden]
  rw [Diagram.montesinosOfRat_add_one he r hx]

end Knot
