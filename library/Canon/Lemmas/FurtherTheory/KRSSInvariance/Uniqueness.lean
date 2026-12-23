import Canon.Lemmas.FurtherTheory.KRSSInvariance.Conjugation
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.FoamCategories.KRSS.Superpolynomial

/-!
# The superpolynomials are invariants of the knot

Braids with the same knot as closure have the same value in every colour, so a knot has exactly
one family of Poincaré polynomials of reduced coloured homology, given by each of its braids.

## Main results

* `FurtherTheory.colouredValue_eq_of_isClosure`.
* `FurtherTheory.existsUnique_isReducedSymmetricSuperpolynomial`.
* `FurtherTheory.isReducedSymmetricSuperpolynomial_iff_of_isClosure`.
-/

noncomputable section

namespace FurtherTheory

open Soergel KnotsQuivers Braid Braid.BraidGroup FoamCat
open scoped Manifold

variable {K : (l : ℕ) → BimoduleComplex ℚ l} {r : ℕ}

/-- Words related for the colour `r`: both or neither close to knots, and then the values agree. -/
def ValueRel (K : (l : ℕ) → BimoduleComplex ℚ l) (r : ℕ)
    (x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → Fin 1)) : Prop :=
  (IsCyclicBraid (mk x.1 (FreeGroup.mk x.2.1)) ↔ IsCyclicBraid (mk y.1 (FreeGroup.mk y.2.1))) ∧
    (IsCyclicBraid (mk x.1 (FreeGroup.mk x.2.1)) →
      braidValue K r (mk x.1 (FreeGroup.mk x.2.1)) = braidValue K r (mk y.1 (FreeGroup.mk y.2.1)))

/-- `ValueRel` is an equivalence relation. -/
theorem valueRel_equivalence (K : (l : ℕ) → BimoduleComplex ℚ l) (r : ℕ) :
    Equivalence (ValueRel K r) :=
  ⟨fun _ => ⟨Iff.rfl, fun _ => rfl⟩, fun h => ⟨h.1.symm, fun hy => (h.2 (h.1.mpr hy)).symm⟩,
    fun h h' => ⟨h.1.trans h'.1, fun hx => (h.2 hx).trans (h'.2 (h.1.mp hx))⟩⟩

/-- **Braids with the same knot as closure have the same value in every colour.** -/
theorem colouredValue_eq_of_isClosure (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r) {n n' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosure (mk n (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (mk n' (FreeGroup.mk w')) L) :
    colouredValue K r w = colouredValue K r w' := by
  have hc := (isCyclicBraid_mk_iff w).mpr hL.sameCycle_strandPerm
  obtain ⟨u, C, hu, ⟨f, hC⟩, hCL⟩ := hL
  obtain ⟨u', C', hu', ⟨f', hC'⟩, hC'L⟩ := hL'
  rw [← colouredValue_eq_of_mk_eq K r hu, ← colouredValue_eq_of_mk_eq K r hu',
    ← braidValue_mk, ← braidValue_mk]
  rw [← hu] at hc
  refine (Braid.rel_of_lMarkovEquiv (ValueRel K r) (valueRel_equivalence K r)
    (fun n v v' _ _ h => ?_) (fun n v v' _ _ _ _ => ?_) (fun n hn v e _ _ _ _ _ => ?_)
    u u' (fun _ => 0) (fun _ => 0) (fun _ => rfl)
    (Braid.lMarkovEquiv_of_isotopic_closedBraids hC hC' (hCL.trans hC'L.symm) (fun _ => rfl)
      (fun _ => Subsingleton.elim _ _) (fun _ => rfl) fun _ => Subsingleton.elim _ _)).2 hc
  · simp only [ValueRel, h, iff_self, true_and, implies_true]
  · simp only [ValueRel, ← FreeGroup.mul_mk, map_mul]
    set A := mk n (FreeGroup.mk v)
    set B := mk n (FreeGroup.mk v')
    have hab : B * A = A⁻¹ * (A * B) * A := by group
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · rw [hab]
      simpa using h.conj A⁻¹
    · have := h.conj A
      rwa [show A * (B * A) * A⁻¹ = A * B by group] at this
    · rw [hab, ← braidValue_conj hK hr h A⁻¹, inv_inv]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set S : BraidGroup (m + 2) := if e then σNat (m + 2) m else (σNat (m + 2) m)⁻¹
    have hword : mk (m + 1 + 1) (FreeGroup.mk (((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), e) ::
        v.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2))) =
        S * inclSucc (m + 1) (mk (m + 1) (FreeGroup.mk v)) := by
      rw [inclSucc_mk_mk, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
      congr 1
      simp only [S, σNat_of_lt (show m < m + 2 - 1 by omega)]
      cases e <;> rfl
    simp only [ValueRel, hword]
    set β := mk (m + 1) (FreeGroup.mk v)
    have hiff : IsCyclicBraid (S * inclSucc (m + 1) β) ↔ IsCyclicBraid β := by
      obtain ⟨h₁, h₂, h₃⟩ := toPerm_inclSucc_mul_adjSwap β (Fin.last m) rfl
      have hs : toPerm (m + 2) S = adjSwap (m + 2) ⟨m, by omega⟩ := by
        simp only [S, σNat_of_lt (show m < m + 2 - 1 by omega)]
        cases e
        · exact toPerm_σ_inv _
        · exact toPerm_σ _
      have hc :
          IsCyclicBraid (S * inclSucc (m + 1) β) ↔ IsCyclicBraid (inclSucc (m + 1) β * S) := by
        constructor
        · intro h
          have := h.conj (inclSucc (m + 1) β)
          rwa [show inclSucc (m + 1) β * (S * inclSucc (m + 1) β) * (inclSucc (m + 1) β)⁻¹ =
            inclSucc (m + 1) β * S by group] at this
        · intro h
          have := h.conj S
          rwa [show S * (inclSucc (m + 1) β * S) * S⁻¹ = S * inclSucc (m + 1) β by group] at this
      rw [hc, IsCyclicBraid, map_mul, hs]
      exact Equiv.Perm.forall_sameCycle_iff_of_insert_last h₁ h₂ h₃
    refine ⟨hiff, fun h => ?_⟩
    have := braidValue_stabilisation hK hr 1 β (by rw [one_mul]; exact hiff.mp h) e
    rwa [map_one, one_mul, one_mul] at this

/-- A braid closing to a knot gives its superpolynomials, and every one of its superpolynomials
is given by that braid, at any family of symmetrizers. -/
theorem isReducedSymmetricSuperpolynomial_iff_of_isClosure (hK : IsSymmetrizerFamily K)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : Braid.IsClosure (mk n (FreeGroup.mk w)) L)
    (P : ℕ → AQTField) :
    IsReducedSymmetricSuperpolynomial L P ↔
      P 0 = 1 ∧ ∀ r, 1 ≤ r → P r = colouredValue K r w := by
  refine ⟨?_, fun h => isReducedSymmetricSuperpolynomial_of_isClosure hK w hw h.1 h.2⟩
  rintro ⟨h0, -, n', w', hw', h⟩
  exact ⟨h0, fun r hr => ((h r hr K hK).2.2).trans
    (colouredValue_eq_of_isClosure hK hr hw' hw)⟩

/-- **Every knot has exactly one family of Poincaré polynomials of reduced homology coloured by
the symmetric powers.** -/
theorem existsUnique_isReducedSymmetricSuperpolynomial
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! P, IsReducedSymmetricSuperpolynomial L P := by
  obtain ⟨P, hP⟩ := exists_isReducedSymmetricSuperpolynomial L
  refine ⟨P, hP, fun Q hQ => ?_⟩
  obtain ⟨K, hK, -⟩ := exists_isSymmetrizerFamily ℚ
  obtain ⟨n, w, hw, -⟩ := hP.2.2
  have h₁ := (isReducedSymmetricSuperpolynomial_iff_of_isClosure hK hw P).mp hP
  have h₂ := (isReducedSymmetricSuperpolynomial_iff_of_isClosure hK hw Q).mp hQ
  funext r
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [h₁.1, h₂.1]
  · rw [h₁.2 r hr, h₂.2 r hr]

end FurtherTheory
