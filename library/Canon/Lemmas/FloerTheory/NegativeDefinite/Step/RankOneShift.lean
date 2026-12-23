/-
The square and the shift of a class when one periodic domain spans modulo null ones.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing

/-!
# The shift of a two-handle of rank one

In a triple of one two-handle the domains of the bands have square zero and value zero on the
classes of triangles at the top point.  When every triply periodic domain has a multiple that
differs from a multiple of one domain `P` of square `q < 0` by such a null domain, a class of value
`l` on `P` has square `l² / q` and, the signature being `-1`, shift `(l² / q + 1) / 4` (Ozsváth
and Szabó, Section 9 of *Holomorphic disks and three-manifold invariants: properties and
applications*).

## Main results

* `FloerTheory.NegativeDefinite.hasTriangleChernSquare_of_null`: the square.
* `FloerTheory.NegativeDefinite.hasTriangleShift_of_null`: the shift.
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
  {P : S → ℤ} {qP l : ℤ}

/-- **The square of a class of a triple of rank one**: with every domain a rational multiple of
`P` modulo domains of value zero on the class and of intersection zero with `P`, it is `l² / q`. -/
theorem hasTriangleChernSquare_of_null (hQ : HasQuadraticIndex a b c z x y v)
    (hS : HasFreeSides a b c) (hP : HasIntersectionPairing a b c z P P qP) (hqP : qP < 0)
    (hl : HasTriangleChernPairing z ψ P l)
    (hnull : ∀ T, IsTriplyPeriodicDomain a b c z T → ∃ m k : ℤ, m ≠ 0 ∧
      HasTriangleChernPairing z ψ (m • T - k • P) 0 ∧
      HasIntersectionPairing a b c z P (m • T - k • P) 0) :
    HasTriangleChernSquare z ψ ((l : ℚ) ^ 2 / qP) := by
  obtain ⟨pa, pb, pc, -, -, -, hp, -⟩ := id hP
  obtain ⟨L, hadd, -, hL⟩ := hQ.exists_pairing ψ
  have hPp : IsTriplyPeriodicDomain a b c z P := ⟨_, _, _, hp⟩
  let V : AddSubgroup (S → ℤ) :=
    { carrier := {T | IsTriplyPeriodicDomain a b c z T}
      add_mem' := fun h h' => h.add h'
      zero_mem' := by simpa using hPp.combination 0 0 hPp
      neg_mem' := fun h => h.neg }
  let Lh : V →+ ℤ := AddMonoidHom.mk' (fun T => L T) fun T T' => hadd _ _ T.2 T'.2
  have hlP : l = Lh ⟨P, hPp⟩ := (hL P hPp l).1 hl
  have hR : HasPeriodicBoundary a b c z ((-l) • P) ((-l) • pa) ((-l) • pb) ((-l) • pc) := by
    simpa using hp.combination (-l) 0 hp
  have hQQ : HasIntersectionPairing a b c z ((-l) • P) ((-l) • P) (l * l * qP) := by
    refine ⟨_, _, _, _, _, _, hR, hR, ?_⟩
    rw [hP.eq_sum hS hp hp (fun _ _ => rfl) fun _ _ => rfl]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨_, -qP, l * l * qP, by omega, hQQ, fun T hT => ⟨L T, (hL T hT _).2 rfl, ?_⟩, ?_⟩
  · obtain ⟨m, k, hm, hl0, hq0⟩ := hnull T hT
    obtain ⟨ta, tb, tc, ht⟩ := id hT
    have hD : HasPeriodicBoundary a b c z (m • T - k • P) (m • ta + (-k) • pa)
        (m • tb + (-k) • pb) (m • tc + (-k) • pc) := by
      simpa [sub_eq_add_neg, neg_smul] using ht.combination m (-k) hp
    -- both the value and the intersection with `P` see the multiple of `P` alone
    have e₁ : m * L T - k * l = 0 := by
      have hmem : IsTriplyPeriodicDomain a b c z (m • T - k • P) := ⟨_, _, _, hD⟩
      have h := (hL _ hmem 0).1 hl0
      have h' : Lh (m • ⟨T, hT⟩ - k • ⟨P, hPp⟩) = m * L T - k * l := by
        rw [map_sub, map_zsmul, map_zsmul, ← hlP]
        rfl
      rw [← h']
      exact h.symm
    have e₂ : m * (∑ i, ∑ j, pb i * tc j * algebraicIntersection (b i) (c j)) - k * qP = 0 := by
      have h := hq0.eq_sum hS hp hD (fun _ _ => rfl) fun _ _ => rfl
      rw [h, hP.eq_sum hS hp hp (fun _ _ => rfl) fun _ _ => rfl]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨_, _, _, _, _, _, hR, ht, mul_left_cancel₀ hm ?_⟩
    have e₃ : ∑ i, ∑ j, ((-l) • pb) i * tc j * algebraicIntersection (b i) (c j) =
        -l * ∑ i, ∑ j, pb i * tc j * algebraicIntersection (b i) (c j) := by
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [e₃]
    linear_combination (-qP) * e₁ + l * e₂
  · push_cast
    field_simp

/-- **The shift of a class of a triple of rank one and signature `-1`** is `(l² / q + 1) / 4`. -/
theorem hasTriangleShift_of_null (hT : IsTwoHandleTriple a b c z 1)
    (hQ : HasQuadraticIndex a b c z x y v) (hS : HasFreeSides a b c)
    (hσ : IsTripleSignature a b c z (-1)) (hP : HasIntersectionPairing a b c z P P qP)
    (hqP : qP < 0) (hl : HasTriangleChernPairing z ψ P l)
    (hnull : ∀ T, IsTriplyPeriodicDomain a b c z T → ∃ m k : ℤ, m ≠ 0 ∧
      HasTriangleChernPairing z ψ (m • T - k • P) 0 ∧
      HasIntersectionPairing a b c z P (m • T - k • P) 0) :
    HasTriangleShift z 1 ψ (((l : ℚ) ^ 2 / qP + 1) / 4) :=
  ⟨hT, _, -1, hasTriangleChernSquare_of_null hQ hS hP hqP hl hnull, hσ, by push_cast; ring⟩

end FloerTheory.NegativeDefinite

end
