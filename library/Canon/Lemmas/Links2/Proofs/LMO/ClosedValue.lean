/-
The value of the closed diagrams after the symmetrisation, and the official map `ι_n`.
-/
import Canon.Aarhus.Proofs.ClosedValue
import Canon.Lemmas.Links2.Proofs.LMO.JacobiIota

/-!
# The map `ι_n` after the symmetrisation

The proofs use the map `Jacobi.closedValue` on Jacobi diagrams with coloured legs.  It places the
legs of each colour on an interval in all orders, closes the intervals by the map of Le, Murakami
and Ohtsuki, and drops the trivalent graphs of degree greater than `n`.  Since the symmetrisation is
bijective, the values of the official `LMO.iota` on the chord diagrams determine this map.

## Main results

* `Published2.Links.LMO.eq_closedValue_iff`
-/

open Jacobi Aarhus

namespace Published2.Links.LMO

variable {K : Type} [Field K] [CharZero K] {k : ℕ}

/-- **The map of the proofs is the official map `ι_n` after the symmetrisation.**  A linear map `F`
from the diagrams with legs of `k` colours to the trivalent graphs of degree at most `n` is
`Jacobi.closedValue` exactly when the following holds for each diagram `D` on `k` intervals without
trivalent vertices.  If `D` is the symmetrisation of `x`, then `F x` is the class of the value of
the official `LMO.iota` on the chord diagram of `D` on `k` circles.  Here `c` names the ends of the
chords of `D`, and the chord diagram is given by the names along each interval. -/
theorem eq_closedValue_iff (n : ℕ)
    (F : TangleSpace K (colourKinds k) →ₗ[K] Space.Truncated K n) :
    F = closedValue K k n ↔
      ∀ (D : TangleDiagram (Fin k)) (c : D.L → ℕ), IsEmpty D.V → IsChordNaming D c →
        ∀ x, symmetrization K (List.finRange k) (colourKinds k) (fun _ => SiteKind.interval)
            (List.nodup_finRange k) (fun _ _ => ⟨rfl, rfl⟩)
            (fun t ht => absurd (List.mem_finRange t) ht) x = TangleSpace.of K _ D →
          F x = Space.Truncated.mk K n
            (_root_.LMO.iota K n k (ChordDiagram.Space.ofWords K fun i => (D.legs i).map c)) := by
  have key (D : TangleDiagram (Fin k)) (c : D.L → ℕ) (hD : IsEmpty D.V) (hc : IsChordNaming D c)
      (x) (hx : symmetrization K (List.finRange k) (colourKinds k) (fun _ => SiteKind.interval)
        (List.nodup_finRange k) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) x = TangleSpace.of K _ D) :
      closedValue K k n x = Space.Truncated.mk K n
        (_root_.LMO.iota K n k (ChordDiagram.Space.ofWords K fun i => (D.legs i).map c)) := by
    rw [← (eq_jMap_iff n (fun _ => Or.inl rfl) _).1 rfl D c hD hc, ← hx, neg_mul]
    rfl
  refine ⟨fun h => h ▸ key, fun h => ?_⟩
  let e := symmetrizationEquiv K (List.finRange k) (colourKinds k) (fun _ => SiteKind.interval)
    (List.nodup_finRange k) (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
    (fun _ h => nomatch h)
  suffices F ∘ₗ e.symm.toLinearMap = closedValue K k n ∘ₗ e.symm.toLinearMap by
    ext x
    simpa using LinearMap.congr_fun this (e x)
  refine TangleSpace.hom_ext fun D => ?_
  refine LinearMap.eqOn_span (fun x hx => ?_)
    (TangleSpace.of_mem_span_isEmpty (fun _ => Or.inl rfl) D)
  obtain ⟨E, hE, rfl⟩ := hx
  obtain ⟨c, hc⟩ := exists_isChordNaming E
  exact (h E c hE hc _ (e.apply_symm_apply _)).trans (key E c hE hc _ (e.apply_symm_apply _)).symm

end Published2.Links.LMO
