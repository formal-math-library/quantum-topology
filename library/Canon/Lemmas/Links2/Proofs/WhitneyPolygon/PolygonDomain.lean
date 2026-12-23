/-
The polygons that have domains in the proofs and the official Whitney polygons.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonDomain
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.PolygonMap

/-!
# Polygons with edges on several tori

The proofs about domains of polygons take a family of tori and discs whose boundary runs through
some of them, in the order given by a sequence of indices (`FloerAnalysis.IsPolygon`).  The vertices
may coincide, and each of them is on two different tori.  If the vertices are distinct and
consecutive edges have different indices, these are the official Whitney polygons.

## Main result

* `Published2.Links.PolygonMap.isPolygon_iff`
-/

open HeegaardFloer FloerAnalysis Metric Set

namespace Published2.Links.PolygonMap

variable {S : Type*} [TopologicalSpace S] {d n : ℕ}

/-- **Polygons of the proofs are official Whitney polygons**: for distinct vertices, in their order
on the circle, and a sequence of indices in which consecutive ones differ, the polygons of the
proofs are the discs that are official Whitney polygons for the tori with these indices, for some
values at the vertices. -/
theorem isPolygon_iff {c : Fin n → Fin d → Circle → S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i ≤ m, t i < t (i + 1)) (hm : t (m + 1) = t 0 + 2 * Real.pi) {f : ℕ → Fin n}
    (hf : ∀ i < m, f i ≠ f (i + 1)) (hf' : f m ≠ f 0) :
    FloerAnalysis.IsPolygon c u (m + 1) t f ↔ ∃ x y, IsWhitneyPolygon (vertices ht hm)
      (fun j => torus fun k => range (c (f (m - j)) k)) x y u := by
  have hexp : Complex.exp (t (m + 1) * Complex.I) = Complex.exp (t 0 * Complex.I) := by
    rw [hm, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
  let v : ℕ → SymmetricProductSpace S d := fun i => diskExtension u (Complex.exp (t i * Complex.I))
  have key := isPolygonMap_iff SymmetricProductSpace.mk ht hm (fun i => c (f i)) v u
  constructor
  · exact fun h => ⟨_, _, (key.1 ⟨fun _ _ => rfl, h.edge⟩).2⟩
  · rintro ⟨x, y, h⟩
    have he := (key.2 ⟨congrArg (diskExtension u) hexp, fun z hz => ?_, fun i z hz => ?_, h.2.2⟩).2
    · refine ⟨fun e he => (ht e (by omega)).le, hm, he, fun e he' => ?_, fun e he' => ?_⟩
      · rcases e with _ | e
        · exact ⟨f m, hf', hexp ▸ he m (by omega) _ ⟨(ht m le_rfl).le, le_rfl⟩⟩
        · exact ⟨f e, hf e (by omega), he e (by omega) _ ⟨(ht e (by omega)).le, le_rfl⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with hlt | rfl
        · exact ⟨f (e + 1), (hf e hlt).symm,
            he (e + 1) (by omega) _ ⟨le_rfl, (ht (e + 1) (by omega)).le⟩⟩
        · exact ⟨f 0, hf'.symm, hexp ▸ he 0 (by omega) _ ⟨le_rfl, (ht 0 (by omega)).le⟩⟩
    · rw [← diskExtension_coe u z, hz]
      exact congrArg (diskExtension u) hexp
    · rw [← diskExtension_coe u z, hz, vertices_angle]
      exact congrArg v (Nat.add_sub_add_right m 1 i)

end Published2.Links.PolygonMap
