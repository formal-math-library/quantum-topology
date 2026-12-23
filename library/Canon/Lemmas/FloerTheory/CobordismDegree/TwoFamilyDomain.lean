/-
Triply periodic domains with boundary in two of the three families of circles.
-/
import Canon.Lemmas.FurtherTheory.PositiveFraming.ChernSquare
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleClasses

/-!
# Triply periodic domains with boundary in two families of circles

In a pointed Heegaard triple every relation among the circles of the three families is the boundary
of a triply periodic domain.  A domain with boundary in two of the families closes up to a two-cycle
in the boundary of the four-manifold of the triple, so its intersection numbers are zero.  If the
first Chern class of a class of triangles has a square, it is rationally dual to a domain, so its
value on such a domain is zero too.

## Main results

All names are in the namespace `FloerTheory.CobordismDegree`.

* `intersectionPairing_eq_zero`: the intersection numbers.
* `hasTriangleChernPairing_zero`: the value of the first Chern class.
* `exists_hasPeriodicBoundary`: the domain of a relation.
-/

open Set Function Bruschlinsky HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerTheory.CobordismDegree

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {ja jb jc : Fin d → ℤ} {P : S → ℤ}

/-- **A triply periodic domain with boundary in two of the three families** has the intersection
number zero with every other one. -/
theorem intersectionPairing_eq_zero (hT : IsPointedTriple a b c z)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (h0 : ja = 0 ∨ jb = 0 ∨ jc = 0) {R : S → ℤ}
    {q : ℤ} (h : HasIntersectionPairing a b c z R P q) : q = 0 := by
  have := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  obtain ⟨Q, hQ, -⟩ := exists_intersectionForm_of_system ℚ hT.1 hT.2.1
  have hrel : ∀ {P : S → ℤ} {ja jb jc : Fin d → ℤ}, HasPeriodicBoundary a b c z P ja jb jc →
      ∑ i, (ja i : ℚ) • circleClass ℚ (circleMap (hT.2.1.1 i)) +
        ∑ i, (jb i : ℚ) • circleClass ℚ (circleMap (hT.2.2.1.1 i)) +
          ∑ i, (jc i : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 i)) = 0 := fun hP =>
    LinearMap.ext fun u => by
      have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) u
      simp only [LinearMap.add_apply, sum_smul_circleClass_apply, LinearMap.zero_apply] at h ⊢
      exact_mod_cast h
  have hmem : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (j : Fin d → ℤ),
      ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) ∈ systemSpan ℚ hg := fun hg j =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hiso : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (j k : Fin d → ℤ),
      Q (∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)))
        (∑ i, (k i : ℚ) • circleClass ℚ (circleMap (hg.1 i))) = 0 := fun hg j k =>
    hQ.systemSpan_isotropic hg _ (hmem hg j) _ (hmem hg k)
  obtain ⟨ka, kb, kc, -, -, -, hR, -, -⟩ := id h
  have e := hQ.sum_apply hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.2.2.1 kb jc
  rw [← h.eq_sum (hasFreeSides_of_isPointedTriple hT) hR hP (fun _ _ => rfl) fun _ _ => rfl] at e
  refine Int.cast_injective (α := ℚ) (e.symm.trans ?_)
  have h1 := eq_neg_of_add_eq_zero_right (hrel hP)
  rcases h0 with rfl | rfl | rfl
  · rw [h1, map_neg, map_add, hiso hT.2.2.1]
    simp
  · rw [eq_neg_of_add_eq_zero_right ((add_right_comm _ _ _).trans (hrel hR)), map_neg, map_add,
      LinearMap.neg_apply, LinearMap.add_apply, hiso hT.2.2.2.1, h1, map_neg, map_add, hiso hT.2.1]
    simp
  · simp

variable [Nonempty S] {x y v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {q : ℚ}

/-- **The Chern pairing of a domain with boundary in two of the three families** is zero, if the
triple has a Chern square. -/
theorem hasTriangleChernPairing_zero (hT : IsPointedTriple a b c z)
    (hq : HasTriangleChernSquare z ψ q) (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (h0 : ja = 0 ∨ jb = 0 ∨ jc = 0) : HasTriangleChernPairing z ψ P 0 := by
  obtain ⟨R, m, -, hm, -, hR, -⟩ := hq
  obtain ⟨l, hl, hRP⟩ := hR P ⟨ja, jb, jc, hP⟩
  exact (mul_eq_zero.1 (intersectionPairing_eq_zero hT hP h0 hRP)).resolve_left hm.ne' ▸ hl

/-- **Every relation among the circles** of the three families is the boundary of a triply periodic
domain. -/
theorem exists_hasPeriodicBoundary (hT : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (hj : ∀ w : H1 S, ∑ i, ja i * degree (circleMap (hT.2.1.1 i)) w +
      ∑ i, jb i * degree (circleMap (hT.2.2.1.1 i)) w +
        ∑ i, jc i * degree (circleMap (hT.2.2.2.1.1 i)) w = 0) :
    ∃ P, HasPeriodicBoundary a b c z P ja jb jc := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, fun _ _ _ _ => rfl, rfl, finZeroElim, finZeroElim, finZeroElim⟩
  · obtain ⟨P, -, hP, -⟩ := exists_periodicBoundary_of_forall hT hd ψ (ja := ja) (jb := jb)
      (jc := jc) fun w => by simpa [circleSum, LinearMap.sum_apply] using hj w
    exact ⟨P, hP⟩

end FloerTheory.CobordismDegree
