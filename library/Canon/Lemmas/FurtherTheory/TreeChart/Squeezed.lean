/-
Lasagna diagrams with their balls squeezed to caps around the links.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Reshaped
import Canon.Lemmas.FurtherTheory.TreeChart.Squeeze

/-!
# Diagrams with squeezed balls

The links of the input balls of a lasagna diagram lie in caps, the images of compact convex sets
of space.  The balls are squeezed into any neighbourhoods of these caps, and the value of the
diagram stays; so it depends on the balls through their caps alone.

## Main results

* `FurtherTheory.TreeChart.exists_squeezed`: the diagram with squeezed balls.
-/

open Set Function Filter Metric Lasagna Knot
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The balls of a diagram are squeezed** into neighbourhoods of their caps. -/
theorem exists_squeezed (D : Lasagna.Diagram L T) {K : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hK : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) (hne : ∀ i, (K i).Nonempty)
    (hL : ∀ i, ∀ p ∈ (L i).carrier, ∃ x ∈ K i, stereoInv x = p) {O : ι → Set R4}
    (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, ∀ x ∈ K i, (D.ball i).sphereMap (stereoInv x) ∈ O i) :
    ∃ D' : Lasagna.Diagram L T, D'.surface = D.surface ∧
      (∀ i, (D'.ball i).image ⊆ (D.ball i).image ∩ O i) ∧
      (∀ i, ∃ W : Set R4, IsOpen W ∧ (∀ x ∈ K i, (stereoInv x : R4) ∈ W) ∧
        EqOn (D'.ball i).toFun (D.ball i).toFun (W ∩ closedBall 0 1)) ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  suffices ∀ s : Finset ι, ∃ D' : Lasagna.Diagram L T, D'.surface = D.surface ∧
      (∀ i ∉ s, EqOn (D'.ball i).toFun (D.ball i).toFun (closedBall 0 1)) ∧
      (∀ i ∈ s, (D'.ball i).image ⊆ (D.ball i).image ∩ O i) ∧
      (∀ i ∈ s, ∃ W : Set R4, IsOpen W ∧ (∀ x ∈ K i, (stereoInv x : R4) ∈ W) ∧
        EqOn (D'.ball i).toFun (D.ball i).toFun (W ∩ closedBall 0 1)) ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) by
    obtain ⟨D', h1, -, h2, h3, h4⟩ := this Finset.univ
    exact ⟨D', h1, fun i => h2 i (Finset.mem_univ i), fun i => h3 i (Finset.mem_univ i), h4⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨D, rfl, fun i _ => eqOn_refl _ _, by simp, by simp, fun _ _ => rfl⟩
  | @insert j s hjs ih =>
    obtain ⟨E, hES, hEo, hEi, hEW, hEv⟩ := ih
    obtain ⟨U, hU, hcU, hs, -⟩ := (D.ball j).exists_open'
    have hO' : IsOpen (U ∩ (D.ball j).toFun ⁻¹' O j) :=
      (contMDiffOn_iff_contDiffOn.1 hs).continuousOn.isOpen_inter_preimage hU (hO j)
    obtain ⟨W, hW, hKW, hΘ⟩ := exists_supportedFamily_squeeze (hK j) (hv j) (hne j) hO'
      fun x hx => ⟨hcU (sphere_subset_closedBall (stereoInv x).2), hKO j x hx⟩
    obtain ⟨ε, hε, h⟩ := exists_reshaped A E j hW fun p hp => by
      obtain ⟨x, hx, rfl⟩ := hL j p hp
      exact hKW x hx
    obtain ⟨Θ, hΘs, hΘW, hΘO⟩ := hΘ ε hε
    obtain ⟨D', hS, ho, hj, hev⟩ := h Θ hΘs hΘW
    have hj' : EqOn (D'.ball j).toFun ((D.ball j).toFun ∘ Θ 1) (closedBall 0 1) := fun p hp =>
      (hj hp).trans (hEo j hjs (mem_closedBall_zero_iff.2 (hΘO p hp).2))
    refine ⟨D', hS.trans hES, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun d v => (hev d v).trans (hEv d v)⟩
    · rw [Finset.mem_insert, not_or] at hi
      exact (ho i hi.1).trans (hEo i hi.2)
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rintro _ ⟨p, hp, rfl⟩
        rw [hj' hp]
        exact ⟨mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hΘO p hp).2), (hΘO p hp).1.2⟩
      · have hij : i ≠ j := fun e => hjs (e ▸ hi)
        rw [Ball.image, (ho i hij).image_eq]
        exact hEi i hi
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨W, hW, hKW, fun p hp => (hj' hp.2).trans (by rw [comp_apply, hΘW 1 p hp.1])⟩
      · have hij : i ≠ j := fun e => hjs (e ▸ hi)
        obtain ⟨W', h1, h2, h3⟩ := hEW i hi
        exact ⟨W', h1, h2, ((ho i hij).mono inter_subset_right).trans h3⟩

end FurtherTheory.TreeChart

end
