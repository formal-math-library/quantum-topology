/-
The coarse picture of a frame on the surface of a handle triple is admissible.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Shift
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.CoarseJump
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TriangleLabels
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedHandle

/-!
# The coarse picture of a handle triple

In an admissible handle triple whose first pair has a periodic domain, the exceptional circle takes
part in the relation of the first two families.  So for every triangle frame with these families,
the exceptional circle its meridian, the coarse picture is admissible, whatever the longitude is.

## Main results

* `FurtherProofs.OpenBook.isAdmissibleDiagram_of_triple`: the first pair of an admissible triple.
* `FurtherProofs.OpenBook.IsHandleTriple.coarse_eq_zero`: the coarse picture.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  FloerAnalysis FloerAnalysis.Surgery FloerTheory.AbsoluteGrading FloerTheory.TorsionNonvanishing

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The first pair of an admissible triple is admissible.** -/
theorem isAdmissibleDiagram_of_triple {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
    (h : IsPointedTriple a b c z)
    (hadm : ∀ P, IsTriplyPeriodicDomain a b c z P →
      (∀ p ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, 0 ≤ P p) →
      ∀ p ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, P p = 0) :
    IsAdmissibleDiagram univ a b {z} := by
  intro φ hφ hpos v hv
  obtain ⟨hS, ha, hb, hc, hab, -⟩ := id h
  have := hS.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have hcl : IsClosed (circleSet a ∪ circleSet b) :=
    (DomainBoundary.isClosed_curves ha.isCurveFamily).union
      (DomainBoundary.isClosed_curves hb.isCurveFamily)
  have hloc : ∀ p ∉ circleSet a ∪ circleSet b, ∀ᶠ w in 𝓝 p, φ w = φ p := fun p hp =>
    HS.eventually_eq_of_components hcl
      (fun u hu v hv => hφ.1 u ⟨mem_univ u, hu⟩ v (by rwa [← compl_eq_univ_sdiff])) hp
  obtain ⟨x, y, -, hx, hy, -⟩ := exists_null_jumps hS ha hb hab hφ
  have hP := hasPeriodicBoundary_comm₂₃ (hasPeriodicBoundary_comm₁₂
    (hasPeriodicBoundary_of_jumps (a := c) (z := z) hloc
      (fun k t h => hx k t fun hm => (mem_iUnion.1 hm).elim h)
      fun k t h => hy k t fun hm => (mem_iUnion.1 hm).elim h))
  simp only [hφ.2.1 z rfl, sub_zero] at hP
  -- next to every point there are points off the last family
  obtain ⟨C, hC⟩ := Isotopy.exists_cutFamily_of_circles hc.1 hc.2.1
  have hCu : C.union = circleSet c := iUnion_congr hC
  obtain ⟨w, hw, hwoff⟩ := mem_closure_iff_nhds.1 (compl_subset_closure (F := C) hcl hv.2) _
    (hloc v hv.2)
  rw [← show φ w = φ v from hw]
  exact hadm φ ⟨_, _, _, hP⟩ (fun p hp => hpos p ⟨mem_univ _, fun h => hp (Or.inl h)⟩) w
    fun h => hwoff (h.elim Or.inr fun h => Or.inl (hCu ▸ h))

/-- **The coarse picture of a frame on the surface of an admissible handle triple is admissible**,
when the first pair has a periodic domain and the exceptional circle is the meridian. -/
theorem IsHandleTriple.coarse_eq_zero {t : ℕ} {a b c : Fin (t + 1) → Circle → S} {z : S}
    {i₀ : Fin (t + 1)} (h : IsHandleTriple a b c z i₀)
    (hadm : ∀ P, IsTriplyPeriodicDomain a b c z P →
      (∀ p ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, 0 ≤ P p) →
      ∀ p ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, P p = 0)
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
    (hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0) {F : TriangleFrame S t} (ha : F.lower = a)
    (hz : F.base = z) {ρ : Equiv.Perm (Fin (t + 1))} (hρ : ρ (Fin.last t) = i₀)
    (hr : ∀ k, range (F.meridianSystem k) = range (b (ρ k))) :
    ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
      (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0 := by
  intro φ hφ hpos
  subst ha hz hρ
  have := h.isPointed.1.compactSpace
  obtain ⟨p, q, hpq, hq⟩ := h.exists_relation hP hne
  have hb := h.isPointed.2.2.1.isCurveFamily
  have hm := F.isCurveFamily_meridianSystem
  have hemb : ∀ {g : Fin (t + 1) → Circle → S} (hg : IsCurveFamily g) (k : Fin (t + 1)),
      Topology.IsEmbedding (⟨g k, hg.continuous k⟩ : C(Circle, S)) := fun hg k =>
    ((hg.continuous k).isClosedEmbedding (hg.injective k)).isEmbedding
  have hsign : ∀ k, ∃ ε : ℤ, ε ≠ 0 ∧
      windings b hb.continuous (ρ k) = ε • windings F.meridianSystem hm.continuous k := fun k =>
    (degree_eq_or_eq_neg (hemb hb (ρ k)) (hemb hm k) (hr k).symm).elim
      (fun h => ⟨1, one_ne_zero, by rw [one_smul]; exact h⟩)
      fun h => ⟨-1, by simp, by rw [neg_one_smul]; exact h⟩
  choose ε hε h₁ using hsign
  refine OpenBook.coarse_eq_zero (x := p) (y := fun k => q (ρ k) * ε k)
    (hl := h.isPointed.2.1.isCurveFamily.continuous) (hm := hm.continuous) (fun u => ?_)
    (by simp [hq, hε]) (fun ψ hψ hψ0 => ?_) hφ hpos
  · have key := LinearMap.congr_fun hpq (cls u)
    rw [← Equiv.sum_comp ρ fun k => q k • windings b hb.continuous k] at key
    simp only [h₁] at key
    simpa [windings, degree_cls, mul_assoc] using key
  · have hset : circleSet F.meridianSystem = circleSet b :=
      (iUnion_congr hr).trans (ρ.surjective.iUnion_comp fun k => range (b k))
    rw [hset] at hψ hψ0 ⊢
    exact isAdmissibleDiagram_of_triple h.isPointed hadm ψ hψ hψ0

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
