/-
Lemmas only: points of weights moved off the lower circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPentagon
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPoints
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps

/-!
# Points off the five families

A point off the auxiliary four families has in its region one off the lower circles too, and no
class of discs or triangles of the four tells the two apart.  So weights read at points off the
four families are read at points off all five.

## Main results

* `FloerTheory.RectangleSigns.exists_point_off_lower`: one point.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **A point of the same region off the lower circles**, for all classes of the four families. -/
theorem exists_point_off_lower (h : F.IsAuxSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) {p : S}
    (hp : ∀ a, p ∉ circleSet (F.auxFamilies hε hε' a)) :
    ∃ p', p' ∉ circleSet F.lower ∧ (∀ a, p' ∉ circleSet (F.auxFamilies hε hε' a)) ∧
      (∀ a b (x y : SymmetricProductSpace S (t + 1))
        (φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a))
          (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b)) x y) n,
        IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) p' φ
            n ↔
          IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) p φ
            n) ∧
      ∀ a b c (x y v : SymmetricProductSpace S (t + 1))
        (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a))
          (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b))
          (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' c)) x y v) n,
        IsTriangleMultiplicity p' ψ n ↔ IsTriangleMultiplicity p ψ n := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hfam := F.isCurveFamily_auxFamilies hε hε' h.isSmall.lt_half h.isSmall.le_radius
  set U : Set S := (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun a =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((hfam a).continuous k)).isClosed).isOpen_compl
  have hpU : p ∈ U := fun e => let ⟨a, ha⟩ := mem_iUnion.1 e; hp a ha
  obtain ⟨p', hq, hT⟩ := (auxPentagon h hS hc).dense_compl_curves.exists_mem_open
    hUo.connectedComponentIn ⟨p, mem_connectedComponentIn hpU⟩
  have hsub : connectedComponentIn U p ⊆ U := connectedComponentIn_subset U p
  have hpre : IsPreconnected (connectedComponentIn U p) := isPreconnected_connectedComponentIn
  have hoff : ∀ a, p' ∉ circleSet (F.auxFamilies hε hε' a) := fun a e =>
    hsub hT (mem_iUnion.2 ⟨a, e⟩)
  have hin : ∀ r ∈ connectedComponentIn U p, ∀ k, r ∉ circleSet (F.auxFamilies hε hε' k) :=
    fun r hr k e => hsub hr (mem_iUnion.2 ⟨k, e⟩)
  refine ⟨p', fun e => hq (mem_iUnion.2 ⟨(0 : Fin 5), e⟩), hoff, fun a b x y φ n => ?_,
    fun a b c x y v ψ n => ?_⟩
  · obtain ⟨f, hcon, -, -, hmul⟩ := Plus.exists_discDomain (hfam a) (hfam b) φ
    rw [hmul p' (hin p' hT a) (hin p' hT b), hmul p (hp a) (hp b),
      Plus.eq_of_isPreconnected hcon hpre
        (fun r hr e => e.elim (hin r hr a) (hin r hr b)) hT (mem_connectedComponentIn hpU)]
  · obtain ⟨f, hdom, hmul⟩ := Plus.exists_triangleDomain (hfam a) (hfam b) (hfam c) ψ
    rw [hmul p' (hin p' hT a) (hin p' hT b) (hin p' hT c), hmul p (hp a) (hp b) (hp c),
      Plus.eq_of_isPreconnected (Plus.constant_of_isTriangleDomain hdom) hpre
        (fun r hr e => e.elim (fun e => e.elim (hin r hr a) (hin r hr b)) (hin r hr c)) hT
        (mem_connectedComponentIn hpU)]

end FloerTheory.RectangleSigns

end
