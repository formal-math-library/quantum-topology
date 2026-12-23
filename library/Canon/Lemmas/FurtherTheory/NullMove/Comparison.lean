/-
Two results of the surgery along the same solid tori are related by a diffeomorphism.
-/
import Canon.Clasper.FramedSurgery
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Comparison of two results of one surgery

Surgery along framed solid tori `κ` of an oriented 3-manifold `M` may be presented by a map
`f : M → N` and new solid tori of `N`, or by a map `f' : M → N'` and new solid tori of `N'`.  The
map which is `f' ∘ f⁻¹` on the image of `f` and matches the new solid tori is then an
orientation-preserving diffeomorphism of `N` onto `N'`.

## Main results

* `FurtherTheory.NullMove.exists_diffeomorph_of_isFramedSurgery`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Clasper

namespace FurtherTheory.NullMove

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] {ι : Type*} {o : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}
  {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N} {f' : M → N'} {ν' : ι → ℝ × ℂ → N'}

/-- Every point of the result of a surgery is in the image of the complement of the cores or in a
new solid torus. -/
theorem mem_or_mem_of_isFramedSurgery (h : IsFramedSurgery o κ oN f ν) (y : N) :
    (∃ p, p ∉ GraphClasper.tubeCores κ ∧ f p = y) ∨
      ∃ x, ∃ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q = y := by
  have hy : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
      ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
    rw [h.2.2.2.2.2.2.2.2.1]
    exact mem_univ y
  rcases hy with ⟨p, hp, hy⟩ | hy
  · exact Or.inl ⟨p, hp, hy⟩
  · obtain ⟨x, q, hq, hy⟩ := mem_iUnion.1 hy
    exact Or.inr ⟨x, q, hq, hy⟩

/-- The point `(s, w)` of a punctured new solid torus is the image of a point of the punctured old
one. -/
theorem apply_tube_of_isFramedSurgery (h : IsFramedSurgery o κ oN f ν) (x : ι) (s : ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ ∧
      κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∉
        GraphClasper.tubeCores κ ∧
      f (κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I))) = ν x (s, w) := by
  have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  refine ⟨hn, h.1.notMem_tubeCores x _ (by rwa [← norm_ne_zero_iff, hn, norm_ne_zero_iff])
    (hn.trans_lt hw1).le, ?_⟩
  have e := h.2.2.2.2.2.2.2.2.2 x w.arg (-s) ‖w‖ ⟨norm_pos_iff.2 hw0, hw1⟩
  rwa [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e

/-- Two results of the surgery along the same solid tori are compared by a map: it carries `f p`
to `f' p` for `p` off the cores, and each new solid torus to the other one. -/
theorem exists_map_of_isFramedSurgery (h : IsFramedSurgery o κ oN f ν)
    (h' : IsFramedSurgery o κ oN' f' ν') :
    ∃ g : N → N', (∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q := by
  have key : ∀ y : N, ∃ z : N', (∀ p, p ∉ GraphClasper.tubeCores κ → f p = y → z = f' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q = y → z = ν' x q := by
    intro y
    by_cases hy : ∃ p, p ∉ GraphClasper.tubeCores κ ∧ f p = y
    · obtain ⟨p₀, hp₀, rfl⟩ := hy
      refine ⟨f' p₀, fun p hp hpe => by rw [h.2.2.1 hp hp₀ hpe], fun x q hq hqe => ?_⟩
      obtain ⟨s, w⟩ := q
      have hw1 : ‖w‖ < 1 := by simpa using hq.2
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact h.2.2.2.2.2.2.2.1 x s ⟨p₀, hp₀, hqe.symm⟩
      obtain ⟨-, hp₁, e1⟩ := apply_tube_of_isFramedSurgery h x s hw0 hw1
      obtain ⟨-, -, e2⟩ := apply_tube_of_isFramedSurgery h' x s hw0 hw1
      rw [← e2, h.2.2.1 hp₁ hp₀ (e1.trans hqe)]
    · rcases mem_or_mem_of_isFramedSurgery h y with hy' | ⟨x₀, q₀, hq₀, rfl⟩
      · exact absurd hy' hy
      · refine ⟨ν' x₀ q₀, fun p hp hpe => absurd ⟨p, hp, hpe⟩ hy, fun x q hq hqe => ?_⟩
        obtain ⟨rfl, h2, h3⟩ := (h.2.2.2.2.2.2.1 x x₀ q hq q₀ hq₀).1 hqe
        exact ((h'.2.2.2.2.2.2.1 x x q hq q₀ hq₀).2 ⟨rfl, h2, h3⟩).symm
  choose g hg1 hg2 using key
  exact ⟨g, fun p hp => hg1 (f p) p hp rfl, fun x q hq => hg2 (ν x q) x q hq rfl⟩

/-- The comparison map is smooth and preserves orientation. -/
theorem contMDiff_and_preserves_of_isFramedSurgery [T2Space M] (h : IsFramedSurgery o κ oN f ν)
    (h' : IsFramedSurgery o κ oN' f' ν') {g : N → N'}
    (hg1 : ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p)
    (hg2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧ oN.Preserves oN' g := by
  have hC : IsClosed (GraphClasper.tubeCores κ) := h.1.isCompact_tubeCores.isClosed
  have key : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ oN.PreservesAt oN' g y := by
    intro y
    rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩
    · have hopen : (GraphClasper.tubeCores κ)ᶜ ∈ 𝓝 p := hC.isOpen_compl.mem_nhds hp
      have hev : ∀ᶠ z in 𝓝 p, g (f z) = f' z := Filter.eventually_of_mem hopen fun z hz => hg1 z hz
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (f p) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (h.2.1.contMDiffAt hopen)
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.1 p hp))
          (h'.2.1.contMDiffAt hopen) hev
      exact ⟨h1, (h.2.2.2.1 p hp).of_comp_right
        ((h'.2.2.2.1 p hp).congr_of_eventuallyEq (hev.mono fun z hz => hz.symm))
        (h1.mdifferentiableAt (by simp)) ((h.2.1.contMDiffAt hopen).mdifferentiableAt (by simp))⟩
    · have hopen : (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ∈ 𝓝 q :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq
      have hev : ∀ᶠ z in 𝓝 q, g (ν x z) = ν' x z :=
        Filter.eventually_of_mem hopen fun z hz => hg2 x z hz
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (ν x q) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) ((h.2.2.2.2.1 x).contMDiffAt hopen)
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.2.2.1 x q hq))
          ((h'.2.2.2.2.1 x).contMDiffAt hopen) hev
      exact ⟨h1, (h.2.2.2.2.2.1 x q hq).of_comp_right
        ((h'.2.2.2.2.2.1 x q hq).congr_of_eventuallyEq (hev.mono fun z hz => hz.symm))
        (h1.mdifferentiableAt (by simp))
        (((h.2.2.2.2.1 x).contMDiffAt hopen).mdifferentiableAt (by simp))⟩
  exact ⟨fun y => (key y).1, fun y => (key y).2⟩

omit [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N'] in
/-- A comparison map is inverted by every comparison map in the other direction. -/
theorem leftInverse_of_isFramedSurgery (h : IsFramedSurgery o κ oN f ν) {g : N → N'} {g' : N' → N}
    (hg1 : ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p)
    (hg2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q)
    (hg1' : ∀ p, p ∉ GraphClasper.tubeCores κ → g' (f' p) = f p)
    (hg2' : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g' (ν' x q) = ν x q) :
    Function.LeftInverse g' g := by
  intro y
  rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩
  · rw [hg1 p hp, hg1' p hp]
  · rw [hg2 x q hq, hg2' x q hq]

/-- **Two results of the surgery along the same solid tori are related by a diffeomorphism** which
preserves orientation and carries the complement of the cores over as the two maps say. -/
theorem exists_diffeomorph_of_isFramedSurgery [T2Space M] (h : IsFramedSurgery o κ oN f ν)
    (h' : IsFramedSurgery o κ oN' f' ν') :
    ∃ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' g ∧
      ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p := by
  obtain ⟨g, hg1, hg2⟩ := exists_map_of_isFramedSurgery h h'
  obtain ⟨g', hg1', hg2'⟩ := exists_map_of_isFramedSurgery h' h
  obtain ⟨hs, ho⟩ := contMDiff_and_preserves_of_isFramedSurgery h h' hg1 hg2
  exact ⟨{ toFun := g
           invFun := g'
           left_inv := leftInverse_of_isFramedSurgery h hg1 hg2 hg1' hg2'
           right_inv := leftInverse_of_isFramedSurgery h' hg1' hg2' hg1 hg2
           contMDiff_toFun := hs
           contMDiff_invFun :=
            (contMDiff_and_preserves_of_isFramedSurgery h' h hg1' hg2').1 }, ho, hg1⟩

end FurtherTheory.NullMove
