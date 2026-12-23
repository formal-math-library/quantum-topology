/-
Parallel copies of the curves of a lamination, as smooth diagrams and as sets of points.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.MarkedCurveDiagram
import Canon.Lemmas.Checks.MarkedSurface.LaminationDiagram
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SmoothDiagrams
import Canon.Lemmas.Links2.Proofs.MarkedSurface.WeightedImage
import Canon.Published2.MarkedSurface.ParallelCopies

/-!
# Parallel copies of the curves of a lamination

In the proofs a smooth diagram consists of parallel copies of a lamination when its curves are
matched with those of the lamination, by smooth isotopies and as often as the weights say.
Officially a set of points consists of parallel copies when it is the union of images of the curves
under isotopies of the surface, any two of which meet at most in marked points.

Both notions say that the diagram is irreducible and that its class in the skein algebra is the
bangle of the lamination.  So they agree when the two skein algebras do.

## Main results

* `Published2.Links.MarkedSurface.exists_isCopies_iff_isIrreducible`: the characterisation in the
  proofs;
* `Published2.Links.MarkedSurface.isParallelCopies_iff_isIrreducible`: the official one;
* `Published2.Links.MarkedSurface.isParallelCopies_iff_exists_isCopies`: the copies of the proofs
  about subsets of a marked surface, `MarkedSurface.IsCopies`, are the official ones;
* `Published2.Links.MarkedSurface.exists_isCopies_iff_isParallelCopies`: the two notions agree.
-/

open Set
open scoped Manifold ContDiff
open Canon.MarkedSurface (ClassicalSkeinAlgebra CurveDiagram IntegerLamination)
open MarkedSurface (AmbientIsotopic IsCopies IsIntegerLamination IsIrreducible SkeinAlgebra
  copiesDiagram mem_copiesDiagram)

namespace Published2.Links.MarkedSurface

open Published2.MarkedSurface

section Official

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- Parallel copies of an integer lamination form an irreducible diagram with the bangle of the
lamination as its class. -/
private theorem isIrreducible_and_mk_eq_bangle [T2Space S] (hM : M.Finite) {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) {K : Set S} (hK : IsParallelCopies M μ K) :
    IsIrreducible M K ∧ SkeinAlgebra.mk M K = _root_.MarkedSurface.bangle M μ := by
  obtain ⟨P, hP, hd, rfl⟩ := hK
  have hμx (x : Σ C, Fin (μ C)) := (hμ.1 x.1 (Finsupp.mem_support_iff.2 x.2.pos.ne')).1
  have hirr x : IsIrreducible M (P x) := (hP x).isIrreducible (hμx x)
  let e : (Σ C, Fin (μ C)) ≃ μ.support.sigma fun C => Finset.range (μ C) :=
    { toFun := fun x => ⟨⟨x.1, x.2⟩, Finset.mem_sigma.2
        ⟨Finsupp.mem_support_iff.2 x.2.pos.ne', Finset.mem_range.2 x.2.2⟩⟩
      invFun := fun x => ⟨x.1.1, x.1.2, Finset.mem_range.1 (Finset.mem_sigma.1 x.2).2⟩ }
  let : Fintype (Σ C, Fin (μ C)) := .ofEquiv _ e.symm
  refine ⟨_root_.MarkedSurface.isIrreducible_iUnion hirr hd, ?_⟩
  have h := _root_.MarkedSurface.mk_biUnion_eq_prod hM Finset.univ (fun x _ => (hirr x).1)
    fun x _ y _ h => hd h
  simp only [Finset.mem_univ, iUnion_true] at h
  rw [h, Finset.prod_congr rfl fun x _ =>
    (SkeinAlgebra.mk_eq_of_ambientIsotopic (hμx x).1 (hirr x).1 (hP x)).symm]
  refine (e.prod_comp fun x => SkeinAlgebra.mk M x.1.1).trans ?_
  rw [Finset.prod_coe_sort _ fun x : Σ _, ℕ => SkeinAlgebra.mk M x.1, Finset.prod_sigma,
    _root_.MarkedSurface.bangle, Finsupp.prod]
  exact Finset.prod_congr rfl fun C _ =>
    (Finset.prod_const (SkeinAlgebra.mk M C)).trans (congrArg _ (Finset.card_range (μ C)))

/-- Copies such that one isotopy moves all curves onto chosen copies are parallel copies. -/
private theorem isParallelCopies_copiesDiagram {μ : Set S →₀ ℕ} {P : Set S → ℕ → Set S}
    (h : IsCopies M μ P) : IsParallelCopies M μ (copiesDiagram μ P) := by
  have hsupp (x : Σ C, Fin (μ C)) : x.1 ∈ μ.support := Finsupp.mem_support_iff.2 x.2.pos.ne'
  refine ⟨fun x => P x.1 x.2, fun x => h.ambientIsotopic (hsupp x) x.2, ?_, ?_⟩
  · rintro ⟨C, i⟩ ⟨D, j⟩ hxy
    refine h.inter_subset C (hsupp ⟨C, i⟩) D (hsupp ⟨D, j⟩) i j ?_
    by_contra! hn
    obtain ⟨rfl, hn⟩ := hn
    exact hxy (congrArg _ (Fin.ext hn))
  · ext x
    rw [mem_copiesDiagram, mem_iUnion]
    exact ⟨fun ⟨C, _, i, hi, hx⟩ => ⟨⟨C, i, hi⟩, hx⟩,
      fun ⟨y, hx⟩ => ⟨y.1, hsupp y, y.2, y.2.2, hx⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- An irreducible diagram with the bangle of an integer lamination as its class consists of copies
such that one isotopy moves all curves onto chosen copies. -/
private theorem exists_isCopies_of_isIrreducible (o : Manifold.Orientation I S)
    (hSM : _root_.MarkedSurface.IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) {K : Set S} (hK : IsIrreducible M K)
    (hmk : SkeinAlgebra.mk M K = _root_.MarkedSurface.bangle M μ) :
    ∃ P, IsCopies M μ P ∧ copiesDiagram μ P = K := by
  obtain ⟨P, hP, -⟩ := Checks.MarkedSurface.exists_copiesDiagram o hSM hS
  obtain ⟨hc, hirr, hmk'⟩ := hP μ hμ
  obtain ⟨g, hg, hg0, hgM, rfl⟩ :=
    ((_root_.MarkedSurface.irreducible_basis hSM hS).2.2 _ _ hirr hK).1 (hmk'.trans hmk.symm)
  refine ⟨fun C i => g 1 '' P μ C i, ⟨fun j => ?_, fun C hC D hD i j hij => ?_⟩, ?_⟩
  · obtain ⟨f, hf, hf0, hfM, hi⟩ := hc.slide j
    exact ⟨fun t => (f t).trans (g t), hg.comp (continuous_fst.prodMk hf),
      congrArg₂ Homeomorph.trans hf0 hg0,
      fun t x hx => (congrArg (g t) (hfM t x hx)).trans (hgM t x hx),
      fun C hC => (image_comp (g 1) (f 1) C).trans (congrArg _ (hi C hC))⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    obtain rfl := (g 1).injective hab
    have hM := hc.inter_subset C hC D hD i j hij ⟨ha, hb⟩
    rwa [hgM 1 _ hM]
  · simp only [copiesDiagram, image_iUnion]

/-- **A set of points consists of parallel copies of a lamination exactly when it is an irreducible
diagram with the bangle of the lamination as its class.** -/
theorem isParallelCopies_iff_isIrreducible (o : Manifold.Orientation I S)
    (hSM : _root_.MarkedSurface.IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) {K : Set S} : IsParallelCopies M μ K ↔
      IsIrreducible M K ∧ SkeinAlgebra.mk M K = _root_.MarkedSurface.bangle M μ := by
  refine ⟨isIrreducible_and_mk_eq_bangle hSM.finite hμ, fun ⟨hK, hmk⟩ => ?_⟩
  obtain ⟨P, hP, rfl⟩ := exists_isCopies_of_isIrreducible o hSM hS hμ hK hmk
  exact isParallelCopies_copiesDiagram hP

/-- **Copies that one isotopy reaches.**  The proofs about subsets of a marked surface choose
infinitely many copies of every curve, such that one isotopy moves all curves onto chosen copies.
The first `μ C` copies of the curves `C` form the official parallel copies, and all official ones
arise so. -/
theorem isParallelCopies_iff_exists_isCopies (o : Manifold.Orientation I S)
    (hSM : _root_.MarkedSurface.IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) {K : Set S} :
    IsParallelCopies M μ K ↔ ∃ P, IsCopies M μ P ∧ copiesDiagram μ P = K := by
  refine ⟨fun hK => ?_, fun ⟨P, hP, h⟩ => h ▸ isParallelCopies_copiesDiagram hP⟩
  obtain ⟨hirr, hmk⟩ := isIrreducible_and_mk_eq_bangle hSM.finite hμ hK
  exact exists_isCopies_of_isIrreducible o hSM hS hμ hirr hmk

end Official

variable {S : Canon.MarkedSurface}

/-- **In the proofs a diagram consists of parallel copies of a lamination exactly when it is
irreducible with the bangle of the lamination as its class.** -/
theorem exists_isCopies_iff_isIrreducible (hS : ¬S.HasOncePuncturedSphereComponent)
    (μ : IntegerLamination S) (G : CurveDiagram S) :
    (∃ ρ, μ.IsCopies G ρ) ↔ G.IsIrreducible ∧ ClassicalSkeinAlgebra.mk G = μ.bangle := by
  have hirr {G : CurveDiagram S} {ρ} (h : μ.IsCopies G ρ) : G.IsIrreducible :=
    h.isIrreducible fun hB _ h _ => CurveDiagram.exists_disc_of_isIsotopic hB h
  refine ⟨fun ⟨ρ, h⟩ => ⟨hirr h, h.mk_eq_bangle⟩, fun ⟨hG, hmk⟩ => ?_⟩
  obtain ⟨G', ρ, h⟩ := IntegerLamination.exists_isCopies μ
  exact h.of_isIsotopic (isIsotopic_of_mk_eq hS (hirr h) hG (h.mk_eq_bangle.trans hmk.symm))

/-- **Parallel copies of a lamination are the same in the two parts of the library** on every marked surface
none of whose components is a sphere with one marked point. -/
theorem exists_isCopies_iff_isParallelCopies (hS : ¬S.HasOncePuncturedSphereComponent)
    (μ : IntegerLamination S) (G : CurveDiagram S) : (∃ ρ, μ.IsCopies G ρ) ↔
      IsParallelCopies (S.marked : Set S.carrier) μ.weightedImage G.image := by
  have := SharedLemmasB.secondCountable_carrier S
  rw [exists_isCopies_iff_isIrreducible hS, isParallelCopies_iff_isIrreducible
    (Manifold.Orientation.ofOther S.orientation) ⟨finrank_euclideanSpace_fin,
      S.marked.finite_toSet⟩ (fun x hx h1 => hS ⟨x, hx, h1⟩) (isIntegerLamination_weightedImage μ),
    SharedLemmasB.isIrreducible_iff_image, ← skeinHom_bangle, ← skeinHom_mk,
    (skeinHom_bijective hS).1.eq_iff]

end Published2.Links.MarkedSurface
