/-
Disjoint open annuli round disjoint curves of a closed surface and open discs round points.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.Surface.CurveFlat
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Collars of curves and discs round points

Finitely many disjoint simple closed curves and points of a closed surface are the middle circles
and the centres of disjoint open annuli and discs.  The surface is only a topological space: it is
a copy of a Riemann surface, where the annuli are known.

## Main results

* `FurtherTheory.SeamSystem.exists_collars`
-/

open Set Topology Metric Surface
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SeamSystem

/-- Disjoint compact sets have disjoint open neighbourhoods. -/
theorem exists_isOpen_disjoint {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {C : ι → Set X} (hC : ∀ i, IsCompact (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, C i ⊆ O i) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  have h : ∀ i j, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      (i ≠ j → C i ⊆ U ∧ C j ⊆ V ∧ Disjoint U V) := fun i j => by
    by_cases h : i = j
    · exact ⟨∅, ∅, isOpen_empty, isOpen_empty, fun h' => (h' h).elim⟩
    · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact (hC i) (hC j) (hd h)
      exact ⟨U, V, hU, hV, fun _ => ⟨h1, h2, h3⟩⟩
  choose U V hU hV hUV using h
  refine ⟨fun i => (⋂ j ∈ {j | i ≠ j}, U i j) ∩ ⋂ j ∈ {j | j ≠ i}, V j i, fun i =>
    ((toFinite _).isOpen_biInter fun j _ => hU i j).inter
      ((toFinite _).isOpen_biInter fun j _ => hV j i), fun i => subset_inter
      (subset_iInter₂ fun j hj => (hUV i j hj).1) (subset_iInter₂ fun j hj => (hUV j i hj).2.1),
    fun i j hij => ?_⟩
  exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (hUV i j hij).2.2
    (mem_iInter₂.1 hx.1 j hij) (mem_iInter₂.1 hx'.2 i hij)

/-- A curve of a Riemann surface is the middle circle of an open annulus in any neighbourhood. -/
theorem exists_collar {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {γ : Circle → Y} (hγ : IsEmbedding γ) {W : Set Y} (hW : IsOpen W)
    (hγW : range γ ⊆ W) :
    ∃ c : Circle × ℝ → Y, IsOpenEmbedding c ∧ range c ⊆ W ∧ ∀ z, c (z, 0) = γ z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ Y := HeegaardFloer.SmoothEmbedding.isManifold_real Y
  obtain ⟨o, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation Y
  obtain ⟨c, hc, hci, hco, hcW, hc0⟩ := MarkedSurface.exists_collar_circle o
    Complex.finrank_real_complex hγ (fun z => IsSimpleClosedCurve.planarAt
      (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) ⟨γ, hγ, rfl⟩ (mem_range_self z)) hW hγW
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.addRight
    ((orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num⟩)).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hσ0 : (σ 0 : ℝ) = 0 := by simp [σ]
  let f : Circle × ℝ → Circle × ℝ := fun q => (q.1, (σ q.2 : ℝ))
  have hfm : ∀ q, f q ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := fun q =>
    ⟨mem_univ _, Ioo_subset_Icc_self (σ q.2).2⟩
  have hfr : range f = univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨z, t⟩
    exact ⟨fun ⟨q, h⟩ => h ▸ ⟨mem_univ _, (σ q.2).2⟩,
      fun ht => ⟨(z, σ.symm ⟨t, ht.2⟩), by simp [f]⟩⟩
  have hK : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  have h1 : IsEmbedding ((univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ)).domRestrict c) :=
    ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
      (injOn_iff_injective.1 hci)).isEmbedding
  have h2 : IsEmbedding fun q => (⟨f q, hfm q⟩ : ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1)) :=
    .of_comp (by fun_prop) continuous_subtype_val
      (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp σ.isEmbedding))
  refine ⟨c ∘ f, ⟨h1.comp h2, ?_⟩, ?_, fun z => by simp [f, hσ0, hc0]⟩
  · rw [range_comp, hfr]
    exact hco
  · exact range_subset_iff.2 fun q => hcW (mem_image_of_mem _ (hfm q))

/-- A point of a Riemann surface is the centre of an open disc in any neighbourhood. -/
theorem exists_disc {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {p : Y} {W : Set Y}
    (hW : IsOpen W) (hp : p ∈ W) :
    ∃ D : ℂ → Y, IsOpenEmbedding D ∧ range D ⊆ W ∧ D 0 = p := by
  let φ := chartAt ℂ p
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm hW) (φ p)
    ⟨mem_chart_target ℂ p, by
      rw [mem_preimage, φ.left_inv (mem_chart_source ℂ p)]; exact hp⟩
  have hb : range (OpenPartialHomeomorph.univBall (φ p) r) = ball (φ p) r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (φ p) r,
      OpenPartialHomeomorph.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ hr]
  let e := (OpenPartialHomeomorph.univBall (φ p) r).trans φ.symm
  have he : e.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter]
    exact eq_univ_of_forall fun v => (hrW (hb ▸ mem_range_self v)).1
  refine ⟨e, e.isOpenEmbedding he, range_subset_iff.2 fun v => (hrW (hb ▸ mem_range_self v)).2,
    ?_⟩
  simp [e, φ]

/-- A closed surface is a copy of a Riemann surface. -/
theorem nonempty_homeomorph_curve {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) : Nonempty (X ≃ₜ FloerAnalysis.Diag.Hyperelliptic.Curve g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hX
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  obtain ⟨θ⟩ := FloerAnalysis.Diag.Hyperelliptic.exists_homeomorph_standard g
  exact ⟨(e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans θ⟩

/-- **Collars and discs.**  Disjoint curves and points of a closed surface are the middle circles
and the centres of disjoint open annuli and discs. -/
theorem exists_collars {X : Type*} [TopologicalSpace X] {g : ℕ} (hX : IsOfType X g 0 0)
    {κ : Type*} [Finite κ] {γ : κ → Circle → X} (hγ : ∀ i, IsEmbedding (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {Q : Set X} (hQ : Q.Finite)
    (hQd : ∀ i, Disjoint (range (γ i)) Q) :
    ∃ (c : κ → Circle × ℝ → X) (D : Q → ℂ → X), (∀ i, IsOpenEmbedding (c i)) ∧
      (∀ q, IsOpenEmbedding (D q)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (Pairwise fun q r => Disjoint (range (D q)) (range (D r))) ∧
      (∀ i q, Disjoint (range (c i)) (range (D q))) ∧ (∀ i z, c i (z, 0) = γ i z) ∧
      ∀ q, D q 0 = q := by
  obtain ⟨Ψ⟩ := nonempty_homeomorph_curve hX
  have : T2Space X := Ψ.symm.t2Space
  have : Finite Q := hQ
  let C : κ ⊕ Q → Set X := Sum.elim (fun i => range (γ i)) fun q => {(q : X)}
  obtain ⟨O, hO, hCO, hOd⟩ := exists_isOpen_disjoint (C := C)
    (by rintro (i | q); exacts [isCompact_range (hγ i).continuous, isCompact_singleton]) (by
      rintro (i | q) (j | r) h
      · exact hd fun h' => h (h' ▸ rfl)
      · exact disjoint_singleton_right.2 fun h' => disjoint_left.1 (hQd i) h' r.2
      · exact disjoint_singleton_left.2 fun h' => disjoint_left.1 (hQd j) h' q.2
      · exact disjoint_singleton.2 fun h' => h (congrArg Sum.inr (Subtype.ext h')))
  have hO' : ∀ i, IsOpen (Ψ.symm ⁻¹' O i) := fun i => (hO i).preimage Ψ.symm.continuous
  choose c hc hcO hc0 using fun i => exists_collar (Ψ.isEmbedding.comp (hγ i)) (hO' (Sum.inl i)) (by
    rintro _ ⟨z, rfl⟩
    simpa using hCO (Sum.inl i) (mem_range_self z))
  choose D hD hDO hD0 using fun q : Q => exists_disc (p := Ψ q) (hO' (Sum.inr q)) (by
    simpa using hCO (Sum.inr q) rfl)
  have hcO' : ∀ i, range (Ψ.symm ∘ c i) ⊆ O (Sum.inl i) := fun i =>
    range_subset_iff.2 fun p => hcO i (mem_range_self p)
  have hDO' : ∀ q, range (Ψ.symm ∘ D q) ⊆ O (Sum.inr q) := fun q =>
    range_subset_iff.2 fun p => hDO q (mem_range_self p)
  exact ⟨fun i => Ψ.symm ∘ c i, fun q => Ψ.symm ∘ D q, fun i => Ψ.symm.isOpenEmbedding.comp (hc i),
    fun q => Ψ.symm.isOpenEmbedding.comp (hD q),
    fun i j h => (hOd (Sum.inl_injective.ne h)).mono (hcO' i) (hcO' j),
    fun q r h => (hOd (Sum.inr_injective.ne h)).mono (hDO' q) (hDO' r),
    fun i q => (hOd Sum.inl_ne_inr).mono (hcO' i) (hDO' q), fun i z => by simp [hc0],
    fun q => by simp [hD0]⟩

end FurtherTheory.SeamSystem
