/-
Contact diagrams whose circles cross given loops of a page.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageEdges
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.BookVertex
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.DistinguishedClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.CrossingIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.DisjointIsotopies
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ArcStrips

/-!
# Contact diagrams for loops of a page

The loops of a page that are dual to the strips of an open book cross the circles of a contact
diagram once, in the points of the distinguished generator.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_contactDiagram`: the diagram.

Route: the loops cross thin strips once at each height; an isotopy that keeps the pages carries a
diagram of the thin strips to one whose arcs meet the loops in their crossings only.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ}
  {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {o : Manifold.Orientation (𝓡 3) M}

/-- Thin strips of an open book. -/
theorem IsStripBook.thin (h : IsStripBook o T ρ δ F) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsStripBook o T ρ δ fun i p => F i (p.1, r * p.2) :=
  { h with
    isStripSystem := h.isStripSystem.thin_all hr hr1
    exists_isPageCut := by simpa only [mul_zero] using h.exists_isPageCut }

/-- What holds near zero holds for small multiples of bounded numbers. -/
theorem eventually_forall_mul {P : ℝ → Prop} (h : ∀ᶠ v in 𝓝 (0 : ℝ), P v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v ∈ Icc (-1 : ℝ) 1, P (r * v) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr v hv
  refine h _ ?_
  rw [mem_ball_zero_iff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr.1]
  exact (mul_le_of_le_one_right hr.1.le (abs_le.2 hv)).trans_lt hr.2

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {w : M}

/-- **Contact diagrams for loops.**  In a page of an open book with strips, each of the loops `γ k`
at `w` crosses the middle line of one strip, once and transversally.  Then every contact structure
that the book supports has a contact diagram with the halves of the book as its bodies and with the
basepoint `w`, in which each loop meets one lower and one upper circle, at half its time, in a point
of the distinguished generator; there the circles are given lines. -/
theorem IsStripBook.exists_contactDiagram (hB : IsStripBook o T ρ δ F)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold3.IsSupportingOpenBook o α L ρ) (hw : ρ w = -1 ∧ w ∉ ⋃ i, range (L i))
    {γ : Fin d → ℝ → M} (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ k))
    (hγ' : ∀ k u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) u (1 : ℝ) ≠ 0)
    (hpage : ∀ k u, ρ (γ k u) = -1 ∧ γ k u ∉ ⋃ i, range (L i)) (hγ0 : ∀ k, γ k 0 = w)
    (hinj : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ i u = γ k v → i = k ∧ u = v)
    -- the crossings with the strips
    {s₀ u₀ : Fin d → ℝ} (hs₀ : ∀ k, s₀ k ∈ Ioo (0 : ℝ) 1) (hu₀ : ∀ k, u₀ k ∈ Ioo (0 : ℝ) 1)
    (h0 : ∀ k, F k (s₀ k, 0) = γ k (u₀ k))
    (huniq : ∀ j k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, F j (s, 0) = γ k u →
      j = k ∧ u = u₀ k)
    (htr : ∀ k (a : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) (u₀ k) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
      a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F k) (s₀ k, 0) ((1 : ℝ), (0 : ℝ)))
    -- the lines
    {E : Fin d → ℝ × ℝ → M}
    (hE : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (E k) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (E k) p) ∧ ρ (E k p) = -1 ∧
        E k p ∉ ⋃ i, range (L i))
    (hEo : ∀ k, ∀ v : TangentSpace (𝓡 3) (E k (1 / 2, 0)),
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (E k (1 / 2, 0)) v) = -Complex.I →
        IsPositiveTriple o (E k (1 / 2, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (E k) (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (E k) (1 / 2, 0) ((0 : ℝ), (1 : ℝ))) v)
    {e c : Fin d → ℝ} (he : ∀ k, 0 < e k)
    (hEγ : ∀ k, ∀ᶠ u in 𝓝 (0 : ℝ), γ k (1 / 2 + u) = E k (1 / 2, e k * u)) (hc : ∀ k, 0 < c k) :
    ∃ (D : AnalyticDiagram (-o)) (x : D.Generator) (a : Fin d ≃ Fin (D.genus + 1 - 1)),
      IsContactDiagram o α D x ∧ D.inclusion D.basepoint = w ∧
      D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0} ∧
      D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} ∧
      (∀ (v : ∀ q : M, TangentSpace (𝓡 3) q)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v), (∀ q, 0 < α q fun _ => v q) →
          x ∈ D.spinGenerators (Manifold.VectorFieldClass.mk v hv)) ∧
      (∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, (γ k u ∈ range (D.inclusion ∘ D.lower (a i)) ↔
        i = k ∧ u = 1 / 2) ∧ (γ k u ∈ range (D.inclusion ∘ D.upper (a i)) ↔ i = k ∧ u = 1 / 2)) ∧
      (∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
        (E k p ∈ range (D.inclusion ∘ D.upper (a k)) ↔ p.2 = 0) ∧
        (E k p ∈ range (D.inclusion ∘ D.lower (a k)) ↔ p.2 = c k * (p.1 - 1 / 2))) ∧
      ∀ k, ∃ q ∈ SymmetricProductSpace.points x.1, D.inclusion q = γ k (1 / 2) := by
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have hsm := hB.isOpenBook.1
  have hS := hB.isStripSystem
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  -- disjoint neighbourhoods of the ways
  let Y : Fin d → Set M := fun k => (fun s => F k (s, 0)) '' Icc 0 1 ∪ γ k '' uIcc (u₀ k) (1 / 2)
  have huI : ∀ k, uIcc (u₀ k) (1 / 2) ⊆ Ioo 0 1 := fun k =>
    ordConnected_Ioo.uIcc_subset (hu₀ k) hhalf
  have hline : ∀ k, ContinuousOn (fun s => F k (s, 0)) (Icc 0 1) := fun k =>
    (hS.continuousOn k).comp (by fun_prop) fun s hs => ⟨hs, by norm_num⟩
  have hY : ∀ k, IsCompact (Y k) := fun k =>
    (isCompact_Icc.image_of_continuousOn (hline k)).union (isCompact_uIcc.image (hγ k).continuous)
  have hYγ : ∀ i k, i ≠ k → Disjoint (Y i) (γ k '' Icc 0 1) := fun i k hik => by
    rw [disjoint_left]
    rintro _ (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩) ⟨v, hv, hvu⟩
    · exact hik (huniq i k s hs v hv hvu.symm).1
    · exact hik (hinj i k u (huI i hu) v hv hvu.symm).1
  have hYd : Pairwise (Disjoint on fun k => 𝓝ˢ (Y k)) := fun i k hik => by
    refine separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (hY i) (hY k) ?_)
    refine disjoint_union_right.2 ⟨?_, (hYγ i k hik).mono_right
      (image_mono ((huI k).trans Ioo_subset_Icc_self))⟩
    refine disjoint_union_left.2 ⟨(hS.disjoint hik).mono ?_ ?_, ((hYγ k i hik.symm).mono
      subset_union_left (image_mono ((huI i).trans Ioo_subset_Icc_self))).symm⟩
    all_goals
      rintro _ ⟨s, hs, rfl⟩
      exact mem_image_of_mem _ ⟨hs, by norm_num⟩
  by_contra hG
  obtain ⟨U, hYU, hUd⟩ := hYd.exists_mem_filter_of_disjoint
  let N : Fin d → Set M := fun k =>
    interior (U k) \ ((⋃ i ∈ ({k} : Set (Fin d))ᶜ, γ i '' Icc 0 1) ∪ {w})
  have hN : ∀ k, IsOpen (N k) := fun k => isOpen_interior.sdiff
    (((toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_Icc.image (hγ i).continuous).isClosed).union isClosed_singleton)
  have hNd : Pairwise fun i k => Disjoint (N i) (N k) := fun i k hik =>
    (hUd hik).mono (sdiff_subset.trans interior_subset) (sdiff_subset.trans interior_subset)
  have hYN : ∀ k, Y k ⊆ N k := fun k y hy => by
    refine ⟨subset_interior_iff_mem_nhdsSet.2 (hYU k) hy, ?_⟩
    rintro (h | rfl)
    · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hYγ k i (Ne.symm hi)) hy h
    · have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      rcases hy with ⟨s, hs, h⟩ | ⟨u, hu, h⟩
      · exact (hu₀ k).1.ne (huniq k k s hs 0 h01 (h.trans (hγ0 k).symm)).2
      · exact (huI k hu).1.ne' (hinj k k u (huI k hu) 0 h01 (h.trans (hγ0 k).symm)).2
  -- thin strips, which the loops cross once at each height
  have hbox : ∀ k, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F k) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F k) p) ∧ ρ (F k p) = -1 ∧
        F k p ∉ ⋃ i, range (L i) := fun k p hp =>
    ⟨(hS.contMDiffOn k).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp),
      hS.mfderiv_injective k p hp, hS.mem_page k p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩⟩
  have hcross := fun k => exists_crossesOnce hL hsm (hS.continuousOn k) (hS.injOn k) (hs₀ k) (hu₀ k)
    (eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs₀ k, by norm_num⟩) (hbox k)) (hγ k)
    (fun u => (hpage k u).1) (h0 k) (fun s hs u hu h => (huniq k k s hs u hu h).2) (htr k)
  choose m τ ν hτ0 hτ hcross using hcross
  have hFN : ∀ k, ∀ᶠ v : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, F k (s, v) ∈ N k := fun k => by
    have h1 : IsCompact ((Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) ∩ F k ⁻¹' (N k)ᶜ) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((hS.continuousOn k).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
          (hN k).isClosed_compl) inter_subset_left
    have h2 : (0 : ℝ) ∈ (Prod.snd '' ((Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) ∩ F k ⁻¹' (N k)ᶜ))ᶜ := by
      rintro ⟨⟨s, v⟩, ⟨hp, hpN⟩, rfl⟩
      exact hpN (hYN k (Or.inl ⟨s, hp.1, rfl⟩))
    filter_upwards [(h1.image continuous_snd).isClosed.isOpen_compl.mem_nhds h2,
      Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with v hv hv1 s hs
    exact by_contra fun h => hv ⟨(s, v), ⟨⟨hs, Ioo_subset_Icc_self hv1⟩, h⟩, rfl⟩
  have hγN : ∀ k, ∀ᶠ v : ℝ in 𝓝 0, ∀ u ∈ uIcc (τ k v) (1 / 2), γ k u ∈ N k := fun k => by
    have h1 : ∀ u ∈ uIcc (u₀ k) (1 / 2), γ k u ∈ N k := fun u hu => hYN k (Or.inr ⟨u, hu, rfl⟩)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1
      ((hγ k).continuous.continuousAt.preimage_mem_nhds ((hN k).mem_nhds (h1 _ left_mem_uIcc)))
    have h3 : Tendsto (τ k) (𝓝 0) (𝓝 (u₀ k)) := by
      have := (hτ k).tendsto
      rwa [hτ0] at this
    filter_upwards [h3.eventually (Metric.ball_mem_nhds _ hε)] with v hv u hu
    rcases uIcc_subset_uIcc_union_uIcc (b := u₀ k) hu with h | h
    · exact h2 ((convex_ball _ _).ordConnected.uIcc_subset hv (Metric.mem_ball_self hε) h)
    · exact h1 u h
  obtain ⟨r, hr, hr1⟩ := ((eventually_all.2 fun k => (hcross k).and
    (eventually_forall_mul ((hFN k).and (hγN k)))).and (Ioc_mem_nhdsGT (one_pos (α := ℝ)))).exists
  set f : Fin d → ℝ × ℝ → M := fun k p => F k (p.1, r * p.2) with hf
  have hB' : IsStripBook o T ρ δ f := hB.thin hr1.1 hr1.2
  have hS' := hB'.isStripSystem
  have hfN : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f k p ∈ N k := fun k p hp =>
    ((hr k).2 p.2 hp.2).1 p.1 hp.1
  have hbox' : ∀ k, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ρ (f k p) = -1 ∧
      f k p ∉ ⋃ i, range (L i) := fun k p hp =>
    hS'.mem_page k p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  have hwN : ∀ k, w ∉ N k := fun k h => h.2 (Or.inr rfl)
  have hI : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  -- a diagram of the thin strips
  obtain ⟨H, hHs, hadd, hH, hHT⟩ := exists_pageTurn hsm hB.apply_tube
  have hwf : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, f i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
    refine ⟨hw, fun h => ?_⟩
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 h
    exact hwN k (hfN k p ⟨hp.1, hI hp.2⟩)
  obtain ⟨h, hh, h1⟩ := (MeasureTheory.Measure.dense_of_ae
    (hB'.ae_exists_isBookGenerator hadd hH hHT hwf)).inter_open_nonempty {c | |c| < 1 / 4}
      (isOpen_lt continuous_abs continuous_const) ⟨0, by simp⟩
  obtain ⟨D, -, hDw, a, -, hD, -, -⟩ := h1 hh
  obtain ⟨x, p, hx, hp, hpf⟩ := hD.exists_isContactDiagram hα hH
  have hxs := fun (v : ∀ q : M, TangentSpace (𝓡 3) q)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) (hαv : ∀ q, 0 < α q fun _ => v q) =>
    mem_spinGenerators_of_isBookDiagram hα hB.preservesOrientation hB.apply_tube hHs hadd hH hHT hD
      hp hpf hv hαv
  -- the isotopy
  obtain ⟨V, -, -, hV⟩ := exists_turningField hsm hB.apply_tube
  have hIm : ∀ p z : ℂ, p = -1 → z = -Complex.I → 0 < (starRingEnd ℂ p * z).im := by
    rintro _ _ rfl rfl
    simp
  have hv₀ : stripHeight h ∈ Icc (-1 : ℝ) 1 := by
    have h1 := abs_lt.1 (abs_stripHeight_lt_half (hh.trans (by norm_num)))
    exact ⟨le_trans (by norm_num) h1.1.le, h1.2.le.trans (by norm_num)⟩
  have hfB : ∀ k, ∀ v ∈ Icc (-1 : ℝ) 1, f k (0, v) ∈ (⋃ i, range (L i)) ∧
      f k (1, v) ∈ ⋃ i, range (L i) := fun k v hv => by
    obtain ⟨j, t, c, m, -, -, -, h1⟩ := hS'.exists_end_one k
    obtain ⟨j', t', c', m', -, -, -, h0⟩ := hS'.exists_end_zero k
    rw [h1 1 ⟨sub_le_self _ hS'.pos.le, le_rfl⟩ v hv, h0 0 ⟨le_rfl, hS'.pos.le⟩ v hv, sub_self,
      mul_zero, mul_zero, neg_zero, Complex.ofReal_zero, T.core, T.core]
    exact ⟨mem_iUnion.2 ⟨j', mem_range_self _⟩, mem_iUnion.2 ⟨j, mem_range_self _⟩⟩
  have hψ := fun k => exists_isotopy_crossing (o := o) hL hsm (hγ k) (hγ' k) (hpage k)
    (fun u hu v hv h => (hinj k k u hu v hv h).2) (hS'.contMDiffOn k) (hS'.mfderiv_injective k)
    (hS'.injOn k) (hbox' k) (hfB k) (fun p hp => by
      have h2 := hV _ (hbox' k p hp).2
      rw [(hbox' k p hp).1, mul_neg_one] at h2
      exact ⟨V _, h2, hB'.isPositiveTriple k hp (hIm _ _ (hbox' k p hp).1 h2)⟩)
    (hr k).1 (hE k) (hEo k) (he k) (hEγ k) (hc k) hh (hN k)
    (fun p hp => hfN k p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    ((hr k).2 _ hv₀).2
  choose ψ hψ hψN hψB hψρ hψ0 hψγ hψE using hψ
  obtain ⟨Ψ, hΨ, hΨN, hΨf⟩ := Manifold.IsCompactlySupportedIsotopy.exists_of_disjoint hNd hψ hψN
  have hΨρ : ∀ y ∉ ⋃ i, range (L i), Ψ 1 y ∉ (⋃ i, range (L i)) ∧ ρ (Ψ 1 y) = ρ y := fun y hy => by
    by_cases h : ∃ k, y ∈ N k
    · obtain ⟨k, hk⟩ := h
      rw [hΨN k 1 y hk]
      exact hψρ k 1 y hy
    · rw [hΨf 1 y fun k hk => h ⟨k, hk⟩]
      exact ⟨hy, rfl⟩
  have hΨL : ∀ y ∈ ⋃ i, range (L i), Ψ 1 y = y := fun y hy => by
    by_cases h : ∃ k, y ∈ N k
    · obtain ⟨k, hk⟩ := h
      rw [hΨN k 1 y hk]
      exact hψB k 1 y hy
    · exact hΨf 1 y fun k hk => h ⟨k, hk⟩
  have hΦ : (-o).Preserves (-o) (Ψ 1) := (-o).preserves_of_diffeomorph_family Ψ hΨ.1 hΨ.2.1 1
  have hΨi : Manifold.IsSmoothlyIsotopicRefl (Ψ 1) :=
    .of_family hΨ.1 (fun y => by rw [hΨ.2.1]; rfl) fun _ => rfl
  -- the bodies
  have hΨS : ∀ P : ℂ → Prop, Ψ 1 '' {q | q ∈ ⋃ i, range (L i) ∨ P (ρ q)} =
      {q | q ∈ ⋃ i, range (L i) ∨ P (ρ q)} := fun P => by
    have h1 : ∀ y, Ψ 1 y ∈ {q | q ∈ ⋃ i, range (L i) ∨ P (ρ q)} ↔
        y ∈ {q | q ∈ ⋃ i, range (L i) ∨ P (ρ q)} := fun y => by
      by_cases hy : y ∈ ⋃ i, range (L i)
      · rw [hΨL y hy]
      · exact or_congr (iff_of_false (hΨρ y hy).1 hy) (by rw [(hΨρ y hy).2])
    ext z
    obtain ⟨y, rfl⟩ := (Ψ 1).surjective z
    exact (Ψ 1).injective.mem_set_image.trans (h1 y).symm
  -- the arcs on the page
  have hfπ : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f k p ∈ (⋃ i, range (L i)) ∨
      ρ (f k p) = -1 := by
    rintro k ⟨s, v⟩ ⟨hs, hv⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact Or.inl (hfB k v hv).1
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact Or.inl (hfB k v hv).2
    · exact Or.inr (hS'.mem_page k (s, v) ⟨⟨hs0, hs1⟩, hv⟩).1
  have hclimb : ∀ s, climb s ∈ Icc (-1 : ℝ) 1 := fun s =>
    abs_le.1 ((abs_climb_lt s).le.trans (by norm_num))
  have hkey : ∀ k (A A' : Set M), (∀ y ∈ A, ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, y = f k p) →
      (∀ y ∈ A', y ∈ (⋃ i, range (L i)) ∨ ρ y = 1) → ∀ z, ρ z = -1 → z ∉ ⋃ i, range (L i) →
        (z ∈ Ψ 1 '' (A ∪ A') ↔ z ∈ ψ k 1 '' A) := by
    intro k A A' hA hA' z hz hzL
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := hA y hy
        exact ⟨_, hy, (hΨN k 1 _ (hfN k p hp)).symm⟩
      · by_cases hyL : y ∈ ⋃ i, range (L i)
        · exact absurd (by rwa [hΨL y hyL]) hzL
        · rw [(hΨρ y hyL).2, (hA' y hy).resolve_left hyL] at hz
          norm_num at hz
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hA y hy
      exact ⟨_, Or.inl hy, hΨN k 1 _ (hfN k p hp)⟩
  have hpage' : ∀ k (g : ℝ → ℝ), (∀ s, g s ∈ Icc (-1 : ℝ) 1) →
      ∀ y ∈ (fun s => f k (s, g s)) '' Icc 0 1,
        ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, y = f k p := by
    rintro k g hg _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨hs, hg s⟩, rfl⟩
  have hlow : ∀ k z, ρ z = -1 → z ∉ ⋃ i, range (L i) →
      (z ∈ range ((Ψ 1 ∘ D.inclusion) ∘ D.lower (a.symm k)) ↔ z ∈ ψ k 1 '' climbingArc (f k)) := by
    intro k z hz hzL
    rw [comp_assoc, range_comp, hD.range_lower, comp_apply, a.apply_symm_apply]
    refine hkey k _ _ (hpage' k _ hclimb) ?_ z hz hzL
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    by_cases hy : f k (s, climb s) ∈ ⋃ i, range (L i)
    · exact Or.inl (by rwa [hH.2.2.1 _ _ hy])
    · refine Or.inr ?_
      rw [hH.2.2.2 _ _ hy, (hfπ k _ ⟨hs, hclimb s⟩).resolve_left hy]
      simp
  have hup : ∀ k z, ρ z = -1 → z ∉ ⋃ i, range (L i) →
      (z ∈ range ((Ψ 1 ∘ D.inclusion) ∘ D.upper (a.symm k)) ↔ z ∈ ψ k 1 '' levelArc (f k) h) := by
    intro k z hz hzL
    rw [comp_assoc, range_comp, hD.range_upper, comp_apply, a.apply_symm_apply]
    refine hkey k _ _ (hpage' k _ fun _ => hv₀) ?_ z hz hzL
    rintro y ⟨s, hs, hy⟩
    by_cases hyL : y ∈ ⋃ i, range (L i)
    · exact Or.inl hyL
    · refine Or.inr ?_
      have h1 : (H Real.pi).toHomeomorph y ∉ ⋃ i, range (L i) := fun h =>
        hyL (((H Real.pi).toHomeomorph.injective (hH.2.2.1 _ _ h)) ▸ h)
      have h2 := hH.2.2.2 Real.pi y hyL
      rw [← show f k (s, stripHeight h) = (H Real.pi).toHomeomorph y from hy] at h1 h2
      rw [(hfπ k _ ⟨hs, hv₀⟩).resolve_left h1] at h2
      simpa using h2.symm
  have hψNN : ∀ i, ∀ y ∈ N i, ψ i 1 y ∈ N i := fun i y hy => by
    by_contra h
    have h1 : ψ i 1 y = y := (ψ i 1).injective (hψN i 1 _ h)
    exact h (by rwa [h1])
  -- the crossings with the loops
  have hmem : crossTime h ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (Ioo_subset_Ioo (by norm_num) (by norm_num) (crossTime_mem hh))
  have hgraph : ∀ g : ℝ → ℝ, (∀ s, g s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) →
      g (crossTime h) = stripHeight h → ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1,
        (γ k u ∈ ψ i 1 '' ((fun s => f i (s, g s)) '' Icc 0 1) ↔ i = k ∧ u = 1 / 2) := by
    intro g hg hgx i k u hu
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hsu⟩
      obtain rfl : i = k := by
        by_contra hik
        have h1 := hψNN i _ (hfN i (s, g s) ⟨hs, hI (hg s)⟩)
        rw [show ψ i 1 (f i (s, g s)) = γ k u from hsu] at h1
        exact h1.2 (Or.inl (mem_iUnion₂.2 ⟨k, Ne.symm hik, u, hu, rfl⟩))
      refine ⟨rfl, ?_⟩
      obtain rfl := (hψγ i s hs _ (hg s)).1 ⟨u, hu, hsu.symm⟩
      dsimp only at hsu
      rw [hgx, hψ0] at hsu
      exact (hinj i i _ hhalf u hu hsu).2.symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, ⟨_, hmem, rfl⟩, by dsimp only; rw [hgx, hψ0]⟩
  have hpx : ∀ i, p i ∈ SymmetricProductSpace.points x.1 := fun i => by
    rw [← hp, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  refine hG ⟨pushforwardDiagram D (Ψ 1) hΦ, x, a.symm, isContactDiagram_pushforwardDiagram hΨ hΦ hx,
    (congrArg (Ψ 1) hDw).trans (hΨf 1 w hwN), ?_, ?_, fun v hv hαv => ?_, fun i k u hu => ⟨?_, ?_⟩,
    fun k => ?_, fun k => ?_⟩
  · exact (congrArg (Ψ 1 '' ·) hD.lowerBody_eq).trans (hΨS fun z => z.im ≤ 0)
  · exact (congrArg (Ψ 1 '' ·) hD.upperBody_eq).trans (hΨS fun z => 0 ≤ z.im)
  · rw [spinGenerators_pushforwardDiagram D (Ψ 1) hΦ (isCarriedBy_self_of_isotopic hΨi _)]
    exact hxs v hv hαv
  · exact (hlow i _ (hpage k u).1 (hpage k u).2).trans (hgraph climb (fun s => by
      have h1 := abs_lt.1 (abs_climb_lt s)
      exact ⟨le_trans (by norm_num) h1.1.le, h1.2.le⟩) (climb_crossTime hh) i k u hu)
  · exact (hup i _ (hpage k u).1 (hpage k u).2).trans (hgraph (fun _ => stripHeight h) (fun _ => by
      have h1 := abs_lt.1 (abs_stripHeight_lt_half (hh.trans (by norm_num)))
      exact ⟨le_trans (by norm_num) h1.1.le, h1.2.le⟩) rfl i k u hu)
  · filter_upwards [hE k, hψE k] with p hp hpE
    exact ⟨(hup k _ hp.2.2.1 hp.2.2.2).trans hpE.1, (hlow k _ hp.2.2.1 hp.2.2.2).trans hpE.2⟩
  · refine ⟨p (a.symm k), ?_, ?_⟩
    · exact hpx _
    · show Ψ 1 (D.inclusion (p (a.symm k))) = _
      rw [hpf, comp_apply, a.apply_symm_apply, ← hψ0 k]
      exact hΨN k 1 _ (hfN k _ ⟨hmem, hv₀⟩)

end FurtherProofs.ContactClass
