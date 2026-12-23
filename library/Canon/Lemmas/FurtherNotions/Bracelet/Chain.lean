/-
Chains of simple closed curves in an annulus, each touching the next one.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.RingDiagram
import Canon.Lemmas.FurtherNotions.Bracelet.Surgery
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chains of touching curves

A *chain* is a sequence of Jordan curves of the ring `1 < ‖z‖ < 3` in which each curve touches the
next one in one point and curves that are not neighbours do not meet; all of them except possibly
the last one run around the origin.  The class of its union in the skein algebra of a surface with
the ring as annular neighbourhood of a loop `L` is a Chebyshev polynomial in the class of `L`, by
resolution of the last touching point.

* `FurtherNotions.Bracelet.IsChain`: chains.
* `FurtherNotions.Bracelet.IsChain.mk_ringMap`: the class of a chain.
-/

open Set Topology Jordan MarkedSurface Polynomial

namespace FurtherNotions.Bracelet

variable {A B D A' B' J J' K N : Set ℂ} {p x : ℂ}

/-- A Jordan curve is locally a line. -/
theorem planarAt_of_isJordanCurve (hJ : IsJordanCurve J) :
    ∀ z ∈ J, PlanarAt J z {w | w.im = 0} := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  rintro _ ⟨ζ, rfl⟩
  exact Surface.planarAt_range_circle Port.hasPlaneCharts_plane hγ hinj ζ

/-- The two resolutions of a crossing are not ordered: complex conjugation of the chart exchanges
them. -/
theorem isResolution_swap {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) : IsResolution M K p K₂ K₁ := by
  obtain ⟨e, hp, hp0, hsq, hM, hK, hK₁, hK₂, h1, h2⟩ := h
  rw [image_inter_source_eq_iff] at hK hK₁ hK₂
  set f := e.transHomeomorph Complex.conjCLE.toHomeomorph
  have hf : ∀ x, f x = starRingEnd ℂ (e x) := fun x => rfl
  have hn : ∀ z : ℂ, |(starRingEnd ℂ z).re| + |(starRingEnd ℂ z).im| = |z.re| + |z.im| := by simp
  have hc : ∀ z : ℂ, starRingEnd ℂ z ∈ cross ↔ z ∈ cross := fun z => by simp [cross]
  have hs : ∀ (ε : ℝ) (z : ℂ), starRingEnd ℂ z ∈ smoothing ε ↔ z ∈ smoothing (-ε) := fun ε z => by
    simp [smoothing, hc]
  refine ⟨f, hp, by rw [hf, hp0, map_zero], fun z hz => ?_, fun x hx => ?_,
    (image_inter_source_eq_iff f).2 fun x hx => ?_, (image_inter_source_eq_iff f).2 fun x hx => ?_,
    (image_inter_source_eq_iff f).2 fun x hx => ?_, h2, h1⟩
  · exact hsq ((hn z).le.trans hz)
  · rw [hf, hn]
    exact hM x hx
  · rw [hf, hc]
    exact hK x hx
  · rw [hf, hs]
    exact hK₂ x hx
  · rw [hf, hs, neg_neg]
    exact hK₁ x hx

/-! ### The inside of a joined curve -/

/-- The parity of the number of times that a Jordan curve encloses a point. -/
theorem markedSign_of_isJordanCurve (hJ : IsJordanCurve J) (hx : x ∉ J) :
    (x ∈ inside J → markedSign {x} J = -1) ∧ (x ∉ inside J → markedSign {x} J = 1) := by
  have h1 : ∀ m ∈ ({x} : Finset ℂ), m ∉ (∅ : Set ℂ) ∪ J := fun m hm => by
    rw [Finset.mem_singleton.1 hm, empty_union]
    exact hx
  have h2 := markedSign_union_circle (M := {x}) (K' := ∅) (isDisk_cell hJ) isCompact_empty
    (fun a ha => ha.elim) hJ.isCompact
    (fun a ha => Or.inl (by rw [empty_union] at ha ⊢; exact planarAt_of_isJordanCurve hJ a ha))
    (inter_empty _) h1
  rw [markedSign_empty, one_mul, empty_union, Finset.coe_singleton] at h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h2, inter_singleton_of_mem (show x ∈ cell J from Or.inl h), ncard_singleton, pow_one]
  · rw [h2, inter_singleton_of_notMem fun h' : x ∈ cell J => h'.elim h hx, ncard_empty, pow_zero]

/-- If the two resolutions of a crossing are two disjoint Jordan curves `A`, `B` and a single
Jordan curve `D`, then `D` encloses a point exactly if one of the curves `A`, `B` does so and the
other does not. -/
theorem mem_inside_iff_of_isResolution {X : Set ℂ} (hX : IsCompact X)
    (hXp : ∀ a ∈ X, PlanarAt X a {z | z.im = 0} ∨ PlanarAt X a cross) (hA : IsJordanCurve A)
    (hB : IsJordanCurve B) (hD : IsJordanCurve D) (hd : Disjoint A B)
    (h : IsResolution {x} X p (A ∪ B) D) (hx : x ∉ X) (hxA : x ∉ A) (hxB : x ∉ B) (hxD : x ∉ D)
    (h0 : x ∈ inside A) : x ∈ inside D ↔ x ∉ inside B := by
  have hu : ∀ a ∈ A ∪ B, PlanarAt (A ∪ B) a {z | z.im = 0} ∨ PlanarAt (A ∪ B) a cross := by
    rintro a (ha | ha)
    · refine Or.inl ((planarAt_of_isJordanCurve hA a ha).of_inter_eq
        hB.isCompact.isClosed.isOpen_compl (disjoint_left.1 hd ha) ?_)
      rw [union_inter_distrib_right, inter_compl_self, union_empty]
    · refine Or.inl ((planarAt_of_isJordanCurve hB a ha).of_inter_eq
        hA.isCompact.isClosed.isOpen_compl (disjoint_right.1 hd ha) ?_)
      rw [union_inter_distrib_right, inter_compl_self, empty_union]
  have hs : ∀ {Y : Set ℂ}, x ∉ Y → ∀ m ∈ ({x} : Finset ℂ), m ∉ Y := fun hY m hm => by
    rwa [Finset.mem_singleton.1 hm]
  have hc : (({x} : Finset ℂ) : Set ℂ) = {x} := Finset.coe_singleton x
  have h1 := markedSign_of_isResolution (M := {x}) hX hXp (hA.isCompact.union hB.isCompact) hu
    (hc ▸ h) (hs hx) (hs fun h => h.elim hxA hxB)
  have h2 := markedSign_of_isResolution (M := {x}) hX hXp hD.isCompact
    (fun a ha => Or.inl (planarAt_of_isJordanCurve hD a ha)) (hc ▸ isResolution_swap h) (hs hx)
    (hs hxD)
  have h3 := markedSign_union (M := {x}) hA.isCompact
    (fun a ha => Or.inl (planarAt_of_isJordanCurve hA a ha)) hB.isCompact
    (fun a ha => Or.inl (planarAt_of_isJordanCurve hB a ha)) hu
    (fun q hq => (disjoint_left.1 hd hq.1 hq.2).elim) (hs fun h => h.elim hxA hxB)
  rw [(markedSign_of_isJordanCurve hA hxA).1 h0] at h3
  by_cases hB0 : x ∈ inside B
  · rw [(markedSign_of_isJordanCurve hB hxB).1 hB0, h1, ← h2] at h3
    refine ⟨fun h' => ?_, fun h' => (h' hB0).elim⟩
    rw [(markedSign_of_isJordanCurve hD hxD).1 h'] at h3
    exact absurd h3 (by decide)
  · rw [(markedSign_of_isJordanCurve hB hxB).2 hB0, h1, ← h2] at h3
    refine ⟨fun _ => hB0, fun _ => by_contra fun h' => ?_⟩
    rw [(markedSign_of_isJordanCurve hD hxD).2 h'] at h3
    exact absurd h3 (by decide)

/-! ### Chains -/

/-- `IsChain n K J`: a *chain* of `n + 1` Jordan curves of the ring, of which `J` is the last one
and `K` the union of the other ones.  Each curve but the last one has the origin inside and touches
the next one in one point; curves that are not neighbours do not meet. -/
inductive IsChain : ℕ → Set ℂ → Set ℂ → Prop
  | single {J : Set ℂ} (hJ : IsJordanCurve J) (hJr : J ⊆ ring) : IsChain 0 ∅ J
  | snoc {n : ℕ} {K J J' : Set ℂ} {p : ℂ} (h : IsChain n K J) (h0 : (0 : ℂ) ∈ inside J)
      (hJ' : IsJordanCurve J') (hJ'r : J' ⊆ ring) (hp : J ∩ J' = {p}) (ht : TouchAt J J' p)
      (hd : Disjoint K J') : IsChain (n + 1) (K ∪ J) J'

namespace IsChain

variable {n : ℕ}

/-- The last curve of a chain is a Jordan curve. -/
theorem isJordanCurve (h : IsChain n K J) : IsJordanCurve J := by
  cases h <;> assumption

/-- The last curve of a chain lies in the ring. -/
theorem subset_ring (h : IsChain n K J) : J ⊆ ring := by
  cases h <;> assumption

/-- The other curves of a chain lie in the ring. -/
theorem union_subset_ring (h : IsChain n K J) : K ⊆ ring := by
  induction h with
  | single => exact empty_subset _
  | snoc h _ _ _ _ _ _ ih => exact union_subset ih h.subset_ring

/-- The union of the other curves of a chain is compact. -/
theorem isCompact (h : IsChain n K J) : IsCompact K := by
  induction h with
  | single => exact isCompact_empty
  | snoc h _ _ _ _ _ _ ih => exact ih.union h.isJordanCurve.isCompact

/-- The last curve of a chain can be changed away from the other ones. -/
theorem congr_last (h : IsChain n K J) (hJ' : IsJordanCurve J') (hJ'r : J' ⊆ ring) {V : Set ℂ}
    (hV : IsOpen V) (hKV : K ⊆ V) (hJV : ∀ z ∈ V, (z ∈ J' ↔ z ∈ J)) : IsChain n K J' := by
  cases h with
  | single => exact single hJ' hJ'r
  | @snoc n K₀ J₀ _ p h h0 hJ hJr hp ht hd =>
    have hpV : p ∈ V := hKV (Or.inr (hp ▸ mem_singleton p : p ∈ J₀ ∩ J).1)
    refine snoc h h0 hJ' hJ'r (p := p) ?_ (ht.congr (hV.mem_nhds hpV) (fun z _ => Iff.rfl) hJV) ?_
    · rw [← hp]
      ext z
      exact and_congr_right fun hz => hJV z (hKV (Or.inr hz))
    · rw [disjoint_left] at hd ⊢
      exact fun z hz hzJ => hd hz ((hJV z (hKV (Or.inl hz))).1 hzJ)

/-- The union of a chain is near each of its points a line or a cross. -/
theorem planarAt (h : IsChain n K J) :
    ∀ a ∈ K ∪ J, PlanarAt (K ∪ J) a {z | z.im = 0} ∨ PlanarAt (K ∪ J) a cross := by
  induction h with
  | single hJ =>
    rw [empty_union]
    exact fun a ha => Or.inl (planarAt_of_isJordanCurve hJ a ha)
  | @snoc n K J J' p h _ hJ' _ hp ht hd ih =>
    have hc := h.isCompact.union h.isJordanCurve.isCompact
    intro a ha
    by_cases haJ' : a ∈ J'
    · by_cases haJ : a ∈ J
      · obtain rfl : a = p := by
          rw [← mem_singleton_iff, ← hp]
          exact ⟨haJ, haJ'⟩
        obtain ⟨e, hae, h0, hN, -, h1, h2⟩ :=
          ht.exists_chart (h.isCompact.isClosed.isOpen_compl.mem_nhds (disjoint_right.1 hd haJ'))
        refine Or.inr ⟨e, hae, h0, (image_inter_source_eq_iff e).2 fun x hx => ?_⟩
        rw [mem_union, mem_union, or_iff_right (hN hx), h1 x hx, h2 x hx]
        exact max_or_min_eq_zero_iff _ _
      · have haK : a ∉ K ∪ J := fun h => h.elim (disjoint_right.1 hd haJ') haJ
        refine Or.inl ((planarAt_of_isJordanCurve hJ' a haJ').of_inter_eq hc.isClosed.isOpen_compl
          haK ?_)
        rw [union_inter_distrib_right (K ∪ J), inter_compl_self, empty_union]
    · have haK := ha.resolve_right haJ'
      have hi : (K ∪ J) ∩ J'ᶜ = (K ∪ J ∪ J') ∩ J'ᶜ := by
        rw [union_inter_distrib_right (K ∪ J), inter_compl_self, union_empty]
      exact (ih a haK).imp (fun h => h.of_inter_eq hJ'.isCompact.isClosed.isOpen_compl haJ' hi)
        fun h => h.of_inter_eq hJ'.isCompact.isClosed.isOpen_compl haJ' hi

/-- The union of a chain is a curve diagram of the ring. -/
theorem isCurveDiagram (h : IsChain n K J) : IsCurveDiagram ringᶜ (K ∪ J) where
  isCompact := h.isCompact.union h.isJordanCurve.isCompact
  unmarked a ha _ := h.planarAt a ha
  marked a ha haM := (haM (union_subset h.union_subset_ring h.subset_ring ha)).elim
  finite_marked := by
    rw [(disjoint_compl_right_iff_subset.2
      (union_subset h.union_subset_ring h.subset_ring)).inter_eq]
    exact finite_empty

open Classical in
/-- **The class of a chain.** Let the ring be an annular neighbourhood of the loop `L` on a surface.
The class of a chain of `n + 1` curves is the Chebyshev polynomial `C_(n+1)` in the class of `L` if
also the last curve of the chain has the origin inside, and otherwise it is `-C_n`. -/
theorem mk_ringMap {S : Type*} [TopologicalSpace S] [T2Space S] {M L : Set S} {c : Circle × ℝ → S}
    (hc : IsAnnularNeighbourhood M L c) (h : IsChain n K J) :
    SkeinAlgebra.mk M (ringMap c '' (K ∪ J)) = if (0 : ℂ) ∈ inside J
      then aeval (SkeinAlgebra.mk M L) (Chebyshev.C ℤ (n + 1))
      else -aeval (SkeinAlgebra.mk M L) (Chebyshev.C ℤ n) := by
  induction n generalizing K J with
  | zero =>
    cases h with
    | single hJ hJr =>
      rw [empty_union, Nat.cast_zero, zero_add, Chebyshev.C_one, Chebyshev.C_zero, aeval_X]
      split_ifs with h0
      · exact mk_ringMap_image_of_zero_mem_inside hc hJ hJr h0
      · rw [mk_ringMap_image_of_zero_notMem_inside hc hJ hJr h0, map_ofNat]
  | succ n ih =>
    cases h with
    | @snoc _ K₀ J₀ _ p h h0 hJ' hJ'r hp ht hd =>
      have hpJ : p ∈ J₀ ∩ J := hp ▸ mem_singleton p
      obtain ⟨N, hN, hNc, hNs⟩ := exists_mem_nhds_isClosed_subset
        ((isOpen_ring.inter h.isCompact.isClosed.isOpen_compl).mem_nhds
          ⟨hJ'r hpJ.2, disjoint_right.1 hd hpJ.2⟩)
      obtain ⟨A, B, D, hA, hB, hD, hAB, hout, hinA, hinB, hres⟩ :=
        exists_resolution h.isJordanCurve hJ' hp ht hN
      have hNr : N ⊆ ring := hNs.trans inter_subset_left
      have hKN : Disjoint K₀ N := disjoint_right.2 fun z hz => (hNs hz).2
      have h0N : (0 : ℂ) ∉ N := fun h' => ne_zero_of_mem_ring (hNr h') rfl
      have hr : ∀ {X : Set ℂ}, (∀ z ∉ N, z ∈ X → z ∈ J₀ ∨ z ∈ J) → X ⊆ ring := fun hX z hz => by
        by_cases hzN : z ∈ N
        · exact hNr hzN
        · exact (hX z hzN hz).elim (fun h' => h.subset_ring h') fun h' => hJ'r h'
      have hAr : A ⊆ ring := hr fun z hz h' => Or.inl ((hout z hz).1.1 h')
      have hBr : B ⊆ ring := hr fun z hz h' => Or.inr ((hout z hz).2.1.1 h')
      have hDr : D ⊆ ring := hr fun z hz => (hout z hz).2.2.1
      have hz : ∀ {X : Set ℂ}, X ⊆ ring → (0 : ℂ) ∉ X := fun hX h' =>
        ne_zero_of_mem_ring (hX h') rfl
      -- the two resolutions, as chains
      have hcA : IsChain n K₀ A := h.congr_last hA hAr hNc.isOpen_compl
        hKN.subset_compl_right fun z hz => (hout z hz).1
      have hcD : IsChain n K₀ D := h.congr_last hD hDr
        (hNc.isOpen_compl.inter hJ'.isCompact.isClosed.isOpen_compl)
        (subset_inter hKN.subset_compl_right hd.subset_compl_right)
        fun z hz => (hout z hz.1).2.2.trans (or_iff_left hz.2)
      have hA0 : (0 : ℂ) ∈ inside A := (hinA 0 h0N (hz h.subset_ring)).2 h0
      have hB0 : (0 : ℂ) ∈ inside B ↔ (0 : ℂ) ∈ inside J := hinB 0 h0N (hz hJ'r)
      have hmono : ∀ {X X₁ X₂ : Set ℂ} {M' : Set ℂ}, M' ⊆ Nᶜ → IsResolution Nᶜ X p X₁ X₂ →
          IsResolution M' X p X₁ X₂ := by
        rintro X X₁ X₂ M' hM' ⟨e, he⟩
        exact ⟨e, he.1, he.2.1, he.2.2.1, fun x hx => he.2.2.2.1 x ⟨hx.1, hM' hx.2⟩, he.2.2.2.2⟩
      have hD0 : (0 : ℂ) ∈ inside D ↔ (0 : ℂ) ∉ inside B := by
        have h1 := (IsChain.single h.isJordanCurve h.subset_ring).snoc h0 hJ' hJ'r hp ht
          (empty_disjoint _)
        have h2 := hmono (singleton_subset_iff.2 h0N) (hres ∅ (empty_disjoint _))
        have h3 := h1.planarAt
        simp only [empty_union] at h2 h3
        exact mem_inside_iff_of_isResolution (h.isJordanCurve.isCompact.union hJ'.isCompact) h3 hA
          hB hD hAB h2 (hz (union_subset h.subset_ring hJ'r)) (hz hAr) (hz hBr) (hz hDr) hA0
      -- the class of the chain is the sum of the classes of the resolutions
      have hKr := h.union_subset_ring
      have hdiag : IsCurveDiagram ringᶜ (K₀ ∪ (J₀ ∪ J)) := by
        rw [← union_assoc]
        exact (h.snoc h0 hJ' hJ'r hp ht hd).isCurveDiagram
      have hres' := hmono (compl_subset_compl.2 hNr) (hres K₀ hKN)
      have hadd := mk_ringMap_eq_add hc (union_subset hKr (union_subset h.subset_ring hJ'r))
        (union_subset hKr (union_subset hAr hBr)) (union_subset hKr hDr) hdiag hres'
      have hdiag' := hres'.isCurveDiagram_left hdiag
      rw [← union_assoc] at hdiag'
      have hBd := (IsChain.single hB hBr).isCurveDiagram
      rw [empty_union] at hBd
      have hdis : Disjoint (K₀ ∪ A) B := disjoint_union_left.2 ⟨disjoint_left.2 fun z hzK hzB =>
        disjoint_left.1 hd hzK ((hout z (disjoint_left.1 hKN hzK)).2.1.1 hzB), hAB⟩
      rw [← union_assoc K₀ A, mk_ringMap_union hc (union_subset hKr hAr) hBr hcA.isCurveDiagram hBd
        hdiag' hdis, ih hcA, ih hcD, if_pos hA0, hD0, hB0] at hadd
      rw [union_assoc, hadd, Nat.cast_succ, add_assoc, one_add_one_eq_two, Chebyshev.C_add_two]
      split_ifs with hJ0
      · rw [mk_ringMap_image_of_zero_mem_inside hc hB hBr (hB0.2 hJ0), map_sub, map_mul, aeval_X]
        ring
      · rw [mk_ringMap_image_of_zero_notMem_inside hc hB hBr fun h' => hJ0 (hB0.1 h')]
        ring

end IsChain

end FurtherNotions.Bracelet
