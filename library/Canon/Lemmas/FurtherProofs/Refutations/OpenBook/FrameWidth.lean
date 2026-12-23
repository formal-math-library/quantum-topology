/-
Small widths for a frame with an admissible coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.FloerAnalysis.SURG.TriangleOutside
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.SplitLift

/-!
# Small widths of a frame

No thin family of a frame separates the surface: with one more circle of the torus it cuts out
regions that all reach the outside of the inner bands and the inner cross.  So a frame with an
admissible coarse picture has admissible quadruples of every small width.

## Main results

* `FurtherProofs.OpenBook.isPreconnected_families`: the complements of the thin families.
* `FurtherProofs.OpenBook.exists_width`: the quadruples.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- **Graphs in the bands with the meridian and a graph over the longitude** do not separate. -/
theorem isPreconnected_compl_grid {f d : ℝ → ℝ} (hfp : Periodic f (2 * π))
    (hf : ∀ s, |f s| < 1 / 2) (hd : Continuous d)
    (hdp : ∀ (u : ℝ) (m : ℤ), ∃ k : ℤ, d (u + m) = d u + k)
    (hdr : ∀ u, (u, d u) ∈ cross (F.radius / 2)) :
    IsPreconnected ((⋃ i, range fun s => F.band i (s, f s)) ∪
      ((range fun v => F.torus (0, v)) ∪ range fun u => F.torus (u, d u)))ᶜ := by
  set T : Set S := (range fun v => F.torus (0, v)) ∪ range fun u => F.torus (u, d u)
  have hr := F.radius_pos
  have hT : T ⊆ F.torus '' cross (F.radius / 2) := union_subset
    (range_subset_iff.2 fun v => ⟨(0, v), mem_cross.2 (Or.inl ⟨0, by simpa using hr⟩), rfl⟩)
    (range_subset_iff.2 fun u => ⟨_, hdr u, rfl⟩)
  set X := ((⋃ i, range fun s => F.band i (s, f s)) ∪ T)ᶜ
  have hX : ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ ⊆ X :=
    compl_subset_compl.2 (union_subset_union (iUnion_mono fun i =>
      range_subset_iff.2 fun s => ⟨(s, f s), hf s, rfl⟩) hT)
  have hTZ : ∀ z ∈ cross F.radius, F.torus z ∈ T ↔ z ∈ graphGrid d := by
    refine fun z hz => ⟨?_, ?_⟩
    · rintro (⟨v, hv⟩ | ⟨u, hu⟩)
      · obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective z hz _ (F.meridian_mem_cross v) hv.symm
        exact Or.inl ⟨m, by simpa using hm⟩
      · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective z hz _ (F.cross_half_subset (hdr u)) hu.symm
        obtain ⟨k, hk⟩ := hdp u m
        refine Or.inr ⟨n - k, ?_⟩
        rw [show z.1 = u + m by simp only at hm; linarith, hk]
        push_cast
        simp only at hn
        linarith
    · rintro (⟨m, hm⟩ | ⟨k, hk⟩)
      · exact Or.inl ⟨z.2, by simpa [← hm] using (F.torus_periodic (0, z.2) m 0).symm⟩
      · exact Or.inr ⟨z.1, (F.torus_periodic (z.1, d z.1) 0 k).symm.trans
          (congrArg F.torus (Prod.ext (by simp) (by simp only; linarith)))⟩
  refine isPreconnected_of_forall F.base fun x hx => ⟨connectedComponentIn X x,
    connectedComponentIn_subset X x, ?_, mem_connectedComponentIn hx,
    isPreconnected_connectedComponentIn⟩
  by_cases h1 : x ∈ ⋃ i, F.band i '' {p | |p.2| < 1 / 2}
  · obtain ⟨i, ⟨s, y⟩, hy, rfl⟩ := mem_iUnion.1 h1
    obtain ⟨hy₁, hy₂⟩ := abs_lt.1 (show |y| < 1 / 2 from hy)
    have hmem : ∀ τ, |τ| ≤ 1 / 2 → τ ≠ f s → F.band i (s, τ) ∈ X := fun τ hτ hne h =>
      hne ((F.band_mem_iff i hfp (fun s => (hf s).trans (by norm_num))
        (hT.trans (image_mono F.cross_half_subset)) (hτ.trans_lt (by norm_num))).1 h)
    have hne : y ≠ f s := fun e => hx (Or.inl (mem_iUnion.2 ⟨i, s, by rw [e]⟩))
    rcases hne.lt_or_gt with hlt | hlt
    · refine F.base_mem_component_band hX i (e := -(1 / 2)) (by norm_num) fun τ hτ => ?_
      rw [uIcc_of_ge hy₁.le] at hτ
      exact hmem τ (abs_le.2 ⟨hτ.1, by linarith [hτ.2]⟩) (hτ.2.trans_lt hlt).ne
    · refine F.base_mem_component_band hX i (e := 1 / 2) (by norm_num) fun τ hτ => ?_
      rw [uIcc_of_le hy₂.le] at hτ
      exact hmem τ (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩) (hlt.trans_le hτ.1).ne'
  by_cases h2 : x ∈ F.torus '' cross (F.radius / 2)
  · obtain ⟨z, hz, rfl⟩ := h2
    refine F.base_mem_component_torus hX (isClosed_graphGrid hd) (fun w hw hwZ h => ?_)
      (fun w hw => exists_cell hd F.radius_lt hw) (F.cross_half_subset hz)
      fun h => hx (Or.inr ((hTZ z (F.cross_half_subset hz)).2 h))
    refine h.elim (fun h => ?_) fun h => hwZ ((hTZ w hw).1 h)
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact F.band_ne_torus i _ ((hf s).trans (by norm_num)) w hw hs
  · exact F.base_mem_component_outside hX fun h => h.elim h1 h2

variable [RiemannSurface S] [CompactSpace S]

/-- **The thin families do not separate.** -/
theorem isPreconnected_families {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius / 2) {i : Fin 4} (hi : i ≠ 0) :
    IsPreconnected (circleSet (F.families hε hε' i))ᶜ := by
  have hr' := F.radius_pos
  -- it is enough to cut along one more family
  have key : ∀ {a b : Fin (t + 1) → Circle → S} {G : Set S},
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k)) →
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k)) →
      (Pairwise fun k k' => Disjoint (range (b k)) (range (b k'))) → IsPreconnected Gᶜ →
      circleSet a ⊆ G → G ⊆ circleSet b ∪ circleSet a → IsPreconnected (circleSet a)ᶜ := by
    intro a b G ha hb hb' hG h₁ h₂
    obtain ⟨C, hC⟩ := exists_cutFamily_of_circles hb hb'
    refine hG.subset_closure (compl_subset_compl.2 h₁) ((compl_subset_closure (F := C)
      (isClosed_iUnion_of_finite fun k =>
        (isCompact_range (ha k).contMDiff.continuous).isClosed)).trans
      (closure_mono (compl_subset_compl.2 ?_)))
    rwa [CutFamily.union, iUnion_congr hC]
  have h₁ := F.isSmoothEmbedding_meridianSystem
  have h₂ := F.isSmoothEmbedding_middleSystem hε (by linarith) (by linarith)
  have h₃ := F.isSmoothEmbedding_longitudeSystem hε (by linarith)
  have hzero : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross (F.radius / 2) := fun u =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hr'⟩)
  have hsin : ∀ s : ℝ, |Real.sin s| ≤ 1 := Real.abs_sin_le_one
  fin_cases i
  · exact absurd rfl hi
  · show IsPreconnected (circleSet F.meridianSystem)ᶜ
    refine key h₁ h₃ (F.disjoint_longitudeSystem hε (by linarith)) (isPreconnected_compl_grid F
      (f := fun _ => 0) (d := fun _ => 0) (fun _ => rfl) (by simp) continuous_const
      (fun _ _ => ⟨0, by simp⟩) hzero) ?_ ?_
    · rw [F.circleSet_meridianSystem]
      exact union_subset_union_right _ subset_union_left
    · rw [F.circleSet_meridianSystem, F.circleSet_longitudeSystem]
      exact union_subset (subset_union_left.trans subset_union_right) (union_subset
        (subset_union_right.trans subset_union_right) (subset_union_right.trans subset_union_left))
  · show IsPreconnected (circleSet (F.middleSystem hε hε'))ᶜ
    refine key h₂ h₁ F.disjoint_meridianSystem (isPreconnected_compl_grid F
      (f := fun s => ε * Real.sin s) (d := diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num)
        hε hε' (3 / 10)) (fun s => by simp) (fun s => ?_)
      (contDiff_diagonalHeight _ _ hε hε' _).continuous
      (fun u m => ⟨-m, by
        rw [diagonalHeight_add_intCast]
        push_cast
        ring⟩) (diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hr)) ?_ ?_
    · rw [abs_mul, abs_of_pos hε]
      nlinarith [hsin s]
    · rw [F.circleSet_middleSystem]
      exact union_subset_union_right _ subset_union_right
    · rw [F.circleSet_middleSystem, F.circleSet_meridianSystem]
      exact union_subset (subset_union_left.trans subset_union_right) (union_subset
        (subset_union_right.trans subset_union_left) (subset_union_right.trans subset_union_right))
  · show IsPreconnected (circleSet (F.longitudeSystem ε))ᶜ
    refine key h₃ h₁ F.disjoint_meridianSystem (isPreconnected_compl_grid F
      (f := fun s => 2 * ε * Real.sin (s - π / 3)) (d := fun _ => 0) (fun s => ?_) (fun s => ?_)
      continuous_const (fun _ _ => ⟨0, by simp⟩) hzero) ?_ ?_
    · simp only [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi]
    · rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [hsin (s - π / 3)]
    · rw [F.circleSet_longitudeSystem]
      exact union_subset_union_right _ subset_union_right
    · rw [F.circleSet_longitudeSystem, F.circleSet_meridianSystem]
      exact union_subset (subset_union_left.trans subset_union_right) (union_subset
        (subset_union_right.trans subset_union_left) (subset_union_right.trans subset_union_right))

/-- **Small widths exist.**  A frame with an admissible coarse picture has admissible quadruples of
every small width. -/
theorem exists_width [Nonempty S] (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) :
    ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S), ∃ ε₀ > 0,
      ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ε < 1 / 16 ∧ ε ≤ F.radius / 2 ∧
        ∃ (hs : F.IsSmall Q K circ lo hi ch q hε hε')
          (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ),
          (F.quadruple hs hS hc).IsAdmissible := by
  have hr := F.radius_pos
  obtain ⟨Q, K, circ, lo, hi, ch, q, -, hfar, ε₁, hε₁, hsm⟩ := F.exists_isSmall
    (finite_singleton F.base) rfl (singleton_subset_iff.2
      ⟨mem_univ _, fun h => h.elim F.base_notMem F.base_notMem_coarse⟩)
  obtain ⟨ε₂, hε₂, hadm⟩ := F.exists_admissible (hS := hS) hfar hcoarse
  refine ⟨Q, K, circ, lo, hi, ch, q, min (min ε₁ ε₂) (min (1 / 16) (F.radius / 2)),
    by positivity, fun ε hε hε' hlt => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hlt
  have hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ := fun i =>
    isPreconnected_families F hε hε' (by linarith) h₄.le
  exact ⟨h₃, h₄.le, hsm ε hε hε' h₁, hc, (hadm ε hε hε' h₂ _ hc).1⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
