/-
Points of thin ribbons about loops reach the vertex beside two families of circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.ThinRibbon

/-!
# Points that reach the vertex

Two closed sets cross some loops at a point of a closed surface at their middles only.  Then in a
thin ribbon about the loops the points of a third closed set, which the two miss, are joined to the
vertex of the loops beside the two sets.

## Main results

* `FurtherProofs.ContactClass.IsLoopSystem.eventually_exists_isPreconnected`: ways to the vertex.
-/

open Set Function Filter Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {κ : Type*} [Finite κ]
  {g : κ → ℝ → S} {w : S} {χ : ℂ → S} {a : κ × Bool → ℂ} {T : κ → ℝ × ℝ → S} {m n : κ → ℝ}
  {A B C V : Set S} {ε ρ : ℝ} {f : S → ℝ}

/-- **Ways to the vertex** in thin ribbons. -/
theorem IsLoopSystem.eventually_exists_isPreconnected (h : IsLoopSystem (E := ℂ) g w χ a T)
    (hA : IsLoopCut g T m A) (hB : IsLoopCut g T n B)
    (hf : IsSurfaceRibbon (E := ℂ) T (⋃ i, g i '' Icc 0 1) V ε ρ f) (hρ : 0 < ρ) (hε : 0 < ε)
    (hC : IsClosed C) (hCA : Disjoint C (A ∪ B)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ V ∩ C, f x ≤ t →
      ∃ D ⊆ {x ∈ V | f x ≤ t} \ (A ∪ B), IsPreconnected D ∧ x ∈ D ∧ w ∈ D := by
  obtain ⟨φ, r, hφ, hφT, -⟩ := h.exists_isCrossing hf hρ hε hA
  have hhalf : ∀ i, g i (1 / 2) ∈ A := fun i => by
    rw [h.apply_half i]
    exact (hA.eventually_mem_iff i).self_of_nhds.2 (by simp)
  have hφg : ∀ i, φ i (1 / 2, 0) = g i (1 / 2) := fun i => by
    rw [hφT i _ (by simpa [middleSquare] using hφ.pos.le), h.apply_half]
    simp
  have hΓA : ∀ z ∈ ⋃ i, g i '' Icc 0 1, z ∈ A ∪ B → ∃ i, z = g i (1 / 2) := fun z hz hzA => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
    exact ⟨i, congrArg (g i) (hzA.elim (hA.eq_half i u hu) (hB.eq_half i u hu))⟩
  have h0 : ((1 / 2 : ℝ), (0 : ℝ)) ∈ middleSquare r := by simpa [middleSquare] using hφ.pos.le
  -- squares that the third set misses
  obtain ⟨η, hηC, hη⟩ : ∃ η, (∀ i, middleSquare η ⊆ {p | φ i p ∉ C}) ∧ η ∈ Ioo 0 r :=
    ((eventually_all.2 fun i => eventually_middleSquare_subset
      (((φ i).continuousAt (hφ.subset_source i h0)).eventually (hC.isOpen_compl.mem_nhds fun h1 =>
        disjoint_left.1 hCA h1 (Or.inl (hφg i ▸ hhalf i))))).and (Ioo_mem_nhdsGT hφ.pos)).exists
  have hmid : ∀ i, g i (1 / 2) ∈ lineStrips φ r η := fun i =>
    mem_iUnion.2 ⟨i, (1 / 2, 0), by simpa using ⟨hφ.pos, hη.1⟩, hφg i⟩
  have hsub : (A ∪ B) ∩ ⋃ i, g i '' Icc 0 1 ⊆ lineStrips φ r η := fun x hx => by
    obtain ⟨i, rfl⟩ := hΓA x hx.2 hx.1
    exact hmid i
  filter_upwards [hf.eventually_mem hε (hA.isClosed.union hB.isClosed)
    (hφ.isOpen_lineStrips hη.2.le) hsub, Ioo_mem_nhdsGT (lt_min hη.1 hε)] with t hAt ht x hx hxt
  have hxO : x ∉ lineStrips φ r η := fun h1 => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h1
    have h2 : p ∈ middleSquare r := ⟨le_of_lt hp.1, (le_of_lt hp.2).trans hη.2.le⟩
    rw [(hφ.apply_square i p h2).2] at hxt
    exact hηC i ⟨hxt.trans (ht.2.le.trans (min_le_left _ _)), le_of_lt hp.2⟩ hx.2
  -- down to a leg and along it
  have hleg : ∀ y ∈ ⋃ i, g i '' Icc 0 1, y ∉ lineStrips φ r η →
      ∃ D ⊆ {x ∈ V | f x ≤ t} \ (A ∪ B), IsPreconnected D ∧ y ∈ D ∧ w ∈ D := fun y hy hyO => by
    obtain ⟨D, hD, hDc, hyD, hwD⟩ := h.exists_leg hA hy fun h1 => hyO (hsub ⟨Or.inl h1, hy⟩)
    refine ⟨D, fun z hz => ⟨⟨hf.subset (hD hz).1, ((hf.eq_zero_iff z (hf.subset (hD hz).1)).2
      (hD hz).1).trans_le ht.1.le⟩, fun h1 => (hD hz).2 ?_⟩, hDc, hyD, hwD⟩
    obtain ⟨i, rfl⟩ := hΓA z (hD hz).1 h1
    exact hhalf i
  rcases (hf.nonneg x).eq_or_lt with h1 | h1
  · exact hleg x ((hf.eq_zero_iff x hx.1).1 h1.symm) hxO
  · obtain ⟨D, hD, hDc, hxD, hDf, y, hy, hy0⟩ := hφ.exists_way_compl hf
      (ht.2.trans_le ((min_le_left _ _).trans hη.2.le)) (ht.2.le.trans (min_le_right _ _)) hx.1 h1
      hxt ⟨le_rfl, ht.1.le⟩ hη.2.le hxO
    obtain ⟨E, hE, hEc, hyE, hwE⟩ := hleg y ((hf.eq_zero_iff y (hD hy).1).1 hy0) (hD hy).2
    refine ⟨D ∪ E, union_subset (fun z hz => ?_) hE, hDc.union y hy hyE hEc, Or.inl hxD, Or.inr hwE⟩
    have hzt : f z ≤ t := (hDf z hz).2.trans (max_le hxt ht.1.le)
    exact ⟨⟨(hD hz).1, hzt⟩, fun h2 => (hD hz).2 (hAt z ⟨(hD hz).1, h2⟩ hzt)⟩

end FurtherProofs.ContactClass
