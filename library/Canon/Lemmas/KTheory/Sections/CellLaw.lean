/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.CellDecomposition
import Canon.Lemmas.KTheory.Sections.WallSigns

/-!
# Translations on classes of cells

A translation that keeps cells commutes with the boundaries between them.  If the classes of the
cells are identified with one group by signs as boundaries, a law by which the translation moves
the classes of one cell holds on the faces that it keeps.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_cellBoundary`: the boundaries.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_cellClass`: the law on the faces.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

namespace IsBundleMapAlong

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [T2Space X] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {φ : G →* G} {e : X ≃ₜ X} {F : P → P} {ι : Type*} [DecidableEq ι]
  {C : Finset ι → SubMulAction G X}

omit [DecidableEq ι] in
/-- A translation commutes with the boundary between two cells that it keeps. -/
theorem pullK_cellBoundary (hb : IsBundleMapAlong φ τ τ e F) (hφ : Continuous φ) {r c : Finset ι}
    (hr : Set.MapsTo e (C r : Set X) (C r)) (hrpre : ∀ x, e x ∈ C r → x ∈ C r)
    (hc : Set.MapsTo e (C c : Set X) (C c)) (hcpre : ∀ x, e x ∈ C c → x ∈ C c) (a : ℕ)
    (x : τ.PartK (C r) (a + 1)) :
    hb.pullK hφ hc (isProperMap_restrict_homeomorph e hc hcpre) a (τ.cellBoundary C a r c x) =
      τ.cellBoundary C a r c
        (hb.pullK hφ hr (isProperMap_restrict_homeomorph e hr hrpre) (a + 1) x) := by
  classical
  by_cases hcut : IsCut (C c) (C c ⊔ C r) (C r) ∧ LocallyCompactSpace ↥(C c ⊔ C r)
  · have := hcut.2
    rw [cellBoundary_eq _ hcut.1, cellBoundary_eq _ hcut.1]
    exact hb.pullK_boundary hφ hcut.1 hcut.1
      (fun _ hx => hx.imp (fun hx => hc hx) fun hx => hr hx) hc hr
      (isProperMap_restrict_homeomorph e _ fun z hz => hz.imp (hcpre z) (hrpre z)) _ _ a x
  · have h0 : τ.cellBoundary C a r c = 0 := dif_neg hcut
    rw [h0, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]

/-- **The law of a translation passes to the faces that it keeps.** -/
theorem pullK_cellClass (hb : IsBundleMapAlong φ τ τ e F) (hφ : Continuous φ) {w : ι}
    (hfix : ∀ Q, w ∈ Q → Set.MapsTo e (C Q : Set X) (C Q))
    (hpre : ∀ Q, w ∈ Q → ∀ x, e x ∈ C Q → x ∈ C Q) {s : Finset ι → ι → ℤ}
    (hs : ∀ Q i, s Q i * s Q i = 1) {M : Type*} [AddCommGroup M]
    {E : ∀ Q a, M →+ τ.PartK (C Q) a} {v : Finset ι} {d : ℕ}
    (hbd : ∀ Q i, i ∉ Q → insert i Q ⊆ v → ∀ m,
      τ.cellBoundary C (d + Q.card) (insert i Q) Q (E (insert i Q) (d + Q.card + 1) m) =
        s Q i • E Q (d + Q.card) m)
    (hw : w ∈ v) {μ : M → M}
    (hv : ∀ m, hb.pullK hφ (hfix v hw) (isProperMap_restrict_homeomorph e _ (hpre v hw))
      (d + v.card) (E v (d + v.card) m) = E v (d + v.card) (μ m))
    (Q : Finset ι) (hQ : Q ⊆ v) (hwQ : w ∈ Q) (a : ℕ) (ha : a = d + Q.card) (m : M) :
    hb.pullK hφ (hfix Q hwQ) (isProperMap_restrict_homeomorph e _ (hpre Q hwQ)) a (E Q a m) =
      E Q a (μ m) := by
  induction hk : v.card - Q.card generalizing Q a m with
  | zero =>
    obtain rfl : Q = v := Finset.eq_of_subset_of_card_le hQ (by omega)
    subst ha
    exact hv m
  | succ k ih =>
    obtain ⟨i, hi, hiQ⟩ : ∃ i ∈ v, i ∉ Q := by
      by_contra hn
      push Not at hn
      have := Finset.card_le_card hn
      omega
    subst ha
    have hsub : insert i Q ⊆ v := Finset.insert_subset hi hQ
    have hcard := Finset.card_insert_of_notMem hiQ
    have hE : ∀ m, E Q (d + Q.card) m = s Q i • τ.cellBoundary C (d + Q.card) (insert i Q) Q
        (E (insert i Q) (d + Q.card + 1) m) := fun m => by
      rw [hbd Q i hiQ hsub m, smul_smul, hs, one_smul]
    rw [hE, hE, map_zsmul, hb.pullK_cellBoundary hφ (hfix _ (Finset.mem_insert_of_mem hwQ))
      (hpre _ (Finset.mem_insert_of_mem hwQ)) (hfix Q hwQ) (hpre Q hwQ),
      ih (insert i Q) hsub (Finset.mem_insert_of_mem hwQ) (d + Q.card + 1) (by omega) m (by omega)]

end IsBundleMapAlong

/-- With a sign as boundary from a facet of the cell without walls, the class of that cell is the
signed boundary of the class of the facet. -/
theorem cellClass_eq_smul_boundary {G X H P : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
    {ι : Type*} [DecidableEq ι] {C : Finset ι → SubMulAction G X} {w : ι} {ε : ℤ}
    (hε : ε * ε = 1) {M : Type*} [AddCommGroup M] {E : ∀ Q a, M →+ τ.PartK (C Q) a} {a : ℕ}
    (hbd : ∀ m, τ.cellBoundary C a (insert w ∅) ∅ (E (insert w ∅) (a + 1) m) = ε • E ∅ a m)
    (hcut : IsCut (C ∅) (C ∅ ⊔ C {w}) (C {w})) [LocallyCompactSpace ↥(C ∅ ⊔ C {w})] (m : M) :
    E ∅ a m = ε • hcut.boundary a (E {w} (a + 1) m) := by
  have h := hbd m
  rw [insert_empty_eq, cellBoundary_eq _ hcut] at h
  rw [h, smul_smul, hε, one_smul]

end KTheory.CompactOperatorBundle
