import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Proofs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainSystems
import Canon.Surface.Wajnryb.Proofs.CurveCover
import Canon.Surface.Wajnryb.Proofs.Push.Swap
import Canon.Surface.Wajnryb.Proofs.Stabiliser.CurveAction

/-!
# Injectivity over the complex of cut systems

In genus three and more every simple move leaves a class in common and every cell has a class
common to all its vertices, so lifts of curves are transported along walks. The twists about
curves disjoint from the first keep the standard lift: those of odd label fix the system of the
odd curves, and one of even label `2 k` fixes the system of the odd curves before it and the even
ones from it on, reached through systems that contain the first curve.

## Main results

* `FurtherProofs.DInvariant.Surface.CutSystem.exists_mem_of_adj`,
  `FurtherProofs.DInvariant.Surface.CutSystem.exists_common_of_mem_cells`
* `FurtherProofs.DInvariant.Surface.Wajnryb.Relations.injective_of_data` -/

open Braid Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

namespace CutSystem

open _root_.Surface.CutSystem

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

/-- In genus two and more adjacent cut systems have a class in common. -/
theorem exists_mem_of_adj (hg : 2 ≤ g) {s t : CutSystem X g} (h : (moveGraph X g).Adj s t) :
    ∃ a ∈ s.curves, a ∈ t.curves := by
  obtain ⟨A, a, b, ha, -, -, hs, ht, -⟩ := h
  have hfin : A.Finite := s.finite_curves.subset (hs ▸ subset_insert a A)
  have hc := s.ncard_curves
  rw [hs, ncard_insert_of_notMem ha hfin] at hc
  obtain ⟨k, hk⟩ := (ncard_pos hfin).1 (by omega : 0 < A.ncard)
  exact ⟨k, hs ▸ mem_insert_of_mem a hk, ht ▸ mem_insert_of_mem b hk⟩

/-- In genus three and more every cell has a class common to all its vertices. -/
theorem exists_common_of_mem_cells (hg : 3 ≤ g) {s : CutSystem X g}
    {p : (moveGraph X g).Walk s s} (hp : p ∈ cells X g s) :
    ∃ a, ∀ t ∈ p.support, a ∈ t.curves := by
  have key : ∀ (A : Set (CurveClass X)) {l : List (CutSystem X g)}, 0 < A.ncard → p.support = l →
      (∀ t ∈ l, A ⊆ t.curves) → ∃ a, ∀ t ∈ p.support, a ∈ t.curves := fun A l hA hl h => by
    obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero hA.ne'
    exact ⟨a, fun t ht => h t (hl ▸ ht) ha⟩
  rcases hp with ⟨t, u, ⟨A, x, y, z, hA, hs, ht, hu, -⟩, hsup⟩ |
    ⟨t, u, v, ⟨A, x, x', y, y', hA, hs, ht, hu, hv, -⟩, hsup⟩ |
    ⟨w, ⟨A, x, hA, h0, h1, h2, h3, h4, -⟩, hw, hsup⟩
  · refine key A (by omega) hsup fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [hs, ht, hu, subset_insert]
  · refine key A (by omega) hsup fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp only [hs, ht, hu, hv] <;> exact (subset_insert _ _).trans (subset_insert _ _)
  · refine key A (by omega) hsup fun r hr => ?_
    rw [← hw] at hr
    simp only [List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨i, rfl⟩ | rfl
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1] <;>
        first
        | exact (subset_insert _ _).trans (subset_insert _ _)
        | (simp only [Fin.reduceFinMk, h2, h3, h4]; exact (subset_insert _ _).trans (subset_insert _ _))
    · rw [h0]; exact (subset_insert _ _).trans (subset_insert _ _)

end CutSystem

namespace Wajnryb

open _root_.Surface.Wajnryb

private theorem braid_two :
    let S : Fin 5 → BraidGroup 6 := fun i => BraidGroup.σ i
    let q := S 0 * S 1 * S 2 * S 0 * S 1 * S 0
    let a := S 0 * (S 2)⁻¹ * (S 3)⁻¹
    S 1 = a * (q⁻¹ * S 3 * q) * a⁻¹ := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

variable {g : ℕ} {G : Type*} [Group G] {x : ℕ → G}

/-- The second twist is a word in the others and the swap. -/
theorem Relations.two_eq (R : Relations g x) :
    x 2 = x 1 * (x 3)⁻¹ * (x 4)⁻¹ * ((swapWord x)⁻¹ * x 4 * swapWord x) *
      (x 1 * (x 3)⁻¹ * (x 4)⁻¹)⁻¹ := by
  have := R.three_le
  set φ := R.chainHom 0 5 (by omega)
  have hφ : ∀ i : Fin 5, φ (BraidGroup.σ i) = x (i.val + 1) := fun i =>
    (R.chainHom_σ 0 5 (by omega) i).trans (by rw [Nat.zero_add, add_comm])
  have e := congrArg φ braid_two
  simp only [map_mul, map_inv, hφ] at e
  simpa [swapWord] using e

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {c : ℕ → Set S}

omit [CompactSpace S] in
/-- The systems below that of the odd curves are reached through systems with the first curve. -/
theorem exists_walk_alternateSystem (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) :
    ∀ (n j : ℕ) (_ : j + n = g) (_ : 1 ≤ j) (hj : j ≤ g),
      ∃ p : (CutSystem.moveGraph S g).Walk (alternateSystem Sg hg hc (le_refl g))
          (alternateSystem Sg hg hc hj),
        ∀ s ∈ p.support,
          CurveClass.mk (c 1) (isSimpleClosedCurve_chain hc le_rfl (by omega)) ∈ s.curves
  | 0, j, hn, h1, hj => by
    obtain rfl : j = g := by omega
    refine ⟨.nil, fun s hs => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hs
    subst hs
    exact mem_alternateSystem.2 ⟨1, _, ⟨le_rfl, by omega, .inl ⟨by omega, 0, rfl⟩⟩, rfl⟩
  | n + 1, j, hn, h1, hj => by
    obtain ⟨p, hp⟩ := exists_walk_alternateSystem Sg hg hc n (j + 1) (by omega) (by omega)
      (by omega)
    refine ⟨p.concat (alternateSystem_adj Sg hg hc (j := j) (by omega)), fun s hs => ?_⟩
    simp only [SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hp s hs
    · exact mem_alternateSystem.2 ⟨1, _, ⟨le_rfl, by omega, .inl ⟨by omega, 0, rfl⟩⟩, rfl⟩

/-- **Injectivity.** With the covering data for the group of the first curve and the swap, a map
onto the mapping classes from a group with the relations is injective. -/
theorem Relations.injective_of_data (R : Relations g x)
    (hgen : Subgroup.closure (Set.range fun i : Fin (2 * g + 1) => x i) = ⊤)
    (Sg : ClosedOriented S g) (hg : 3 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (φ : G →* HomeoMod Sg.orientation (∅ : Set S))
    (D : CurveCover.Data φ (CutSystem.moveGraph S g) CutSystem.curves
      (CurveClass.mk (c 1) (isSimpleClosedCurve_chain hc le_rfl (by omega)))
      (alternateSystem Sg (by omega : 2 ≤ g) hc (le_refl g)) (curveGroup g x) (swapWord x)
      (skipMover x))
    (hswap : φ (swapWord x) • alternateSystem Sg (by omega : 2 ≤ g) hc (le_refl g) =
      alternateSystem Sg (by omega : 2 ≤ g) hc (le_refl g))
    (hfix : ∀ i ≤ 2 * g, (i = 0 ∨ Odd i) →
      φ (x i) • alternateSystem Sg (by omega : 2 ≤ g) hc (le_refl g) =
        alternateSystem Sg (by omega : 2 ≤ g) hc (le_refl g))
    (heven : ∀ k, 2 ≤ k → ∀ hk : k ≤ g,
      φ (x (2 * k)) • alternateSystem Sg (by omega : 2 ≤ g) hc (j := k - 1) (by omega) =
        alternateSystem Sg (by omega : 2 ≤ g) hc (j := k - 1) (by omega)) :
    Function.Injective φ := by
  set c₀ := CurveClass.mk (c 1) (isSimpleClosedCurve_chain hc le_rfl (by omega : 1 ≤ 2 * g))
  refine D.injective (CutSystem.isSimplyConnectedWith_cells_proved Sg.isOfType (by omega))
    (fun u p hp => CutSystem.exists_common_of_mem_cells hg hp) fun f₀ hf₀ h₀ => ?_
  refine ⟨(fun i => x i) '' {i | i ≤ 2 * g ∧ i ≠ 2} ∪ {swapWord x}, ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    set H := Subgroup.closure ((fun i => x i) '' {i | i ≤ 2 * g ∧ i ≠ 2} ∪ {swapWord x})
    have hm : ∀ k ≤ 2 * g, k ≠ 2 → x k ∈ H := fun k hk hk' =>
      Subgroup.subset_closure (.inl ⟨k, ⟨hk, hk'⟩, rfl⟩)
    by_cases hi : (i : ℕ) = 2
    · have hq : swapWord x ∈ H := Subgroup.subset_closure (.inr rfl)
      have h4 := hm 4 (by omega) (by omega)
      have ha := mul_mem (mul_mem (hm 1 (by omega) (by omega))
        (inv_mem (hm 3 (by omega) (by omega)))) (inv_mem h4)
      show x i ∈ H
      rw [hi, R.two_eq]
      exact mul_mem (mul_mem ha (mul_mem (mul_mem (inv_mem hq) h4) hq)) (inv_mem ha)
    · exact hm i (by omega) hi
  · rintro _ (⟨i, ⟨hi, hi2⟩, rfl⟩ | rfl)
    · have hmem : x i ∈ curveGroup g x := keepGroup_le_curveGroup <| by
        by_cases h0 : i = 0
        · exact h0 ▸ zero_mem_keepGroup
        by_cases h1 : i = 1
        · exact h1 ▸ one_mem_keepGroup
        exact mem_keepGroup (by omega) hi
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | hodd
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact D.isKept_of_walk hf₀ h₀ hmem
            (SimpleGraph.Walk.nil.copy rfl (hfix 0 (by omega) (.inl rfl)).symm)
            (by simpa using D.base_mem)
        have hk2 : 2 ≤ k := by omega
        obtain ⟨p, hp⟩ := exists_walk_alternateSystem Sg (by omega) hc (g - (k - 1)) (k - 1)
          (by omega) (by omega) (by omega)
        let τ : CutSystem.moveGraph S g →g CutSystem.moveGraph S g :=
          ⟨fun s => φ (x (k + k)) • s, fun h => CutSystem.adj_smul _ h⟩
        have hu : φ (x (k + k)) • alternateSystem Sg (by omega : 2 ≤ g) hc (j := k - 1)
            (by omega) = alternateSystem Sg (by omega : 2 ≤ g) hc (j := k - 1) (by omega) := by
          rw [← two_mul]; exact heven k hk2 (by omega)
        refine D.isKept_of_walk hf₀ h₀ hmem (p.append ((p.reverse.map τ).copy hu rfl))
          fun s hs => ?_
        rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_copy,
          SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse, List.mem_map] at hs
        rcases hs with hs | ⟨t, ht, rfl⟩
        · exact hp s hs
        · have := CutSystem.smul_mem_curves_smul (φ (x (k + k))) t
            (hp t (List.mem_reverse.1 ht))
          rwa [show φ (x (k + k)) • c₀ = c₀ from D.fixes _ hmem] at this
      · exact D.isKept_of_walk hf₀ h₀ hmem
          (SimpleGraph.Walk.nil.copy rfl (hfix i hi (.inr hodd)).symm)
          (by simpa using D.base_mem)
    · exact D.isKept_swap hf₀ h₀ hswap

end Wajnryb

end FurtherProofs.DInvariant.Surface
