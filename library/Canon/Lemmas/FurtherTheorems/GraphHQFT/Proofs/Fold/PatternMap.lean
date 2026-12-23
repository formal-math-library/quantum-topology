/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarPieces

/-!
# Homeomorphisms of closed patterns

Triangles of a closed pattern that are glued where those of another one are make a homeomorphic
space.

## Main results

* `FieldTheoryResults.DeltaSurface.IsClosedPattern.exists_homeomorph`
-/

open Function
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.DeltaSurface.IsClosedPattern

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {n : ℕ}
  {tri : Fin n → C(stdSimplex ℝ (Fin 3), S)} {tri' : Fin n → C(stdSimplex ℝ (Fin 3), S')}
  {positive positive' : Fin n → Bool} {mate mate' : Fin n × Fin 3 → Fin n × Fin 3}

/-- Patterns whose triangles meet in the same points have the same gluing. -/
theorem mate_eq (H : IsClosedPattern tri positive mate) (H' : IsClosedPattern tri' positive' mate')
    (h : ∀ i q i' q', tri i q = tri i' q' → tri' i q = tri' i' q') : mate' = mate := by
  funext ⟨i, k⟩
  let q : stdSimplex ℝ (Fin 2) := ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num⟩
  have hq : ∀ k j : Fin 3, stdSimplex.map k.succAbove q j = 0 → j = k := by
    intro k j hj
    by_contra hne
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hne
    have hm : (0 : ℝ) = 1 / 2 := hj.symm.trans (stdSimplex.map_succAbove_apply k q m)
    norm_num at hm
  have h₀ : ∀ k : Fin 3, stdSimplex.map k.succAbove q k = 0 := fun k =>
    stdSimplex.map_succAbove_apply_self k q
  rcases eq_or_eq_mate H'.mate_mate (Finset.card_le_one.2 fun a ha b hb => by
    rw [Finset.mem_filter] at ha hb
    exact (hq k a ha.2).trans (hq k b hb.2).symm)
      (H'.glued (i, _) (_, _) (h _ _ _ _ (H.tri_edge (i, k) q))) with ⟨hi, hx⟩ | ⟨k', hk, hi, hx⟩
  · exact absurd (Prod.ext hi.symm (hq k _ ((congrArg (fun x : stdSimplex ℝ (Fin 3) =>
      x (mate (i, k)).2) hx).trans (h₀ _)))) (H.mate_ne (i, k))
  · obtain rfl := hq _ _ hk
    refine Prod.ext hi.symm (hq _ _ ((congrArg (fun x : stdSimplex ℝ (Fin 3) =>
      x (mate' (i, k')).2) hx).trans ?_))
    dsimp only
    rw [map_perm_apply, ← hk]
    refine congrArg _ ((Equiv.symm_apply_eq _).2 (FieldTheoryResults.Orbifold.edgeTransfer_self _ _).symm)

/-- The triangles of a closed pattern in another order. -/
theorem renumber (H : IsClosedPattern tri positive mate) {m : ℕ} (σ : Fin m ≃ Fin n) :
    IsClosedPattern (fun i => tri (σ i)) (fun i => positive (σ i))
      fun a => (σ.symm (mate (σ a.1, a.2)).1, (mate (σ a.1, a.2)).2) where
  mate_mate a := by simp [H.mate_mate]
  mate_ne a h := H.mate_ne (σ a.1, a.2) (Prod.ext
    ((σ.symm_apply_eq).1 (congrArg Prod.fst h)) (congrArg Prod.snd h :))
  tri_edge a q := by simpa using H.tri_edge (σ a.1, a.2) q
  direction a := by simpa using H.direction (σ a.1, a.2)
  glued z z' h := by
    have key : ∀ y y', EqvGen (EdgeStep mate) y y' → EqvGen (EdgeStep fun a : Fin m × Fin 3 =>
        (σ.symm (mate (σ a.1, a.2)).1, (mate (σ a.1, a.2)).2)) (σ.symm y.1, y.2)
          (σ.symm y'.1, y'.2) := by
      intro y y' e
      induction e with
      | rel y y' hy =>
        obtain ⟨k, q, hx, rfl⟩ := hy
        exact .rel _ _ ⟨k, q, hx, by simp⟩
      | refl y => exact .refl _
      | symm y y' _ ih => exact ih.symm _ _
      | trans y y' y'' _ _ ih ih' => exact ih.trans _ _ _ ih'
    simpa using key _ _ (H.glued (σ z.1, z.2) (σ z'.1, z'.2) h)
  surjective p := by
    obtain ⟨i, q, h⟩ := H.surjective p
    exact ⟨σ.symm i, q, by simpa using h⟩

/-- **Triangles that are glued where those of another pattern are** make a homeomorphic space. -/
theorem exists_homeomorph [T2Space S] [T2Space S'] (H : IsClosedPattern tri positive mate)
    (H' : IsClosedPattern tri' positive' mate')
    (h : ∀ i q i' q', tri i q = tri i' q' → tri' i q = tri' i' q') :
    ∃ e : S ≃ₜ S', ∀ i q, e (tri i q) = tri' i q := by
  obtain rfl := H.mate_eq H' h
  have h' : ∀ z z', EqvGen (EdgeStep mate') z z' → tri z.1 z.2 = tri z'.1 z'.2 := by
    intro z z' e
    induction e with
    | rel z z' hz =>
      obtain ⟨k, q, hx, rfl⟩ := hz
      rw [hx]
      exact H.tri_edge (z.1, k) q
    | refl z => rfl
    | symm z z' _ ih => exact ih.symm
    | trans z z' z'' _ _ ih ih' => exact ih.trans ih'
  let π : C((_ : Fin n) × stdSimplex ℝ (Fin 3), S) :=
    ⟨fun z => tri z.1 z.2, continuous_sigma fun i => (tri i).continuous⟩
  let π' : C((_ : Fin n) × stdSimplex ℝ (Fin 3), S') :=
    ⟨fun z => tri' z.1 z.2, continuous_sigma fun i => (tri' i).continuous⟩
  have hs : Surjective π := fun p => by
    obtain ⟨i, q, rfl⟩ := H.surjective p
    exact ⟨⟨i, q⟩, rfl⟩
  have hs' : Surjective π' := fun p => by
    obtain ⟨i, q, rfl⟩ := H'.surjective p
    exact ⟨⟨i, q⟩, rfl⟩
  have hπ : Topology.IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous hs
  have hf : FactorsThrough π' π := fun z z' e => h _ _ _ _ e
  obtain ⟨f, hm⟩ : ∃ f : C(S, S'), ∀ z, f (π z) = π' z :=
    ⟨hπ.lift π' hf, DFunLike.congr_fun (hπ.lift_comp π' hf)⟩
  have : CompactSpace S := ⟨by rw [← hs.range_eq]; exact isCompact_range π.continuous⟩
  refine ⟨f.continuous.homeoOfEquivCompactToT2 (f := .ofBijective f ⟨fun p p' e => ?_,
    fun p => ?_⟩), fun i q => hm ⟨i, q⟩⟩
  · obtain ⟨z, rfl⟩ := hs p
    obtain ⟨z', rfl⟩ := hs p'
    rw [hm, hm] at e
    exact h' (z.1, z.2) (z'.1, z'.2) (H'.glued (z.1, z.2) (z'.1, z'.2) e)
  · obtain ⟨z, rfl⟩ := hs' p
    exact ⟨π z, hm z⟩

end FieldTheoryResults.DeltaSurface.IsClosedPattern

end
