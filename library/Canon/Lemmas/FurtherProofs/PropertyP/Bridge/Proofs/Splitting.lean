/-
Holes with one more sheet are taken apart.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.SheetPairCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShiftedHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# Taking holes apart

The hole along the fibre of a map which turns once more in a collar is taken apart, if the numbers
obey the laws for two sheets.

## Main result

* `FurtherProofs.PropertyP.splitsHoles`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Increasing times for the members of a list. -/
private theorem exists_times {α : Type*} (l : List α) {c d : ℝ} (h : c < d) :
    ∃ L : List (ℝ × α), L.map Prod.snd = l ∧ L.Pairwise (fun h h' => h.1 < h'.1) ∧
      ∀ h ∈ L, h.1 ∈ Ioo c d := by
  induction l generalizing c with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons x l ih =>
    obtain ⟨t, ht, ht'⟩ := exists_between h
    obtain ⟨L, h1, h2, h3⟩ := ih ht'
    refine ⟨(t, x) :: L, by simp [h1], List.pairwise_cons.2 ⟨fun h hh => (h3 h hh).1, h2⟩, ?_⟩
    exact List.forall_mem_cons.2 ⟨⟨ht, ht'⟩, fun h hh => ⟨ht.trans (h3 h hh).1, (h3 h hh).2⟩⟩

/-- **The law for holes with one more sheet** follows from those for two sheets. -/
theorem splitsHoles {n : Counting} (hn : IsInvariant n) (hn' : ResolvesCrossings n)
    (hn'' : HidesFolds n) : SplitsHoles n := by
  intro N _ _ _ _ _ _ o S _ _ _ _ _ _ a b A B G J ρ g μ ν h L L' t t₁ t₂ E₁ E₂ hE hL hL' H H'
  have hG : IsCircleMap G := (H.hole (t, G) (by simp)).2
  have hE₁ : IsCircleMap E₁ := (H'.hole (t₁, E₁) (by simp)).2
  have hE₂ : IsCircleMap E₂ := (H'.hole (t₂, E₂) (by simp)).2
  obtain ⟨hA, hB⟩ : IsCircleMap A ∧ IsCircleMap B := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hE₁, hE₂⟩, ⟨hE₂, hE₁⟩]
  obtain ⟨J', E, h1, h2, ⟨φ, p1, p2, p3⟩, ψ, Z, q1, q2, q3, q4, q5⟩ := h.exists_isSheetPair hA hB hG
  have hg : IsCrossing g fun s => b (J' (s, 0)) := by simpa only [h2] using h.isCrossing
  obtain ⟨oS⟩ := h.isCollar.nonempty_orientation h.lt_pi.le hA.contMDiff o
  -- the order of the two holes
  obtain ⟨η, W, hη, w1, w2, w3⟩ : ∃ (η : ℝ) (W : (N → ℂ) → List (ℝ × (N → ℂ))), (η = 1 ∨ η = -1) ∧
      (∀ X, (W X).Perm [(1 / 2 - η / 10, X), (1 / 2, B)]) ∧
      (∀ X, (W X).Pairwise fun h h' => h.1 < h'.1) ∧ (W A).map Prod.snd = [E₁, E₂] := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, fun X => [(1 / 2 - 1 / 10, X), (1 / 2, E₂)], .inl rfl, fun X => .refl _,
        fun X => by norm_num, rfl⟩
    · exact ⟨-1, fun X => [(1 / 2, E₁), (1 / 2 - -1 / 10, X)], .inr rfl, fun X => .swap _ _ _,
        fun X => by norm_num, rfl⟩
  have hτ : 1 / 2 - η / 10 ∈ Ioo (1 / 10 : ℝ) (9 / 10) ∧ 1 / 2 - η / 10 ≠ 1 / 2 := by
    rcases hη with rfl | rfl <;> norm_num
  -- the other holes
  obtain ⟨L₀, l1, l2, l3⟩ := exists_times (L.map Prod.snd) (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨L₁, l4, l5, l6⟩ := exists_times (L'.map Prod.snd) (show (9 / 10 : ℝ) < 1 by norm_num)
  have hK : ∀ h ∈ L₀ ++ L₁, h.1 ∉ Ioo (1 / 10 : ℝ) (9 / 10) := fun h hh h' =>
    (List.mem_append.1 hh).elim (fun hh => (l3 h hh).2.not_gt h'.1) fun hh =>
      (l6 h hh).1.not_gt h'.2
  have hS : ∀ W : List (ℝ × (N → ℂ)), (∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) ∧ IsCircleMap h.2) →
      IsStack a b (L₀ ++ (W ++ L₁)) := fun W hW => by
    refine ⟨H.left, H.right, fun h hh => ?_⟩
    rcases List.mem_append.1 hh with hh | hh
    · obtain ⟨h', h3, h4⟩ := List.mem_map.1 (l1 ▸ List.mem_map_of_mem (f := Prod.snd) hh)
      exact ⟨⟨(l3 h hh).1.le, (l3 h hh).2.trans (by norm_num)⟩, h4 ▸ (H.hole h' (by simp [h3])).2⟩
    rcases List.mem_append.1 hh with hh | hh
    · exact ⟨⟨by linarith [(hW h hh).1.1], by linarith [(hW h hh).1.2]⟩, (hW h hh).2⟩
    · obtain ⟨h', h3, h4⟩ := List.mem_map.1 (l4 ▸ List.mem_map_of_mem (f := Prod.snd) hh)
      exact ⟨⟨by linarith [(l6 h hh).1], (l6 h hh).2⟩, h4 ▸ (H.hole h' (by simp [h3])).2⟩
  have hP : ∀ W : List (ℝ × (N → ℂ)), (∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10)) →
      W.Pairwise (fun h h' => h.1 < h'.1) →
      (L₀ ++ (W ++ L₁)).Pairwise fun h h' => h.1 < h'.1 := fun W hW hW' => by
    refine List.pairwise_append.2 ⟨l2, List.pairwise_append.2 ⟨hW', l5, fun h hh h' hh' =>
      (hW h hh).2.trans (l6 h' hh').1⟩, fun h hh h' hh' => (l3 h hh).2.trans ?_⟩
    exact (List.mem_append.1 hh').elim (fun hh' => (hW h' hh').1) fun hh' =>
      lt_trans (by norm_num) (l6 h' hh').1
  have hQ : ∀ W : List (ℝ × (N → ℂ)), (L₀ ++ (W ++ L₁)).Perm (W ++ (L₀ ++ L₁)) := fun W =>
    List.perm_append_comm_assoc _ _ _
  have m0 : ∀ X : N → ℂ, IsCircleMap X → ∀ h ∈ [((1 / 2 : ℝ), X)],
      h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) ∧ IsCircleMap h.2 := fun X hX => by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by norm_num, hX⟩
  have m1 : ∀ X : N → ℂ, IsCircleMap X → ∀ h ∈ W X,
      h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) ∧ IsCircleMap h.2 := fun X hX h hh => by
    have h3 := (w1 X).mem_iff.1 hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl
    exacts [⟨hτ.1, hX⟩, ⟨by norm_num, hB⟩]
  -- the stacks
  have S₁ := hS _ (m0 G hG)
  have S₂ := hS _ (m0 (fun y => -(E y * B y)) ⟨(h1.left.mul hB).contMDiff.neg, fun y => by
    rw [norm_neg, (h1.left.mul hB).norm_eq_one]⟩)
  have S₃ := hS _ (m1 E h1.left)
  have S₄ := hS _ (m1 A hA)
  have r1 : H.IsReplaceable n S₁ := H.isReplaceable_of_map_snd hn S₁ (by simp [l1, l4]) hL
    (hP _ (fun h hh => (m0 G hG h hh).1) (List.pairwise_singleton _ _))
  have r2 : S₁.IsReplaceable n S₂ := (S₁.isReplaceable_of_path hn S₂ (hQ _) (hQ _) (by norm_num)
    (fun h hh h' => hK h hh (h' ▸ by norm_num)) q1 q2 q3 (fun s hs y hy _ => q5 s hs y hy)
    fun y hy s _ s' _ h0 => by simpa [q4 y hy] using h0).1
  have r3 : S₂.IsReplaceable n S₃ := (h1.isReplaceable_of_hidesFolds hn hn' hn'' oS
    (by linarith [Real.pi_lt_d2]) hg hη hK S₂ S₃ (hQ _) ((hQ _).trans ((w1 E).append_right _))).1
  have r4 : S₃.IsReplaceable n S₄ := (S₃.isReplaceable_of_path hn S₄
    (K := (1 / 2, B) :: (L₀ ++ L₁)) ((hQ _).trans ((w1 E).append_right _))
    ((hQ _).trans ((w1 A).append_right _)) (by linarith [hτ.1.1]) (List.forall_mem_cons.2
      ⟨hτ.2.symm, fun h hh h' => hK h hh (h' ▸ hτ.1)⟩) p1 p2 isClosed_empty
    (fun _ _ _ hy => hy.elim) fun y _ s hs s' hs' h0 => (p3 s' hs' y).2 ((p3 s hs y).1 h0)).1
  have r5 : S₄.IsReplaceable n H' := S₄.isReplaceable_of_map_snd hn H' (by simp [l1, l4, w3])
    (hP _ (fun h hh => (m1 A hA h hh).1) (w2 A)) hL'
  intro f hf
  exact r1.trans (r2.trans (r3.trans (r4.trans r5))) hf

end FurtherProofs.PropertyP
