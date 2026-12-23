/-
Lists of holes in which two sheets are joined or make a fold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleLists
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductHole

/-!
# Two sheets in a list of holes

Two neighbours in a list of holes, which are two sheets in a collar of a surface, can be replaced by
the hole along the fibre of their product, if the hole along the fibre of the quotient makes all
numbers zero.  This is so if the collar is large.

## Main results

* `FurtherProofs.PropertyP.IsSheetPair.replacesHoles`
* `FurtherProofs.PropertyP.IsSheetPair.hidesHoles`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : Counting} {a b : N → ℂ}
  {l l' w : List (N → ℂ)} {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → N} {B E : N → ℂ}
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [CompactSpace S]

/-- **Two neighbours in a list of holes are joined**, if the fold of the two sheets makes all
numbers zero. -/
theorem IsSheetPair.replacesHoles (hn : IsInvariant n) (hn' : ResolvesCrossings n)
    (h : IsSheetPair ρ g J B E) (hg : IsCrossing g fun s => b (J (s, 0)))
    (hw : w = [E, B] ∨ w = [B, E])
    (h0 : HidesHoles n a b (l ++ (fun y => -(conj (E y) * B y)) :: l')) :
    ReplacesHoles n a b (l ++ (w ++ l')) (l ++ (fun y => -(E y * B y)) :: l') ∧
      ReplacesHoles n a b (l ++ (fun y => -(E y * B y)) :: l') (l ++ (w ++ l')) := by
  obtain ⟨η, W, hη, hW, hW', hWp, rfl⟩ : ∃ (η : ℝ) (W : List (ℝ × (N → ℂ))), (η = 1 ∨ η = -1) ∧
      W.Perm [(1 / 2 - η / 10, E), (1 / 2, B)] ∧ (∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10)) ∧
      W.Pairwise (fun h h' => h.1 < h'.1) ∧ W.map Prod.snd = w := by
    rcases hw with rfl | rfl
    · exact ⟨1, [(1 / 2 - 1 / 10, E), (1 / 2, B)], .inl rfl, .refl _, by norm_num, by norm_num, rfl⟩
    · exact ⟨-1, [(1 / 2, B), (1 / 2 - -1 / 10, E)], .inr rfl, .swap _ _ _, by norm_num,
        by norm_num, rfl⟩
  refine replacesHoles_of_window hn (W' := [(1 / 2, fun y => -(E y * B y))]) hW' (by norm_num) hWp
    (List.pairwise_singleton _ _) fun {L₀ L₁} H H' e hK hP => ?_
  let V : List (ℝ × (N → ℂ)) := [(1 / 2, fun y => -(conj (E y) * B y))]
  have hV : ∀ h ∈ V, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) := by norm_num [V]
  have hp : ∀ W : List (ℝ × (N → ℂ)), (L₀ ++ (W ++ L₁)).Perm (W ++ (L₀ ++ L₁)) := fun W =>
    List.perm_append_comm_assoc _ _ _
  have H₀ : IsStack a b (L₀ ++ (V ++ L₁)) := by
    refine ⟨H.left, H.right, fun k hk => ?_⟩
    rcases List.mem_append.1 ((hp V).mem_iff.1 hk) with hk | hk
    · rw [List.mem_singleton.1 hk]
      exact ⟨by norm_num, (h.left.star.mul h.right).contMDiff.neg, fun y => by
        rw [norm_neg, (h.left.star.mul h.right).norm_eq_one]⟩
    · exact H.hole k ((hp W).mem_iff.2 (List.mem_append_right _ hk))
  refine And.symm (h.isReplaceable hn hn' hg hη (fun k hk => (hK k hk).2) H' H (hp _)
    ((hp _).trans (hW.append_right _)) H₀ (hp _) (U₀ := Ioo 0 1 ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ) (prod_mono (fun t ht => ⟨by linarith [ht.1],
      by linarith [ht.2]⟩) (subset_univ _)) subset_rfl fun {f} hf => ?_)
  refine HidesHoles.isInvisible (by rw [e]; exact h0) H₀ (hP V hV (List.pairwise_singleton _ _))
    (fun k hk => ?_) hf
  rcases List.mem_append.1 ((hp V).mem_iff.1 hk) with hk | hk
  · linarith [(hV k hk).1]
  · exact (hK k hk).1.1

/-- **The fold of two sheets makes all numbers zero** in a large collar. -/
theorem IsSheetPair.hidesHoles [ConnectedSpace S] (hn : IsInvariant n) (hn' : HidesFolds n)
    (o : Manifold.Orientation (𝓡 2) S) (h : IsSheetPair ρ g J B E) (hρ : 2 * Real.pi ≤ ρ)
    (hg : IsCrossing g fun s => b (J (s, 0))) :
    HidesHoles n a b (l ++ (fun y => -(conj (E y) * B y)) :: l') := by
  refine hidesHoles_of_window hn (W := [(1 / 2, fun y => -(conj (E y) * B y))]) (by norm_num)
    (List.pairwise_singleton _ _) fun {L₀ L₁} H hK {f} hf v hv hv1 X j hj hX m hm hmj => ?_
  have h1 : ∀ k ∈ L₀ ++ L₁, IsCircleMap k.2 := fun k hk =>
    (H.hole k (List.perm_middle.mem_iff.2 (List.mem_cons_of_mem _ hk))).2
  refine hn' (C := H.cylinder hf) o (r := stackHole (L₀ ++ L₁)) h hρ H.right hg
    (contMDiff_stackHole h1) (fun p hp => ⟨⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      mem_univ _⟩, ?_, ?_⟩) hv hv1 hj hX m hm fun p hp => (hmj p hp).mono_right
        (image_mono (subset_univ _))
  · exact stackHole_ne_zero (N := N) h1 fun k hk hp' => (hK k hk).2 (hp' ▸ hp.1)
  · exact stackHole_of_perm List.perm_middle p

end FurtherProofs.PropertyP
