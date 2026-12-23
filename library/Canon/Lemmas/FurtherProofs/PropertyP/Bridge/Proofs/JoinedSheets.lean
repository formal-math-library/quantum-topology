/-
Three equal sheets in the product of a surface and a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.TurnedProduct

/-!
# Three equal sheets

In the product of a surface and a circle let `z` be the angle of the circle, and `u` a map of the
surface to the circle.  Holes along fibres of `z` and of `u * z` are joined to three along the fibre
of `u * z ^ m`.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.replacesHoles_three`
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP.IsCircleProduct

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] {J : S × ℝ → N} {n : Counting} {a b : N → ℂ} {l : List (N → ℂ)}
  {z u : N → ℂ} {g : S → ℂ}

section

variable (hn : IsInvariant n) (hn' : ResolvesCrossings n) (hn'' : HidesFolds n)
  (o : Manifold.Orientation (𝓡 2) S) (hJ : IsCircleProduct J)
  (hz : ∀ s t, z (J (s, t)) = Complex.exp (t * Complex.I)) (hu : ∀ s t, u (J (s, t)) = g s)
  (hg : IsCrossing g fun s => b (J (s, 0)))
include hn hn' hn'' o hJ hz hu hg

/-- Sheets of `z` are joined to one of `u * z` before them. -/
private theorem replacesHoles_right (j : ℕ) (l' : List (N → ℂ)) (hj : j = 1 → ∃ m, l' = z :: m) :
    ReplacesHoles n a b (l ++ u * z :: (List.replicate j z ++ l'))
      (l ++ u * z ^ (j + 1) :: l') := by
  induction j generalizing l' with
  | zero =>
    rw [zero_add, pow_one]
    exact fun _ _ H H' h h' => H.isReplaceable_of_map_snd hn H' (h.trans h'.symm)
  | succ j ih =>
    rw [List.replicate_succ', List.append_assoc]
    refine (ih (z :: l') fun _ => ⟨l', rfl⟩).trans ?_ (isCircleMap_of_mem_append
      (w := u * z :: List.replicate j z) (w' := [u * z ^ (j + 1)]) ?_)
    · have h1 := (hJ.replacesHoles (a := a) (l := l) (l' := l') hn hn' hn'' o hz hu hg (k := j + 1)
        (.inr rfl) (by
          rcases j with - | j
          · exact .inr ⟨rfl, .inl (hj rfl)⟩
          · exact .inl (by lia))).1
      rwa [List.append_assoc, List.append_assoc] at h1
    · simpa using hJ.isCircleMap_mul_pow hz hu hg.contMDiff hg.norm_eq_one (j + 1)

/-- Sheets of `z` are joined to one of `u * z` behind them, which is followed by another one. -/
private theorem replacesHoles_left (j : ℕ) (l l' : List (N → ℂ)) :
    ReplacesHoles n a b (l ++ (List.replicate j z ++ u * z :: u * z :: l'))
      (l ++ u * z ^ (j + 1) :: u * z :: l') := by
  induction j generalizing l with
  | zero =>
    rw [zero_add, pow_one]
    exact fun _ _ H H' h h' => H.isReplaceable_of_map_snd hn H' (h.trans h'.symm)
  | succ j ih =>
    have h1 := ih (l ++ [z])
    rw [← List.append_cons, ← List.append_cons] at h1
    refine h1.trans ?_ ?_
    · rcases j with - | j
      · have h2 := (hJ.replacesHoles_beside (a := a) (l := l) (l' := u * z :: l') hn hn' hn'' o hz
          hu hg (.inl rfl) (.inl ⟨l', rfl⟩)).1
        rw [List.append_assoc, List.append_assoc] at h2
        rwa [zero_add, pow_one]
      · have h2 := (hJ.replacesHoles (a := a) (l := l) (l' := u * z :: l') hn hn' hn'' o hz hu hg
          (k := j + 1 + 1) (.inl rfl) (.inl (by lia))).1
        rwa [List.append_assoc, List.append_assoc] at h2
    · intro E h2 h3
      simp only [List.mem_append, List.mem_cons] at h2 h3
      have h4 : E = u * z ^ (j + 1) := by tauto
      exact h4 ▸ hJ.isCircleMap_mul_pow hz hu hg.contMDiff hg.norm_eq_one (j + 1)

/-- **Three equal sheets.** -/
theorem replacesHoles_three {m : ℕ} (hm : 1 ≤ m) (w : List (N → ℂ)) :
    ReplacesHoles n a b (u * z :: (List.replicate (2 * (m - 1)) z ++
        u * z :: u * z :: (List.replicate m z ++ w)))
      (u * z ^ m :: u * z ^ m :: u * z ^ m :: z :: w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h0 := hJ.isCircleMap_mul_pow hz hu hg.contMDiff hg.norm_eq_one (k + 1)
  rw [Nat.add_sub_cancel, two_mul, List.replicate_add, List.replicate_succ', List.append_assoc,
    List.append_assoc]
  have h1 := replacesHoles_right (a := a) (l := []) hn hn' hn'' o hJ hz hu hg k
    (List.replicate k z ++ u * z :: u * z :: (List.replicate k z ++ z :: w))
    (by rintro rfl; exact ⟨_, rfl⟩)
  have h2 := replacesHoles_left (a := a) hn hn' hn'' o hJ hz hu hg k [u * z ^ (k + 1)]
    (List.replicate k z ++ z :: w)
  have h3 := replacesHoles_right (a := a) (l := [u * z ^ (k + 1), u * z ^ (k + 1)]) hn hn' hn'' o hJ
    hz hu hg k (z :: w) fun _ => ⟨w, rfl⟩
  refine h1.trans (h2.trans h3 fun E h4 h5 => ?_) fun E h4 h5 => ?_ <;>
  · have h6 : E = u * z ^ (k + 1) := by
      simp only [List.mem_append, List.mem_cons, List.nil_append, List.cons_append] at h4 h5
      tauto
    exact h6 ▸ h0

end

end FurtherProofs.PropertyP.IsCircleProduct
