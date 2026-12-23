import Canon.Lemmas.Links2.PointedGraph.Levels
import Canon.Lemmas.Links2.Proofs.Subfactor.InitialTriplePoint
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# Matchings of two graphs and pairs of principal graphs

The enumeration of pairs of principal graphs takes two weighted graphs whose vertices carry a depth,
with an involution of each depth of either graph and a bijection of their vertices at every odd
depth.  This is an official pair of principal graphs: its duality consists of the involutions at
even depths and of the bijections.  The involutions at odd depths have no meaning.

## Main results

* `Published2.Links.SmallIndexSubfactors.IsDualityOf`: the matching gives a duality.
* `Published2.Links.SmallIndexSubfactors.existsUnique_pair`: each matching gives exactly one pair.
* `Published2.Links.SmallIndexSubfactors.exists_depthMatching`: each pair comes from a matching.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph _root_.Subfactor.Gap
open _root_.SmallIndexSubfactors.Enumeration (DepthMatching)
open Published2.Links.Subfactor (toPointedGraph depth_eq_of_adj_ne_zero)

variable {V W : Type} {G : WGraph V} {G' : WGraph W} {d d' : ℝ}

/-- The map `δ` of the vertices of two graphs is the duality that a matching of the proofs gives: at
even depths it consists of the two involutions, at odd depths of the bijection of the two graphs. -/
structure IsDualityOf (D : DepthMatching G G') (δ : V ⊕ W → V ⊕ W) : Prop where
  /-- The duals of the even vertices of the first graph. -/
  left : ∀ n, Even n → ∀ v : {v // G.depth v = n}, δ (.inl v.1) = .inl (D.left n v).1
  /-- The duals of the even vertices of the second graph. -/
  right : ∀ n, Even n → ∀ w : {w // G'.depth w = n}, δ (.inr w.1) = .inr (D.right n w).1
  /-- The duals of the odd vertices of the first graph. -/
  left_odd : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), δ (.inl v.1) = .inr (D.across n hn v).1
  /-- The duals of the odd vertices of the second graph. -/
  right_odd : ∀ n (hn : Odd n) (w : {w // G'.depth w = n}),
    δ (.inr w.1) = .inl ((D.across n hn).symm w).1

/-- The depth of a weighted graded graph is that of the pointed graph. -/
theorem isLevel_toPointedGraph (h : G.IsGraded d) : IsLevel (toPointedGraph h) G.depth where
  base := h.depth_base
  adj _ _ hvw := (depth_eq_of_adj_ne_zero h hvw).symm
  down v hv := by
    obtain ⟨u, hu, huv⟩ := h.exists_parent v fun h0 => hv (h.eq_base v h0)
    exact ⟨u, by rwa [h.adj_comm] at huv, hu.symm⟩

/-- **Matchings give pairs of principal graphs.**  For two weighted graded graphs each matching of
their vertices in the sense of the proofs is the duality of exactly one official pair of principal
graphs. -/
theorem existsUnique_pair (h : G.IsGraded d) (h' : G'.IsGraded d') (D : DepthMatching G G') :
    ∃! P : PrincipalGraphPair V W, P.principal = toPointedGraph h ∧
      P.dualPrincipal = toPointedGraph h' ∧ IsDualityOf D P.dual := by
  have hl := isLevel_toPointedGraph h
  have hl' := isLevel_toPointedGraph h'
  let δ : V ⊕ W → V ⊕ W := Sum.elim
    (fun v => if hv : Even (G.depth v) then .inl (D.left _ ⟨v, rfl⟩).1
      else .inr (D.across _ (Nat.not_even_iff_odd.1 hv) ⟨v, rfl⟩).1)
    (fun w => if hw : Even (G'.depth w) then .inr (D.right _ ⟨w, rfl⟩).1
      else .inl ((D.across _ (Nat.not_even_iff_odd.1 hw)).symm ⟨w, rfl⟩).1)
  have hδ : IsDualityOf D δ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro n hn ⟨v, rfl⟩
      exact dif_pos hn
    · rintro n hn ⟨v, rfl⟩
      exact dif_pos hn
    · rintro n hn ⟨v, rfl⟩
      exact dif_neg (Nat.not_even_iff_odd.2 hn)
    · rintro n hn ⟨v, rfl⟩
      exact dif_neg (Nat.not_even_iff_odd.2 hn)
  refine ⟨⟨toPointedGraph h, toPointedGraph h', hl.isConnected, hl'.isConnected,
    fun _ _ => hl.depth_ne, fun _ _ => hl'.depth_ne, δ, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, hδ⟩, ?_⟩
  · rintro (v | w)
    · rcases Nat.even_or_odd (G.depth v) with hv | hv
      · rw [hδ.left _ hv ⟨v, rfl⟩, hδ.left _ hv, D.left_left]
      · rw [hδ.left_odd _ hv ⟨v, rfl⟩, hδ.right_odd _ hv, Equiv.symm_apply_apply]
    · rcases Nat.even_or_odd (G'.depth w) with hw | hw
      · rw [hδ.right _ hw ⟨w, rfl⟩, hδ.right _ hw, D.right_right]
      · rw [hδ.right_odd _ hw ⟨w, rfl⟩, hδ.left_odd _ hw, Equiv.apply_symm_apply]
  · have key : ∀ x, Sum.elim G.depth G'.depth (δ x) = Sum.elim G.depth G'.depth x := by
      rintro (v | w)
      · rcases Nat.even_or_odd (G.depth v) with hv | hv
        · rw [hδ.left _ hv ⟨v, rfl⟩]
          exact (D.left _ _).2
        · rw [hδ.left_odd _ hv ⟨v, rfl⟩]
          exact (D.across _ hv _).2
      · rcases Nat.even_or_odd (G'.depth w) with hw | hw
        · rw [hδ.right _ hw ⟨w, rfl⟩]
          exact (D.right _ _).2
        · rw [hδ.right_odd _ hw ⟨w, rfl⟩]
          exact ((D.across _ hw).symm _).2
    have hd : ∀ x, Sum.elim (depth (toPointedGraph h)) (depth (toPointedGraph h')) x =
        (Sum.elim G.depth G'.depth x : ℕ) := by
      rintro (v | w)
      exacts [hl.depth_eq v, hl'.depth_eq w]
    exact fun x => by rw [hd, hd, key]
  · intro v
    rw [hl.mem_evenVertices]
    rcases Nat.even_or_odd (G.depth v) with hv | hv
    · rw [hδ.left _ hv ⟨v, rfl⟩]
      exact iff_of_true rfl hv
    · rw [hδ.left_odd _ hv ⟨v, rfl⟩]
      exact iff_of_false Bool.false_ne_true (Nat.not_even_iff_odd.2 hv)
  · intro w
    rw [hl'.mem_evenVertices]
    rcases Nat.even_or_odd (G'.depth w) with hw | hw
    · rw [hδ.right _ hw ⟨w, rfl⟩]
      exact iff_of_true rfl hw
    · rw [hδ.right_odd _ hw ⟨w, rfl⟩]
      exact iff_of_false Bool.false_ne_true (Nat.not_even_iff_odd.2 hw)
  · rintro ⟨_, _, _, _, _, _, δ', _, _, _, _⟩ ⟨rfl, rfl, hδ'⟩
    have : δ' = δ := by
      funext x
      rcases x with v | w
      · rcases Nat.even_or_odd (G.depth v) with hv | hv
        · exact (hδ'.left _ hv ⟨v, rfl⟩).trans (hδ.left _ hv ⟨v, rfl⟩).symm
        · exact (hδ'.left_odd _ hv ⟨v, rfl⟩).trans (hδ.left_odd _ hv ⟨v, rfl⟩).symm
      · rcases Nat.even_or_odd (G'.depth w) with hw | hw
        · exact (hδ'.right _ hw ⟨w, rfl⟩).trans (hδ.right _ hw ⟨w, rfl⟩).symm
        · exact (hδ'.right_odd _ hw ⟨w, rfl⟩).trans (hδ.right_odd _ hw ⟨w, rfl⟩).symm
    subst this
    rfl

/-- **Pairs of principal graphs come from matchings.**  The duality of every official pair of
principal graphs that are weighted graded graphs of the proofs is given by a matching. -/
theorem exists_depthMatching (h : G.IsGraded d) (h' : G'.IsGraded d') {P : PrincipalGraphPair V W}
    (hP : P.principal = toPointedGraph h) (hP' : P.dualPrincipal = toPointedGraph h') :
    ∃ D : DepthMatching G G', IsDualityOf D P.dual := by
  have hl := isLevel_toPointedGraph h
  have hl' := isLevel_toPointedGraph h'
  have hd : ∀ x, Sum.elim G.depth G'.depth (P.dual x) = Sum.elim G.depth G'.depth x := by
    have hd' : ∀ x, Sum.elim (depth P.principal) (depth P.dualPrincipal) x =
        (Sum.elim G.depth G'.depth x : ℕ) := by
      rintro (v | w)
      exacts [hP ▸ hl.depth_eq v, hP' ▸ hl'.depth_eq w]
    exact fun x => Nat.cast_inj.1 ((hd' _).symm.trans ((P.depth_dual x).trans (hd' x)))
  have hodd : ∀ {n : ℕ}, Odd n → ¬Even n := Nat.not_even_iff_odd.2
  have hleft : ∀ n, ∃ f : {v // G.depth v = n} → {v // G.depth v = n}, (∀ v, f (f v) = v) ∧
      (Even n → ∀ v, P.dual (.inl v.1) = .inl (f v).1) := fun n => by
    by_cases hn : Even n
    · have h1 : ∀ v : {v // G.depth v = n}, ∃ u : {v // G.depth v = n},
          P.dual (.inl v.1) = .inl u.1 := fun v => by
        obtain ⟨u, hu⟩ := Sum.isLeft_iff.1 ((P.isLeft_dual_inl v.1).2
          (hP ▸ (hl.mem_evenVertices v.1).2 (v.2.symm ▸ hn)))
        exact ⟨⟨u, by simpa [hu, v.2] using hd (.inl v.1)⟩, hu⟩
      choose f hf using h1
      refine ⟨f, fun v => Subtype.ext (Sum.inl_injective (β := W) ?_), fun _ => hf⟩
      rw [← hf, ← hf, P.dual_dual]
    · exact ⟨id, fun _ => rfl, fun h => absurd h hn⟩
  have hright : ∀ n, ∃ f : {w // G'.depth w = n} → {w // G'.depth w = n}, (∀ w, f (f w) = w) ∧
      (Even n → ∀ w, P.dual (.inr w.1) = .inr (f w).1) := fun n => by
    by_cases hn : Even n
    · have h1 : ∀ w : {w // G'.depth w = n}, ∃ u : {w // G'.depth w = n},
          P.dual (.inr w.1) = .inr u.1 := fun w => by
        obtain ⟨u, hu⟩ := Sum.isRight_iff.1 ((P.isRight_dual_inr w.1).2
          (hP' ▸ (hl'.mem_evenVertices w.1).2 (w.2.symm ▸ hn)))
        exact ⟨⟨u, by simpa [hu, w.2] using hd (.inr w.1)⟩, hu⟩
      choose f hf using h1
      refine ⟨f, fun w => Subtype.ext (Sum.inr_injective (α := V) ?_), fun _ => hf⟩
      rw [← hf, ← hf, P.dual_dual]
    · exact ⟨id, fun _ => rfl, fun h => absurd h hn⟩
  have hacross : ∀ n, Odd n → ∃ f : {v // G.depth v = n} ≃ {w // G'.depth w = n},
      (∀ v, P.dual (.inl v.1) = .inr (f v).1) ∧ ∀ w, P.dual (.inr w.1) = .inl (f.symm w).1 :=
    fun n hn => by
    have h1 : ∀ v : {v // G.depth v = n}, ∃ w : {w // G'.depth w = n},
        P.dual (.inl v.1) = .inr w.1 := fun v => by
      obtain ⟨w, hw⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 fun h0 => hodd hn
        (v.2 ▸ (hl.mem_evenVertices v.1).1 (hP ▸ (P.isLeft_dual_inl v.1).1 h0)))
      exact ⟨⟨w, by simpa [hw, v.2] using hd (.inl v.1)⟩, hw⟩
    have h2 : ∀ w : {w // G'.depth w = n}, ∃ v : {v // G.depth v = n},
        P.dual (.inr w.1) = .inl v.1 := fun w => by
      obtain ⟨v, hv⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 fun h0 => hodd hn
        (w.2 ▸ (hl'.mem_evenVertices w.1).1 (hP' ▸ (P.isRight_dual_inr w.1).1 h0)))
      exact ⟨⟨v, by simpa [hv, w.2] using hd (.inr w.1)⟩, hv⟩
    choose f hf using h1
    choose g hg using h2
    refine ⟨⟨f, g, fun v => Subtype.ext (Sum.inl_injective (β := W) ?_),
      fun w => Subtype.ext (Sum.inr_injective (α := V) ?_)⟩, hf, hg⟩
    · rw [← hg, ← hf, P.dual_dual]
    · rw [← hf, ← hg, P.dual_dual]
  choose left left_left hleft using hleft
  choose right right_right hright using hright
  choose across hacross using hacross
  exact ⟨⟨left, left_left, right, right_right, across⟩, hleft, hright,
    fun n hn => (hacross n hn).1, fun n hn => (hacross n hn).2⟩

end Published2.Links.SmallIndexSubfactors
