/-
Closed webs in which the colourings of a word of rows are seen.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SquarePairs
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordWebs

/-!
# Closing off a word of rows

A word of rows over a level with finitely many edges is seen in every large square of some closed
web, with nothing on its left. All colourings of the word are then seen there, and so are all pairs
of heights of other closed webs that contain the word in the same square.

* `FoamCat.Sl2.AllWebs.Colours.apply_nearest`: outside a square that contains the whole web its
  colourings do not change.
* `FoamCat.Sl2.AllWebs.IsFinite.exists_closure`: **the closed web.**
-/

open PresentedBicategory GlFoam GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2.AllWebs

/-- The levels of sequences of labels are finite. -/
theorem isFinite_labelLevel {m : ℕ} (ℓ : Labels m) : IsFinite (labelLevel ℓ) :=
  ⟨m, fun i => ⟨fun hi => by rw [labelLevel, Int.toNat_of_nonpos (by omega)]; simp [labelSum],
    fun hi => by rw [labelLevel_of_le ℓ hi, labelLevel_of_le ℓ le_rfl]⟩⟩

variable {W : ℤ × ℤ → ℤ} {n : ℕ}

/-- If a web goes on straight outside a square, so do its colourings. -/
theorem Colours.apply_nearest {b : Fin 2 → ℤ × ℤ → ℤ} (hb : Colours W b)
    (hW : ∀ p, W (nearest n p) = W p) (x : Fin 2) (p : ℤ × ℤ) : b x (nearest n p) = b x p := by
  obtain ⟨k, hk⟩ : ∃ k, p.1.natAbs - n + (p.2.natAbs - n) = k := ⟨_, rfl⟩
  induction k generalizing p with
  | zero => rw [nearest_of_mem_box (mem_box.2 (by omega))]
  | succ k ih =>
    obtain ⟨q, hq, hqp, hk'⟩ : ∃ q : ℤ × ℤ, IsNearBrick q p ∧ nearest n q = nearest n p ∧
        q.1.natAbs - n + (q.2.natAbs - n) = k := by
      simp only [IsNearBrick, nearest, Prod.ext_iff, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf,
        Prod.snd_inf]
      rcases lt_or_ge (n : ℤ) p.1 with h₁ | h₁
      · exact ⟨(p.1 - 1, p.2), by dsimp only; omega⟩
      rcases lt_or_ge p.1 (-(n : ℤ)) with h₂ | h₂
      · exact ⟨(p.1 + 1, p.2), by dsimp only; omega⟩
      rcases lt_or_ge (n : ℤ) p.2 with h₃ | h₃
      · exact ⟨(p.1, p.2 - 1), by dsimp only; omega⟩
      · exact ⟨(p.1, p.2 + 1), by dsimp only; omega⟩
    have := hb.2 x q p hq
    rw [← hW q, ← hW p, hqp, sub_self] at this
    rw [← hqp, ih q hk']
    simpa [Follows, sub_eq_zero] using this

/-- **A word of rows is seen in every large square of a closed web**, with nothing on its left. Each
colouring of the word is seen there, and so are the pairs of heights of all closed webs that contain
the word in this square. -/
theorem IsFinite.exists_closure {h : Level} (hh : IsFinite h) {u : List Row} {s : List Pair}
    (hs : IsPath fits rowStep (some h) u s) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (H : ℤ × ℤ →₀ ℤ) (b : HeightFamily H 2),
      (∀ p ∈ box n, H p = height h u p) ∧ (∀ x, b.1 x (-(n : ℤ), -(n : ℤ)) = 0) ∧
        pairs (squarePair n b.1) 0 (u.length + 1) = s ∧
          ∀ (G : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box n, G p = c + height h u p) →
            ∀ a : HeightFamily G 2, ∃ (b : HeightFamily H 2) (d : Fin 2 → ℤ),
              (∀ x, b.1 x (-(n : ℤ), -(n : ℤ)) = 0) ∧
                ∀ x, ∀ p ∈ box n, a.1 x p = d x + b.1 x p := by
  obtain ⟨b₀, hb₀, rfl⟩ := exists_colours (hasRows_height h u)
    (fun i j hj => by rw [height_of_nonpos _ _ _ hj, height_of_nonpos _ _ _ le_rfl])
    (fun i j hj => by
      rw [height_of_length_le _ _ (by omega), height_of_length_le _ _ (by omega)])
    (by simpa only [zero_add, height_of_length_le _ _ le_rfl] using hs)
  obtain ⟨N, hN⟩ := hh.exists_height_nearest u
  obtain ⟨-, e, he, -, -, M, hM⟩ := hs
  rw [pairs_add, zero_add, pairs, pairs, List.getLast?_concat, Option.some.injEq] at he
  subst he
  refine ⟨N + M.natAbs + u.length + 1, fun n hn => ?_⟩
  obtain ⟨hW, hleft⟩ := hN n (by omega)
  obtain ⟨H, -, hH, hclos⟩ := hb₀.isPlaneWeb.exists_closure hleft
  have hc : (-(n : ℤ), -(n : ℤ)) ∈ box n := mem_box.2 (by simp)
  obtain ⟨b, hb⟩ := hclos b₀ ⟨⟨0, fun p _ => by rw [hb₀.1, zero_add]⟩, fun x s _ _ =>
    hb₀.2 x _ _ (isNearBrick_of_segment s)⟩
  refine ⟨H, b, hH, fun x => by rw [hb x _ hc _ hc rfl, sub_self],
    pairs_congr fun x i j h₁ h₂ => ?_, fun G c hG a => ?_⟩
  · have hu : (-(n : ℤ), (u.length : ℤ)) ∈ box n := mem_box.2 (by omega)
    have h₀ : b₀ x (-(n : ℤ), (u.length : ℤ)) = 0 := hM _ (by omega) x
    rw [squarePair, hb x _ (nearest_mem_box n _) _ hu rfl, hb₀.apply_nearest hW, h₀, sub_zero]
  · obtain ⟨b, hb⟩ := hclos _ (coloursOn_of_heightFamily hG a)
    exact ⟨b, fun x => a.1 x (-(n : ℤ), -(n : ℤ)), fun x => by rw [hb x _ hc _ hc rfl, sub_self],
      fun x p hp => by rw [hb x _ hp _ hc rfl, add_sub_cancel]⟩

end FoamCat.Sl2.AllWebs
