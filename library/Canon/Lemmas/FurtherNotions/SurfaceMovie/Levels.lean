/-
The frames of the movie of a link cobordism are levels of the surface.
-/
import Canon.Lemmas.FurtherTheory.SmallIsotopy
import Canon.Lemmas.FurtherNotions.SurfaceMovie

/-!
# The levels of a surface with a movie

The movie of a surface is read off the surface by slicing it, and a movie presents a surface if it
can be read off after small isotopies.

## Main results

* `FurtherNotions.IsMovieOf.exists_levels`: the frames are levels of the surface.
* `FurtherNotions.represents_iff_exists_levels`: a movie is read off the surface that it presents, moved
  a little, by slicing it.
-/

open Knot

namespace FurtherNotions

variable {X Z : Σ P : Diagram.PD, P.Orientation}

/-- **The frames of the movie of a surface are levels of the surface**, at increasing times. -/
theorem IsMovieOf.exists_levels {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : IsMovieOf m F₀ J F₁ S) :
    ∃ ts : List ℝ, (∀ t ∈ ts, t ∈ Set.Ioo (0 : ℝ) 1) ∧ ts.Pairwise (· < ·) ∧
      List.Forall₂ (fun t H => ∀ x, (x, t) ∈ S.carrier ↔ x ∈ H.2.link.carrier) ts J := by
  induction m generalizing J with
  | nil =>
    obtain ⟨rfl, -⟩ := (isMovieOf_nil F₀ F₁ J S).1 h
    exact ⟨[], by simp, .nil, .nil⟩
  | cons m s ih =>
    cases m with
    | nil =>
      obtain ⟨rfl, -⟩ := (isMovieOf_single s F₀ J F₁ S).1 h
      exact ⟨[], by simp, .nil, .nil⟩
    | cons m s' =>
      obtain ⟨J', G, S₁, T, rfl, hm, -, rfl⟩ := (isMovieOf_snoc_snoc m s' s F₀ J F₁ S).1 h
      obtain ⟨ts, hts, hinc, hlev⟩ := ih hm
      have hmid (x) : (x, (1 / 2 : ℝ)) ∈ (S₁.stack T).carrier ↔ x ∈ G.link.carrier := by
        obtain ⟨ε, hε, h₀⟩ := T.bottom'
        obtain ⟨ε', hε', h₁⟩ := S₁.top'
        have h₀ := (h₀ 0 hε).1 x
        have h₁ := (h₁ 1 (by linarith)).1 x
        show _ ∧ (x, 2 * (1 / 2 : ℝ)) ∈ S₁.carrier ∨ _ ∧ (x, 2 * (1 / 2 : ℝ) - 1) ∈ T.carrier ↔ _
        rw [mul_one_div_cancel two_ne_zero, sub_self, h₀, h₁]
        exact ⟨fun h => h.elim And.right And.right, fun h => .inl ⟨le_rfl, h⟩⟩
      have hlow {t : ℝ} (ht : t < 1) (x) : (x, t / 2) ∈ (S₁.stack T).carrier ↔
          (x, t) ∈ S₁.carrier := by
        show t / 2 ≤ 1 / 2 ∧ (x, 2 * (t / 2)) ∈ S₁.carrier ∨ 1 / 2 ≤ t / 2 ∧ _ ↔ _
        rw [mul_div_cancel₀ t two_ne_zero]
        exact ⟨fun h => h.elim And.right fun h => by linarith [h.1], fun h => .inl ⟨by linarith, h⟩⟩
      refine ⟨ts.map (· / 2) ++ [1 / 2], ?_, List.pairwise_append.2 ⟨hinc.map _ fun a b h =>
        div_lt_div_of_pos_right h two_pos, List.pairwise_singleton _ _, ?_⟩,
        List.rel_append (List.forall₂_map_left_iff.2 ?_) (.cons hmid .nil)⟩
      · simp only [List.mem_append, List.mem_map, List.mem_singleton]
        rintro _ (⟨t, ht, rfl⟩ | rfl)
        · exact ⟨half_pos (hts t ht).1, by linarith [(hts t ht).2]⟩
        · norm_num
      · simp only [List.mem_map, List.mem_singleton]
        rintro _ ⟨t, ht, rfl⟩ _ rfl
        linarith [(hts t ht).2]
      · exact ((List.forall₂_and_left _ _).2 ⟨hts, hlev⟩).imp fun t H h x =>
          (hlow h.1.2 x).trans (h.2 x)

/-- **A movie is read off the surface that it presents**, moved a little, by slicing it: `m`
presents `S` if finitely many isotopies, each of which moves no point of its surface as far as `ε`,
carry `S` to a surface with the movie `m`, whose levels at some increasing times are the links of
the frames. -/
theorem represents_iff_exists_levels {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} {ε : ℝ} (hε : 0 < ε) :
    Movie.Represents m F₀ J F₁ S ↔ ∃ S' : LinkCobordism F₀.link F₁.link,
      Relation.ReflTransGen (FurtherTheory.MovedCobordism.IsSmall ε) S S' ∧
      IsMovieOf m F₀ J F₁ S' ∧ ∃ ts : List ℝ, (∀ t ∈ ts, t ∈ Set.Ioo (0 : ℝ) 1) ∧
        ts.Pairwise (· < ·) ∧
        List.Forall₂ (fun t H => ∀ x, (x, t) ∈ S'.carrier ↔ x ∈ H.2.link.carrier) ts J :=
  ⟨fun ⟨S', hS, h⟩ => ⟨S', FurtherTheory.MovedCobordism.exists_chain hε hS, h,
    IsMovieOf.exists_levels h⟩,
    fun ⟨S', hS, h, _⟩ => ⟨S', FurtherTheory.MovedCobordism.isotopicB_of_chain hS, h⟩⟩

end FurtherNotions
