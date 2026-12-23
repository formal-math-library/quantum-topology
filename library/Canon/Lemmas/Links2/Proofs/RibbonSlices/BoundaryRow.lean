/-
The word of a boundary as the row of the vertical ribbons over it.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours
import Canon.Lemmas.Links2.RibbonSlices.Rows
import Canon.RibbonGraph.Stack

/-!
# The words of boundaries as rows of cuts

In the proofs the points of a boundary are read as a word of colours with directions
(`RibbonGraphB.Boundary.colWord`).  Officially such a word is the row in which a horizontal plane
cuts a ribbon graph.

## Main result

* `Published2.Links.RibbonSlices.isRowAt_cylinder_iff`: the vertical ribbons over a boundary are cut
  in its word.
-/

universe v u

open Set RibbonGraphB CategoryTheory

namespace Published2.Links.RibbonSlices

open Published2.RibbonSlices (IsRowAt IsTransverseLevel isRowAt_iff_exists)

variable {C : Type u} [Category.{v} C] {A : Boundary C} {h : ℝ} {w : List (C × Bool)}

/-- The points in which a horizontal plane meets the vertical ribbons over a boundary. -/
private theorem exists_mem_cylinder_iff (hh : h ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} {X : C} {ε : Bool} :
    (∃ τ n, ((p.1, p.2, h), τ, n, X) ∈ A.cylinder.1 ∧ 0 < outward ε * τ.2.2) ↔
      ∃ v, (p, v, X, ε) ∈ A.pts := by
  constructor
  · rintro ⟨τ, n, ⟨⟨q, v, Y, δ⟩, ha, t, -, x, hx, y, -, z, he⟩, hτ⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2, -⟩, rfl, -, rfl⟩ := he
    obtain rfl : p = q := Prod.ext h1 h2
    obtain rfl : ε = δ := by
      cases ε <;> cases δ <;> simp [outward] at hτ ⊢ <;> linarith
    exact ⟨v, ha⟩
  · rintro ⟨v, ha⟩
    exact ⟨_, _, ⟨_, ha, h, hh, 1, one_pos, 1, one_pos, 0, rfl⟩, by cases ε <;> simp [outward]⟩

/-- **The word of a boundary is its row.**  A horizontal plane cuts the vertical ribbons over a
boundary in a row exactly when the points of the boundary lie at different places from left to
right, and the row is then the word of the boundary. -/
theorem isRowAt_cylinder_iff (hh : h ∈ Icc (0 : ℝ) 1) :
    IsRowAt A.cylinder h w ↔ InjOn (fun a => a.1.2) A.pts ∧ A.colWord = w := by
  set K := A.pointList.map fun a => (a.1, a.2.2)
  have hK : A.colWord = K.map Prod.snd := by simp [K, Boundary.colWord, Function.comp_def]
  have hreg : IsTransverseLevel A.cylinder h := by
    refine ⟨?_, fun κ hκ => hκ.elim⟩
    rintro _ ⟨a, -, t, -, x, hx, -, -, -, rfl⟩ -
    cases a.2.2.2 <;> simp [outward, hx.ne']
  have hmem {p X ε} : (p, X, ε) ∈ K ↔
      ∃ τ n, ((p.1, p.2, h), τ, n, X) ∈ A.cylinder.1 ∧ 0 < outward ε * τ.2.2 := by
    rw [exists_mem_cylinder_iff hh]
    simp [K]
  have hsort (hA : InjOn (fun a => a.1.2) A.pts) : K.Pairwise fun a b => a.1.2 < b.1.2 := by
    refine List.pairwise_map.2 (A.pairwise_pointList.imp_of_mem fun {a a'} ha ha' h1 => ?_)
    refine h1.resolve_right fun ⟨h2, h3⟩ => ?_
    rw [hA (A.mem_pointList.1 ha) (A.mem_pointList.1 ha') h2] at h3
    exact lt_irrefl _ h3
  rw [hK]
  constructor
  · rintro ⟨-, L, rfl, hL, hL'⟩
    have hA : InjOn (fun a => a.1.2) A.pts := fun a ha a' ha' he => by
      have h1 (b) (hb : b ∈ A.pts) : (b.1, b.2.2) ∈ L :=
        (hL' _ _ _).2 ((exists_mem_cylinder_iff hh).2 ⟨b.2.1, hb⟩)
      have h2 := List.inj_on_of_nodup_map (List.pairwise_map.2 hL).nodup (h1 a ha) (h1 a' ha') he
      exact A.position_injective a ha a' ha' (Prod.mk.inj h2).1
    refine ⟨hA, congrArg _ ?_⟩
    have : Std.Antisymm fun a b : (ℝ × ℝ) × C × Bool => a.1.2 < b.1.2 :=
      ⟨fun _ _ h1 h2 => (lt_asymm h1 h2).elim⟩
    have : Std.Irrefl fun a b : (ℝ × ℝ) × C × Bool => a.1.2 < b.1.2 := ⟨fun _ => lt_irrefl _⟩
    exact (hsort hA).eq_of_mem_iff hL fun _ => hmem.trans (hL' _ _ _).symm
  · rintro ⟨hA, rfl⟩
    exact isRowAt_iff_exists.2 ⟨hreg, K, rfl, hsort hA, fun _ _ _ => hmem⟩

end Published2.Links.RibbonSlices
