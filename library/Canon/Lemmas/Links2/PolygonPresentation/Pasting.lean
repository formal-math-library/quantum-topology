/-
The sides that remain when polygons are pasted together.
-/
import Canon.Lemmas.Links2.PolygonPresentation
import Canon.Published2.PolygonPresentation.Recutting

/-!
# Sides that remain after pasting

When a polygonal presentation `Q` arises from `P` by pasting, different sides of `Q` are different
sides of `P`, and sides are glued in `Q` as they are in `P`.

## Main results

* `Published2.PolygonPresentation.IsPasting.exists_side`: the sides of `P` that the sides of `Q`
  are.
-/

open Set unitInterval

namespace Published2.PolygonPresentation

variable {X : Type*} [TopologicalSpace X] {P Q : PolygonPresentation X}

/-- If a side of `Q` is glued to one that is the side `r` of `P`, then it is the side of `P` that is
glued to `r`. -/
theorem map_sidePoint_of_pair {s : Σ f, Fin (Q.numSides f)} {r : Σ f, Fin (P.numSides f)} {b : Bool}
    (h : ∀ t : I, Q.map (sidePoint (Q.pair s) t) = P.map (sidePoint r (cond b t (σ t)))) (t : I) :
    Q.map (sidePoint s t) =
      P.map (sidePoint (P.pair r) (cond ((Q.isParallel s == b) == P.isParallel r) t (σ t))) := by
  rw [← Q.map_pair, h, ← P.map_pair r]
  congr 2
  cases Q.isParallel s <;> cases b <;> cases P.isParallel r <;> simp

/-- Two sides of `Q` that are the same side of `P` are equal or glued to each other. -/
theorem eq_or_eq_pair {s s' : Σ f, Fin (Q.numSides f)} {r : Σ f, Fin (P.numSides f)} {b b' : Bool}
    (h : ∀ t : I, Q.map (sidePoint s t) = P.map (sidePoint r (cond b t (σ t))))
    (h' : ∀ t : I, Q.map (sidePoint s' t) = P.map (sidePoint r (cond b' t (σ t)))) :
    s' = s ∨ s' = Q.pair s := by
  obtain ⟨t, ht⟩ : ∃ t : I, ¬(t = 0 ∨ t = 1) :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [Subtype.ext_iff]⟩
  have e : Q.map (sidePoint s t) = Q.map (sidePoint s' (cond (b == b') t (σ t))) := by
    rw [h, h']
    congr 2
    cases b <;> cases b' <;> simp
  rcases Q.eq_or_of_map_eq _ _ e with e | ⟨q, u, h₁, h₂⟩ | ⟨q, -, h₁, -⟩
  · exact Or.inl (eq_of_sidePoint_eq (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) e).1.symm
  · obtain ⟨rfl, rfl⟩ := eq_of_sidePoint_eq (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) h₁
    have hu := (cond_symm_eq_iff (b == b') t).not.2 ht
    exact Or.inr (eq_of_sidePoint_eq (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h)) h₂).1
  · exact absurd (Or.inl
      (eq_of_sidePoint_eq (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) h₁).2) ht

/-- **The sides that remain after pasting.**  Different sides of `Q` can be taken as different sides
of `P`, such that glued sides of `Q` are glued sides of `P`. -/
theorem IsPasting.exists_side (h : P.IsPasting Q) :
    ∃ (side : (Σ f, Fin (Q.numSides f)) → Σ f, Fin (P.numSides f))
      (b : (Σ f, Fin (Q.numSides f)) → Bool), Function.Injective side ∧
        (∀ s, side (Q.pair s) = P.pair (side s)) ∧
          ∀ s t, Q.map (sidePoint s t) = P.map (sidePoint (side s) (cond (b s) t (σ t))) := by
  classical
  choose r b hr using h
  let R : (Σ f, Fin (Q.numSides f)) → (Σ f, Fin (Q.numSides f)) → Prop := WellOrderingRel
  have hR (s : Σ f, Fin (Q.numSides f)) : R (Q.pair s) s ↔ ¬R s (Q.pair s) :=
    ⟨fun h h' => asymm h h', fun h => ((trichotomous_of R s (Q.pair s)).resolve_left h).resolve_left
      (Q.pair_ne s).symm⟩
  let side s := if R s (Q.pair s) then r s else P.pair (r (Q.pair s))
  let b' s := if R s (Q.pair s) then b s else
    ((Q.isParallel s == b (Q.pair s)) == P.isParallel (r (Q.pair s)))
  have h₁ (s) : side (Q.pair s) = P.pair (side s) := by
    by_cases hs : R s (Q.pair s)
    · have := (hR s).not.2 (not_not.2 hs)
      simp [side, hs, this, Q.pair_pair]
    · have := (hR s).2 hs
      simp [side, hs, this, Q.pair_pair, P.pair_pair]
  have h₂ (s t) : Q.map (sidePoint s t) = P.map (sidePoint (side s) (cond (b' s) t (σ t))) := by
    by_cases hs : R s (Q.pair s)
    · simp [side, b', hs, hr s t]
    · simpa [side, b', hs] using map_sidePoint_of_pair (hr (Q.pair s)) t
  refine ⟨side, b', fun s s' e => ?_, h₁, h₂⟩
  rcases eq_or_eq_pair (h₂ s) (fun t => (h₂ s' t).trans (by rw [← e])) with e' | e'
  · exact e'.symm
  · exact absurd (by rw [← h₁, ← e', e]) (P.pair_ne (side s))

end Published2.PolygonPresentation
