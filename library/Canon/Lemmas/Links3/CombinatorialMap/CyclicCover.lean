import Canon.Lemmas.Links3.CombinatorialMap.UnionOfTori
import Canon.Published3.CombinatorialMap.CyclicCover

/-!
# Paths in a cyclic cover

An edge path of a triangulated surface lifts to the cyclic cover of a multicurve from every sheet
at its start, and the sheet at its end is given by its algebraic intersection number with the
multicurve. The Euler characteristic of the cover is `N` times that of the surface.
-/

namespace Published3.CombinatorialMap.NormalMulticurve

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} (γ : NormalMulticurve M)

/-- The algebraic intersection number of an edge path with the multicurve. -/
def intersectionNumber (l : List D) : ℤ :=
  (l.map fun d => γ.turning d - γ.turning (M.dual.rot d)).sum

/-- An edge path lifts to a path from any sheet at its start. -/
theorem exists_lift (N : ℕ) [NeZero N] {l : List D} {u w : V} (h : M.IsPath l u w) (k : ZMod N) :
    ∃ l', l'.map Prod.fst = l ∧
      (γ.cyclicCover N).IsPath l' (u, k) (w, k + γ.intersectionNumber l) := by
  induction l generalizing u k with
  | nil =>
    obtain rfl : u = w := h
    exact ⟨[], rfl, by simp [CombinatorialMapB.IsPath, intersectionNumber]⟩
  | cons d l ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨l', h1, h2⟩ := ih h (k + (γ.turning d - γ.turning (M.dual.rot d) : ℤ))
    refine ⟨(d, k) :: l', by rw [List.map_cons, h1], rfl, ?_⟩
    have e : (k + γ.intersectionNumber (d :: l) : ZMod N) =
        k + (γ.turning d - γ.turning (M.dual.rot d) : ℤ) + γ.intersectionNumber l := by
      simp only [intersectionNumber, List.map_cons, List.sum_cons, Int.cast_add, add_assoc]
    rw [e]
    exact h2

/-- A path in the cover projects to a path whose intersection number is the difference between the
sheets. -/
theorem isPath_map_fst (N : ℕ) [NeZero N] {l : List (D × ZMod N)} {u w : V × ZMod N}
    (h : (γ.cyclicCover N).IsPath l u w) :
    M.IsPath (l.map Prod.fst) u.1 w.1 ∧ w.2 = u.2 + γ.intersectionNumber (l.map Prod.fst) := by
  induction l generalizing u with
  | nil =>
    obtain rfl : u = w := h
    exact ⟨rfl, by simp [intersectionNumber]⟩
  | cons d l ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨⟨rfl, h1⟩, h2.trans ?_⟩
    simp only [intersectionNumber, List.map_cons, List.sum_cons, Int.cast_add, ← add_assoc]
    rfl

/-- There are twice as many darts as edges. -/
theorem card_eq_two_mul_card (M : CombinatorialMapB D V E F) : Nat.card D = 2 * Nat.card E := by
  have h := ncard_eq_mul_ncard_image M.edge Set.univ 2 fun a _ => by
    have h : {x ∈ Set.univ | M.edge x = M.edge a} = {a, M.flip a} := by
      ext x
      simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, eq_comm (b := M.edge a), M.edge_eq_iff]
      rfl
    rw [h, Set.ncard_pair (M.flip_ne a).symm]
  rwa [Set.image_univ, M.edge_surjective.range_eq, Set.ncard_univ, Set.ncard_univ] at h

/-- The Euler characteristic of the cyclic cover is `N` times that of the surface. -/
theorem euler_cyclicCover (N : ℕ) [NeZero N] :
    (Nat.card (V × ZMod N) : ℤ) - Nat.card (Set.range fun x => s(x, γ.coverFlip N x)) +
      Nat.card (F × ZMod N) = N * ((Nat.card V : ℤ) - Nat.card E + Nat.card F) := by
  have h1 := card_eq_two_mul_card (γ.cyclicCover N)
  have h2 := card_eq_two_mul_card M
  rw [Nat.card_prod, Nat.card_zmod] at h1
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  have h3 : Nat.card (Set.range fun x => s(x, γ.coverFlip N x)) = Nat.card E * N := by
    rw [h2] at h1
    nlinarith
  rw [h3]
  push_cast
  ring

end Published3.CombinatorialMap.NormalMulticurve
