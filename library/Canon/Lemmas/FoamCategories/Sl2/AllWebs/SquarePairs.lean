/-
Operators of drawn foams on the colourings of closed webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.DrawnDegrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.PlanePairs

/-!
# The colourings of a web that is seen in a closed web

A web that is read level by level is seen in a large square of a closed web, with nothing on its
left. The colourings of the closed web are then colourings of the web, together with what lies
outside. So one can compare the operator of drawn foams on functions of colourings with a linear map
on combinations of colourings of the web.

* `FoamCat.Sl2.AllWebs.squarePair`: the colouring of the plane that continues one of a square.
* `FoamCat.Sl2.AllWebs.seen`: functions of what is seen in a square.
* `FoamCat.Sl2.AllWebs.Acts`: an operator acts by a linear map on what is seen.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H H' H'' : ℤ × ℤ →₀ ℤ}
  {n : ℕ} {W W' W'' : ℤ × ℤ → ℤ}

/-- The nearest brick of a square. -/
def nearest (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (-(n : ℤ), -(n : ℤ)) ⊔ ((n : ℤ), (n : ℤ)) ⊓ p

/-- It is in the square. -/
theorem nearest_mem_box (n : ℕ) (p : ℤ × ℤ) : nearest n p ∈ box n := by
  rw [mem_box]
  simp only [nearest, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
  omega

/-- The nearest brick of one in the square. -/
theorem nearest_of_mem_box {p : ℤ × ℤ} (hp : p ∈ box n) : nearest n p = p := by
  rw [mem_box] at hp
  refine Prod.ext ?_ ?_ <;>
    simp only [nearest, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf] <;> omega

/-- The pair of heights `b` in a square, continued straight to all bricks. -/
def squarePair (n : ℕ) (b : Fin 2 → ℤ × ℤ →₀ ℤ) : Fin 2 → ℤ × ℤ → ℤ := fun x p => b x (nearest n p)

/-- Across an edge of a closed web the heights of a pair follow its label. -/
theorem follows_heightFamily (b : HeightFamily H 2) (x : Fin 2) {p q : ℤ × ℤ}
    (h : IsNearBrick p q) : Follows (b.1 x p - b.1 x q) (H p - H q) := by
  by_cases hpq : p = q
  · exact .inl (by rw [hpq, sub_self])
  · obtain ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.exists_segment hpq
    · exact b.2.2 x s
    · have : Follows _ _ := b.2.2 x s
      simpa [jump] using this.neg

/-- The pairs of a closed web colour the web that is seen there, if it goes on straight. -/
theorem colours_squarePair (hH : ∀ p ∈ box n, H p = W p) (hW : ∀ p, W (nearest n p) = W p)
    (b : HeightFamily H 2) : Colours W (squarePair n b.1) := by
  refine ⟨fun p => ?_, fun x p q hpq => ?_⟩
  · rw [← hW, ← hH _ (nearest_mem_box n p)]
    exact b.2.sum_apply _
  · rw [← hW p, ← hW q, ← hH _ (nearest_mem_box n p), ← hH _ (nearest_mem_box n q)]
    exact follows_heightFamily b x (hpq.clamp _ _)

open Classical in
/-- The function of pairs of heights that is `f` on the levels from `0` to `k` of the square, if the
pair is `o` at its border and outside, and zero otherwise. -/
def seen (n k : ℕ) (o : Fin 2 → ℤ × ℤ →₀ ℤ) (f : List Pair → K) (a : Fin 2 → ℤ × ℤ →₀ ℤ) : K :=
  if ∀ x, ∀ p : ℤ × ℤ, n ≤ |p.1| ∨ n ≤ |p.2| → a x p = o x p then
    f (pairs (squarePair n a) 0 (k + 1)) else 0

/-- The combination `F` of foams from the web of `H` to that of `H'`, whose levels from `0` to `k`
and `k'` are seen in a square, acts on what is seen there by the linear map `E`. -/
def Acts (φ : MvPolynomial (Fin 2) ℤ →+* K) (n : ℕ) (H H' : ℤ × ℤ →₀ ℤ) (k k' : ℕ)
    (F : FreeAlgebra (SymPoly 2 ℤ) Move) (E : Module.End K (List Pair →₀ K)) : Prop :=
  ∀ o : Fin 2 → ℤ × ℤ →₀ ℤ, (∀ x, o x (-(n : ℤ), -(n : ℤ)) = 0) →
    ∀ (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (f : List Pair → K),
      (∀ a : HeightFamily H' 2, v a.1 = seen n k' o f a.1) → ∀ b : HeightFamily H 2,
        moveHom φ F v b.1 =
          seen n k o (fun s => Finsupp.linearCombination K f (E (single s 1))) b.1

variable {k k' k'' : ℕ} {F F' : FreeAlgebra (SymPoly 2 ℤ) Move}
  {E E' : Module.End K (List Pair →₀ K)}

/-- Composites. -/
theorem Acts.mul (h : Acts φ n H H' k k' F E) (h' : Acts φ n H' H'' k' k'' F' E') :
    Acts φ n H H'' k k'' (F * F') (E' ∘ₗ E) := fun o ho v f hv b => by
  rw [map_mul, Module.End.mul_apply, h o ho _ _ (h' o ho v f hv) b]
  congr 2
  funext s
  have : Finsupp.linearCombination K (fun s => Finsupp.linearCombination K f (E' (single s 1))) =
      Finsupp.linearCombination K f ∘ₗ E' := by
    ext s
    simp
  rw [this]
  rfl

/-- The identity. -/
theorem Acts.one : Acts φ n H H k k 1 LinearMap.id := fun o _ v f hv b => by
  simpa using hv b

/-- The empty combination. -/
theorem Acts.zero : Acts φ n H H' k k' 0 0 := fun o _ v f hv b => by
  simp [seen]

/-- Sums. -/
theorem Acts.add (h : Acts φ n H H' k k' F E) (h' : Acts φ n H H' k k' F' E') :
    Acts φ n H H' k k' (F + F') (E + E') := fun o ho v f hv b => by
  rw [map_add, LinearMap.add_apply, Pi.add_apply, h o ho v f hv, h' o ho v f hv]
  simp only [seen, LinearMap.add_apply, map_add]
  split_ifs <;> simp

/-- Multiples. -/
theorem Acts.zsmul (h : Acts φ n H H' k k' F E) (c : ℤ) :
    Acts φ n H H' k k' (c • F) (c • E) := fun o ho v f hv b => by
  rw [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, h o ho v f hv]
  simp only [seen, LinearMap.smul_apply, map_zsmul]
  split_ifs <;> simp

/-! ### Large squares -/

/-- The level `h` has finitely many edges, and far on the left its heights are zero. -/
def IsFinite (h : Level) : Prop := ∃ N : ℕ, ∀ i : ℤ, (i ≤ -N → h i = 0) ∧ (N ≤ i → h i = h N)

variable {h : Level} {u v w : List Row}

/-- In a large square one sees the whole web, with nothing on its left. -/
theorem IsFinite.exists_height_nearest (hh : IsFinite h) (u : List Row) : ∃ N : ℕ, ∀ n ≥ N,
    (∀ p, height h u (nearest n p) = height h u p) ∧ ∀ j, height h u (-(n : ℤ), j) = 0 := by
  obtain ⟨N, hN⟩ := hh
  obtain ⟨M, hM⟩ := exists_forall_eq_zero u
  have hsum : ∀ w ⊆ u, ∀ i : ℤ, M < i.natAbs → w.sum i = 0 := by
    intro w hw i hi
    induction w with
    | nil => rfl
    | cons r w ih =>
      rw [List.cons_subset] at hw
      rw [List.sum_cons, Finsupp.add_apply, ih hw.2, hM r hw.1 i hi, add_zero]
  refine ⟨N + M + u.length + 1, fun n hn => ⟨fun p => ?_, fun j => ?_⟩⟩
  · have e₁ : (nearest n p).1 = max (-(n : ℤ)) (min n p.1) := rfl
    have e₂ : (nearest n p).2 = max (-(n : ℤ)) (min n p.2) := rfl
    have hdrop : u.drop (nearest n p).2.toNat = u.drop p.2.toNat := by
      by_cases h₂ : p.2 ≤ n
      · congr 1
        omega
      · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    rw [height, height, hdrop]
    by_cases h₁ : -(n : ℤ) ≤ p.1 ∧ p.1 ≤ n
    · rw [show (nearest n p).1 = p.1 by omega]
    · rw [hsum _ (List.drop_subset _ _) _ (by omega), hsum _ (List.drop_subset _ _) _ (by omega)]
      rcases le_or_gt p.1 (-(N : ℤ)) with h₃ | h₃
      · rw [(hN _).1 (by omega), (hN _).1 h₃]
      · rw [(hN _).2 (by omega), (hN p.1).2 (by omega)]
  · rw [height, (hN _).1 (by omega), hsum _ (List.drop_subset _ _) _ (by omega), add_zero]

/-- The combination `F` of foams from the web `u` to the web `v` over the level `h` acts by `E` in
all closed webs in which `u` is seen in a large square, with nothing on the left. -/
def ActsBy (φ : MvPolynomial (Fin 2) ℤ →+* K) (h : Level) (u v : List Row)
    (F : FreeAlgebra (SymPoly 2 ℤ) Move) (E : Module.End K (List Pair →₀ K)) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ H₀ H : ℤ × ℤ →₀ ℤ, (∀ p ∈ box n, H₀ p = height h u p) →
    (∀ p, H p = H₀ p + (height h v p - height h u p)) → Acts φ n H₀ H u.length v.length F E

end FoamCat.Sl2.AllWebs
