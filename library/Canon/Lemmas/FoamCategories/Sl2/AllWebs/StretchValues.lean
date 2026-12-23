/-
The values of repeated levels in closed webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SquarePairs

/-!
# The values of repeated levels

A web is seen in a closed web, and one of its levels is repeated or no longer is. The membranes that
move the rows below it act on colourings as the elementary foam does: the pair of the level is
repeated, or no longer is.

* `FoamCat.Sl2.AllWebs.actsBy_stretch`: **the values.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {h : Level} {u v : List Row}

/-- A level can be repeated if its labels are at most `2`. -/
theorem act_zero {x : Level} (hx : ∀ i, (x i - x (i - 1)).natAbs ≤ 2) :
    Row.act 0 (some x) = some x := by
  classical
  have hr : IsRow 0 x := fun i => by simpa using ⟨hx i, by simpa using hx (i + 1)⟩
  rw [Row.act, if_pos hr]
  simp

/-- The same levels at different rows of bricks. -/
theorem pairs_eq_pairs {b b' : Fin 2 → ℤ × ℤ → ℤ} {a a' : ℤ} {n : ℕ}
    (h : ∀ x i, ∀ k < n, b x (i, a + (k : ℕ)) = b' x (i, a' + (k : ℕ))) :
    pairs b a n = pairs b' a' n := by
  induction n generalizing a a' with
  | zero => rfl
  | succ n ih =>
    rw [pairs, pairs, ih fun x i k hk => by
      have := h x i (k + 1) (by omega)
      push_cast at this
      rwa [add_comm (k : ℤ), ← add_assoc, ← add_assoc] at this]
    congr 1
    funext x i
    simpa using h x i 0 (by omega)

/-- **The colourings of a web with a repeated level** in closed webs: at the border of the square
they are those of the web itself, and the pair of the level is repeated. -/
theorem exists_stretchPairs (hφ : φ (X 0) ≠ φ (X 1)) (hv : (wordAct Row.act v (some h)).isSome) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H H' : ℤ × ℤ →₀ ℤ, (∀ p ∈ box n, H p = height h (u ++ v) p) →
      (∀ p, H' p = H p + (height h (u ++ 0 :: v) p - height h (u ++ v) p)) →
        ∃ e : HeightFamily H 2 ≃ HeightFamily H' 2,
          IsDrawnEquiv φ (box n) (rowsDown v (u.length + 1)) (rowsUp v (u.length + 1)) e ∧
          ∀ a : HeightFamily H 2,
            (∀ x, ∀ p : ℤ × ℤ, n ≤ |p.1| ∨ n ≤ |p.2| → (e a).1 x p = a.1 x p) ∧
            let b := squarePair n a.1
            pairs b 0 ((u ++ v).length + 1) =
              pairs b 0 u.length ++ [fun x i => b x (i, u.length)] ++
                pairs b (u.length + 1) v.length ∧
            pairs (squarePair n (e a).1) 0 ((u ++ 0 :: v).length + 1) =
              pairs b 0 u.length ++ [fun x i => b x (i, u.length), fun x i => b x (i, u.length)] ++
                pairs b (u.length + 1) v.length := by
  obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨N, hN⟩ := exists_forall_eq_zero (u ++ v)
  refine ⟨N + (u ++ v).length + 2, fun n hn H H' hH hH' => ?_⟩
  have hv' : ∀ r ∈ v, ∀ i ∈ r.support, (r i).natAbs ≤ 2 ∧ |i| < n := fun r hr i hi => by
    refine ⟨(eq_height_of_wordAct hh').2 r hr i, ?_⟩
    have : ¬ N < i.natAbs := fun h =>
      Finsupp.mem_support_iff.1 hi (hN r (List.mem_append_right _ hr) i h)
    rw [Int.abs_eq_natAbs]
    omega
  obtain ⟨e, he, hd⟩ := exists_stretchEquiv hφ hv' (by omega) (c := 0)
    (fun p hp => by rw [hH p hp, zero_add]) hH'
  refine ⟨e, hd, fun a => ?_⟩
  -- where two levels are equal, the pair of heights is
  have hstep : ∀ x, ∀ p : ℤ × ℤ, p ∈ box n → (p.1, p.2 - 1) ∈ box n →
      height h (u ++ v) (p.1, p.2 - 1) = height h (u ++ v) p → a.1 x (p.1, p.2 - 1) = a.1 x p :=
    fun x p hp hp' h => by
      have := apply_hexNeighbour_eq (H := H) (p := p) (k := 0) (by
        simpa [hexNeighbour, hH _ hp, hH _ hp'] using h) a x
      simpa [hexNeighbour] using this
  have hsum : ∀ (k : ℕ) (i : ℤ), N < i.natAbs → ((u ++ v).drop k).sum i = 0 := fun k i hi => by
    rw [← Finsupp.applyAddHom_apply, map_list_sum]
    refine List.sum_eq_zero fun m hm => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
    exact hN r (List.mem_of_mem_drop hr) i hi
  refine ⟨fun x p hp => ?_, ?_⟩
  · rw [he]
    split_ifs with hp'
    · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hp
      rw [Int.abs_eq_natAbs] at hp'
      refine hstep x p (mem_box.2 (by omega)) (mem_box.2 (by simp only; omega)) ?_
      rw [height, height, hsum _ _ (by simp only; omega), hsum _ _ (by omega)]
    · rfl
  have hnear : ∀ i k : ℤ, 0 ≤ k → k ≤ n → nearest n (i, k) = (max (-(n : ℤ)) (min n i), k) :=
    fun i k hk hk' => Prod.ext rfl (by
      change max (-(n : ℤ)) (min n k) = k
      omega)
  have hlev : ∀ x i, ∀ k : ℕ, k ≤ (u ++ v).length + 1 → squarePair n (e a).1 x (i, (k : ℤ)) =
      squarePair n a.1 x (i, if k ≤ u.length then k else k - 1) := fun x i k hk => by
    have hi : |max (-(n : ℤ)) (min n i)| ≤ n := abs_le.2 (by omega)
    rw [squarePair, squarePair, hnear _ _ (by omega) (by omega), he]
    simp only [hi, true_and]
    split_ifs with h₁ h₂ h₂
    · omega
    · rw [hnear _ _ (by omega) (by omega)]
    · rw [hnear _ _ (by omega) (by omega)]
    · rw [hnear _ _ (by omega) (by omega)]
      refine (hstep x _ (mem_box.2 (by simp only; omega)) (mem_box.2 (by simp only; omega)) ?_).symm
      rw [height, height, List.drop_of_length_le (by simp only; omega),
        List.drop_of_length_le (by simp only; omega)]
  constructor
  · rw [List.length_append, add_right_comm, pairs_add, pairs_add]
    simp [pairs]
  · rw [show (u ++ 0 :: v).length + 1 = u.length + 2 + v.length by simp; ring, pairs_add, pairs_add]
    rw [List.length_append] at hlev
    refine congrArg₂ _ (congrArg₂ _ (pairs_eq_pairs fun x i k hk => ?_) ?_)
      (pairs_eq_pairs fun x i k hk => ?_)
    · rw [zero_add, hlev x i k (by omega), if_pos hk.le]
    · have h₁ : ∀ x i, squarePair n (e a).1 x (i, u.length) = squarePair n a.1 x (i, u.length) :=
        fun x i => by rw [hlev x i _ (by omega), if_pos le_rfl]
      have h₂ : ∀ x i, squarePair n (e a).1 x (i, u.length + 1) =
          squarePair n a.1 x (i, u.length) := fun x i => by
        have := hlev x i (u.length + 1) (by omega)
        rwa [if_neg (by omega), Nat.cast_add_one, add_sub_cancel_right] at this
      simp only [pairs, zero_add, h₁, h₂]
    · have := hlev x i (u.length + 2 + k) (by omega)
      rw [if_neg (by omega)] at this
      push_cast at this ⊢
      rw [zero_add, this]
      congr 2
      ring

/-- **The values of a repeated level**: in closed webs the membranes that move the rows below it act
as the elementary foam, and those back as the elementary foam back. -/
theorem actsBy_stretch (hφ : φ (X 0) ≠ φ (X 1)) (hh : IsFinite h)
    (hv : (wordAct Row.act v (some h)).isSome) (x : Fin 2 → K) :
    ActsBy φ h (u ++ v) (u ++ 0 :: v)
        ((rowsDown v (u.length + 1)).map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod
        (evaluation x (foamCell (some h) u .stretch v)) ∧
      ActsBy φ h (u ++ 0 :: v) (u ++ v)
        ((rowsUp v (u.length + 1)).map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod
        (evaluation x (foamCell (some h) u .shrink v)) := by
  obtain ⟨N, hN⟩ := exists_stretchPairs (u := u) hφ hv
  obtain ⟨N', hN'⟩ := hh.exists_height_nearest (u ++ v)
  obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 hv
  have key : ∀ n ≥ max N N', ∀ H H' : ℤ × ℤ →₀ ℤ, (∀ p ∈ box n, H p = height h (u ++ v) p) →
      (∀ p, H' p = H p + (height h (u ++ 0 :: v) p - height h (u ++ v) p)) →
        ∃ e : HeightFamily H 2 ≃ HeightFamily H' 2,
          IsDrawnEquiv φ (box n) (rowsDown v (u.length + 1)) (rowsUp v (u.length + 1)) e ∧
          ∀ (a : HeightFamily H 2) (o : Fin 2 → ℤ × ℤ →₀ ℤ) (f : List Pair → K),
            seen n (u ++ 0 :: v).length o f (e a).1 = seen n (u ++ v).length o (fun s =>
              Finsupp.linearCombination K f
                (evaluation x (foamCell (some h) u .stretch v) (single s 1))) a.1 ∧
            seen n (u ++ v).length o f a.1 = seen n (u ++ 0 :: v).length o (fun s =>
              Finsupp.linearCombination K f
                (evaluation x (foamCell (some h) u .shrink v) (single s 1))) (e a).1 := by
    intro n hn H H' hH hH'
    obtain ⟨e, hd, he⟩ := hN n (le_of_max_le_left hn) H H' hH hH'
    refine ⟨e, hd, fun a o f => ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := he a
    have hcol := colours_squarePair hH (hN' n (le_of_max_le_right hn)).1 a
    have hact : wordAct Row.act [0] (some h') = some h' := act_zero fun i => by
      have := hcol.isPlaneWeb.natAbs_sub_le (p := (i, u.length)) (q := (i - 1, u.length))
        (by simp [IsNearBrick])
      have e := fun i => height_append (h := h) (u := u) (v := v) i 0
      simp only [Nat.cast_zero, add_zero] at e
      rwa [e, e, ← congrFun (eq_height_of_wordAct hh').1 i,
        ← congrFun (eq_height_of_wordAct hh').1 (i - 1)] at this
    have hiff : (∀ x, ∀ p : ℤ × ℤ, n ≤ |p.1| ∨ n ≤ |p.2| → (e a).1 x p = o x p) ↔
        ∀ x, ∀ p : ℤ × ℤ, n ≤ |p.1| ∨ n ≤ |p.2| → a.1 x p = o x p :=
      forall_congr' fun x => forall_congr' fun p => forall_congr' fun hp => by rw [h₀ x p hp]
    classical
    constructor
    · refine if_congr hiff ?_ rfl
      beta_reduce
      rw [h₁, h₂, evaluation_foamCell (p := .stretch) x hh' ⟨rfl, hact.symm, trivial⟩
        (length_pairs ..) (length_pairs ..)]
      refine ((congrArg _ (embed_single ..)).trans ?_).symm
      rw [Finsupp.linearCombination_single, one_smul]
    · refine if_congr hiff.symm ?_ rfl
      beta_reduce
      rw [h₁, h₂, evaluation_foamCell (p := .shrink) x hh' ⟨by rw [hact]; rfl, hact, trivial⟩
        (length_pairs ..) (length_pairs ..)]
      refine ((congrArg _ (embed_single ..)).trans ?_).symm
      rw [Finsupp.linearCombination_single, one_smul]
  constructor <;> refine ⟨max N N', fun n hn H₀ H h₀ hH o _ f g hf b => ?_⟩
  · obtain ⟨e, hd, he⟩ := key n hn H₀ H h₀ hH
    rw [hd.apply, hf, (he b o g).1]
  · obtain ⟨e, hd, he⟩ := key n hn H H₀ (fun p hp => by rw [hH, h₀ p hp]; ring)
      fun p => by rw [hH]; ring
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [hd.symm_apply, hf, (he a o g).2]

end FoamCat.Sl2.AllWebs
