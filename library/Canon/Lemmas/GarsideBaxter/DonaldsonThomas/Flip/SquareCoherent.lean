import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InnerVertices
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SquareAmalgam

/-!
# A flip is coherent on every square without adjacent glued sides

In a square whose adjacent sides are not glued to each other, two points are one vertex of the
surface only on opposite sides, far apart. So at each step of a flip the glued points are joined
to the mutated one in the same direction, and the mutations commute with the amalgamation.

* `GarsideBaxter.DonaldsonThomas.eq_or_glued_of_mk_eq`: when two vertices of faces are one.
* `GarsideBaxter.DonaldsonThomas.SideFlip.opposite_of_squareMap_eq`: glued points are opposite.
* `GarsideBaxter.DonaldsonThomas.SideFlip.isCoherentRun_square`: the flip is coherent.
-/

open Cluster Cluster.FlipSeed

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ} {F E : Type*} {side : F → Fin 3 → E}

/-- Gluing is symmetric. -/
theorem vertexGlued_symm {a b : F × TriangleVertex m} (h : VertexGlued side m a b) :
    VertexGlued side m b a := by
  obtain ⟨k, l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨l, k, h₁.symm, h₂.symm, h₄, h₃, h₆.symm, h₅.symm⟩

/-- Two vertices of faces name one vertex exactly when they are equal or glued. -/
theorem eq_or_glued_of_mk_eq (hle : Surface.SideLeTwo side) {a b : F × TriangleVertex m}
    (h : Quot.mk (VertexGlued side m) a = Quot.mk (VertexGlued side m) b) :
    a = b ∨ VertexGlued side m a b := by
  have trans : ∀ x y, VertexGlued side m x y → (a = x ∨ VertexGlued side m a x) →
      (a = y ∨ VertexGlued side m a y) := by
    rintro ⟨g, x⟩ ⟨g', y⟩ hxy (rfl | hax)
    · exact Or.inr hxy
    obtain ⟨f, p⟩ := a
    obtain ⟨k, l, hne, hs, hp, hx, e₁, e₂⟩ := hax
    obtain ⟨l', l'', hne', hs', hx', hy, e₁', e₂'⟩ := hxy
    obtain rfl : l = l' := add_right_cancel (eq_of_faceWeight_eq_zero hx hx')
    rcases hle (f, k) (g, l) (g', l'') hs hs' with h | h | h
    · exact absurd h hne
    · exact absurd h hne'
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine Or.inl (Prod.ext rfl (eq_of_mem_side hp hy ?_))
      simp only at *
      omega
  have key := congrArg (Quot.lift (fun x => a = x ∨ VertexGlued side m a x) fun x y h =>
    propext ⟨trans x y h, trans y x (vertexGlued_symm h)⟩) h
  exact key.mp (Or.inl rfl)

section Step

variable {I J : Type*} [DecidableEq I]

/-- A list of vertices with no arrows between them is coherent when each of them is. -/
theorem isCoherentRun_of_pairwise (g : I → J) :
    ∀ {ks : List I} {W : Matrix I I ℤ}, ks.Nodup →
      (∀ k ∈ ks, ∀ l ∈ ks, W k l = 0) → (∀ k ∈ ks, IsCoherentAt g W k) →
      IsCoherentRun g W ks := by
  intro ks
  induction ks with
  | nil => exact fun _ _ _ => trivial
  | cons k ks ih =>
    intro W hnd hzero hc
    obtain ⟨hk, hnd⟩ := List.nodup_cons.1 hnd
    have hW : ∀ l ∈ ks, ∀ i, matrixMutation id W k i l = W i l ∧
        matrixMutation id W k l i = W l i := by
      intro l hl i
      have h₁ := hzero k (by simp) l (by simp [hl])
      have h₂ := hzero l (by simp [hl]) k (by simp)
      have hlk : l ≠ k := fun e => hk (e ▸ hl)
      by_cases hik : i = k
      · subst hik
        simp [matrixMutation, h₁, h₂]
      · simp [matrixMutation, hik, hlk, h₁, h₂]
    refine ⟨hc k (by simp), ih hnd (fun l hl l' hl' => ?_) fun l hl i j hij => ?_⟩
    · rw [(hW l' hl' l).1]
      exact hzero l (by simp [hl]) l' (by simp [hl'])
    · rw [(hW l hl i).1, (hW l hl i).2, (hW l hl j).1, (hW l hl j).2]
      exact hc l (by simp [hl]) i j hij

end Step

namespace SideFlip

variable {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3}

/-- The face and the position of a point of the square: the first face up to the diagonal. -/
theorem rep_cases (hm : 2 ≤ m) (i : QuadPoint m) :
    (∃ q, quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1 = oldFirst f₁ k₁ q ∧
        firstPoint q = i.1) ∨
      ∃ q, quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1 = oldSecond f₂ k₂ q ∧
        secondPoint q = i.1 ∧ 0 < i.1.2 := by
  by_cases h : i.1.2 ≤ 0
  · obtain ⟨q, hq⟩ := exists_firstPoint i.2 h
    exact Or.inl ⟨q, by rw [← hq, quadVertex_firstPoint], hq⟩
  · exact (exists_label hm i).imp id fun ⟨q, h₁, h₂⟩ => ⟨q, h₁, h₂, not_le.1 h⟩

/-- The side of the square of a point on it. -/
theorem point_of_side (hm : 2 ≤ m) (i : QuadPoint m) {k : Fin 3} {a : F × TriangleVertex m}
    (ha : a = quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1)
    (hk : faceWeight a.2 (k + 2) = 0) :
    (a.1, k) = (f₁, k₁) ∨
      (a.1, k) = (f₁, k₁ + 1) ∧ 2 * i.1.2 - i.1.1 = -(m : ℤ) ∨
      (a.1, k) = (f₁, k₁ + 2) ∧ i.1.1 = -(m : ℤ) ∨
      (a.1, k) = (f₂, k₂ + 1) ∧ 2 * i.1.2 - i.1.1 = (m : ℤ) ∨
      (a.1, k) = (f₂, k₂ + 2) ∧ i.1.1 = (m : ℤ) := by
  subst ha
  rcases rep_cases (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm i with
    ⟨q, hq, hqi⟩ | ⟨q, hq, hqi, hpos⟩
  · have := q.valid
    obtain ⟨a1, a2, -, a4⟩ := fin_three_shift k₁
    have e := faceWeight_rotate_two (k₁ + 1) q
    simp only [hq, oldFirst] at hk ⊢
    rw [← hqi]
    simp only [firstPoint, Prod.mk.injEq, true_and]
    rcases Surface.fin_three_cases k₁ k with rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [e] at hk
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · rw [a4, faceWeight_rotate_self] at hk
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · have := q.valid
    obtain ⟨a1, a2, -, a4⟩ := fin_three_shift k₂
    have e := faceWeight_rotate_two (k₂ + 1) q
    have e' := faceWeight_rotate_one (k₂ + 1) q
    simp only [hq, oldSecond] at hk ⊢
    rw [← hqi] at hpos ⊢
    simp only [a1] at e'
    simp only [secondPoint, Prod.mk.injEq, true_and] at hpos ⊢
    rcases Surface.fin_three_cases k₂ k with rfl | rfl | rfl
    · rw [e'] at hk
      omega
    · rw [e] at hk
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
    · rw [a4, faceWeight_rotate_self] at hk
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))

variable (hm : 2 ≤ m) (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂)
  (hle : Surface.SideLeTwo side) (hT₁ : Function.Injective (side f₁))
  (hT₂ : Function.Injective (side f₂)) (hne₁ : side f₁ (k₁ + 2) ≠ side f₂ (k₂ + 1))
  (hne₂ : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 1))
include hf hd hle hT₁ hT₂ hne₁ hne₂

/-- Two different points that are one vertex lie on two opposite sides. -/
theorem opposite_of_squareMap_eq {i j : QuadPoint m}
    (h : squareMap side f₁ k₁ f₂ k₂ hm i = squareMap side f₁ k₁ f₂ k₂ hm j) (hij : i ≠ j) :
    i.1.1 - j.1.1 = 2 * (m : ℤ) ∨ j.1.1 - i.1.1 = 2 * (m : ℤ) ∨
      (2 * i.1.2 - i.1.1) - (2 * j.1.2 - j.1.1) = 2 * (m : ℤ) ∨
      (2 * j.1.2 - j.1.1) - (2 * i.1.2 - i.1.1) = 2 * (m : ℤ) := by
  rcases eq_or_glued_of_mk_eq hle h with e | ⟨k, l, hne, hs, hak, hbl, -, -⟩
  · refine absurd (Subtype.ext ?_) hij
    rcases rep_cases (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm i with
      ⟨p, hp, hpi⟩ | ⟨p, hp, hpi, -⟩ <;>
      rcases rep_cases (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm j with
        ⟨q, hq, hqj⟩ | ⟨q, hq, hqj, -⟩ <;>
      rw [hp, hq] at e <;>
      first
        | exact absurd (congrArg Prod.fst e) hf
        | exact absurd (congrArg Prod.fst e).symm hf
        | rw [← hpi, ← hqj, (rotate _).injective (congrArg Prod.snd e)]
  have hi := point_of_side hm i rfl hak
  have hj := point_of_side hm j rfl hbl
  generalize quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1 = a at *
  generalize quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) j.1 = b at *
  have hpartner : ∀ {c c' : F × Fin 3}, c ≠ c' → side c.1 c.2 = side c'.1 c'.2 →
      c = (f₁, k₁) → c' = (f₂, k₂) := by
    rintro c c' hcc hc rfl
    rcases hle c' (f₁, k₁) (f₂, k₂) hc.symm hd with h' | h' | h'
    exacts [absurd h'.symm hcc, absurd (congrArg Prod.fst h') hf, h']
  have hside : ∀ {c : F × Fin 3}, c = (f₂, k₂) → c ≠ (f₁, k₁) ∧ c ≠ (f₁, k₁ + 1) ∧
      c ≠ (f₁, k₁ + 2) ∧ c ≠ (f₂, k₂ + 1) ∧ c ≠ (f₂, k₂ + 2) := by
    rintro c rfl
    exact ⟨fun e => hf (congrArg Prod.fst e).symm, fun e => hf (congrArg Prod.fst e).symm,
      fun e => hf (congrArg Prod.fst e).symm,
      fun e => Surface.fin_three_add_one_ne k₂ (congrArg Prod.snd e).symm,
      fun e => Surface.fin_three_add_two_ne k₂ (congrArg Prod.snd e).symm⟩
  by_cases hi₀ : (a.1, k) = (f₁, k₁)
  · obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hside (hpartner hne hs hi₀)
    rcases hj with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [absurd h n₁, absurd h n₂, absurd h n₃, absurd h n₄, absurd h n₅]
  by_cases hj₀ : (b.1, l) = (f₁, k₁)
  · obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hside (hpartner (Ne.symm hne) hs.symm hj₀)
    rcases hi with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [absurd h n₁, absurd h n₂, absurd h n₃, absurd h n₄, absurd h n₅]
  rcases hi.resolve_left hi₀ with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ | ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;>
    rcases hj.resolve_left hj₀ with ⟨hj, hj'⟩ | ⟨hj, hj'⟩ | ⟨hj, hj'⟩ | ⟨hj, hj'⟩ <;>
    obtain ⟨hf₁, rfl⟩ := Prod.ext_iff.1 hi <;> obtain ⟨hf₂, rfl⟩ := Prod.ext_iff.1 hj <;>
    simp only at hf₁ hf₂ <;> rw [hf₁, hf₂] at hs hne <;>
    first
      | omega
      | exact absurd rfl hne
      | exact absurd hs hne₁
      | exact absurd hs.symm hne₁
      | exact absurd hs hne₂
      | exact absurd hs.symm hne₂
      | exact absurd (hT₁ hs) (Surface.fin_three_add_two_ne_add_one k₁)
      | exact absurd (hT₁ hs).symm (Surface.fin_three_add_two_ne_add_one k₁)
      | exact absurd (hT₂ hs) (Surface.fin_three_add_two_ne_add_one k₂)
      | exact absurd (hT₂ hs).symm (Surface.fin_three_add_two_ne_add_one k₂)

/-- The mutations of a flip are coherent for the square map. -/
theorem isCoherentRun_square :
    IsCoherentRun (squareMap side f₁ k₁ f₂ k₂ hm) (quadMatrix m) (quadMutations m) := by
  have hskew : ∀ n a b, quadStage hm n a b = -quadStage hm n b a := fun n a b => by
    have h₁ := form_seedAfter quadEta_skew (quadSteps hm n) (quadMatrix m) _ quadEta_single a b
    have h₂ := form_seedAfter quadEta_skew (quadSteps hm n) (quadMatrix m) _ quadEta_single b a
    rw [quadEta_skew, h₁] at h₂
    simp only [quadStage]
    omega
  have key : ∀ n, n ≤ m - 1 →
      IsCoherentRun (squareMap side f₁ k₁ f₂ k₂ hm) (quadMatrix m) (quadSteps hm n) := by
    intro n hn
    induction n with
    | zero => simp [quadSteps, IsCoherentRun]
    | succ n ih =>
      rw [quadSteps_succ, isCoherentRun_append]
      refine ⟨ih (by omega), isCoherentRun_of_pairwise _ (nodup_quadStep hm hn)
        (fun k hk l hl => ?_) fun k hk a b hab => ?_⟩
      · have hk' := (mem_quadStep hm hn).1 hk
        have hl' := (mem_quadStep hm hn).1 hl
        refine (quadStage_apply hm hn hk' l).trans (neg_eq_zero.2 ?_)
        simp only [InStep] at hk' hl'
        simp (disch := omega) only [squareArrows, ind, if_neg, sub_zero]
      · change 0 ≤ quadStage hm n a k * quadStage hm n b k ∧
          0 ≤ quadStage hm n k a * quadStage hm n k b
        have hk' := (mem_quadStep hm hn).1 hk
        rw [hskew n a k, hskew n b k, neg_mul_neg, and_self, quadStage_apply hm hn hk',
          quadStage_apply hm hn hk', neg_mul_neg]
        rcases eq_or_ne a b with rfl | hne
        · exact mul_self_nonneg _
        have hopp := opposite_of_squareMap_eq hm hf hd hle hT₁ hT₂ hne₁ hne₂ hab hne
        simp only [squareArrows, ind]
        split_ifs <;> omega
  rw [quadMutations_eq hm]
  exact key _ le_rfl

end SideFlip

end GarsideBaxter.DonaldsonThomas
