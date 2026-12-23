/-
Two rows of heights are carried onto drawn pieces between straight strands.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Blends
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.DrawnPieces
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Levels

/-!
# Two rows of heights with straight strands

If all strands but those of one piece keep their places from one row of heights to the next, then
the picture of the two rows is carried onto straight strands beside this piece by a homeomorphism of
the plane. Below and above the two rows it is given by order isomorphisms of the line, so it can be
continued there.

* `FoamCat.Sl2.CarriesRows`: the homeomorphism carries the picture of two rows onto a given set.
* `FoamCat.Sl2.KeepsSides`: the strands beside a piece keep their places.
* `FoamCat.Sl2.KeepsSides.exists_arc`, `FoamCat.Sl2.KeepsSides.exists_vertex`: the homeomorphisms.
-/

open Set Jordan Skein.WebDrawing Function

namespace FoamCat.Sl2

/-- The homeomorphism `ψ` of the plane is given by order isomorphisms of the line below the height
`-2` and above the real line. -/
structure Joins (θ θ' : ℝ ≃o ℝ) (ψ : ℂ ≃ₜ ℂ) : Prop where
  /-- Below the strip it is given by the first isomorphism. -/
  low : ∀ z, z.im ≤ -2 → ψ z = ⟨θ z.re, z.im⟩
  /-- Above the strip it is given by the second isomorphism. -/
  high : ∀ z, 0 ≤ z.im → ψ z = ⟨θ' z.re, z.im⟩

/-- The homeomorphism `ψ` carries the picture of the rows `T` and `T'` onto `S`, and its vertices
onto `V`. -/
structure CarriesRows (T T' : ℤ → ℤ) (θ θ' : ℝ ≃o ℝ) (S V : Set ℂ) (ψ : ℂ ≃ₜ ℂ) : Prop extends
    Joins θ θ' ψ where
  /-- The edges. -/
  image : ψ '' rowPicture T T' = S
  /-- The vertices. -/
  image_nodes : ψ '' rowNodes T T' = V

variable {θ θ' : ℝ ≃o ℝ} {Λ φ : ℂ ≃ₜ ℂ} {X X' : ℤ → ℤ} {t : List ℤ} {a m n r : ℕ} {A t₀ : ℤ}

/-- A blend joins the two isomorphisms, also after a homeomorphism that moves only the strip. -/
theorem IsBlend.joins (h : IsBlend θ θ' Λ) (hφ : ∀ z, z.im ∉ Ioo (-2) 0 → φ z = z) :
    Joins θ θ' (Λ.trans φ) where
  low z hz := by
    rw [Homeomorph.trans_apply, hφ _ fun h' => ?_, h.of_le hz]
    rw [h.im_eq] at h'
    exact h'.1.not_ge hz
  high z hz := by
    rw [Homeomorph.trans_apply, hφ _ fun h' => ?_, h.of_ge hz]
    rw [h.im_eq] at h'
    exact h'.2.not_ge hz

/-- The strands at the positions `X` on one row and `X'` on the next one keep their places, but for
those of a piece with `m` lower and `n` upper legs between the uprights `A` and `B`, which has `a`
strands on its left and `r` on its right. -/
structure KeepsSides (X X' : ℤ → ℤ) (a m n r : ℕ) (A B : ℤ) : Prop where
  /-- The positions on the lower row increase. -/
  lower : StrictMono X
  /-- The positions on the upper row increase. -/
  upper : StrictMono X'
  /-- The strands on the left keep their places. -/
  eq_left : ∀ k : ℕ, k < a → X' k = X k
  /-- The strands on the right keep their places. -/
  eq_right : ∀ k : ℕ, k < r → X' (a + n + k) = X (a + m + k)
  /-- The strands on the left are on the left of the piece. -/
  lt_left : X (a - 1) < A ∧ X' (a - 1) < A
  /-- The strands on the right are on the right of the piece. -/
  lt_right : B < X (a + m) ∧ B < X' (a + n)
  /-- The lower legs of the piece. -/
  mem : ∀ k : ℕ, a ≤ k → k < a + m → A ≤ X k ∧ X k ≤ B

namespace KeepsSides

variable {B : ℤ}

/-- The uprights beside the piece. -/
theorem setOf_eq (h : KeepsSides X X' a m n r A B) (ht : ∀ c ∈ t, c ≠ 0)
    (hlen : t.length = a + m + r) :
    {i | (i < A ∨ B < i) ∧ level X t (i - 1) ≠ level X t i} =
      {i | (∃ k < a, i = X (k : ℕ)) ∨ ∃ k < r, i = X (a + m + (k : ℕ))} := by
  ext i
  simp only [mem_ofPred_eq, level_ne_iff h.lower ht, hlen]
  constructor
  · rintro ⟨hi, k, hk, rfl⟩
    rcases lt_or_ge k a with h₁ | h₁
    · exact .inl ⟨k, h₁, rfl⟩
    rcases lt_or_ge k (a + m) with h₂ | h₂
    · have := h.mem k h₁ h₂
      omega
    · exact .inr ⟨k - (a + m), by omega, congrArg X (by omega)⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨.inl ((h.lower.monotone (by omega)).trans_lt h.lt_left.1), k, by omega, rfl⟩
    · exact ⟨.inr (h.lt_right.1.trans_le (h.lower.monotone (by omega))), a + m + k, by omega,
        by push_cast; rfl⟩

/-- The strands beside the piece are straightened. -/
theorem image_uprights (h : KeepsSides X X' a m n r A B) (ht : ∀ c ∈ t, c ≠ 0)
    (hlen : t.length = a + m + r) (hθ : ∀ k : ℤ, θ (X k) = k) (hθ' : ∀ k : ℤ, θ' (X' k) = k)
    (hΛ : IsBlend θ θ' Λ) :
    Λ '' uprights {i | (i < A ∨ B < i) ∧ level X t (i - 1) ≠ level X t i} =
      sideStrands 2 a r (gain m n (-2)) := by
  rw [h.setOf_eq ht hlen]
  refine hΛ.image_uprights (X := fun k => X k) (Y := fun k => X (a + m + k)) (fun k hk => ?_)
    fun k hk => ?_
  · exact ⟨by simpa using hθ k, by simpa [h.eq_left k hk] using hθ' k⟩
  · exact ⟨by simpa using hθ (a + m + k), by simpa [h.eq_right k hk] using hθ' (a + n + k)⟩

/-- The bounds of the piece. -/
theorem bounds (h : KeepsSides X X' a m n r A B) (hθ : ∀ k : ℤ, θ (X k) = k)
    (hθ' : ∀ k : ℤ, θ' (X' k) = k) :
    (a - 1 < θ A ∧ a - 1 < θ' A) ∧ θ B < a + m ∧ θ' B < a + n := by
  have e₁ := hθ (a - 1)
  have e₂ := hθ' (a - 1)
  have e₃ := hθ (a + m)
  have e₄ := hθ' (a + n)
  push_cast at e₁ e₂ e₃ e₄
  rw [← e₁, ← e₃, ← e₄, θ.lt_iff_lt, θ.lt_iff_lt, θ'.lt_iff_lt]
  refine ⟨⟨by exact_mod_cast h.lt_left.1, ?_⟩, by exact_mod_cast h.lt_right.1,
    by exact_mod_cast h.lt_right.2⟩
  rw [e₁, ← e₂, θ'.lt_iff_lt]
  exact_mod_cast h.lt_left.2

/-- A change of one column is carried onto an arc between straight strands. -/
theorem exists_arc (h : KeepsSides X X' a m n r A (A + 1)) (ht : ∀ c ∈ t, c ≠ 0)
    (hlen : t.length = a + m + r) (hθ : ∀ k : ℤ, θ (X k) = k) (hθ' : ∀ k : ℤ, θ' (X' k) = k)
    (hT : t₀ ≠ level X t A) {u v : ℝ}
    (hu : level X t (A - 1) = level X t A ∧ u = 0 ∨ level X t (A - 1) = t₀ ∧ u = -2)
    (hv : level X t (A + 1) = level X t A ∧ v = 0 ∨ level X t (A + 1) = t₀ ∧ v = -2)
    {g : ℝ → ℝ} {p q : ℂ} {Q : Set ℂ} (H : IsSideArc 2 a g p q Q) (hg : g 0 = n ∧ g (-2) = m)
    (hp : u = 0 ∧ p = ⟨θ' A, 0⟩ ∨ u = -2 ∧ p = ⟨θ A, -2⟩)
    (hq : v = 0 ∧ q = ⟨θ' (A + 1), 0⟩ ∨ v = -2 ∧ q = ⟨θ (A + 1), -2⟩) :
    ∃ ψ, CarriesRows (level X t) (update (level X t) A t₀) θ θ' (sideStrands 2 a r g ∪ Q) ∅ ψ := by
  obtain ⟨Λ, hΛ⟩ := exists_blend θ θ'
  have hΛ : IsBlend θ θ' Λ := hΛ
  have hb := h.bounds hθ hθ'
  push_cast at hb
  have hu' : u = 0 ∨ u = -2 := hu.imp (fun h => h.2) fun h => h.2
  have hv' : v = 0 ∨ v = -2 := hv.imp (fun h => h.2) fun h => h.2
  have K := hΛ.isSideArc hb.1.1 hb.1.2 hb.2.1 hb.2.2 hu' hv'
  have e₁ : Λ ⟨A, u⟩ = p := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hΛ.of_ge le_rfl, hΛ.of_le le_rfl]
  have e₂ : Λ ⟨A + 1, v⟩ = q := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hΛ.of_ge le_rfl, hΛ.of_le le_rfl]
  rw [e₁, e₂] at K
  obtain ⟨φ, k₁, k₂⟩ := K.exists_homeomorph H (by rw [hg.1, gain_of_ge (by norm_num)])
    (by rw [hg.2, gain_of_le le_rfl]) r
  refine ⟨Λ.trans φ, hΛ.joins k₁, ?_, by
    rw [rowNodes_update (hu.imp And.left And.left) (hv.imp And.left And.left), image_empty]⟩
  rw [← k₂, rowPicture_update hT hu hv, show ⇑(Λ.trans φ) = φ ∘ Λ from rfl, image_comp, image_union]
  congr 2
  rw [← h.image_uprights ht hlen hθ hθ' hΛ]
  congr 2
  ext i
  simp only [mem_ofPred_eq, ← and_assoc]
  exact and_congr_left' (by omega)

/-- A change of two neighbouring columns is carried onto a vertex between straight strands. -/
theorem exists_vertex (h : KeepsSides X X' a 0 3 r A (A + 2)) (ht : ∀ c ∈ t, c ≠ 0)
    (hlen : t.length = a + r) (hθ : ∀ k : ℤ, θ (X k) = k) (hθ' : ∀ k : ℤ, θ' (X' k) = k)
    (hX' : ∀ k : ℕ, k < 3 → X' (a + k) = A + k) {t₁ : ℤ} (h₀ : t₀ ≠ level X t A)
    (h₁ : t₁ ≠ level X t A) (h₀₁ : t₀ ≠ t₁)
    (hA : level X t (A - 1) = level X t A ∧ level X t (A + 1) = level X t A ∧
      level X t (A + 2) = level X t A) :
    ∃ ψ, CarriesRows (level X t) (update (update (level X t) A t₀) (A + 1) t₁) θ θ' (slab a 0 3 r)
      {⟨a + 1, -1⟩} ψ := by
  obtain ⟨Λ, hΛ⟩ := exists_blend θ θ'
  have hΛ : IsBlend θ θ' Λ := hΛ
  have hb := h.bounds hθ hθ'
  push_cast at hb
  have K := hΛ.isSideStar (m := 0) (n := 3) hb.1.1 hb.1.2 (by simpa using hb.2.1)
    (by simpa using hb.2.2)
  have H := isSideStar_vertex (h := 2) le_rfl a 3
  have e : (fun j : Fin 3 => Λ ⟨A + (j : ℕ), 0⟩) = fun j : Fin 3 => ⟨a + (j : ℕ), 0⟩ := by
    funext j
    rw [hΛ.of_ge le_rfl]
    have := hθ' (a + (j : ℕ))
    rw [hX' _ j.2] at this
    push_cast at this
    simp only [this]
  rw [e] at K
  obtain ⟨φ, k₁, k₂, k₃, -⟩ := K.exists_homeomorph H rfl rfl r
  refine ⟨Λ.trans φ, hΛ.joins k₁, ?_, by
    rw [rowNodes_update_update h₀ h₁ h₀₁ hA.1 hA.2.1 hA.2.2, image_singleton,
      Homeomorph.trans_apply, k₃]
    norm_num⟩
  rw [slab_vertex a r three_pos, ← k₂, rowPicture_update_update h₀ h₁ h₀₁ hA.1 hA.2.1 hA.2.2,
    show ⇑(Λ.trans φ) = φ ∘ Λ from rfl, image_comp, image_union, ← image_iUnion]
  congr 3
  · rw [← h.image_uprights ht (by omega) hθ hθ' hΛ]
    congr 2
    ext i
    simp only [mem_ofPred_eq, ← and_assoc]
    exact and_congr_left' (by omega)
  · ext z
    simpa [Fin.exists_fin_succ, brickLeg, add_assoc, one_add_one_eq_two] using or_assoc

end KeepsSides

end FoamCat.Sl2
