/-
Foams between sl2 webs that are drawn in a square.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Sphere
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.DrawnDegrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SquarePairs

/-!
# Foams that are drawn in a square

Elementary foams are drawn with membranes and dots in every closed web in which the lower web is
seen in a large square.  A combination of composites of elementary foams is drawn in a square if all
these membranes and dots are there.

* `FoamCat.Sl2.AllWebs.squareCells`: what is drawn in a square.
* `FoamCat.Sl2.AllWebs.exists_mem_squareCells`: **all foams are drawn in some square.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open FreeAlgebra (ι)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {h : Level} {n n' : ℕ} {u v w : List Row} {σ τ : Cell} {W W' W'' : ℤ × ℤ → ℤ}
  {l l' : List Move} {d d' : ℤ}

/-- Elementary foams after other ones. -/
theorem Leads.trans (hl : Leads n W W' l d) (hl' : Leads n W' W'' l' d') :
    Leads n W W'' (l ++ l') (d + d') := by
  refine ⟨fun p hp => (hl'.eq_outside p hp).trans (hl.eq_outside p hp), fun H₀ H c h₀ hH => ?_⟩
  obtain ⟨H₁, hH₁⟩ := exists_replaced H₀ hl.eq_outside
  obtain ⟨T, hT⟩ := hl.exists_isComposite H₀ H₁ c h₀ hH₁
  obtain ⟨T', hT'⟩ := hl'.exists_isComposite H₁ H c (fun p hp => by rw [hH₁, h₀ p hp]; ring)
    fun p => by rw [hH₁, hH]; ring
  exact ⟨_, hT.trans hT'⟩

/-- The combinations of foams from the web `u` to the web `v` over the level `h` that are drawn with
membranes and dots in the square of size `n`, up to relations. -/
def squareCells (h : Level) (n : ℕ) (u v : List Row) : Submodule ℤ Cell :=
  Submodule.span ℤ {σ | σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v ∧
      ∃ l d, draw σ = (l.map (ι _)).prod ∧ Leads n (height h u) (height h v) l d} ⊔
    ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (some h) u v

/-- They are combinations of foams. -/
theorem squareCells_le_cells :
    squareCells h n u v ≤ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v :=
  sup_le (Submodule.span_le.2 fun _ hσ => hσ.1) (ideal_le_cells _ _ _)

/-- What is drawn in a square is drawn in larger ones. -/
theorem squareCells_mono (hn : n ≤ n') : squareCells h n u v ≤ squareCells h n' u v :=
  sup_le_sup (Submodule.span_mono fun _ ⟨hσ, l, d, hd, hl⟩ => ⟨hσ, l, d, hd, hl.mono hn⟩) le_rfl

/-- **Composites** of what is drawn in a square are drawn there. -/
theorem mul_mem_squareCells (hσ : σ ∈ squareCells h n u v) (hτ : τ ∈ squareCells h n v w) :
    σ * τ ∈ squareCells h n u w := by
  obtain ⟨σ, h₁, ρ, hρ, rfl⟩ := Submodule.mem_sup.1 hσ
  obtain ⟨τ, h₂, ρ', hρ', rfl⟩ := Submodule.mem_sup.1 hτ
  rw [mul_add, add_mul, add_assoc]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (add_mem
    (mul_mem_ideal_of_mem_cells hρ (squareCells_le_cells (Submodule.mem_sup_left h₂)))
    (mul_mem_ideal_of_mem_cells' (squareCells_le_cells hσ) hρ')))
  clear hσ hτ
  induction h₁, h₂ using Submodule.span_induction₂ with
  | mem_mem σ τ h₁ h₂ =>
    obtain ⟨hσ, l, d, hd, hl⟩ := h₁
    obtain ⟨hτ, l', d', hd', hl'⟩ := h₂
    exact Submodule.subset_span ⟨mul_mem_cells hσ hτ, l ++ l', d + d', by simp [hd, hd'],
      hl.trans hl'⟩
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

/-- Elementary foams that are not spheres. -/
theorem exists_foamCell_mem_squareCells (u v : List Row) {s t : List Row} (p : Piece s t)
    (hp : (⟨s, t, p⟩ : Σ s t, Piece s t) ≠ ⟨[], [], .sphere⟩) :
    ∃ n, foamCell (some h) u p v ∈ squareCells h n (u ++ s ++ v) (u ++ t ++ v) := by
  have hmem := foamCell_mem_cells (z := some h) (k := ℤ) u p v
  rcases hv : wordAct Row.act v (some h) with _ | h'
  · exact ⟨0, by simp [foamCell, hv]⟩
  by_cases hf : p.IsFoam h'
  swap
  · exact ⟨0, by simp [foamCell, hv, hf]⟩
  have e : foamCell (some h) u p v = ι ℤ (u, ⟨(h', ⟨s, t, p⟩), hf⟩, v) := by simp [foamCell, hv, hf]
  rw [e] at hmem ⊢
  obtain ⟨n, w, hw | hw, hn⟩ := exists_leads_layer (h := h)
    (l := (u, ⟨(h', ⟨s, t, p⟩), hf⟩, v)) hv.symm hp
  · exact ⟨n, Submodule.mem_sup_left (Submodule.subset_span ⟨hmem, w, _, hw, hn⟩)⟩
  · refine ⟨n, Submodule.mem_sup_left ?_⟩
    rw [← neg_mem_iff]
    exact Submodule.subset_span ⟨neg_mem hmem, w, _, by
      rw [map_neg, hw]
      exact neg_neg (w.map (ι (SymPoly 2 ℤ))).prod, hn⟩

/-- Composites of foams that are drawn in squares. -/
theorem exists_mul_mem_squareCells (hσ : ∃ n, σ ∈ squareCells h n u v)
    (hτ : ∃ n, τ ∈ squareCells h n v w) : ∃ n, σ * τ ∈ squareCells h n u w := by
  obtain ⟨n, hσ⟩ := hσ
  obtain ⟨n', hτ⟩ := hτ
  exact ⟨max n n', mul_mem_squareCells (squareCells_mono (le_max_left _ _) hσ)
    (squareCells_mono (le_max_right _ _) hτ)⟩

/-- Nothing is drawn. -/
theorem one_mem_squareCells (h : Level) (n : ℕ) (u : List Row) : 1 ∈ squareCells h n u u :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨one_mem_cells _ _, [], 0, by simp,
    fun _ _ => rfl, fun H₀ H c _ hH => by
      obtain rfl : H = H₀ := Finsupp.ext fun p => by simp [hH]
      exact ⟨_, .nil⟩⟩)

/-- **The sphere with three dots** is drawn with a circle, far on the left. -/
theorem exists_sphere_mem_squareCells (hh : IsFinite h) (u v : List Row) :
    ∃ n, foamCell (some h) u .sphere v ∈ squareCells h n (u ++ v) (u ++ v) := by
  rcases hv : wordAct Row.act v (some h) with _ | h'
  · exact ⟨0, by simp [foamCell, hv]⟩
  obtain ⟨rfl, -⟩ := eq_height_of_wordAct hv
  obtain ⟨N, hN⟩ := hh.exists_height_nearest v
  have h0 : ∀ i : ℤ, i ≤ -(N : ℤ) → height h v (i, 0) = 0 := fun i hi => by
    have := (hN i.natAbs (by omega)).2 0
    rwa [show -(i.natAbs : ℤ) = i by omega] at this
  obtain ⟨i, h₁, h₂⟩ : ∃ i : ℤ, height h v (i - 1, 0) = height h v (i, 0) ∧
      height h v (i + 1, 0) = height h v (i, 0) := ⟨-(N + 1 : ℤ), by
    rw [h0 _ (by omega), h0 _ (by omega), h0 _ (by omega)]
    exact ⟨rfl, rfl⟩⟩
  have key := whisk_mem_ideal (a := some h) u v (by
    rw [hv]
    exact Hom₂.mk_eq_mk_iff.1
      (mk_sphere (Z := False) (k := ℤ) (h := fun i => height h v (i, 0)) h₁ h₂))
  have cell : ∀ {s t : List Row} (p : Piece s t) (u' v' : List Row),
      (⟨s, t, p⟩ : Σ s t, Piece s t) ≠ ⟨[], [], .sphere⟩ → ∃ n, whisk ℤ u v
        (foamCell (some fun i => height h v (i, 0)) u' p v') ∈
          squareCells h n (u ++ (u' ++ s ++ v') ++ v) (u ++ (u' ++ t ++ v') ++ v) :=
    fun p u' v' hp => by
      have := exists_foamCell_mem_squareCells (h := h) (u ++ u') (v' ++ v) p hp
      rw [← whisk_foamCell, hv] at this
      simpa only [List.append_assoc] using this
  have hdot := cell (.rowDot (0 + single i 1) i false) [0 - single i 1] [] (by simp)
  have hsph : ∃ n, whisk ℤ u v (dottedSphere (some fun i => height h v (i, 0)) i 3) ∈
      squareCells h n (u ++ [] ++ v) (u ++ [] ++ v) := by
    have h₅ : ∀ t, [0 - single i 1 - single i (-1), 0 + single i 1 + single i (-1)] = t → ∃ n,
        whisk ℤ u v (foamCell (some fun i => height h v (i, 0)) []
          (.membrane (0 - single i 1) (0 + single i 1) i (-1)) []) ∈
            squareCells h n (u ++ ([0 - single i 1] ++ [0 + single i 1] ++ []) ++ v)
              (u ++ ([] ++ t ++ []) ++ v) := by
      rintro _ rfl
      exact cell _ [] [] (by simp)
    simp only [dottedSphere, map_mul, pow_succ, pow_zero, one_mul]
    exact exists_mul_mem_squareCells (exists_mul_mem_squareCells (exists_mul_mem_squareCells
      (exists_mul_mem_squareCells (exists_mul_mem_squareCells (exists_mul_mem_squareCells
        (cell .stretch [] [] (by simp)) (cell .stretch [] [0] (by simp)))
        (cell (.membrane 0 0 i 1) [] [] (by simp)))
        (exists_mul_mem_squareCells (exists_mul_mem_squareCells hdot hdot) hdot))
        (h₅ [0, 0] (by simp [Finsupp.single_neg])))
        (cell .shrink [] [0] (by simp))) (cell .shrink [] [] (by simp))
  obtain ⟨n, hn⟩ := hsph
  have e : foamCell (some h) u .sphere v =
      whisk ℤ u v (foamCell (some fun i => height h v (i, 0)) [] .sphere []) := by
    have := whisk_foamCell (z := some h) (k := ℤ) u v [] .sphere []
    rw [hv, List.append_nil] at this
    exact this.symm
  have key' : _ ∈ squareCells h n (u ++ [] ++ v) (u ++ [] ++ v) := Submodule.mem_sup_right key
  have := add_mem key' hn
  rw [map_sub, sub_add_cancel, ← e, List.append_nil] at this
  exact ⟨n, this⟩

/-- **All foams are drawn in some square.** -/
theorem exists_mem_squareCells (hh : IsFinite h)
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v) :
    ∃ n, σ ∈ squareCells h n u v := by
  induction hσ using Submodule.span_induction with
  | mem σ hσ =>
    obtain ⟨D, hD, rfl⟩ := hσ
    induction D generalizing u with
    | nil =>
      obtain rfl := isDiag_nil_iff.1 hD
      exact ⟨0, by simpa using one_mem_squareCells h 0 u⟩
    | cons l D ih =>
      obtain ⟨hreg, -, rfl, hD'⟩ := isDiag_cons_iff.1 hD
      rw [List.map_cons, List.prod_cons]
      refine exists_mul_mem_squareCells ?_ (ih hD')
      obtain ⟨u, ⟨⟨h', s, t, p⟩, hp⟩, v⟩ := l
      have e : ι ℤ (u, ⟨(h', ⟨s, t, p⟩), hp⟩, v) = foamCell (some h) u p v := by
        simp only [Gen.reg] at hreg
        simp only [foamCell, ← hreg]
        rw [dif_pos hp]
      rw [e]
      by_cases hs : (⟨s, t, p⟩ : Σ s t, Piece s t) = ⟨[], [], .sphere⟩
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hs
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
        obtain rfl := eq_of_heq h
        simpa [Gen.dom, Gen.cod] using exists_sphere_mem_squareCells hh u v
      · exact exists_foamCell_mem_squareCells u v p hs
  | zero => exact ⟨0, zero_mem _⟩
  | add σ τ _ _ h h' =>
    obtain ⟨n, hn⟩ := h
    obtain ⟨n', hn'⟩ := h'
    exact ⟨max n n', add_mem (squareCells_mono (le_max_left _ _) hn)
      (squareCells_mono (le_max_right _ _) hn')⟩
  | smul a σ _ h => exact h.imp fun n hn => Submodule.smul_mem _ a hn

end FoamCat.Sl2.AllWebs
