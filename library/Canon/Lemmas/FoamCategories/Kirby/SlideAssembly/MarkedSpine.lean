/-
The spine of an annulus dying through a mark turned twice.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkedMovieDeath

/-!
# The spine of a death seen from two marks

A death at a mark turned twice is read along the way of the earlier mark: the shift back in two
moves, the steps there, and the changes of states to the later mark, which the steps of the two
marks pass.  All is indexed by the number of steps done.

## Main results

* `FoamCat.TangleMarking.IsMarkTurn.exists_deathSpine`: **the moves of the spine**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking.IsMarkTurn

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M M' M'' : TangleMarking T}
  {t : Fin r → ℤ} {m : Fin r → ℕ} {c : Fin r} {a : ℕ} {k : Type} [Field k]

/-- **The spine of a death seen from two marks.**  After `q` steps seen from the earlier mark, the
changes `B`, `A` lead to the later mark, where `q + 2` steps are done. -/
theorem exists_deathSpine [CharZero k] (h : IsMarkTurn M M' c) (h' : IsMarkTurn M' M'' c)
    (ha : a ≤ m c) {L : ℕ} (hL : (M''.path c).length = L) (h4 : 4 ≤ L) {m₂ : Fin r → ℕ}
    (hm : m₂ = Function.update m c (m c + 2)) {G : M''.colourArrow k t m₂ ⟶ M''.colourArrow k t m}
    (hG : IsDeathMovie M'' t t m₂ m c a (M''.towerAfter_colourTower _ _)
      (M''.towerAfter_colourTower _ _) G) :
    ∃ (F₂ : ∀ q, M''.wayArrow t m c a k 1 (L - q) ⟶ M''.wayArrow t m c a k 1 (L - (q + 1)))
      (F : ∀ q, M.wayArrow t m c a k 1 (L - q) ⟶ M.wayArrow t m c a k 1 (L - (q + 1)))
      (B : ∀ q, M.wayArrow t m c a k 1 (L - q) ⟶ M'.wayArrow t m c a k 1 (L - (q + 1)))
      (A : ∀ q, M'.wayArrow t m c a k 1 (L - (q + 1)) ⟶ M''.wayArrow t m c a k 1 (L - (q + 2)))
      (E' : M''.colourArrow k t m₂ ⟶ M'.colourArrow k t m₂)
      (E : M'.colourArrow k t m₂ ⟶ M.colourArrow k t m₂),
      (∀ q < L, IsStageMove (2 * M''.stepLevel c (L - 1 - q)) _ _
          (M''.towerAfter_wayTower t m c a 1 (L - q))
          (M''.towerAfter_wayTower t m c a 1 (L - (q + 1))) (F₂ q) ∧
        IsStageMove (2 * M.stepLevel c (L - 1 - q)) _ _ (M.towerAfter_wayTower t m c a 1 (L - q))
          (M.towerAfter_wayTower t m c a 1 (L - (q + 1))) (F q)) ∧
      (∀ q, 0 < q → q + 3 ≤ L →
        (IsWindowIso (2 * M.stepLevel c 0) 3 3 (B q) ∧ IsStageMove (2 * M.stepLevel c 0) _ _
          (M.towerAfter_wayTower t m c a 1 (L - q))
          (M'.towerAfter_wayTower t m c a 1 (L - (q + 1))) (B q)) ∧
        IsWindowIso (2 * M'.stepLevel c 0) 3 3 (A q) ∧ IsStageMove (2 * M'.stepLevel c 0) _ _
          (M'.towerAfter_wayTower t m c a 1 (L - (q + 1)))
          (M''.towerAfter_wayTower t m c a 1 (L - (q + 2))) (A q)) ∧
      (∀ q, 0 < q → q + 4 ≤ L →
        EqUpToUnit k ((B q ≫ A q) ≫ F₂ (q + 2)) (F q ≫ B (q + 1) ≫ A (q + 1))) ∧
      IsWindowIso (2 * M'.stepLevel c 0) 3 3 E' ∧ IsWindowIso (2 * M.stepLevel c 0) 3 3 E ∧
      ∀ q, q + 3 = L → ∀ (eL : M.colourArrow k t m₂ = M.wayArrow t m c a k 1 (L - 0))
        (e₀ : M''.wayArrow t m c a k 1 (L - (q + 2 + 1)) = M''.colourArrow k t m),
          ∃ x : k, G = x • (E' ≫ E ≫ eqToHom eL ≫
            seqComp (X := fun p => M.wayArrow t m c a k 1 (L - p)) F q ≫
              B q ≫ A q ≫ F₂ (q + 2) ≫ eqToHom e₀) := by
  have L' := h.length_path
  have L'' := h'.length_path
  obtain ⟨F₂, F, A, B, E', E, hloc, hAB, hsq, hE', hE, x, eL, e₁, e₂, e₀, hx⟩ :=
    h.exists_twiceDeath h' ha (show 4 ≤ (M.path c).length by omega) hm hG
  generalize hn : (M.path c).length = n at *
  generalize hn'' : (M''.path c).length = n'' at *
  obtain rfl : n'' = n := by omega
  subst hL
  let B' : ∀ q, M.wayArrow t m c a k 1 (n'' - q) ⟶ M'.wayArrow t m c a k 1 (n'' - (q + 1)) :=
    fun q => if hq : q < n'' then eqToHom (congrArg (M.wayArrow t m c a k 1)
      (show n'' - q = n'' - (q + 1) + 1 by omega)) ≫ B (n'' - (q + 1)) else 0
  let A' : ∀ q, M'.wayArrow t m c a k 1 (n'' - (q + 1)) ⟶
      M''.wayArrow t m c a k 1 (n'' - (q + 2)) :=
    fun q => if hq : q + 1 < n'' then eqToHom (congrArg (M'.wayArrow t m c a k 1)
      (show n'' - (q + 1) = n'' - (q + 2) + 1 by omega)) ≫ A (n'' - (q + 2)) else 0
  have A_eq : ∀ {x y : ℕ} (_ : x = y)
      (e₁ : M'.wayArrow t m c a k 1 (x + 1) = M'.wayArrow t m c a k 1 (y + 1))
      (e₂ : M''.wayArrow t m c a k 1 y = M''.wayArrow t m c a k 1 x),
      A x = eqToHom e₁ ≫ A y ≫ eqToHom e₂ := by
    rintro x _ rfl e₁ e₂
    simp
  have B_eq : ∀ {x y : ℕ} (_ : x = y)
      (e₁ : M.wayArrow t m c a k 1 (x + 1) = M.wayArrow t m c a k 1 (y + 1))
      (e₂ : M'.wayArrow t m c a k 1 y = M'.wayArrow t m c a k 1 x),
      B x = eqToHom e₁ ≫ B y ≫ eqToHom e₂ := by
    rintro x _ rfl e₁ e₂
    simp
  have F₂_eq : ∀ {x y : ℕ} (_ : x = y)
      (e₁ : M''.wayArrow t m c a k 1 (n'' - x) = M''.wayArrow t m c a k 1 (n'' - y))
      (e₂ : M''.wayArrow t m c a k 1 (n'' - (y + 1)) =
        M''.wayArrow t m c a k 1 (n'' - (x + 1))),
      F₂ x = eqToHom e₁ ≫ F₂ y ≫ eqToHom e₂ := by
    rintro x _ rfl e₁ e₂
    simp
  refine ⟨F₂, F, B', A', E', E, hloc, fun q h0 hq => ?_, fun q h0 hq => ?_, hE',
    hE, fun q hq _ _ => ⟨x, ?_⟩⟩
  · obtain ⟨-, w₁, l₁⟩ := hAB (n'' - (q + 1)) (by omega) (by omega)
    obtain ⟨⟨w₂, l₂⟩, -⟩ := hAB (n'' - (q + 2)) (by omega) (by omega)
    simp only [B', A', dif_pos (show q < n'' by omega), dif_pos (show q + 1 < n'' by omega)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using w₁.conj_eqToHom (congrArg (M.wayTower t m c a 1)
        (show n'' - q = n'' - (q + 1) + 1 by omega)) rfl (M.towerAfter_wayTower t m c a 1 _) _
    · simpa using l₁.conj (congrArg (M.wayTower t m c a 1)
        (show n'' - q = n'' - (q + 1) + 1 by omega)) rfl (M.towerAfter_wayTower t m c a 1 _) _
    · simpa using w₂.conj_eqToHom (congrArg (M'.wayTower t m c a 1)
        (show n'' - (q + 1) = n'' - (q + 2) + 1 by omega)) rfl
          (M'.towerAfter_wayTower t m c a 1 _) _
    · simpa using l₂.conj (congrArg (M'.wayTower t m c a 1)
        (show n'' - (q + 1) = n'' - (q + 2) + 1 by omega)) rfl
          (M'.towerAfter_wayTower t m c a 1 _) _
  · obtain ⟨y, hy⟩ : ∃ y, q + y + 3 = n'' := ⟨n'' - (q + 3), by omega⟩
    have key := hsq q y (by omega) h0 (by omega)
      (congrArg (M.wayArrow t m c a k 1) (by omega)) (congrArg (M.wayArrow t m c a k 1) (by omega))
      (congrArg (M''.wayArrow t m c a k 1) (by omega))
      (congrArg (M''.wayArrow t m c a k 1) (by omega))
    simp only [B', A', dif_pos (show q < n'' by omega), dif_pos (show q + 1 < n'' by omega),
      dif_pos (show q + 1 + 1 < n'' by omega), Category.assoc]
    rw [B_eq (show n'' - (q + 1) = y + 2 by omega)
        (congrArg (M.wayArrow t m c a k 1) (by omega))
        (congrArg (M'.wayArrow t m c a k 1) (by omega)),
      A_eq (show n'' - (q + 2) = y + 1 by omega)
        (congrArg (M'.wayArrow t m c a k 1) (by omega))
        (congrArg (M''.wayArrow t m c a k 1) (by omega)),
      B_eq (show n'' - (q + 1 + 1) = y + 1 by omega)
        (congrArg (M.wayArrow t m c a k 1) (by omega))
        (congrArg (M'.wayArrow t m c a k 1) (by omega)),
      A_eq (show n'' - (q + 1 + 2) = y by omega)
        (congrArg (M'.wayArrow t m c a k 1) (by omega))
        (congrArg (M''.wayArrow t m c a k 1) (by omega))]
    simp only [Category.assoc, eqToHom_trans_assoc] at key ⊢
    obtain ⟨ε, hε⟩ := key.symm
    refine ⟨ε, ?_⟩
    rw [← cancel_mono (eqToHom (congrArg (M''.wayArrow t m c a k 1)
      (show n'' - (q + 2 + 1) = y by omega)))]
    simpa using congrArg (eqToHom (congrArg (M.wayArrow t m c a k 1)
      (show n'' - q = n'' - q from rfl)) ≫ ·) hε
  · obtain rfl : q = n'' - 3 := by omega
    rw [hx]
    refine congrArg (x • ·) ?_
    simp only [B', A', dif_pos (show n'' - 3 < n'' by omega),
      dif_pos (show n'' - 3 + 1 < n'' by omega), Category.assoc]
    rw [B_eq (show n'' - (n'' - 3 + 1) = 2 by omega)
        (congrArg (M.wayArrow t m c a k 1) (by omega))
        (congrArg (M'.wayArrow t m c a k 1) (by omega)),
      A_eq (show n'' - (n'' - 3 + 2) = 1 by omega)
        (congrArg (M'.wayArrow t m c a k 1) (by omega))
        (congrArg (M''.wayArrow t m c a k 1) (by omega)),
      F₂_eq (show n'' - 3 + 2 = n'' - 1 by omega)
        (congrArg (M''.wayArrow t m c a k 1) (by omega))
        (congrArg (M''.wayArrow t m c a k 1) (by omega))]
    simp

end TangleMarking.IsMarkTurn

end FoamCat

end
