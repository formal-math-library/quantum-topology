/-
Moves of a refined diagram carried by natural families off the site.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherWindows

/-!
# Carried moves

Two states off a site are read in a diagram in which the word at the site is replaced, through
maps of their towers with the word, and in the diagram itself through the straight cuts.  Moves of
the two diagrams are carried by the same natural family if it is a scalar times the moves of the
one at the word and the moves of the other at the straight word up to a unit.  The carried moves
compose, and so do the steps at a layer and the passages of the word through the junction.

## Main definitions

* `FoamCat.IsOffSite.IsCarried`: moves carried by one natural family.

## Main results

* `FoamCat.IsOffSite.IsCarried.comp`: they compose.
* `FoamCat.IsOffSite.isCarried_step`, `FoamCat.IsOffSite.isCarried_transfer`: the steps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {k : Type} [Field k]

namespace IsOffSite

variable {base base' base'' : Option (Fin r) → ℕ} {j P₀ n₁ n₂ : ℕ} {ν ν' ν'' : ℕ × ℕ → ℕ}
  {W W' W'' : ℕ × ℕ → List PlanarPiece} {h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W}
  {h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W'}
  {h'' : IsOffSite u T.layers base'' j P₀ n₁ n₂ ν'' W''} {above above' above'' : Bool}
  {q q' q'' : ℕ → ℤ} {g₀ g₀' g₀'' g gS : ℤ} {β : List PlanarPiece}
  {hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β}
  {X X' X'' R R' R'' : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
  {θ : h.offArrow k above q g g₀ hβ ⟶ X} {θ' : h'.offArrow k above' q' g g₀' hβ ⟶ X'}
  {θ'' : h''.offArrow k above'' q'' g g₀'' hβ ⟶ X''}
  {C : R ⟶ h.offArrow k above q gS g₀ (planar_nil (n₁ + n₂))}
  {C' : R' ⟶ h'.offArrow k above' q' gS g₀' (planar_nil (n₁ + n₂))}
  {C'' : R'' ⟶ h''.offArrow k above'' q'' gS g₀'' (planar_nil (n₁ + n₂))}
  {F : X ⟶ X'} {F₂ : X' ⟶ X''} {f : R ⟶ R'} {f₂ : R' ⟶ R''}

/-- **The moves `F` and `f` are carried by one natural family**: up to a scalar at the word `β`,
through `θ` and `θ'`, and up to a unit at the straight word, through the cuts `C` and `C'`. -/
def IsCarried (θ : h.offArrow k above q g g₀ hβ ⟶ X) (θ' : h'.offArrow k above' q' g g₀' hβ ⟶ X')
    (C : R ⟶ h.offArrow k above q gS g₀ (planar_nil (n₁ + n₂)))
    (C' : R' ⟶ h'.offArrow k above' q' gS g₀' (planar_nil (n₁ + n₂)))
    (F : X ⟶ X') (f : R ⟶ R') : Prop :=
  ∃ φ : h.Family k h' above above' q q' g₀ g₀', IsNatural φ ∧
    EqUpToUnit k (f ≫ C') (C ≫ φ gS [] (planar_nil (n₁ + n₂))) ∧
    ∃ c : k, θ ≫ F = c • (φ g β hβ ≫ θ')

/-- **Carried moves compose.** -/
theorem IsCarried.comp (h₁ : IsCarried θ θ' C C' F f) (h₂ : IsCarried θ' θ'' C' C'' F₂ f₂) :
    IsCarried θ θ'' C C'' (F ≫ F₂) (f ≫ f₂) := by
  obtain ⟨φ, hφ, e, c, ec⟩ := h₁
  obtain ⟨ψ, hψ, e₂, c₂, ec₂⟩ := h₂
  refine ⟨fun g β hβ => φ g β hβ ≫ ψ g β hβ, hφ.comp hψ, ?_, c * c₂, ?_⟩
  · have a := e₂.comp_left f
    have b := e.comp_right (ψ gS [] (planar_nil (n₁ + n₂)))
    simp only [Category.assoc] at a b ⊢
    exact a.trans b
  · rw [← Category.assoc, ec, Linear.smul_comp, Category.assoc, ec₂, Linear.comp_smul, smul_smul,
      Category.assoc]

/-- Renaming the moves. -/
theorem IsCarried.congr {F' : X ⟶ X'} {f' : R ⟶ R'} (h₁ : IsCarried θ θ' C C' F f) (eF : F = F')
    (ef : f = f') : IsCarried θ θ' C C' F' f' := by
  subst eF ef
  exact h₁

end IsOffSite

namespace IsOffSite

variable {base base' : Option (Fin r) → ℕ} {j P₀ n₁ n₂ l : ℕ} {ν ν' : ℕ × ℕ → ℕ}
  {W W' : ℕ × ℕ → List PlanarPiece} {h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W}
  {h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W'} {q q' L L' : ℕ → ℤ}
  {g₀ g₀' g gS : ℤ} {β : List PlanarPiece} {hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β}
  {X X' : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩} {F : X ⟶ X'}

/-- **A step at a layer is carried**, read through straight cuts at any shifts, if its maps at the
word are the moves up to a scalar. -/
theorem isCarried_step {f : h.stateArrow k q ⟶ h'.stateArrow k q'} (hf : IsFreeLift (2 * l) 3 f)
    (hν : ∀ i t, i ≠ l → ν (i, t) = ν' (i, t))
    {fT : h.stateArrow k L ⟶ h'.stateArrow k L'} (hfT : IsFreeLift (2 * l) 3 fT)
    {C : h.stateArrow k L ⟶ h.offArrow k (decide (j ≤ l)) q gS g₀ (planar_nil (n₁ + n₂))}
    {C' : h'.stateArrow k L' ⟶ h'.offArrow k (decide (j ≤ l)) q' gS g₀ (planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * j) 1 3 C) (hC' : IsWindowIso (2 * j) 1 3 C')
    {θ : h.offArrow k (decide (j ≤ l)) q g g₀ hβ ⟶ X}
    {θ' : h'.offArrow k (decide (j ≤ l)) q' g g₀ hβ ⟶ X'}
    (hband : ∀ φ : h.offArrow k (decide (j ≤ l)) q g g₀ hβ ⟶
        h'.offArrow k (decide (j ≤ l)) q' g g₀ hβ,
      IsFreeLift (if j ≤ l then 2 * l + 2 else 2 * l) 3 φ → ∃ c : k, θ ≫ F = c • (φ ≫ θ')) :
    IsCarried θ θ' C C' F fT := by
  obtain ⟨φ, hφ, hn⟩ := exists_stepFamily hf hν g₀
  refine ⟨φ, hn, ?_, hband _ (hφ g β hβ)⟩
  refine hfT.eqUpToUnit_cut (hφ gS [] _) hC hC'
    (h'.hasFreeWindow _ q' gS g₀ (planar_nil _) (isCapsCups_nil _)) ?_
  obtain ⟨pre, post, hl, -, -, -, e⟩ := h.exists_window (q := q) (decide (j ≤ l)) T.isPath
  rcases (show l + 2 ≤ j ∨ l + 1 = j ∨ l = j ∨ j + 1 ≤ l by omega) with hlt | rfl | rfl | hlt
  · exact Or.inl ⟨by omega, if_neg (by omega)⟩
  · refine Or.inr (Or.inr ⟨0, gS, 0, g₀,
      pre ++ [stateStage T.layers base (configPieces u T.layers base ν W) q (l + 1)], post, ?_,
      Or.inl ⟨by omega, if_neg (by omega), by simp [hl]; omega⟩⟩)
    rw [e]
    simp [straightStage]
  · refine Or.inr (Or.inr ⟨0, g₀, 0, gS, pre,
      stateStage T.layers base (configPieces u T.layers base ν W) q l :: post, ?_,
      Or.inr ⟨rfl, if_pos le_rfl, hl⟩⟩)
    rw [e]
    simp [straightStage]
  · exact Or.inr (Or.inl ⟨by omega, if_pos (by omega)⟩)

/-- **The word passes the junction carried**, if its free maps there are the moves up to a
scalar. -/
theorem isCarried_transfer {above above' : Bool} (hq : ∀ x, x ≠ j → q x = q' x)
    (hj : q j + g₀ = q' j + g₀') (hc : IsCapsCups (n₁ + n₂) β)
    {R : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩} {S : List TowerStage}
    {hS : towerAfter u.length S = v.length} (eR : R = towerArrow k u.length S hS)
    {C : R ⟶ h.offArrow k above q gS g₀ (planar_nil (n₁ + n₂))}
    {C' : R ⟶ h.offArrow k above' q' gS g₀' (planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * j) 1 3 (eqToHom eR.symm ≫ C))
    (hC' : IsWindowIso (2 * j) 1 3 (eqToHom eR.symm ≫ C'))
    {θ : h.offArrow k above q g g₀ hβ ⟶ X} {θ' : h.offArrow k above' q' g g₀' hβ ⟶ X'}
    (hband : ∀ φ : h.offArrow k above q g g₀ hβ ⟶ h.offArrow k above' q' g g₀' hβ,
      IsFreeLift (2 * j) 3 φ → ∃ c : k, θ ≫ F = c • (φ ≫ θ')) :
    IsCarried θ θ' C C' F (𝟙 R) := by
  subst eR
  obtain ⟨φ, hφ, hn⟩ := h.exists_transfer (k := k) above above' hq hj
  refine ⟨φ, hn, ?_, hband _ ((h.hasFreeWindow above q g g₀ hβ hc).isFreeLift (hφ g β hβ))⟩
  simp only [eqToHom_refl, Category.id_comp] at hC hC' ⊢
  exact (h.hasFreeWindow above' q' gS g₀' (planar_nil _) (isCapsCups_nil _)).eqUpToUnit hC'
    (hC.comp (hφ _ _ _))

end IsOffSite

end FoamCat

end
