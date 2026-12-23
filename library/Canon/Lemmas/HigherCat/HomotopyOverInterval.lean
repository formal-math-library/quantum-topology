/-
Composites of homotopies over paths in the base of a Kan fibration.
-/
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Homotopies over paths

A homotopy lies over a path when its image in the base does not depend on the parameters. Along a
Kan fibration over a Kan complex two successive homotopies over successive paths have a composite
over a path: the paths span a square in the base, and it lifts.

## Main results

* `HigherCat.exists_homotopy_trans_over`: **the composite over a path.**
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- **The composite over a path.** Homotopies over successive paths in the base of a Kan fibration
over a Kan complex have a composite over a path. -/
theorem exists_homotopy_trans_over {K E B : SSet.{u}} [SSet.KanComplex B] (p : E ⟶ B) [Fibration p]
    {f g k : K ⟶ E} (w₁ : SSet.Homotopy f g) (w₂ : SSet.Homotopy g k) (γ₁ γ₂ : Δ[1] ⟶ B)
    (h₁ : w₁.h ≫ p = snd _ _ ≫ γ₁) (h₂ : w₂.h ≫ p = snd _ _ ≫ γ₂)
    (hγ : γ₁.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      γ₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    ∃ (w : SSet.Homotopy f k) (γ : Δ[1] ⟶ B), w.h ≫ p = snd _ _ ≫ γ := by
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm
  have hend : ∀ (i : Fin 2) (γ : Δ[1] ⟶ B) (Y : SSet.{u}),
      (SSet.const (v i) : Y ⟶ Δ[1]) ≫ γ = SSet.const (γ.app (op ⦋0⦌) (v i)) :=
    fun _ _ _ => SSet.const_comp _ _
  -- the square in the base
  have : Fibration (Limits.terminal.from B) := (isFibrant_iff B).1 inferInstance
  obtain ⟨Hb, -, hbt, hb₁⟩ := exists_lift_cylinder_of_mono
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (p := Limits.terminal.from B)
    (Limits.terminal.from _)
    (boundaryOneTensorDesc γ₁ (SSet.const (γ₂.app (op ⦋0⦌) (v 1)))) 1 γ₂
    (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _) (by
      ext n s
      change γ₂.app n s.1 = if SSet.stdSimplex.asOrderHom s.1 0 = 0 then
        γ₁.app n ((SSet.const (v 1) : _ ⟶ (Δ[1] : SSet.{u})).app n s)
        else (SSet.const (γ₂.app (op ⦋0⦌) (v 1)) : (Δ[1] : SSet.{u}) ⟶ B).app n _
      have key : ∀ i, SSet.stdSimplex.asOrderHom s.1 0 = i →
          s.1 = (SSet.const (v i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app n s.1 := fun i hs =>
        SSet.stdSimplex.ext _ _ fun a => (boundaryOne_asOrderHom_eq s a 0).trans hs
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (SSet.stdSimplex.asOrderHom s.1 0) with
        hs | hs
      · rw [if_pos hs, key 0 hs]
        exact (congrArg (fun t => t.app n s.1) (hend 0 γ₂ Δ[1])).trans
          ((congrArg (fun b => (SSet.const b : (Δ[1] : SSet.{u}) ⟶ B).app n s.1) hγ.symm).trans
            (congrArg (fun t => t.app n s) (hend 1 γ₁ (∂Δ[1] : SSet.{u}))).symm)
      · rw [if_neg (by rw [hs]; decide), key 1 hs]
        exact congrArg (fun t => t.app n s.1) (hend 1 γ₂ Δ[1]))
  -- its lift
  let j : (∂Δ[1] : SSet.{u}) ⊗ K ⟶ (Δ[1] : SSet.{u}) ⊗ K :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ K
  have : Mono j := ⟨fun a b h => by
    apply CartesianMonoidalCategory.hom_ext
    · have h' := congrArg (· ≫ fst _ _) h
      simp only [j, Category.assoc, whiskerRight_fst] at h'
      exact (cancel_mono _).1 (by simpa only [Category.assoc] using h')
    · simpa [j] using congrArg (· ≫ snd _ _) h⟩
  obtain ⟨G, hG, hGt, hG₁⟩ := exists_lift_cylinder_of_mono j (p := p)
    (fst _ _ ▷ Δ[1] ≫ Hb) ((α_ _ _ _).hom ≫ boundaryOneTensorDesc w₁.h (fst K Δ[1] ≫ k)) 1
    ((β_ _ _).hom ≫ w₂.h)
    (by
      ext n ⟨⟨s, x⟩, t⟩
      refine Eq.trans ?_ (congrArg (fun φ => φ.app n (s, t)) hbt).symm
      change p.app n (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then w₁.h.app n (x, t) else k.app n x) =
        if SSet.stdSimplex.asOrderHom s.1 0 = 0 then γ₁.app n t
        else (SSet.const (γ₂.app (op ⦋0⦌) (v 1)) : (Δ[1] : SSet.{u}) ⟶ B).app n t
      split_ifs
      · exact congrArg (fun φ => φ.app n (x, t)) h₁
      · refine (congrArg (fun φ : K ⟶ E => p.app n (φ.app n x)) w₂.h₁).symm.trans ?_
        exact (congrArg (fun φ => φ.app n (x, (SSet.const (v 1) : K ⟶ Δ[1]).app n x)) h₂).trans
          (congrArg (fun φ => φ.app n x) (hend 1 γ₂ K)))
    (by
      ext n ⟨s, x⟩
      refine (congrArg (fun φ => φ.app n (x, s)) h₂).trans ?_
      exact (congrArg (fun φ => φ.app n s) hb₁).symm)
    (by
      rw [← Category.assoc]
      ext n ⟨s, x⟩
      change w₂.h.app n (x, s.1) = if SSet.stdSimplex.asOrderHom s.1 0 = 0 then
        w₁.h.app n (x, (SSet.const (v 1) : K ⟶ (Δ[1] : SSet.{u})).app n x) else k.app n x
      have key : ∀ i, SSet.stdSimplex.asOrderHom s.1 0 = i →
          s.1 = (SSet.const (v i) : K ⟶ Δ[1]).app n x := fun i hs =>
        SSet.stdSimplex.ext _ _ fun a => (boundaryOne_asOrderHom_eq s a 0).trans hs
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (SSet.stdSimplex.asOrderHom s.1 0) with
        hs | hs
      · rw [if_pos hs, key 0 hs]
        exact (congrArg (fun φ : K ⟶ E => φ.app n x) w₂.h₀).trans
          (congrArg (fun φ : K ⟶ E => φ.app n x) w₁.h₁).symm
      · rw [if_neg (by rw [hs]; decide), key 1 hs]
        exact congrArg (fun φ : K ⟶ E => φ.app n x) w₂.h₁)
  have hjn : ∀ (i : Fin 2) (n : SimplexCategoryᵒᵖ) (x : K.obj n),
      ∃ s : (∂Δ[1] : SSet.{u}).obj n, SSet.stdSimplex.asOrderHom s.1 0 = i ∧
        s.1 = (SSet.const (v i) : K ⟶ Δ[1]).app n x := fun i n x => by
    refine ⟨⟨(SSet.const (v i) : K ⟶ Δ[1]).app n x, fun hs => ?_⟩, rfl, rfl⟩
    obtain ⟨a, ha⟩ := hs (i + 1)
    exact absurd (ha.symm.trans (asOrderHom_const_app i n x a)) (by fin_cases i <;> decide)
  let h : K ⊗ Δ[1] ⟶ E := (β_ _ _).hom ≫ lift (𝟙 _) (SSet.const (v 0)) ≫ G
  have hh : ∀ (i : Fin 2) (n : SimplexCategoryᵒᵖ) (x : K.obj n),
      h.app n (x, (SSet.const (v i) : K ⟶ Δ[1]).app n x) =
        if i = 0 then w₁.h.app n (x, (SSet.const (v 0) : K ⟶ Δ[1]).app n x) else k.app n x :=
    fun i n x => by
    obtain ⟨s, hs₀, hs⟩ := hjn i n x
    refine (congrArg (fun z => G.app n ((z, x), _)) hs.symm).trans ?_
    refine (congrArg (fun φ => φ.app n ((s, x),
      (SSet.const (v 0) : K ⟶ Δ[1]).app n x)) hGt).trans ?_
    change (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then _ else _) = _
    rw [hs₀]
    rfl
  refine ⟨{ h := h, h₀ := ?_, h₁ := ?_, rel := ?_ },
    lift (𝟙 _) (SSet.const (v 0)) ≫ Hb, ?_⟩
  · ext n x
    exact ((hh 0 n x).trans (if_pos rfl)).trans (congrArg (fun φ : K ⟶ E => φ.app n x) w₁.h₀)
  · ext n x
    exact (hh 1 n x).trans (if_neg (by decide))
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · ext n ⟨x, t⟩
    exact congrArg (fun φ => φ.app n ((t, x), (SSet.const (v 0) : K ⟶ Δ[1]).app n x)) hG

end HigherCat
