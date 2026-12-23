import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Pillows

Two families `f`, `g` of `n`-simplices that agree on the boundary make a family of boundaries of
`(n + 1)`-simplices: the face opposite to the next to last vertex is `f`, and the others are those
of the degeneration of `g` that repeats its last vertex.

## Main results

* `SSet.exists_pillow`: the family of boundaries, by its faces.
* `SSet.pillow_hom_ext`: it is determined by these faces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {n : ℕ} {Z X : SSet.{u}}

/-- The family of boundaries made by two families of simplices with equal boundaries. -/
theorem exists_pillow (f g : Δ[n] ⊗ Z ⟶ X) (hfg : ∂Δ[n].ι ▷ Z ≫ f = ∂Δ[n].ι ▷ Z ≫ g) :
    ∃ h : (∂Δ[n + 1] : SSet.{u}) ⊗ Z ⟶ X,
      boundary.ι (Fin.last n).castSucc ▷ Z ≫ h = f ∧
        ∀ j, j ≠ (Fin.last n).castSucc → boundary.ι j ▷ Z ≫ h =
          (stdSimplex.δ j ≫ stdSimplex.σ (Fin.last n)) ▷ Z ≫ g := by
  classical
  let c : Fin (n + 2) := (Fin.last n).castSucc
  let σ : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n] := stdSimplex.σ (Fin.last n)
  have hσ : ∀ (m : SimplexCategoryᵒᵖ) (s : (Δ[n + 1] : SSet.{u}).obj m) i,
      stdSimplex.asOrderHom (σ.app m s) i = (Fin.last n).predAbove (stdSimplex.asOrderHom s i) :=
    fun _ _ _ => rfl
  have key : ∀ (m : SimplexCategoryᵒᵖ) (s : (∂Δ[n + 1] : SSet.{u}).obj m) (z : Z.obj m),
      c ∉ Set.range (stdSimplex.asOrderHom s.1) →
      (∃ j, j ≠ c ∧ j ∉ Set.range (stdSimplex.asOrderHom s.1)) →
      f.app m (σ.app m s.1, z) = g.app m (σ.app m s.1, z) := by
    rintro m ⟨s, hs⟩ z hc ⟨j, hjc, hj⟩
    have hmem : σ.app m s ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m := by
      intro h
      obtain rfl | hjl := eq_or_ne j (Fin.last (n + 1))
      · obtain ⟨i, hi⟩ := h (Fin.last n)
        rw [hσ] at hi
        have h₁ : stdSimplex.asOrderHom s i ≠ Fin.last (n + 1) := fun e => hj ⟨i, e⟩
        have h₂ : stdSimplex.asOrderHom s i ≠ c := fun e => hc ⟨i, e⟩
        obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 h₁
        rw [← ha, Fin.predAbove_last_castSucc] at hi
        exact h₂ (by rw [← ha, hi])
      · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hjl
        obtain ⟨i, hi⟩ := h a
        rw [hσ] at hi
        have h₁ : stdSimplex.asOrderHom s i ≠ a.castSucc := fun e => hj ⟨i, e⟩
        obtain e | ⟨b, hb⟩ := (eq_or_ne (stdSimplex.asOrderHom s i) (Fin.last (n + 1))).imp id
          Fin.exists_castSucc_eq.2
        · rw [e, Fin.predAbove_right_last] at hi
          exact hjc (by rw [← hi])
        · rw [← hb, Fin.predAbove_last_castSucc] at hi
          exact h₁ (by rw [← hb, hi])
    exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Z ⟶ X => φ.app m (⟨_, hmem⟩, z)) hfg
  refine ⟨{ app := fun m => ↾fun y => if c ∈ Set.range (stdSimplex.asOrderHom y.1.1)
              then g.app m (σ.app m y.1.1, y.2) else f.app m (σ.app m y.1.1, y.2)
            naturality := fun m m' φ => ?_ }, ?_, fun j hj => ?_⟩
  · ext ⟨s, z⟩
    change ite (c ∈ Set.range fun i => stdSimplex.asOrderHom s.1 (φ.unop.toOrderHom i)) _ _ =
      X.map φ (ite (c ∈ Set.range (stdSimplex.asOrderHom s.1)) _ _)
    by_cases hc' : c ∈ Set.range fun i => stdSimplex.asOrderHom s.1 (φ.unop.toOrderHom i)
    · obtain ⟨i, hi⟩ := hc'
      rw [if_pos ⟨i, hi⟩, if_pos ⟨_, hi⟩]
      exact Eq.trans (by rfl) (NatTrans.naturality_apply g φ
        ((σ.app m s.1, z) : (Δ[n] ⊗ Z : SSet.{u}).obj m))
    · rw [if_neg hc']
      by_cases hc : c ∈ Set.range (stdSimplex.asOrderHom s.1)
      · rw [if_pos hc]
        refine Eq.trans ?_ (NatTrans.naturality_apply g φ
        ((σ.app m s.1, z) : (Δ[n] ⊗ Z : SSet.{u}).obj m))
        obtain ⟨j, hj⟩ := not_forall.1 s.2
        exact key m' ((∂Δ[n + 1] : SSet.{u}).map φ s) (Z.map φ z) hc'
          ⟨j, fun e => hj (e ▸ hc), fun ⟨i, hi⟩ => hj ⟨_, hi⟩⟩
      · rw [if_neg hc]
        exact Eq.trans (by rfl) (NatTrans.naturality_apply f φ
          ((σ.app m s.1, z) : (Δ[n] ⊗ Z : SSet.{u}).obj m))
  · ext m ⟨t, z⟩
    change ite (c ∈ Set.range (stdSimplex.asOrderHom ((stdSimplex.δ c).app m t))) _ _ = _
    rw [if_neg fun ⟨i, hi⟩ => Fin.succAbove_ne c (stdSimplex.asOrderHom t i) hi]
    refine congrArg (fun x => f.app m (x, z)) (stdSimplex.objEquiv.injective ?_)
    ext i : 3
    exact Fin.predAbove_succAbove _ _
  · ext m ⟨t, z⟩
    change ite (c ∈ Set.range (stdSimplex.asOrderHom ((stdSimplex.δ j).app m t))) _ _ = _
    by_cases hc : c ∈ Set.range (stdSimplex.asOrderHom ((stdSimplex.δ j).app m t))
    · rw [if_pos hc]
      rfl
    · rw [if_neg hc]
      exact key m ((boundary.ι j).app m t) z hc ⟨j, hj,
        fun ⟨i, hi⟩ => Fin.succAbove_ne j (stdSimplex.asOrderHom t i) hi⟩

/-- Families of boundaries of simplices with the same faces are equal. -/
theorem pillow_hom_ext {f g : (∂Δ[n + 1] : SSet.{u}) ⊗ Z ⟶ X}
    (h : ∀ j, boundary.ι j ▷ Z ≫ f = boundary.ι j ▷ Z ≫ g) : f = g := by
  ext m ⟨⟨s, hs⟩, z⟩
  have hs' : s ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m := hs
  simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
    Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff] at hs'
  obtain ⟨j, t, rfl⟩ := hs'
  exact congrArg (fun φ : Δ[n] ⊗ Z ⟶ X => φ.app m (stdSimplex.objEquiv.symm t, z)) (h j)

end SSet
