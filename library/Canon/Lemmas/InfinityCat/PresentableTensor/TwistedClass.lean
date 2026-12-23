import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# The morphism classes of twisted arrows

An edge of the twisted arrows of `X` is a `3`-simplex `a' ⟶ a ⟶ b ⟶ b'`.  So in the homotopy
category the class of its target is that of its source composed with the images of the edge in
`Xᵒᵖ` and in `X`.

## Main results

* `SSet.Edge.homMk_comp_of_simplex`: the edges of a simplex compose.
* `SSet.TwistedArrow.homMk_eq_of_edge`: the classes along an edge of twisted arrows.
-/

universe u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace SSet

open Truncated.HomotopyCategory in
/-- In the homotopy category the edges of a simplex between three vertices in order compose. -/
theorem Edge.homMk_comp_of_simplex {X : SSet.{u}} {a b c : X _⦋0⦌} {n : ℕ} (σ : X _⦋n⦌)
    {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) (f : Edge a b) (g : Edge b c) (h : Edge a c)
    (hf : X.map (mkOfLe i j hij).op σ = f.edge) (hg : X.map (mkOfLe j k hjk).op σ = g.edge)
    (hh : X.map (mkOfLe i k (hij.trans hjk)).op σ = h.edge) :
    homMk f.toTruncated ≫ homMk g.toTruncated = homMk h.toTruncated := by
  have face : ∀ (t : Fin 3) (p q : Fin (n + 1)) (hpq : p ≤ q),
      SimplexCategory.δ t ≫ mkOfLeComp i j k hij hjk = mkOfLe p q hpq →
      X.δ t (X.map (mkOfLeComp i j k hij hjk).op σ) = X.map (mkOfLe p q hpq).op σ :=
    fun t p q hpq e => by
      rw [← e, op_comp, Functor.map_comp_apply]
      rfl
  refine homMk_comp_homMk (SSet.Edge.CompStruct.mk (X.map (mkOfLeComp i j k hij hjk).op σ)
    ((face 2 i j hij ?_).trans hf) ((face 0 j k hjk ?_).trans hg)
    ((face 1 i k (hij.trans hjk) ?_).trans hh)).toTruncated
  all_goals
    ext x : 3
    fin_cases x <;> rfl

namespace TwistedArrow

open Truncated.HomotopyCategory in
/-- **The classes along an edge of twisted arrows.**  For an edge `σ` of twisted arrows from `z`
to `z'`, over `p` in the opposite and `r`, the class of `z'` is `p` followed by `z` and `r`. -/
theorem homMk_eq_of_edge {X : SSet.{u}} {a a' b b' : X _⦋0⦌} (σ : (edgewiseSubdivision.obj X) _⦋1⦌)
    (z : Edge a b) (z' : Edge a' b') (p : Edge a' a) (r : Edge b b')
    (h₁ : (edgewiseSubdivision.obj X).δ 1 σ = z.edge)
    (h₀ : (edgewiseSubdivision.obj X).δ 0 σ = z'.edge)
    (hp : (edgewiseSubdivision.toOp X).app _ σ = p.edge)
    (hr : (edgewiseSubdivision.toSelf X).app _ σ = r.edge) :
    homMk z'.toTruncated = homMk p.toTruncated ≫ homMk z.toTruncated ≫ homMk r.toTruncated := by
  let τ : X _⦋3⦌ := σ
  have e : ∀ (i j : Fin 4) (hij : i ≤ j) (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌),
      φ = mkOfLe i j hij → X.map φ.op τ = X.map (mkOfLe i j hij).op τ :=
    fun i j hij φ hφ => by rw [hφ]
  have hz : X.map (mkOfLe (1 : Fin 4) 2 (by decide)).op τ = z.edge := by
    refine ((e 1 2 (by decide) (edgewise.map (SimplexCategory.δ (n := 0) 1)) ?_).symm.trans h₁)
    ext x : 3
    fin_cases x <;> rfl
  have hz' : X.map (mkOfLe (0 : Fin 4) 3 (by decide)).op τ = z'.edge := by
    refine ((e 0 3 (by decide) (edgewise.map (SimplexCategory.δ (n := 0) 0)) ?_).symm.trans h₀)
    ext x : 3
    fin_cases x <;> rfl
  have hp' : X.map (mkOfLe (0 : Fin 4) 1 (by decide)).op τ = p.edge := by
    refine ((e 0 1 (by decide) (SimplexCategory.edgewiseInl.app ⦋1⦌) ?_).symm.trans hp)
    ext x : 3
    fin_cases x <;> rfl
  have hr' : X.map (mkOfLe (2 : Fin 4) 3 (by decide)).op τ = r.edge := by
    refine ((e 2 3 (by decide) (SimplexCategory.edgewiseInr.app ⦋1⦌) ?_).symm.trans hr)
    ext x : 3
    fin_cases x <;> rfl
  obtain ⟨w, hw⟩ : ∃ w : Edge a b', w.edge = X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op τ := by
    refine ⟨Edge.mk _ ?_ ?_, rfl⟩
    · refine Eq.trans ?_ z.src_eq
      rw [← hz]
      change X.map _ (X.map _ τ) = X.map _ (X.map _ τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      refine congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋3⦌ => X.map φ.op τ) ?_
      ext x : 3
      fin_cases x; rfl
    · refine Eq.trans ?_ z'.tgt_eq
      rw [← hz']
      change X.map _ (X.map _ τ) = X.map _ (X.map _ τ)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      refine congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋3⦌ => X.map φ.op τ) ?_
      ext x : 3
      fin_cases x; rfl
  rw [Edge.homMk_comp_of_simplex τ (by decide) (by decide) z r w hz hr' hw.symm,
    Edge.homMk_comp_of_simplex τ (by decide) (by decide) p w z' hp' hw.symm hz']

end TwistedArrow

end SSet
