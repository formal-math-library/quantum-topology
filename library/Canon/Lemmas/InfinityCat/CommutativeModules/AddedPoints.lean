import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.CommutativeModules.FullSubmodule

/-!
# Adding acting points to an object of a module

An object without acting points has a coCartesian edge to an object over `{1, …, n}`, on which units
act.  Letting them act, or forgetting them, gives back the object up to isomorphism.

## Main results

* `InfinityCat.exists_edge_addedPoints`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- **Adding points and letting them act gives back an object.** -/
theorem exists_edge_addedPoints {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit}
    (hs : IsCoCartesianFibration s) (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) (n : ℕ) :
    ∃ w : M _⦋0⦌, s.app _ w = NMarked.pt n ∧
      (∃ e : M _⦋1⦌, M.δ 1 e = x.1 ∧ M.δ 0 e = w ∧ IsCoCartesianEdge s e) ∧
      ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → M.δ 1 e = w →
        ∀ y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌, y.1 = M.δ 0 e →
          ∃ g : Edge x y, IsInvertibleEdge g := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hs.1
  have : Quasicategory M := SSet.quasicategory_of_innerFibration s
  have hx := (vertex_mem_fibre_iff _ _ _).1 x.2
  let φ : Edge (NMarked.pt.{u} (ι := Unit) 0) (NMarked.pt n) :=
    nerve.edgeMk (C := MarkedFin.{u} Unit) (x := MarkedFin.of 0) (y := MarkedFin.of n)
      fun i : Fin 0 => i.elim0
  obtain ⟨a, ha₁, ha, hac⟩ := hs.2 x.1 φ.edge (φ.src_eq.trans hx.symm)
  refine ⟨M.δ 0 a, ?_, ⟨a, ha₁, rfl, hac⟩, fun e he he₁ y hy => ?_⟩
  · rw [δ_naturality_apply, ha]
    exact φ.tgt_eq
  · let f : Edge x.1 (M.δ 0 a) := Edge.mk a ha₁ rfl
    let g : Edge (M.δ 0 a) y.1 := Edge.mk e he₁ hy.symm
    obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk f.toTruncated ≫
      Truncated.HomotopyCategory.homMk g.toTruncated)
    obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff f g d).2 hd.symm
    have hdc : IsCoCartesianEdge s d.edge := c.d₁ ▸ IsCoCartesianEdge.comp_triangle hs.1 c.simplex
      (c.d₂.symm ▸ hac) (c.d₀.symm ▸ he)
    obtain ⟨i, hi⟩ := exists_isInvertibleEdge_ends hs (isCoCartesianEdge_σ_zero hs.1 x.1) hdc
      ((δ_comp_σ_succ_apply (i := (0 : Fin 1)) x.1).trans d.src_eq.symm)
      ((σ_naturality_apply s 0 x.1).trans ((congrArg ((NMarked.{u} Unit).σ 0) hx).trans
        (app_eq_σ_pt_zero s d).symm))
    exact exists_isInvertibleEdge_fibre_pt_zero hs
      (i.ofEq (δ_comp_σ_self_apply (i := (0 : Fin 1)) x.1) d.tgt_eq)
      (isInvertibleEdge_of_edge_eq (f := i) rfl hi)

end InfinityCat
