/-
Layers of foams as spans of diagrams, and decorations by one dot.
-/
import Canon.FoamCategories.Foam.Relations
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Layers of foams

* `FoamCat.layer_mul_mem_cells`, `FoamCat.layer_mem_cells`: a product of layers is a span of
  diagrams when each layer starts at the web where the one before ended.
* `FoamCat.facetDecor_X`: decoration by one dot.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A layer followed by a span of diagrams from the web where it ends is a span of diagrams. -/
theorem layer_mul_mem_cells {o : Option (List ℕ)} {x y u v : List WebStep} {g : FoamGen}
    {m : FoamCell k} (hr : g.reg = wordAct (webAct n) v o)
    (ht : wordAct (webAct n) g.dom g.reg = wordAct (webAct n) g.cod g.reg)
    (hx : x = u ++ g.dom ++ v)
    (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o (u ++ g.cod ++ v) y) :
    FreeAlgebra.ι k (u, g, v) * m ∈
      cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y :=
  mul_mem_cells (ι_mem_cells ⟨hr, ht, hx, rfl⟩) hm

/-- A layer is a span of diagrams between its two webs. -/
theorem layer_mem_cells {o : Option (List ℕ)} {x y u v : List WebStep} {g : FoamGen}
    (hr : g.reg = wordAct (webAct n) v o)
    (ht : wordAct (webAct n) g.dom g.reg = wordAct (webAct n) g.cod g.reg)
    (hx : x = u ++ g.dom ++ v) (hy : u ++ g.cod ++ v = y) :
    FreeAlgebra.ι k (u, g, v) ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y :=
  ι_mem_cells ⟨hr, ht, hx, hy⟩

/-- The decoration by the `j`-th variable is one dot. -/
theorem facetDecor_X (L : List ℕ) (a : ℕ) (R : List ℕ) (j : Fin a) :
    facetDecor k L a R (MvPolynomial.X j) = pieceCell k L (.dot a j) R := by
  classical
  rw [facetDecor, Finset.sum_subset (s₂ := {Finsupp.single j 1}) (fun d hd => by
    rw [Finset.mem_singleton]
    by_contra h
    simp [MvPolynomial.coeff_X, Ne.symm h] at hd) (fun d _ hd => by
    simp [MvPolynomial.notMem_support_iff.1 hd])]
  rw [Finset.sum_singleton, MvPolynomial.coeff_X, if_pos rfl, one_smul]
  have key : ∀ l : List (Fin a), l.Nodup →
      (l.map fun i => pieceCell k L (.dot a i) R ^ Finsupp.single j 1 i).prod =
        if j ∈ l then pieceCell k L (.dot a j) R else 1 := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro hl
      obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.prod_cons, ih hl]
      rcases eq_or_ne j i with rfl | h
      · simp [hi]
      · simp [h]
  rw [key _ (List.nodup_finRange a), if_pos (List.mem_finRange j)]

end FoamCat
