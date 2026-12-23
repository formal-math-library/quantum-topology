/-
The cup between two blocks, bent down.
-/
import Canon.Lemmas.FoamCategories.Rickard.BentCup

/-!
# The cup to the right of a block, closed by a cap

The cup to the right of `a` strands `F_i`, followed by the idempotent of the `a + 1` strands `F_i`
and closed against a strand `F_i` on its right, is that idempotent
(`FoamCat.unit_mul_blockIdem_mul_counit_sub_mem_ideal`).
-/

universe u v w w'

open CategoryTheory Bicategory PresentedBicategory KacMoody

namespace FoamCat

/-- A 2-morphism whose target begins with a 1-morphism `E`, closed by a 2-morphism from `F ≫ E` to
the identity, as the class of one diagram. -/
theorem whiskerLeft_comp_whiskerRight_eq_cell {X L G : Type*} {k : Type*} [CommRing k]
    {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)}
    {a b d : PresentedBicategory k act reg dom cod R} (F : a ⟶ b) (E : b ⟶ a) {P T : b ⟶ d}
    {W : a ⟶ d} (q : T = E ≫ W) {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod b.as P.1 T.1)
    (hn : n ∈ cells k act reg dom cod a.as (F ≫ E).1 (𝟙 a : a ⟶ a).1) :
    ∃ hmn, F ◁ (cell P T m hm ≫ eqToHom q) ≫ (α_ F E W).inv ≫ cell (F ≫ E) (𝟙 a) n hn ▷ W ≫
      (λ_ W).hom = cell (F ≫ P) W (whisk k [] F.1 m * whisk k W.1 [] n) hmn := by
  subst q
  rw [eqToHom_refl, Category.comp_id, associator_inv_eq_cell, leftUnitor_hom_eq_cell,
    whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, cell_comp_cell, cell_comp_cell]
  exact ⟨mul_mem_cells (y := W.1 ++ (E.1 ++ F.1))
    (Hom₂.whisk_mem_cells_of_eq [] F.1 F.2 rfl (List.append_assoc W.1 E.1 F.1) hm)
    (Hom₂.whisk_mem_cells_of_eq W.1 [] rfl (List.append_nil _)
      ((List.append_nil _).trans (List.append_nil _)) hn),
    cell_congr (by simp only [one_mul, mul_one])⟩

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (Q : I → I → MvPolynomial (Fin 2) k) (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (i : I) (lam : X)

include hR

/-- The cup to the right of `a` strands `F_i`, followed by the idempotent of the `a + 1` strands
and closed against a strand `F_i` on its right, is that idempotent modulo the relations. -/
theorem unit_mul_blockIdem_mul_counit_sub_mem_ideal (a : ℕ) :
    gen k α lam (List.replicate a (-1, i)) (Gen.unit i) [(-1, i)] *
          blockIdem k α lam (-1) i (a + 1) [] [(1, i), (-1, i)] *
          gen k α lam (List.replicate (a + 1) (-1, i)) (Gen.counit i) [] -
        (blockIdem k α lam (-1) i (a + 1) [] [] : PreCell k (Letter I) (Gen I X Ex)) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (List.replicate (a + 1) (-1, i)) (List.replicate (a + 1) (-1, i)) := by
  have hw : wordAct (act α) [((1 : ℤˣ), i), (-1, i)] lam = lam := by simp [act]
  have hB := blockIdem_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i (a + 1) [] []
  have hC0 := gen_counit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i []
  have hU := gen_unit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (List.replicate a (-1, i)) i [(-1, i)]
  simp only [List.append_nil, List.nil_append] at hB hC0
  have e1 : List.replicate a ((-1 : ℤˣ), i) ++ [(-1, i)] = List.replicate (a + 1) (-1, i) :=
    List.replicate_succ'.symm
  have h2 := exchange_mem_ideal (R := R) (a := lam) (p := List.replicate (a + 1) ((-1 : ℤˣ), i))
    (q := List.replicate (a + 1) ((-1 : ℤˣ), i)) (n := blockIdem k α lam (-1) i (a + 1) [] []) hC0
    (by rw [hw]; exact hB)
  rw [whisk_blockIdem (lam := lam) (mu := lam) (-1) i (a + 1) [] [(1, i), (-1, i)] [] [] hw,
    whisk_blockIdem (lam := lam) (mu := lam) (-1) i (a + 1) [] [] [] [] rfl, whisk_gen_of_eq
      (List.replicate (a + 1) (-1, i)) [] [] [] (Gen.counit i)
      (show wordAct (act α) [] lam = lam from rfl)] at h2
  simp only [List.append_nil, List.nil_append] at h2
  have h3 := zigzag_mem_ideal' (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam
    (List.replicate a (-1, i)) []
  simp only [List.append_nil, e1] at h3
  have e2 : List.replicate a ((-1 : ℤˣ), i) ++ [(-1, i), (1, i)] ++ [(-1, i)] =
      List.replicate (a + 1) (-1, i) ++ [(1, i), (-1, i)] := by rw [← e1]; simp
  rw [e1, e2] at hU
  convert add_mem (mul_mem_ideal_of_mem_cells' hU h2) (mul_mem_ideal_of_mem_cells h3 hB) using 1
  simp only [sub_mul, mul_sub, mul_assoc, one_mul, sub_add_sub_cancel]

end FoamCat
