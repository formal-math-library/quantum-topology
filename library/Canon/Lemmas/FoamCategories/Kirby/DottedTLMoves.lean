import Canon.FoamCategories.Kirby.DottedTemperleyLieb

/-!
# Moves of diagrams in the dotted Temperley–Lieb category

A diagram of the dotted Temperley–Lieb category is a composite of generators among parallel
strands. This file turns the local relations and the interchange law into equalities of such
composites with any numbers of strands on the two sides.

## Main results

* `FoamCat.DottedTL.gen_interchange`: two generators side by side commute.
* `FoamCat.DottedTL.cup_cap_left`, `cup_cap_right`: the zigzags.
* `FoamCat.DottedTL.cup_cap_self`, `dot_dot_self`, `dot_slide_cap`, `dot_slide_cup`, `neck_cut`:
  the local relations.
-/

noncomputable section

namespace FoamCat.DottedTL

open CategoryTheory PresentedBicategory

variable {k : Type} [CommRing k]

/-- Parallel strands side by side. -/
theorem word_append (a b : ℕ) : word a ++ word b = word (a + b) := List.replicate_append_replicate

/-- A diagram with `a` more strands on its left and `b` on its right. -/
def padded (a b : ℕ) (d : List (Layer Unit DottedTLGen)) : List (Layer Unit DottedTLGen) :=
  d.map fun l => (word a ++ l.1, l.2.1, l.2.2 ++ word b)

/-- Composites of generators are the products of their layers. -/
theorem hom_comp {n m p : ℕ} {d e : List (Layer Unit DottedTLGen)}
    (hd : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target ()
      (word n) (word m) d)
    (he : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target ()
      (word m) (word p) e) :
    hom (k := k) d hd ≫ hom e he = hom (d ++ e) (hd.append he) :=
  (cell_comp_cell _ _).trans (cell_congr (by rw [diagram, diagram, diagram, List.map_append,
    List.prod_append]))

/-- A padded combination of diagrams from a local relation is zero: if the difference `ρ` of two
combinations of diagrams is a relation, then so is the difference of their paddings. -/
theorem cell_eq_of_relation {x y : List Unit} {ρ : PreCell k Unit DottedTLGen}
    (hρ : Relation k x y ρ)
    (hc : ρ ∈ cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target
      () x y)
    (a b : ℕ) {n m : ℕ} (hn : word a ++ x ++ word b = word n) (hm : word a ++ y ++ word b = word m)
    {p q : PreCell k Unit DottedTLGen} (hp : p ∈ cells k (fun (_ _ : Unit) => ())
      (fun (_ : DottedTLGen) => ()) source target () (word n) (word m))
    (hq : q ∈ cells k (fun (_ _ : Unit) => ())
      (fun (_ : DottedTLGen) => ()) source target () (word n) (word m))
    (h : whisk k (word a) (word b) ρ = p - q) :
    cell (obj k n) (obj k m) p hp = cell (obj k n) (obj k m) q hq := by
  refine cell_eq_cell_iff.2 (Submodule.subset_span
    ⟨word a, word b, x, y, ρ, 1, 1, Or.inl hρ, hc, ?_, ?_, ?_⟩)
  · exact one_mem_cells_of_eq () hn.symm
  · exact one_mem_cells_of_eq () hm
  · rw [one_mul, mul_one, h]

/-- The class of a padded diagram. -/
theorem whisk_diagram (a b : ℕ) (d : List (Layer Unit DottedTLGen)) :
    whisk k (word a) (word b) (diagram k d) = diagram k (padded a b d) :=
  whisk_prod _ _ d

/-- Two generators side by side commute, `g` on the left with `a` strands before it, `q` strands
between them and `r` after `g'`. -/
theorem gen_interchange {n m m' p : ℕ} (g g' : DottedTLGen) {a b a' b' c d c' d' : ℕ}
    (q r : ℕ) (hb : b = q + g'.dom + r) (ha' : a' = a + g.cod + q) (hb' : b' = r)
    (hc : c = a + g.dom + q) (hd : d = r) (hc' : c' = a) (hd' : d' = q + g'.cod + r)
    (h₁ : a + g.dom + b = n) (h₂ : a + g.cod + b = m) (h₃ : a' + g'.dom + b' = m)
    (h₄ : a' + g'.cod + b' = p) (h₅ : c + g'.dom + d = n) (h₆ : c + g'.cod + d = m')
    (h₇ : c' + g.dom + d' = m') (h₈ : c' + g.cod + d' = p) :
    gen (k := k) g a b h₁ h₂ ≫ gen g' a' b' h₃ h₄ = gen g' c d h₅ h₆ ≫ gen g c' d' h₇ h₈ := by
  subst b a' b' c d c' d'
  rw [gen, gen, gen, gen, hom_comp, hom_comp]
  refine cell_eq_cell_iff.2 ?_
  have hD := (isDiag_layer h₁ h₂).append (isDiag_layer h₃ h₄)
  have hE := (isDiag_layer h₅ h₆).append (isDiag_layer h₇ h₈)
  refine Submodule.subset_span ⟨[], [], word n, word p, _, 1, 1, Or.inr
    ⟨word a, g, word q, g', word r, ?_, ?_, rfl⟩, ?_, one_mem_cells_of_eq () (by simp [obj]),
    one_mem_cells_of_eq () (by simp [obj]), ?_⟩
  · simpa [layer, source, target, word_append, Nat.add_assoc] using hD
  · simpa [layer, source, target, word_append, Nat.add_assoc] using hE
  · refine sub_mem ?_ ?_
    · simpa [diagram, layer, source, target, word_append, Nat.add_assoc] using
        prod_mem_cells (k := k) hD
    · simpa [diagram, layer, source, target, word_append, Nat.add_assoc] using
        prod_mem_cells (k := k) hE
  · simp [diagram, layer, source, target, word_append, Nat.add_assoc]

/-- Generators with equal numbers of strands on their sides are equal. -/
theorem gen_congr {n m : ℕ} {g : DottedTLGen} {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (h₁ : a + g.dom + b = n) (h₂ : a + g.cod + b = m)
    (h₁' : a' + g.dom + b' = n) (h₂' : a' + g.cod + b' = m) :
    gen (k := k) g a b h₁ h₂ = gen g a' b' h₁' h₂' := by
  subst a' b'
  rfl

/-- The first zigzag among parallel strands. -/
theorem cup_cap_left {n m : ℕ} {a b c d : ℕ} (hc : c = a + 1) (hb : b = d + 1)
    (h₁ : a + DottedTLGen.cup.dom + b = n) (h₂ : a + DottedTLGen.cup.cod + b = m)
    (h₃ : c + DottedTLGen.cap.dom + d = m) (h₄ : c + DottedTLGen.cap.cod + d = n) :
    gen (k := k) .cup a b h₁ h₂ ≫ gen .cap c d h₃ h₄ = 𝟙 (obj k n) := by
  subst b c
  rw [gen, gen, hom_comp, id_eq_cell]
  refine cell_eq_of_relation (Relation.zigzag (k := k))
    (sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (one_mem_cells _ _)) a d
    (by rw [word_append, word_append]; congr 1)
    (by rw [word_append, word_append]; congr 1) _ _ ?_
  rw [map_sub, map_one, whisk_diagram]
  simp [padded, layer, word_append, Nat.add_comm d]

/-- The second zigzag among parallel strands. -/
theorem cup_cap_right {n m : ℕ} {a b c d : ℕ} (ha : a = c + 1) (hd : d = b + 1)
    (h₁ : a + DottedTLGen.cup.dom + b = n) (h₂ : a + DottedTLGen.cup.cod + b = m)
    (h₃ : c + DottedTLGen.cap.dom + d = m) (h₄ : c + DottedTLGen.cap.cod + d = n) :
    gen (k := k) .cup a b h₁ h₂ ≫ gen .cap c d h₃ h₄ = 𝟙 (obj k n) := by
  subst a d
  rw [gen, gen, hom_comp, id_eq_cell]
  refine cell_eq_of_relation (Relation.zigzag' (k := k))
    (sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (one_mem_cells _ _)) c b
    (by rw [word_append, word_append]; congr 1)
    (by rw [word_append, word_append]; congr 1) _ _ ?_
  rw [map_sub, map_one, whisk_diagram]
  simp [padded, layer, word_append, Nat.add_comm b]

/-- A circle among parallel strands has the value two. -/
theorem cup_cap_self {n m : ℕ} {a b c d : ℕ} (hc : c = a) (hd : d = b)
    (h₁ : a + DottedTLGen.cup.dom + b = n) (h₂ : a + DottedTLGen.cup.cod + b = m)
    (h₃ : c + DottedTLGen.cap.dom + d = m) (h₄ : c + DottedTLGen.cap.cod + d = n) :
    gen (k := k) .cup a b h₁ h₂ ≫ gen .cap c d h₃ h₄ = (2 : k) • 𝟙 (obj k n) := by
  subst c d
  rw [gen, gen, hom_comp, id_eq_cell, ← cell_smul (2 : k)]
  refine cell_eq_of_relation (Relation.circle (k := k))
    (sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (Submodule.smul_mem _ _ (one_mem_cells _ _))) a b
    (by rw [word_append, word_append]; congr 1) (by rw [word_append, word_append]; congr 1) _ _ ?_
  rw [map_sub, map_smul, map_one, whisk_diagram]
  simp [padded, layer, word_append]

/-- Two dots on one strand vanish. -/
theorem dot_dot_self {n : ℕ} {a b : ℕ}
    (h₁ : a + DottedTLGen.dot.dom + b = n) (h₂ : a + DottedTLGen.dot.cod + b = n) :
    gen (k := k) .dot a b h₁ h₂ ≫ gen .dot a b h₁ h₂ = 0 := by
  rw [gen, hom_comp]
  refine (cell_eq_of_relation (Relation.dotSq (k := k))
    (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) a b
    (by rw [word_append, word_append]; congr 1) (by rw [word_append, word_append]; congr 1)
    _ (zero_mem _) ?_).trans (cell_zero _ _)
  rw [sub_zero, whisk_diagram]
  simp [padded, layer, word_append]

/-- A dot slides along a cap. -/
theorem dot_slide_cap {n m : ℕ} {a b a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ = a) (hb₁ : b₁ = b + 1)
    (ha₂ : a₂ = a + 1) (hb₂ : b₂ = b)
    (h₁ : a₁ + DottedTLGen.dot.dom + b₁ = n) (h₂ : a₁ + DottedTLGen.dot.cod + b₁ = n)
    (h₃ : a₂ + DottedTLGen.dot.dom + b₂ = n) (h₄ : a₂ + DottedTLGen.dot.cod + b₂ = n)
    (h₅ : a + DottedTLGen.cap.dom + b = n) (h₆ : a + DottedTLGen.cap.cod + b = m) :
    gen (k := k) .dot a₁ b₁ h₁ h₂ ≫ gen .cap a b h₅ h₆ =
      gen .dot a₂ b₂ h₃ h₄ ≫ gen .cap a b h₅ h₆ := by
  subst a₁ b₁ a₂ b₂
  rw [gen, gen, gen, hom_comp, hom_comp]
  refine cell_eq_of_relation (Relation.dotCap (k := k))
    (sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) a b
    (by rw [word_append, word_append]; congr 1) (by rw [word_append, word_append]; congr 1) _ _ ?_
  rw [map_sub, whisk_diagram, whisk_diagram]
  simp [padded, layer, word_append, Nat.add_comm b]

/-- A dot slides along a cup. -/
theorem dot_slide_cup {n m : ℕ} {a b a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ = a) (hb₁ : b₁ = b + 1)
    (ha₂ : a₂ = a + 1) (hb₂ : b₂ = b)
    (h₁ : a₁ + DottedTLGen.dot.dom + b₁ = m) (h₂ : a₁ + DottedTLGen.dot.cod + b₁ = m)
    (h₃ : a₂ + DottedTLGen.dot.dom + b₂ = m) (h₄ : a₂ + DottedTLGen.dot.cod + b₂ = m)
    (h₅ : a + DottedTLGen.cup.dom + b = n) (h₆ : a + DottedTLGen.cup.cod + b = m) :
    gen (k := k) .cup a b h₅ h₆ ≫ gen .dot a₁ b₁ h₁ h₂ =
      gen .cup a b h₅ h₆ ≫ gen .dot a₂ b₂ h₃ h₄ := by
  subst a₁ b₁ a₂ b₂
  rw [gen, gen, gen, hom_comp, hom_comp]
  refine cell_eq_of_relation (Relation.dotCup (k := k))
    (sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) a b
    (by rw [word_append, word_append]; congr 1) (by rw [word_append, word_append]; congr 1) _ _ ?_
  rw [map_sub, whisk_diagram, whisk_diagram]
  simp [padded, layer, word_append, Nat.add_comm b]

/-- The dots on two neighbouring strands add up to the two dotted turnbacks. -/
theorem neck_cut {n m : ℕ} {a b a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ = a) (hb₁ : b₁ = b + 1)
    (ha₂ : a₂ = a + 1) (hb₂ : b₂ = b)
    (h₁ : a₁ + DottedTLGen.dot.dom + b₁ = n) (h₂ : a₁ + DottedTLGen.dot.cod + b₁ = n)
    (h₃ : a₂ + DottedTLGen.dot.dom + b₂ = n) (h₄ : a₂ + DottedTLGen.dot.cod + b₂ = n)
    (h₅ : a + DottedTLGen.cap.dom + b = n) (h₆ : a + DottedTLGen.cap.cod + b = m)
    (h₇ : a + DottedTLGen.cup.dom + b = m) (h₈ : a + DottedTLGen.cup.cod + b = n) :
    gen (k := k) .dot a₁ b₁ h₁ h₂ + gen .dot a₂ b₂ h₃ h₄ =
      gen .dot a₁ b₁ h₁ h₂ ≫ gen .cap a b h₅ h₆ ≫ gen .cup a b h₇ h₈ +
        gen .cap a b h₅ h₆ ≫ gen .cup a b h₇ h₈ ≫ gen .dot a₁ b₁ h₁ h₂ := by
  subst a₁ b₁ a₂ b₂
  rw [gen, gen, gen, gen, hom_comp, hom_comp, hom_comp, hom_comp]
  refine ((cell_add _ _).symm.trans ?_).trans (cell_add _ _)
  refine cell_eq_of_relation (Relation.neck (k := k))
    (sub_mem (sub_mem (add_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl⟩))
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) a b
    (by rw [word_append, word_append]; congr 1) (by rw [word_append, word_append]; congr 1) _ _ ?_
  simp only [map_sub, map_add, whisk_diagram]
  simp [padded, layer, word_append, Nat.add_comm b, sub_sub]

end FoamCat.DottedTL
