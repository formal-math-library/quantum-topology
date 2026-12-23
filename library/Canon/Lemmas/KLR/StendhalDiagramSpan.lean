import Canon.Lemmas.KLR.CategoryAlgebra
import Canon.Lemmas.KLR.StackCategory
import Canon.Lemmas.KLR.StendhalDiagramFar
import Canon.Lemmas.KLR.WStendhalDiagram

/-!
# The algebra spanned by the Stendhal diagrams

The algebra of Stendhal diagrams is presented by dots, crossings and the exchanges of their heights.
So every Stendhal diagram is an element of it, the product of its dots and crossings, and stacking
diagrams is the product of the algebra. The diagrams are a basis: the algebra is the category
algebra of the category of Stendhal diagrams.

## Main definitions

* `KLR.StendhalDiagramAlgebra.ofDiagram k D`: the diagram `D` as an element of the algebra.
* `KLR.StendhalDiagramAlgebra.diagramEquiv`: the algebra spanned by the diagrams, multiplied by
  stacking, is the algebra of Stendhal diagrams.
-/

universe u v

open CategoryTheory

noncomputable section

namespace KLR

open StendhalAlgebra (Gen genTop genBottom)
open StendhalDiagramAlgebra (Block idem)

variable (k : Type v) [CommRing k] {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalDiagram

/-- The generator of the algebra of Stendhal diagrams that a piece is. -/
def Piece.gen : (p : Piece lam ν) → p.IsValid → Gen lam ν
  | Sum.inl x, _ => Sum3.in₁ x
  | Sum.inr (Sum.inl x), h => Sum3.in₂ (Sum3.in₀ ⟨x, StendhalTriple.adjacent_of_neighbours h⟩)
  | Sum.inr (Sum.inr (Sum.inl x)), h => Sum3.in₂ (Sum3.in₁ ⟨x, h⟩)
  | Sum.inr (Sum.inr (Sum.inr x)), h => Sum3.in₂ (Sum3.in₂ ⟨x, h⟩)

@[simp]
theorem Piece.genBottom_gen (p : Piece lam ν) (h : p.IsValid) : genBottom (p.gen h) = p.bottom := by
  rcases p with x | x | x | x <;> rfl

@[simp]
theorem Piece.genTop_gen (p : Piece lam ν) (h : p.IsValid) : genTop (p.gen h) = p.top := by
  rcases p with x | x | x | x <;> rfl

open Classical in
/-- The element of the algebra of Stendhal diagrams that a piece is. -/
def Piece.value (p : Piece lam ν) : Block k lam ν :=
  if h : p.IsValid then StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k (p.gen h)) else 0

variable {k} in
theorem Piece.value_eq {p : Piece lam ν} (h : p.IsValid) :
    p.value k = StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k (p.gen h)) :=
  dif_pos h

/-- Exchanging the heights of two pieces does not change their product. -/
theorem prod_value_eq_of_exchange {p q : List (Piece lam ν)} (h : Exchange p q)
    (hp : ∀ x ∈ p, x.IsValid) (hq : ∀ x ∈ q, x.IsValid) :
    (p.map (Piece.value k)).prod = (q.map (Piece.value k)).prod := by
  have key {a b : Piece lam ν} (ha : a.IsValid) (hb : b.IsValid) :
      ([a, b].map (Piece.value k)).prod =
        StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k (a.gen ha)) *
          StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k (b.gen hb)) := by
    rw [← Piece.value_eq, ← Piece.value_eq, List.map_cons, List.map_singleton, List.prod_cons,
      List.prod_singleton]
  rcases h with ⟨a, b, s, -, rfl, rfl⟩ | ⟨a, b, s, h1, h2, rfl, rfl⟩ |
    ⟨a, b, s, hab, h1, h2, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ |
    ⟨a, m, s, t, rfl, rfl⟩ | ⟨a, m, s, t, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ <;>
  obtain ⟨hp, hp'⟩ := List.forall_mem_cons.1 hp <;>
  obtain ⟨hq, hq'⟩ := List.forall_mem_cons.1 hq <;>
  rw [List.forall_mem_singleton] at hp' hq' <;>
  refine (key hp hp').trans (Eq.trans ?_ (key hq hq').symm)
  · exact StendhalDiagramAlgebra.dot_mul_dot_comm k lam a b s
  · exact StendhalDiagramAlgebra.cross_mul_dot_far k lam s _ h1 h2
  · exact StendhalDiagramAlgebra.cross_mul_cross_far k lam s _ _ hab h1 h2
  · exact StendhalDiagramAlgebra.up_mul_dot_far k lam hp fun e => hb (congrArg Fin.val e)
  · exact StendhalDiagramAlgebra.down_mul_dot_far k lam hp fun e => hb (congrArg Fin.val e)
  · exact StendhalDiagramAlgebra.cross_mul_up_far k lam hp' hq _ _
  · exact StendhalDiagramAlgebra.cross_mul_down_far k lam hp' hq _ _
  · exact StendhalDiagramAlgebra.up_mul_up_far k lam hp' hp hq' hq hm
  · exact StendhalDiagramAlgebra.down_mul_down_far k lam hp hp' hq hq' hm
  · exact StendhalDiagramAlgebra.down_mul_up_far k lam hp' hp hq' hq hm

/-- The pieces of a stack are local pictures of a Stendhal diagram. -/
theorem IsStack.isValid {w : List (Piece lam ν)} {s t : StendhalTriple lam ν} (h : IsStack w s t) :
    ∀ p ∈ w, p.IsValid := by
  induction w generalizing t with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons p w ih => exact List.forall_mem_cons.2 ⟨h.1, ih h.2.2⟩

/-- The product of the pieces of a stack begins with its bottom triple. -/
theorem IsStack.prod_mul_idem {w : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    (h : IsStack w s t) : idem k lam t * (w.map (Piece.value k)).prod * idem k lam s =
      idem k lam t * (w.map (Piece.value k)).prod := by
  induction w generalizing t with
  | nil =>
    obtain rfl : s = t := h
    rw [List.map_nil, List.prod_nil, mul_one, StendhalDiagramAlgebra.idem_mul_idem]
  | cons p w ih =>
    have h1 := StendhalDiagramAlgebra.mk_mul_idem_genBottom k lam (p.gen h.1)
    rw [p.genBottom_gen, ← Piece.value_eq] at h1
    rw [List.map_cons, List.prod_cons, ← h1, mul_assoc (p.value k), mul_assoc, mul_assoc, ih h.2.2]

end StendhalDiagram

namespace StendhalDiagramAlgebra

open StendhalDiagram

/-- A **diagram as an element of the algebra**: the product of its dots and crossings, from the top
to the bottom; straight strands are the idempotent of their triple. -/
def ofDiagram {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) : Block k lam ν :=
  Quot.lift (fun w => idem k lam t * (w.1.map (Piece.value k)).prod)
    (fun w w' ⟨u, v, p, q, h, e, e'⟩ => by
      have h := prod_value_eq_of_exchange k h
        (fun x hx => w.2.isValid x (by rw [e]; simp [hx]))
        (fun x hx => w'.2.isValid x (by rw [e']; simp [hx]))
      simp only [e, e', List.map_append, List.prod_append, h]) D

theorem ofDiagram_mk {s t : StendhalTriple lam ν} {w : List (Piece lam ν)} (h : IsStack w s t) :
    ofDiagram k (.mk w h) = idem k lam t * (w.map (Piece.value k)).prod := rfl

/-- Straight strands are the idempotent of their triple. -/
theorem ofDiagram_nil (s : StendhalTriple lam ν) : ofDiagram k (.mk [] (.nil s)) = idem k lam s :=
  mul_one _

/-- A single piece is its generator. -/
theorem ofDiagram_piece {p : Piece lam ν} (h : p.IsValid) :
    ofDiagram k (.mk [p] (Piece.isStack h)) = mk k lam (FreeAlgebra.ι k (p.gen h)) := by
  have h' := idem_genTop_mul_mk k lam (p.gen h)
  rw [p.genTop_gen] at h'
  refine (congrArg (idem k lam p.top * ·) ?_).trans h'
  rw [List.map_singleton, List.prod_singleton, Piece.value_eq h]

theorem ofDiagram_mul_idem {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    ofDiagram k D * idem k lam s = ofDiagram k D := by
  obtain ⟨w, h, rfl⟩ := exists_mk_eq D
  exact h.prod_mul_idem k

theorem idem_mul_ofDiagram {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    idem k lam t * ofDiagram k D = ofDiagram k D := by
  obtain ⟨w, h, rfl⟩ := exists_mk_eq D
  rw [ofDiagram_mk, ← mul_assoc, idem_mul_idem]

/-- Stacking diagrams is the product of the algebra. -/
theorem ofDiagram_comp {r s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t)
    (E : StendhalDiagram lam r s) : ofDiagram k (comp D E) = ofDiagram k D * ofDiagram k E := by
  obtain ⟨w, h, rfl⟩ := exists_mk_eq D
  obtain ⟨w', h', rfl⟩ := exists_mk_eq E
  rw [comp_mk, ofDiagram_mk, ofDiagram_mk, ofDiagram_mk, List.map_append, List.prod_append,
    ← mul_assoc, ← mul_assoc, h.prod_mul_idem k]

/-- A stack on top of a stack is the product of the two diagrams. -/
theorem ofDiagram_mul {r s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)}
    (h : IsStack w s t) (h' : IsStack w' r s) :
    ofDiagram k (.mk w h) * ofDiagram k (.mk w' h') = ofDiagram k (.mk (w ++ w') (h.append h')) :=
  (ofDiagram_comp k (.mk w h) (.mk w' h')).symm

/-- Diagrams that do not fit together have product zero. -/
theorem ofDiagram_mul_of_ne {r s s' t : StendhalTriple lam ν} (D : StendhalDiagram lam s' t)
    (E : StendhalDiagram lam r s) (h : s ≠ s') : ofDiagram k D * ofDiagram k E = 0 := by
  rw [← ofDiagram_mul_idem k D, ← idem_mul_ofDiagram k E, mul_assoc, ← mul_assoc (idem k lam s'),
    idem_mul_idem_of_ne k lam h.symm, zero_mul, mul_zero]

/-! ### The algebra spanned by the diagrams -/

variable (lam ν) in
/-- A diagram goes to the product of its dots and crossings. -/
def ofCategory : CategoryAlgebra k (StackCat lam ν) →ₐ[k] Block k lam ν :=
  CategoryAlgebra.lift (fun D => ofDiagram k D) (fun D E => ofDiagram_comp k E D)
    (fun D E h => ofDiagram_mul_of_ne k D E fun e => h (StackCat.ext e)) (by
      rw [← sum_idem k lam, ← finsum_eq_sum_of_fintype]
      refine (finsum_congr fun s => ?_).trans
        (finsum_comp_equiv StackCat.equivTriple (f := idem k lam))
      exact mul_one _)

theorem ofCategory_of {s t : StackCat lam ν} (D : s ⟶ t) :
    ofCategory k lam ν (CategoryAlgebra.of k D) = ofDiagram k D :=
  CategoryAlgebra.lift_of _ _ _ _ D

theorem isStack_map_inl {w : List (Piece lam ν)} {s t : StendhalTriple lam ν} :
    WStendhalDiagram.IsStack (w.map Sum.inl) s t ↔ IsStack w s t := by
  induction w generalizing t with
  | nil => rfl
  | cons p w ih => exact and_congr_right fun _ => and_congr_right fun _ => ih

/-- The pieces of a generator are a stack. -/
theorem isStack_genPieces (g : Gen lam ν) :
    IsStack (WStendhalDiagram.genPieces lam g) (genBottom g) (genTop g) :=
  isStack_map_inl.1 (WStendhalDiagram.isStack_genPieces lam g)

/-- A generator is its diagram. -/
theorem mk_ι_gen (g : Gen lam ν) :
    mk k lam (FreeAlgebra.ι k g) = ofDiagram k (.mk _ (isStack_genPieces g)) := by
  rcases g with s | x | ⟨x, h⟩ | x | x
  · exact (ofDiagram_nil k s).symm
  · exact (ofDiagram_piece k (p := Sum.inl x) trivial).symm
  · exact (ofDiagram_piece k (p := Sum.inr (Sum.inl x))
      (StendhalTriple.neighbours_of_adjacent h)).symm
  · exact (ofDiagram_piece k (p := Sum.inr (Sum.inr (Sum.inl x.1))) x.2).symm
  · exact (ofDiagram_piece k (p := Sum.inr (Sum.inr (Sum.inr x.1))) x.2).symm

variable (lam ν) in
/-- The stacks as elements of the algebra spanned by the diagrams. -/
def stackValue :
    WStendhalDiagram.StackValue (ν := ν) lam k (CategoryAlgebra k (StackCat lam ν)) where
  val u a b h :=
    CategoryAlgebra.of k (StackCat.hom (s := ⟨a⟩) (t := ⟨b⟩) u (isStack_map_inl |>.1 h))
  val_mul h h' := CategoryAlgebra.of_mul_of _ _
  val_mul_of_ne h h' e :=
    CategoryAlgebra.of_mul_of_of_ne _ _ fun e' => e (congrArg StackCat.triple e').symm
  sum_nil := by
    rw [CategoryAlgebra.one_def, ← finsum_eq_sum_of_fintype]
    exact finsum_comp_equiv StackCat.equivTriple.symm (f := fun s => CategoryAlgebra.of k (𝟙 s))
  val_exchange hp hq h := congrArg (fun D : _ ⟶ _ => CategoryAlgebra.of k D)
    (Quot.sound ⟨[], [], _, _, h, by simp, by simp⟩)

variable (lam ν) in
/-- A generator goes to its diagram. -/
def toCategory : Block k lam ν →ₐ[k] CategoryAlgebra k (StackCat lam ν) :=
  lift k lam (stackValue k lam ν).gen (stackValue k lam ν).lift_eq

theorem toCategory_mk_ι (g : Gen lam ν) :
    toCategory k lam ν (mk k lam (FreeAlgebra.ι k g)) = (stackValue k lam ν).gen g :=
  (lift_mk _ _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The product of the dots and crossings of a diagram goes to the diagram. -/
theorem toCategory_ofDiagram {s t : StackCat lam ν} (D : s ⟶ t) :
    toCategory k lam ν (ofDiagram k D) = CategoryAlgebra.of k D := by
  obtain ⟨w, h, rfl⟩ := StackCat.exists_hom_eq D
  induction w generalizing t with
  | nil =>
    obtain rfl : s = t := StackCat.ext h
    exact (congrArg _ (ofDiagram_nil k s.triple)).trans (toCategory_mk_ι k (Sum3.in₀ s.triple))
  | cons p w ih =>
    obtain ⟨hp, ht, hw⟩ := h
    obtain rfl : (⟨p.top⟩ : StackCat lam ν) = t := StackCat.ext ht
    refine (congrArg _ (ofDiagram_mul k (Piece.isStack hp) hw).symm).trans ?_
    rw [map_mul, ofDiagram_piece k hp, toCategory_mk_ι]
    refine (congrArg (_ * ·) (ih (t := ⟨p.bottom⟩) hw)).trans ?_
    rcases p with x | x | x | x <;> exact CategoryAlgebra.of_mul_of _ _

variable (lam ν) in
/-- **The algebra spanned by the Stendhal diagrams**, multiplied by stacking, is presented by the
dots and crossings: a diagram goes to the product of its dots and crossings. -/
def diagramEquiv : CategoryAlgebra k (StackCat lam ν) ≃ₐ[k] Block k lam ν :=
  AlgEquiv.ofAlgHom (ofCategory k lam ν) (toCategory k lam ν)
    (by
      refine AlgHom.ext fun x => ?_
      obtain ⟨p, rfl⟩ := mk_surjective k lam x
      refine AlgHom.congr_fun (φ₁ := ((ofCategory k lam ν).comp (toCategory k lam ν)).comp
        (mk k lam)) (φ₂ := mk k lam) (FreeAlgebra.hom_ext (funext fun g => ?_)) p
      exact (congrArg (ofCategory k lam ν) (toCategory_mk_ι k g)).trans
        ((ofCategory_of k _).trans (mk_ι_gen k g).symm))
    (by
      ext s t D
      exact (congrArg _ (ofCategory_of k D)).trans (toCategory_ofDiagram k D))

theorem diagramEquiv_of {s t : StackCat lam ν} (D : s ⟶ t) :
    diagramEquiv k lam ν (CategoryAlgebra.of k D) = ofDiagram k D :=
  ofCategory_of k D

end StendhalDiagramAlgebra

end KLR
