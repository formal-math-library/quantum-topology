import Canon.Lemmas.KLR.StackValue
import Canon.Lemmas.KLR.WStendhalDiagram
import Canon.KLR.StendhalDiagram.Sanity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tests for the values of stacks of pieces

The values of stacks in an algebra `A` are the homomorphisms to `A` from a block of the algebra
`T̃̃` of Stendhal diagrams up to isotopy. One of them is the quotient map onto the algebra `T̃^λ` of
diagrams modulo local relations, and there is one that gives two stacks the same value exactly when
they are the same diagram up to isotopy. The number of pieces alone gives no value.
-/

namespace KLR.StackValueSanity

open WStendhalDiagram
open StendhalAlgebra (Gen genTop genBottom idemF dotF crossF upF downF)
open StendhalDiagramAlgebra (Block mk idem)
open StendhalDiagramSanity (toBlock toBlock_mk pieceElt)
open StendhalDiagram (dot cross left right)

universe u v w

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  {k : Type v} [CommRing k] {A : Type w} [Semiring A] [Algebra k A]

/-- A list of pieces of Stendhal diagrams is a stack here exactly when it is one there. -/
theorem isStack_map_inl {u : List (StendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν} :
    IsStack (u.map Sum.inl) a b ↔ StendhalDiagram.IsStack u a b := by
  induction u generalizing b with
  | nil => rfl
  | cons p u ih => exact and_congr Iff.rfl (and_congr Iff.rfl ih)

/-- The class of each diagram, composed with a homomorphism. -/
noncomputable def ofAlgHom (F : Block k lam ν →ₐ[k] A) : StackValue (ν := ν) lam k A where
  val u a b h := F (toBlock k (StendhalDiagram.mk u (isStack_map_inl.1 h)))
  val_mul h h' := by
    rw [← map_mul, ← StendhalDiagramSanity.toBlock_comp, StendhalDiagramSanity.comp_mk]
  val_mul_of_ne h h' hb := by
    rw [← map_mul, StendhalDiagramSanity.toBlock_mul_toBlock_of_ne k _ _ hb, map_zero]
  sum_nil := by
    rw [← map_one F, ← StendhalDiagramAlgebra.sum_idem k lam, map_sum]
    exact Finset.sum_congr rfl fun a _ => congrArg F (StendhalDiagramSanity.toBlock_one k a)
  val_exchange hp hq h := congrArg (fun x => F (toBlock k x))
    (Quot.sound ⟨[], [], _, _, h, by simp, by simp⟩)

/-- Values that agree on the straight diagrams and on the single pieces are equal. -/
theorem ext_of_pieces {V W : StackValue (ν := ν) lam k A}
    (h0 : ∀ a, V.val [] a a rfl = W.val [] a a rfl)
    (h1 : ∀ (p : StendhalDiagram.Piece lam ν) (hp : p.IsValid),
      V.val [p] p.bottom p.top ⟨hp, rfl, rfl⟩ = W.val [p] p.bottom p.top ⟨hp, rfl, rfl⟩) :
    V = W := by
  have key : ∀ u a b h, V.val u a b h = W.val u a b h := by
    intro u
    induction u with
    | nil =>
      intro a b h
      obtain rfl : a = b := h
      exact h0 a
    | cons p u ih =>
      intro a b h
      obtain ⟨hp, hb, hu⟩ := h
      obtain rfl : p.top = b := hb
      have hp' : IsStack ([p].map Sum.inl) p.bottom p.top := ⟨hp, rfl, rfl⟩
      exact (V.val_mul hp' hu).symm.trans ((congrArg₂ (· * ·) (h1 p hp) (ih a _ hu)).trans
        (W.val_mul hp' hu))
  cases V
  cases W
  congr
  funext u a b h
  exact key u a b h

/-- The element of the diagram with a single piece is the generator of the piece. -/
theorem toBlock_singleton (p : StendhalDiagram.Piece lam ν) (hp : p.IsValid)
    (h : StendhalDiagram.IsStack [p] p.bottom p.top) :
    toBlock k (StendhalDiagram.mk [p] h) =
      mk k lam (FreeAlgebra.ι k (StendhalDiagramSanity.pieceGen p hp)) := by
  rw [toBlock_mk, List.map_singleton, List.prod_singleton,
    StendhalDiagramSanity.idem_top_mul_pieceElt k p hp,
    StendhalDiagramSanity.pieceElt_of_isValid k hp]

/-- Homomorphisms from a block of `T̃̃` that agree on the generators are equal. -/
theorem algHom_ext {F G : Block k lam ν →ₐ[k] A}
    (h : ∀ g : Gen lam ν, F (mk k lam (FreeAlgebra.ι k g)) = G (mk k lam (FreeAlgebra.ι k g))) :
    F = G := by
  have e : F.comp (mk k lam) = G.comp (mk k lam) := FreeAlgebra.hom_ext (funext h)
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := StendhalDiagramAlgebra.mk_surjective k lam x
  exact AlgHom.congr_fun e p

/-- **Values are representations of `T̃̃`.** The values of stacks in an algebra `A` are the
homomorphisms to `A` from the algebra of Stendhal diagrams up to isotopy: a value belongs to the
homomorphism that has the same values on the straight diagrams, the dots and the crossings. -/
theorem exists_equiv_algHom :
    ∃ e : StackValue (ν := ν) lam k A ≃ (Block k lam ν →ₐ[k] A), ∀ V : StackValue (ν := ν) lam k A,
      (∀ s, e V (idem k lam s) = V.val [] s s rfl) ∧
      (∀ a s, e V (mk k lam (dotF a s)) = V.val [dot a s] s s ⟨trivial, rfl, rfl⟩) ∧
      (∀ a s (h : s.Adjacent a), e V (mk k lam (crossF a s h)) =
        V.val [cross a s] s (s.swap a) ⟨StendhalTriple.neighbours_of_adjacent h, rfl, rfl⟩) ∧
      ∀ m s t (h : s.Step m t), e V (mk k lam (upF h)) = V.val [left m s t] s t ⟨h, rfl, rfl⟩ ∧
        e V (mk k lam (downF h)) = V.val [right m s t] t s ⟨h, rfl, rfl⟩ := by
  refine ⟨⟨fun V => StendhalDiagramAlgebra.lift k lam V.gen V.lift_eq, ofAlgHom, fun V => ?_,
    fun F => ?_⟩, fun V => ⟨fun s => ?_, fun a s => ?_, fun a s h => ?_, fun m s t h => ⟨?_, ?_⟩⟩⟩
  · refine ext_of_pieces (fun a => ?_) fun p hp => ?_
    · exact (congrArg _ (StendhalDiagramSanity.toBlock_one k a)).trans
        ((StendhalDiagramAlgebra.lift_mk k lam _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))
    · refine (congrArg _ (toBlock_singleton p hp _)).trans
        ((StendhalDiagramAlgebra.lift_mk k lam _ _ _).trans
          ((FreeAlgebra.lift_ι_apply _ _).trans ?_))
      rcases p with x | x | x | x <;> rfl
  · refine algHom_ext fun g => ?_
    refine (StendhalDiagramAlgebra.lift_mk k lam _ _ _).trans
      ((FreeAlgebra.lift_ι_apply _ _).trans ?_)
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact congrArg F (StendhalDiagramSanity.toBlock_one k s)
    · exact congrArg F (toBlock_singleton (dot a s) trivial _)
    · exact congrArg F (toBlock_singleton (cross a s) (StendhalTriple.neighbours_of_adjacent h) _)
    · exact congrArg F (toBlock_singleton (left m s t) h _)
    · exact congrArg F (toBlock_singleton (right m s t) h _)
  all_goals exact (StendhalDiagramAlgebra.lift_mk k lam _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-! ### Examples and a function that is no value -/

/-- **The algebra `T̃^λ`.** The classes of the diagrams modulo the local relations are a value of
stacks. Under it a black strand with label `i` that crosses the `m`-th red strand to the left and
comes back has the value of a straight strand with as many dots as `λ_m` has on `i`. -/
theorem exists_val_double_crossing (Q : I → I → MvPolynomial (Fin 2) k) :
    ∃ V : StackValue (ν := ν) lam k (StendhalAlgebra Q lam ν), ∀ m s t (h : s.Step m t),
      V.val [right m s t, left m s t] s s ⟨h, rfl, h, rfl, rfl⟩ =
        V.val [dot h.strand s] s s ⟨trivial, rfl, rfl⟩ ^ lam m (s.seq h.strand) *
          V.val [] s s rfl := by
  obtain ⟨e, he⟩ := exists_equiv_algHom (lam := lam) (ν := ν) (k := k)
    (A := StendhalAlgebra Q lam ν)
  obtain ⟨h0, h1, -, h2⟩ := he (e.symm (StendhalDiagramAlgebra.toStendhal k lam Q))
  rw [Equiv.apply_symm_apply] at h0 h1 h2
  refine ⟨e.symm (StendhalDiagramAlgebra.toStendhal k lam Q), fun m s t h => ?_⟩
  have hr : IsStack ([right m s t].map Sum.inl) t s := ⟨h, rfl, rfl⟩
  have hl : IsStack ([left m s t].map Sum.inl) s t := ⟨h, rfl, rfl⟩
  refine (StackValue.val_mul _ hr hl).symm.trans ?_
  rw [← h0, ← h1, ← (h2 m s t h).1, ← (h2 m s t h).2]
  simpa [idem] using StendhalAlgebra.down_mul_up Q lam h

/-- **The number of pieces is not enough**: a value of stacks also tells two arrangements of the
strands apart. So no power of an element, with the number of pieces as the exponent, is a value. -/
theorem not_val_eq_pow_length [Nontrivial A] {s t : StendhalTriple lam ν} (hst : s ≠ t)
    (V : StackValue (ν := ν) lam k A) (x : A) : ¬ ∀ u a b h, V.val u a b h = x ^ u.length := by
  intro h
  have h1 := (congrArg₂ (· * ·) (h [] s s rfl) (h [] t t rfl)).symm.trans
    (V.val_mul_of_ne (u := []) (u' := []) rfl rfl hst)
  simp at h1

/-! ### Stacks with the same value -/

/-- The Stendhal diagrams with red labels `lam` and black labels `ν`. -/
abbrev Diagrams (lam : Fin l → I → ℕ) (ν : Multiset I) : Type u :=
  Σ s t : StendhalTriple lam ν, StendhalDiagram lam s t

open Classical in
/-- A diagram stacked on top of the diagrams with the fitting triple at their top; the others go
to zero. -/
noncomputable def stackOn {a b : StendhalTriple lam ν} (D : StendhalDiagram lam a b) :
    Module.End k (Diagrams lam ν →₀ k) :=
  Finsupp.linearCombination k fun x : Diagrams lam ν => if e : x.2.1 = a then
    Finsupp.single ⟨x.1, b, StendhalDiagramSanity.comp D (e ▸ x.2.2)⟩ 1 else 0

/-- Stacking on a diagram with the fitting triple at its top. -/
theorem stackOn_single {s a b : StendhalTriple lam ν} (D : StendhalDiagram lam a b)
    (E : StendhalDiagram lam s a) :
    stackOn (k := k) D (Finsupp.single ⟨s, a, E⟩ 1) =
      Finsupp.single ⟨s, b, StendhalDiagramSanity.comp D E⟩ 1 := by
  rw [stackOn, Finsupp.linearCombination_single, one_smul, dif_pos rfl]

/-- Stacking on a diagram with another triple at its top. -/
theorem stackOn_single_of_ne {s t a b : StendhalTriple lam ν} (D : StendhalDiagram lam a b)
    (E : StendhalDiagram lam s t) (h : t ≠ a) :
    stackOn (k := k) D (Finsupp.single ⟨s, t, E⟩ 1) = 0 := by
  rw [stackOn, Finsupp.linearCombination_single, one_smul, dif_neg h]

/-- **Nothing but isotopy is forgotten.** The diagrams act on their formal combinations by
stacking, and this is a value under which two stacks agree exactly when they are the same Stendhal
diagram. -/
theorem exists_val_eq_iff [Nontrivial k] :
    ∃ V : StackValue (ν := ν) lam k (Module.End k (Diagrams lam ν →₀ k)),
      ∀ u u' a b (h : IsStack (u.map Sum.inl) a b) (h' : IsStack (u'.map Sum.inl) a b)
        (g : StendhalDiagram.IsStack u a b) (g' : StendhalDiagram.IsStack u' a b),
        V.val u a b h = V.val u' a b h' ↔ StendhalDiagram.mk u g = StendhalDiagram.mk u' g' := by
  have ext : ∀ {F G : Module.End k (Diagrams lam ν →₀ k)},
      (∀ s t (E : StendhalDiagram lam s t), F (Finsupp.single ⟨s, t, E⟩ 1) =
        G (Finsupp.single ⟨s, t, E⟩ 1)) → F = G := fun h =>
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x.1 x.2.1 x.2.2)
  refine ⟨{
    val := fun u a b h => stackOn (StendhalDiagram.mk u (isStack_map_inl.1 h))
    val_mul := fun {u u' a b c} h h' => ext fun s t E => ?_
    val_mul_of_ne := fun {u u' a b b' c} h h' hb => ext fun s t E => ?_
    sum_nil := ext fun s t E => ?_
    val_exchange := fun hp hq h => congrArg stackOn
      (Quot.sound ⟨[], [], _, _, h, by simp, by simp⟩) }, ?_⟩
  · rw [Module.End.mul_apply]
    by_cases e : t = a
    · subst e
      rw [stackOn_single, stackOn_single, stackOn_single, ← StendhalDiagramSanity.comp_assoc,
        StendhalDiagramSanity.comp_mk]
    · rw [stackOn_single_of_ne _ _ e, stackOn_single_of_ne _ _ e, map_zero]
  · rw [Module.End.mul_apply, LinearMap.zero_apply]
    by_cases e : t = a
    · subst e
      rw [stackOn_single, stackOn_single_of_ne _ _ (Ne.symm hb)]
    · rw [stackOn_single_of_ne _ _ e, map_zero]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single t]
    · exact (stackOn_single _ _).trans (congrArg
        (fun x => Finsupp.single (⟨s, t, x⟩ : Diagrams lam ν) (1 : k))
        (StendhalDiagramSanity.one_comp E))
    · exact fun a _ h => stackOn_single_of_ne _ _ (Ne.symm h)
    · exact fun h => (h (Finset.mem_univ t)).elim
  · intro u u' a b h h' g g'
    refine ⟨fun e => ?_, fun e => congrArg stackOn e⟩
    have e1 := congrArg (fun F => F (Finsupp.single ⟨a, a, StendhalDiagramSanity.one a⟩ 1)) e
    simp only [stackOn_single, StendhalDiagramSanity.comp_one] at e1
    have e2 := Finsupp.single_left_injective (one_ne_zero (α := k)) e1
    simpa using e2

end KLR.StackValueSanity
