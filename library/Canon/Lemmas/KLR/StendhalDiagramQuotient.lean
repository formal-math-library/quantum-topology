import Canon.Lemmas.KLR.StendhalDiagramSpan
import Canon.Lemmas.KLR.StendhalLocalQuotient
import Canon.Lemmas.KLR.ViolatedDiagram

/-!
# The quotients of the algebra of Stendhal diagrams

The algebra of Stendhal diagrams modulo local relations and the tensor product algebra are
quotients of the algebra that the Stendhal diagrams span: by the ideal of the local relations, and
by the ideal of the local relations and of the violated diagrams.  Their homogeneous elements of
degree `n` are the combinations of diagrams of degree `n`.

## Main results

* `KLR.StendhalDiagramAlgebra.quotientEquivStendhal`,
  `KLR.StendhalDiagramAlgebra.quotientEquivTensorProduct`: the two quotients.
* `KLR.StendhalDiagramAlgebra.stendhal_grading_eq`,
  `KLR.StendhalDiagramAlgebra.tensorProduct_grading_eq`: their gradings.
-/

universe u v

noncomputable section

namespace KLR.StendhalDiagramAlgebra

open StendhalAlgebra (Gen genTop genBottom genDegree)
open WStendhalDiagram (genPieces)
open StendhalDiagram

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- A diagram is the product of generators with the same pieces; the generators pass the same
triples as the diagram. -/
theorem exists_ofDiagram_eq {w : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    (h : IsStack w s t) : ∃ D : List (Gen lam ν), D.flatMap (genPieces lam) = w ∧
      (StendhalAlgebra.IsViolated D ↔ s.IsViolated ∨ ∃ p ∈ w, p.top.IsViolated) ∧
      ofDiagram k (.mk w h) = (D.map fun g => mk k lam (FreeAlgebra.ι k g)).prod := by
  induction w generalizing t with
  | nil =>
    obtain rfl : s = t := h
    refine ⟨[Sum3.in₀ s], rfl, ?_, (ofDiagram_nil k s).trans (List.prod_singleton).symm⟩
    simp [StendhalAlgebra.IsViolated, genTop, genBottom]
  | cons p w ih =>
    obtain ⟨hp, rfl, hw⟩ := h
    obtain ⟨D, hDw, hv, hD⟩ := ih hw
    refine ⟨p.gen hp :: D, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, hDw]
      rcases p with x | x | x | x <;> rfl
    · have ht : p.bottom.IsViolated → s.IsViolated ∨ ∃ q ∈ w, q.top.IsViolated := fun h => by
        cases w with
        | nil => exact Or.inl ((show s = p.bottom from hw) ▸ h)
        | cons q w => exact Or.inr ⟨q, List.mem_cons_self, hw.2.1 ▸ h⟩
      refine (List.exists_mem_cons_iff _ _ _).trans ?_
      rw [p.genBottom_gen, p.genTop_gen, List.exists_mem_cons_iff, or_left_comm,
        or_comm (a := p.bottom.IsViolated), or_assoc, ← hv]
      exact or_congr_right (or_iff_right_of_imp fun h => hv.2 (ht h))
    · rw [List.map_cons, List.prod_cons, ← hD, ← ofDiagram_piece k hp]
      exact (ofDiagram_mul k (Piece.isStack hp) hw).symm

/-- The kernel of the map onto the algebra of Stendhal diagrams modulo local relations is the ideal
of the local relations. -/
theorem toStendhal_eq_zero_iff {x : Block k lam ν} :
    toStendhal k lam Q x = 0 ↔ x ∈ localIdeal Q lam ν := by
  refine ⟨fun h => ?_, fun h =>
    (TwoSidedIdeal.mem_ker _).1 (LocalBlock.localIdeal_le_ker Q lam ν h)⟩
  obtain ⟨p, rfl⟩ := mk_surjective k lam x
  rw [← LocalBlock.mk_eq_zero_iff, ← LocalBlock.ofStendhal_mk, ← toStendhal_mk, h, map_zero]

variable (lam ν) in
/-- The differences of the two sides of the local relations. -/
def localRelations : Set (Block k lam ν) :=
  {x | ∃ p q, LocalRel Q lam p q ∧ mk k lam p - mk k lam q = x}

variable (k lam ν) in
/-- The violated diagrams: the triple at the bottom or above one of the pieces is violated. -/
def violatedDiagrams : Set (Block k lam ν) :=
  {x | ∃ (s t : StendhalTriple lam ν) (w : List (Piece lam ν)) (h : IsStack w s t),
    (s.IsViolated ∨ ∃ p ∈ w, p.top.IsViolated) ∧ ofDiagram k (.mk w h) = x}

variable (lam ν) in
/-- The map onto the tensor product algebra. -/
def toTensorProduct : Block k lam ν →ₐ[k] TensorProductAlgebra Q lam ν :=
  (TensorProductAlgebra.mk Q lam).comp (toStendhal k lam Q)

/-- The violated diagrams vanish in the tensor product algebra. -/
theorem toTensorProduct_of_isViolated {w : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    (h : IsStack w s t) (hv : s.IsViolated ∨ ∃ p ∈ w, p.top.IsViolated) :
    toTensorProduct Q lam ν (ofDiagram k (.mk w h)) = 0 := by
  obtain ⟨D, -, hD, e⟩ := exists_ofDiagram_eq (k := k) h
  rw [e, toTensorProduct, AlgHom.comp_apply, map_list_prod, List.map_map]
  refine Eq.trans (congrArg (fun L => TensorProductAlgebra.mk Q lam (List.prod L)) ?_)
    (TensorProductAlgebra.mk_prod_eq_zero_of_isViolated Q lam (hD.2 hv))
  exact List.map_congr_left fun g _ => toStendhal_mk k lam Q _

/-- The kernel of the map onto the tensor product algebra is the ideal of the local relations and of
the violated diagrams. -/
theorem toTensorProduct_eq_zero_iff {x : Block k lam ν} : toTensorProduct Q lam ν x = 0 ↔
    x ∈ TwoSidedIdeal.span (localRelations Q lam ν ∪ violatedDiagrams k lam ν) := by
  have hle : TwoSidedIdeal.span (localRelations Q lam ν ∪ violatedDiagrams k lam ν) ≤
      TwoSidedIdeal.ker (toTensorProduct Q lam ν) := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro x (hx | ⟨s, t, w, h, hv, rfl⟩)
    · exact (TwoSidedIdeal.mem_ker _).2 ((congrArg (TensorProductAlgebra.mk Q lam)
        ((toStendhal_eq_zero_iff Q).2 (TwoSidedIdeal.subset_span hx))).trans (map_zero _))
    · exact (TwoSidedIdeal.mem_ker _).2 (toTensorProduct_of_isViolated Q h hv)
  refine ⟨fun hx => ?_, fun hx => (TwoSidedIdeal.mem_ker _).1 (hle hx)⟩
  let J := TwoSidedIdeal.span (localRelations Q lam ν ∪ violatedDiagrams k lam ν)
  have hJ {y : Block k lam ν} : RingCon.mkₐ k J.ringCon y = 0 ↔ y ∈ J := by
    rw [← map_zero (RingCon.mkₐ k J.ringCon)]
    exact (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff _ _ _).trans (by rw [sub_zero]))
  let φ : LocalBlock Q lam ν →ₐ[k] J.ringCon.Quotient :=
    RingCon.liftₐ _ (RingCon.mkₐ k J.ringCon) fun x y h => by
      have h := hJ.2 (TwoSidedIdeal.span_mono Set.subset_union_left
        ((TwoSidedIdeal.rel_iff (localIdeal Q lam ν) x y).1 h))
      rwa [map_sub, sub_eq_zero] at h
  let ψ : TensorProductAlgebra Q lam ν →ₐ[k] J.ringCon.Quotient :=
    RingQuot.liftAlgHom k ⟨φ.comp (LocalBlock.ofStendhal Q lam ν), by
      rintro _ _ ⟨s, hs, rfl, rfl⟩
      rw [map_zero]
      refine (congrArg φ (LocalBlock.ofStendhal_mk Q lam ν _)).trans (hJ.2 ?_)
      exact TwoSidedIdeal.subset_span (Or.inr ⟨s, s, [], .nil s, Or.inl hs, ofDiagram_nil k s⟩)⟩
  obtain ⟨p, rfl⟩ := mk_surjective k lam x
  have h : ψ (toTensorProduct Q lam ν (mk k lam p)) = RingCon.mkₐ k J.ringCon (mk k lam p) := by
    refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans ?_
    exact congrArg φ ((congrArg _ (toStendhal_mk k lam Q p)).trans
      (LocalBlock.ofStendhal_mk Q lam ν p))
  exact hJ.1 (h.symm.trans ((congrArg ψ hx).trans (map_zero ψ)))

theorem toStendhal_surjective : Function.Surjective (toStendhal k lam (ν := ν) Q) := fun y => by
  obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q lam y
  exact ⟨mk k lam p, toStendhal_mk k lam Q p⟩

theorem toTensorProduct_surjective : Function.Surjective (toTensorProduct Q lam ν) :=
  (TensorProductAlgebra.mk_surjective Q lam).comp (toStendhal_surjective Q)

/-! ### Quotients -/

section Quotient

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- An isomorphism of algebras maps the ideal of a set onto the ideal of its image. -/
theorem mem_span_image_iff (e : A ≃ₐ[k] B) {S : Set A} {x : A} :
    e x ∈ TwoSidedIdeal.span (e '' S) ↔ x ∈ TwoSidedIdeal.span S := by
  have h1 : TwoSidedIdeal.span S ≤ (TwoSidedIdeal.span (e '' S)).comap e :=
    TwoSidedIdeal.span_le.2 fun y hy =>
      (TwoSidedIdeal.mem_comap _).2 (TwoSidedIdeal.subset_span ⟨y, hy, rfl⟩)
  have h2 : TwoSidedIdeal.span (e '' S) ≤ (TwoSidedIdeal.span S).comap e.symm := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (TwoSidedIdeal.mem_comap _).2
      ((e.symm_apply_apply y).symm ▸ TwoSidedIdeal.subset_span hy)
  refine ⟨fun h => ?_, fun h => (TwoSidedIdeal.mem_comap _).1 (h1 h)⟩
  have h := (TwoSidedIdeal.mem_comap _).1 (h2 h)
  rwa [e.symm_apply_apply] at h

/-- An algebra modulo the kernel of a homomorphism onto `B` is `B`. -/
def quotientEquiv (f : A →ₐ[k] B) (hf : Function.Surjective f) (J : TwoSidedIdeal A)
    (hJ : ∀ x, f x = 0 ↔ x ∈ J) : J.ringCon.Quotient ≃ₐ[k] B :=
  have h (x y : A) : J.ringCon x y ↔ f x = f y := by
    rw [TwoSidedIdeal.rel_iff, ← hJ, map_sub, sub_eq_zero]
  AlgEquiv.ofBijective (RingCon.liftₐ J.ringCon f fun x y => (h x y).1)
    ⟨fun x y => by
      obtain ⟨x, rfl⟩ := J.ringCon.mk'_surjective x
      obtain ⟨y, rfl⟩ := J.ringCon.mk'_surjective y
      exact fun hxy => (RingCon.eq _).2 ((h x y).2 hxy), fun y => by
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨J.ringCon.mk' x, rfl⟩⟩

variable (e : A ≃ₐ[k] Block k lam ν) {S V : Set A}

/-- Let `A` be an algebra that is isomorphic to the algebra spanned by the Stendhal diagrams.  Its
**quotient by the local relations** is the algebra of Stendhal diagrams modulo local relations. -/
def quotientEquivStendhal (hS : e '' S = localRelations Q lam ν) :
    (TwoSidedIdeal.span S).ringCon.Quotient ≃ₐ[k] StendhalAlgebra Q lam ν :=
  quotientEquiv ((toStendhal k lam Q).comp (e : A →ₐ[k] Block k lam ν))
    (Function.Surjective.comp (g := toStendhal k lam Q) (f := e) (toStendhal_surjective Q)
      e.surjective) _
    fun _ => (toStendhal_eq_zero_iff Q).trans (by
      rw [← mem_span_image_iff e, hS]
      rfl)

/-- Let `A` be an algebra that is isomorphic to the algebra spanned by the Stendhal diagrams.  Its
**quotient by the local relations and the violated diagrams** is the tensor product algebra. -/
def quotientEquivTensorProduct (hS : e '' S = localRelations Q lam ν)
    (hV : e '' V = violatedDiagrams k lam ν) :
    (TwoSidedIdeal.span (S ∪ V)).ringCon.Quotient ≃ₐ[k] TensorProductAlgebra Q lam ν :=
  quotientEquiv ((toTensorProduct Q lam ν).comp (e : A →ₐ[k] Block k lam ν))
    (Function.Surjective.comp (g := toTensorProduct Q lam ν) (f := e) (toTensorProduct_surjective Q)
      e.surjective) _
    fun _ => (toTensorProduct_eq_zero_iff Q).trans (by
      rw [← mem_span_image_iff e, Set.image_union, hS, hV]
      rfl)

end Quotient

/-! ### Degrees -/

variable (c : I → I → ℤ) (d : I → ℤ)

open Classical in
/-- The degree of a piece. -/
def degree (p : Piece lam ν) : ℤ :=
  if h : p.IsValid then genDegree c d lam (p.gen h) else 0

/-- The degree of a generator is the degree of its piece. -/
theorem sum_degree_genPieces (g : Gen lam ν) :
    ((genPieces lam g).map (degree c d)).sum = genDegree c d lam g := by
  have h {p : Piece lam ν} (h : p.IsValid) :
      ([p].map (degree c d)).sum = genDegree c d lam (p.gen h) := by
    rw [List.map_singleton, List.sum_singleton, degree, dif_pos h]
  rcases g with s | x | ⟨x, hx⟩ | x | x
  · rfl
  · exact h (p := Sum.inl x) trivial
  · exact h (p := Sum.inr (Sum.inl x)) (StendhalTriple.neighbours_of_adjacent hx)
  · exact h (p := Sum.inr (Sum.inr (Sum.inl x.1))) x.2
  · exact h (p := Sum.inr (Sum.inr (Sum.inr x.1))) x.2

/-- The degree of a product of generators is the degree of its pieces. -/
theorem sum_degree_flatMap (D : List (Gen lam ν)) :
    ((D.flatMap (genPieces lam)).map (degree c d)).sum = (D.map (genDegree c d lam)).sum := by
  induction D with
  | nil => rfl
  | cons g D ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, sum_degree_genPieces,
      List.map_cons, List.sum_cons]

/-- Products of generators are diagrams or zero. -/
theorem prod_eq_zero_or (g : Gen lam ν) (D : List (Gen lam ν)) :
    ((g :: D).map fun g => mk k lam (FreeAlgebra.ι k g)).prod = 0 ∨
      ∃ (s t : StendhalTriple lam ν) (w : List (Piece lam ν)) (h : IsStack w s t),
        (g :: D).flatMap (genPieces lam) = w ∧
          ((g :: D).map fun g => mk k lam (FreeAlgebra.ι k g)).prod = ofDiagram k (.mk w h) := by
  induction D generalizing g with
  | nil =>
    refine Or.inr ⟨_, _, _, isStack_genPieces g, ?_, ?_⟩
    · rw [List.flatMap_singleton]
    · rw [List.map_singleton, List.prod_singleton, mk_ι_gen]
  | cons g' D ih =>
    rw [List.map_cons, List.prod_cons, mk_ι_gen]
    obtain h | ⟨s, t, w, h, hw, e⟩ := ih g'
    · exact Or.inl (by rw [h, mul_zero])
    · rw [e]
      by_cases ht : t = genBottom g
      · subst ht
        exact Or.inr ⟨s, _, _, (isStack_genPieces g).append h, by rw [← hw]; rfl,
          ofDiagram_mul k _ h⟩
      · exact Or.inl (ofDiagram_mul_of_ne k _ _ ht)

/-- The combinations of the diagrams of degree `n` and of the products of generators of degree `n`
are the same. -/
theorem span_prod_eq {B : Type*} [Semiring B] [Algebra k B] (f : Block k lam ν →ₐ[k] B) (n : ℤ) :
    Submodule.span k {y | ∃ D : List (Gen lam ν), (D.map (genDegree c d lam)).sum = n ∧
        y = (D.map fun g => f (mk k lam (FreeAlgebra.ι k g))).prod} =
      Submodule.span k {y | ∃ (s t : StendhalTriple lam ν) (w : List (Piece lam ν))
        (h : IsStack w s t), (w.map (degree c d)).sum = n ∧ f (ofDiagram k (.mk w h)) = y} := by
  have hf (D : List (Gen lam ν)) : (D.map fun g => f (mk k lam (FreeAlgebra.ι k g))).prod =
      f (D.map fun g => mk k lam (FreeAlgebra.ι k g)).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rw [hf]
    cases D with
    | nil =>
      rw [List.map_nil, List.prod_nil, ← sum_idem k lam, map_sum]
      refine Submodule.sum_mem _ fun s _ => Submodule.subset_span ?_
      exact ⟨s, s, [], .nil s, hD, congrArg f (ofDiagram_nil k s)⟩
    | cons g D =>
      obtain h | ⟨s, t, w, h, hw, e⟩ := prod_eq_zero_or (k := k) g D
      · rw [h, map_zero]
        exact Submodule.zero_mem _
      · refine Submodule.subset_span ⟨s, t, w, h, ?_, congrArg f e.symm⟩
        rw [← hw, sum_degree_flatMap, hD]
  · rintro _ ⟨s, t, w, h, hn, rfl⟩
    obtain ⟨D, hD, -, e⟩ := exists_ofDiagram_eq (k := k) h
    refine Submodule.subset_span ⟨D, ?_, ?_⟩
    · rw [← sum_degree_flatMap, hD, hn]
    · rw [hf, e]

variable (lam ν) in
/-- The elements of degree `n` of the algebra of Stendhal diagrams modulo local relations are the
combinations of diagrams of degree `n`. -/
theorem stendhal_grading_eq (n : ℤ) : StendhalAlgebra.grading c d Q lam ν n =
    Submodule.span k {y | ∃ (s t : StendhalTriple lam ν) (w : List (Piece lam ν))
      (h : IsStack w s t), (w.map (degree c d)).sum = n ∧
        toStendhal k lam Q (ofDiagram k (.mk w h)) = y} := by
  simp only [← span_prod_eq c d, toStendhal_mk]
  rfl

variable (lam ν) in
/-- The elements of degree `n` of the tensor product algebra are the combinations of diagrams of
degree `n`. -/
theorem tensorProduct_grading_eq (n : ℤ) : TensorProductAlgebra.grading c d Q lam ν n =
    Submodule.span k {y | ∃ (s t : StendhalTriple lam ν) (w : List (Piece lam ν))
      (h : IsStack w s t), (w.map (degree c d)).sum = n ∧
        toTensorProduct Q lam ν (ofDiagram k (.mk w h)) = y} := by
  rw [TensorProductAlgebra.grading, stendhal_grading_eq, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨s, t, w, h, hn, rfl⟩, rfl⟩
    exact ⟨s, t, w, h, hn, rfl⟩
  · rintro ⟨s, t, w, h, hn, rfl⟩
    exact ⟨_, ⟨s, t, w, h, hn, rfl⟩, rfl⟩

end KLR.StendhalDiagramAlgebra
