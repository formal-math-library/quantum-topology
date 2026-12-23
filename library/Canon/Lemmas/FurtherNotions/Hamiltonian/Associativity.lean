/-
Associativity of composition through the reduced zero locus.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Associativity
import Canon.Lemmas.FurtherNotions.Hamiltonian.Stages

/-!
# Associativity of composition

Composition through the reduced zero locus is associative up to isomorphism when the middle groups
have normalised integrals: both ways of composing three Hamiltonian algebras are quotients of the
functions on the triple product that all middle groups fix.  One way of composing is the other with
the order of the factors reversed.

## Main definitions

* `FurtherNotions.Hamiltonian.reverse`: the two families of groups of an algebra exchanged.

## Main results

* `FurtherNotions.Hamiltonian.isReducedComposite_reverse`: reversing the order of the factors.
* `FurtherNotions.Hamiltonian.isReducedComposite_assoc`: associativity.
-/

noncomputable section

open TensorProduct RightComodule HamiltonianAlgebra

namespace FurtherNotions.Hamiltonian

variable {ι κ ν τ : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {d : τ → ComplexAlgebraicGroup}

/-- A Hamiltonian algebra of two families of groups with the families exchanged. -/
abbrev reverse (X : HamiltonianAlgebra (Sum.elim a b)) : HamiltonianAlgebra (Sum.elim b a) where
  carrier := X.carrier
  poisson := X.poisson
  action
    | .inl k => X.action (.inr k)
    | .inr i => X.action (.inl i)
  act_comm
    | .inl k, .inl l, h => X.act_comm (.inr k) (.inr l) (by simpa using h)
    | .inl k, .inr i, _ => X.act_comm (.inr k) (.inl i) (by simp)
    | .inr i, .inl k, _ => X.act_comm (.inl i) (.inr k) (by simp)
    | .inr i, .inr j, h => X.act_comm (.inl i) (.inl j) (by simpa using h)
  act_comoment
    | .inl k, .inl l, h => X.act_comoment (.inr k) (.inr l) (by simpa using h)
    | .inl k, .inr i, _ => X.act_comoment (.inr k) (.inl i) (by simp)
    | .inr i, .inl k, _ => X.act_comoment (.inl i) (.inr k) (by simp)
    | .inr i, .inr j, h => X.act_comoment (.inl i) (.inl j) (by simpa using h)

/-- Exchanging the families of groups keeps subquotients. -/
theorem IsSubquotient.reverse {W Z : HamiltonianAlgebra (Sum.elim a b)} {I : Ideal W.carrier}
    {S M : Subalgebra ℂ W.carrier} {π : M →ₐ[ℂ] Z.carrier} (h : IsSubquotient W Z I S π) :
    IsSubquotient (Hamiltonian.reverse W) (Hamiltonian.reverse Z) I S π where
  exists_mem := h.exists_mem
  eq_zero_iff := h.eq_zero_iff
  bracket := h.bracket
  act
    | .inl k => h.act (.inr k)
    | .inr i => h.act (.inl i)
  comoment
    | .inl k => h.comoment (.inr k)
    | .inr i => h.comoment (.inl i)

/-- Algebras are isomorphic if they are so with the families of groups exchanged. -/
theorem isomorphic_of_reverse {X X' : HamiltonianAlgebra (Sum.elim a b)}
    (h : (reverse X).Isomorphic (reverse X')) : X.Isomorphic X' := by
  obtain ⟨e, he, hact, hmom⟩ := isomorphic_iff.1 h
  exact isomorphic_iff.2 ⟨e, he, fun | .inl i => hact (.inr i) | .inr k => hact (.inl k),
    fun | .inl i => hmom (.inr i) | .inr k => hmom (.inl k)⟩

/-- Subquotients come back along isomorphisms. -/
theorem IsSubquotient.exists_comap {σ : Type} {G : σ → ComplexAlgebraicGroup}
    {W W' Z : HamiltonianAlgebra G} {I : Ideal W.carrier} {S M : Subalgebra ℂ W.carrier}
    {π : M →ₐ[ℂ] Z.carrier} (h : IsSubquotient W Z I S π) (e : W'.carrier ≃ₐ[ℂ] W.carrier)
    (he : ∀ u v, e (W'.poisson.bracket u v) = W.poisson.bracket (e u) (e v))
    (hact : ∀ s g u, e ((W'.action s).act g u) = (W.action s).act g (e u))
    (hmom : ∀ s ξ, e ((W'.action s).comoment ξ) = (W.action s).comoment ξ)
    {I' : Ideal W'.carrier} {S' M' : Subalgebra ℂ W'.carrier} (hI : ∀ z, e z ∈ I ↔ z ∈ I')
    (hS : ∀ z, e z ∈ S ↔ z ∈ S') (hM : ∀ z, e z ∈ M ↔ z ∈ M') :
    ∃ π' : M' →ₐ[ℂ] Z.carrier, IsSubquotient W' Z I' S' π' := by
  let φ : M' →ₐ[ℂ] M := (e.toAlgHom.comp M'.val).codRestrict M fun z ↦ (hM _).2 z.2
  have key : ∀ (r : M) z, e z = r.1 → ∃ r' : M', r'.1 = z ∧ π (φ r') = π r := fun r z hz ↦
    ⟨⟨z, (hM z).1 (hz ▸ r.2)⟩, rfl, congrArg π (Subtype.ext hz)⟩
  refine ⟨π.comp φ, fun x ↦ ?_, fun z ↦ (h.eq_zero_iff (φ z)).trans (hI z), fun z w hz hw ↦ ?_,
    fun s g z ↦ ?_, fun s ξ ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h.exists_mem x
    obtain ⟨r, hr, hr'⟩ := key z (e.symm z) (e.apply_symm_apply _)
    exact ⟨r, (hS _).1 (by rwa [hr, e.apply_symm_apply]), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := h.bracket (φ z) (φ w) ((hS _).2 hz) ((hS _).2 hw)
    exact hr' ▸ key r _ ((he _ _).trans hr.symm)
  · obtain ⟨r, hr, hr'⟩ := h.act s g (φ z)
    exact hr' ▸ key r _ ((hact _ _ _).trans hr.symm)
  · obtain ⟨r, hr, hr'⟩ := h.comoment s ξ
    exact hr' ▸ key r _ ((hmom _ _).trans hr.symm)

/-- Exchanging the factors of a product commutes with factorwise maps. -/
theorem comm_map {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] A) (g : B →ₐ[ℂ] B) (z : A ⊗[ℂ] B) :
    Algebra.TensorProduct.comm ℂ A B (Algebra.TensorProduct.map f g z) =
      Algebra.TensorProduct.map g f (Algebra.TensorProduct.comm ℂ A B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- The composite of the algebras in the opposite order, with their families of groups exchanged,
is the composite with its families exchanged. -/
theorem isReducedComposite_reverse {X : HamiltonianAlgebra (Sum.elim a b)}
    {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}
    (h : IsReducedComposite X Y Z) : IsReducedComposite (reverse Y) (reverse X) (reverse Z) := by
  obtain ⟨π, hπ⟩ := isReducedComposite_iff.1 h
  let e := Algebra.TensorProduct.comm ℂ Y.carrier X.carrier
  have hJe : (momentIdeal (reverse Y) (reverse X)).map e.toRingEquiv.toRingHom =
      momentIdeal X Y := by
    rw [momentIdeal, momentIdeal, Ideal.map_span, ← Set.range_comp]
    exact congrArg (Ideal.span ∘ Set.range) (funext fun p ↦
      (map_add e _ _).trans (add_comm _ _))
  have hJ : ∀ z, e z ∈ momentIdeal X Y ↔ z ∈ momentIdeal (reverse Y) (reverse X) := fun z ↦
    hJe ▸ Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)
  have hI : ∀ z, e z ∈ (momentIdeal X Y).radical ↔
      z ∈ (momentIdeal (reverse Y) (reverse X)).radical := fun z ↦
    exists_congr fun n ↦ by rw [← map_pow]; exact hJ _
  have hM : ∀ {I I'} (_ : ∀ z, e z ∈ I ↔ z ∈ I') z, e z ∈ invariantsModulo X Y I ↔
      z ∈ invariantsModulo (reverse Y) (reverse X) I' := fun hI z ↦
    forall₂_congr fun k g ↦ by
      rw [← hI, map_sub]
      exact iff_of_eq (congrArg (· - e z ∈ _) (comm_map _ _ z).symm)
  refine isReducedComposite_iff.2 (hπ.reverse.exists_comap (W' := outer (reverse Y) (reverse X)) e
    (PoissonAlgebra.comm_tensorProduct_bracket _ _) ?_ ?_ hI (hM hJ) (hM hI))
  · rintro (m | i) g u
    · exact (congrArg e (DFunLike.congr_fun (outer_act_inl m g) u)).trans
        ((comm_map _ _ u).trans (DFunLike.congr_fun (outer_act_inr m g) (e u)).symm)
    · exact (congrArg e (DFunLike.congr_fun (outer_act_inr i g) u)).trans
        ((comm_map _ _ u).trans (DFunLike.congr_fun (outer_act_inl i g) (e u)).symm)
  · rintro (m | i) ξ <;> rfl

section Triple

variable (A B C : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C]
  [Algebra ℂ C]

/-- The order of three factors reversed. -/
def reverseTriple : (A ⊗[ℂ] B) ⊗[ℂ] C ≃ₐ[ℂ] (C ⊗[ℂ] B) ⊗[ℂ] A :=
  (TensorProduct.rotate A B C).trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm ℂ B C) AlgEquiv.refl)

variable {A B C}

/-- Reversing a pure tensor. -/
@[simp]
theorem reverseTriple_tmul (x : A) (y : B) (z : C) :
    reverseTriple A B C ((x ⊗ₜ y) ⊗ₜ z) = (z ⊗ₜ y) ⊗ₜ x := by
  simp [reverseTriple]

/-- Reversing commutes with factorwise maps. -/
theorem reverseTriple_map (f : A →ₐ[ℂ] A) (g : B →ₐ[ℂ] B) (h : C →ₐ[ℂ] C)
    (u : (A ⊗[ℂ] B) ⊗[ℂ] C) :
    reverseTriple A B C (Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) h u) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map h g) f (reverseTriple A B C u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u z =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
    | tmul x y => simp

/-- Reversing respects the brackets. -/
theorem reverseTriple_bracket (P : PoissonAlgebra ℂ A) (Q : PoissonAlgebra ℂ B)
    (R : PoissonAlgebra ℂ C) (u v : (A ⊗[ℂ] B) ⊗[ℂ] C) :
    reverseTriple A B C (((P.tensorProduct Q).tensorProduct R).bracket u v) =
      ((R.tensorProduct Q).tensorProduct P).bracket (reverseTriple A B C u)
        (reverseTriple A B C v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | tmul u z =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [add_tmul, map_add, LinearMap.add_apply, hu, hu']
    | tmul x y =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | tmul v z' =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v v' hv hv' => simp only [add_tmul, map_add, hv, hv']
        | tmul x' y' =>
          simp only [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, add_tmul, map_add, reverseTriple_tmul]
          abel

end Triple

variable {X : HamiltonianAlgebra (Sum.elim a b)} {Y : HamiltonianAlgebra (Sum.elim b c)}
  {W : HamiltonianAlgebra (Sum.elim c d)}

/-- Reversing matches the functions that the middle groups fix. -/
theorem reverseTriple_mem_tripleFixed_iff (z : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) :
    reverseTriple X.carrier Y.carrier W.carrier z ∈
      tripleFixed (reverse W) (reverse Y) (reverse X) ↔ z ∈ tripleFixed X Y W := by
  have h₁ : ∀ k g z, diagonalAct (outer (reverse W) (reverse Y)) (reverse X) k g
      (reverseTriple X.carrier Y.carrier W.carrier z) = reverseTriple _ _ _
        (Algebra.TensorProduct.map (diagonalAct X Y k g) (AlgHom.id ℂ W.carrier) z) :=
    fun k g z ↦ by
      rw [diagonalAct, outer_act_inr]
      exact (reverseTriple_map _ _ _ z).symm
  have h₂ : ∀ l g z, Algebra.TensorProduct.map (diagonalAct (reverse W) (reverse Y) l g)
      (AlgHom.id ℂ X.carrier) (reverseTriple X.carrier Y.carrier W.carrier z) =
        reverseTriple _ _ _ (diagonalAct (outer X Y) W l g z) :=
    fun l g z ↦ by
      rw [diagonalAct.eq_1 (outer X Y), outer_act_inr]
      exact (reverseTriple_map _ _ _ z).symm
  rw [mem_tripleFixed, mem_tripleFixed, and_comm]
  refine and_congr (forall₂_congr fun k g ↦ ?_) (forall₂_congr fun l g ↦ ?_)
  · rw [h₁]
    exact (reverseTriple _ _ _).injective.eq_iff
  · rw [h₂]
    exact (reverseTriple _ _ _).injective.eq_iff

/-- An isomorphism that exchanges ideals matches the radicals of their sums. -/
theorem apply_mem_radical_sup_iff {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) {I J : Ideal A} {I' J' : Ideal B} (hI : I.map e.toAlgHom = J')
    (hJ : J.map e.toAlgHom = I') (z : A) : e z ∈ (I' ⊔ J').radical ↔ z ∈ (I ⊔ J).radical := by
  refine exists_congr fun n ↦ ?_
  rw [← map_pow, sup_comm, ← hI, ← hJ, ← Ideal.map_sup]
  exact Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)

/-- Reversing matches the functions that vanish on the zero loci of the moment maps. -/
theorem reverseTriple_mem_tripleIdeal_iff (z : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) :
    reverseTriple X.carrier Y.carrier W.carrier z ∈
      tripleIdeal (reverse W) (reverse Y) (reverse X) ↔ z ∈ tripleIdeal X Y W := by
  refine apply_mem_radical_sup_iff (reverseTriple X.carrier Y.carrier W.carrier) ?_ ?_ z
  · rw [momentIdeal, Ideal.map_span, ← Set.range_comp, Ideal.map_span, ← Set.range_comp]
    refine congrArg (Ideal.span ∘ Set.range) (funext fun p ↦ ?_)
    refine (congrArg _ (add_tmul _ _ _)).trans ((map_add (reverseTriple _ _ _) _ _).trans ?_)
    rw [reverseTriple_tmul, reverseTriple_tmul, add_comm]
    rfl
  · rw [momentIdeal, Ideal.map_span, ← Set.range_comp, momentIdeal, Ideal.map_span,
      ← Set.range_comp]
    refine congrArg (Ideal.span ∘ Set.range) (funext fun p ↦ ?_)
    refine (map_add (reverseTriple _ _ _) _ _).trans ((add_comm _ _).trans ?_)
    refine Eq.trans ?_ (add_tmul _ _ _).symm
    exact congrArg₂ (· + ·) (reverseTriple_tmul _ _ _) (reverseTriple_tmul _ _ _)

/-- Reversing respects the actions of the groups of the first factor. -/
theorem reverseTriple_act_inl (i : ι) (g : (a i).Point)
    (u : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) :
    reverseTriple X.carrier Y.carrier W.carrier
      (((outer (outer X Y) W).action (.inl i)).act g u) =
        ((outer (outer (reverse W) (reverse Y)) (reverse X)).action (.inr i)).act g
          (reverseTriple X.carrier Y.carrier W.carrier u) := by
  rw [outer_act_inl, outer_act_inl, outer_act_inr, reverseTriple_map, Algebra.TensorProduct.map_id]
  rfl

/-- Reversing respects the actions of the groups of the last factor. -/
theorem reverseTriple_act_inr (m : τ) (g : (d m).Point)
    (u : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) :
    reverseTriple X.carrier Y.carrier W.carrier
      (((outer (outer X Y) W).action (.inr m)).act g u) =
        ((outer (outer (reverse W) (reverse Y)) (reverse X)).action (.inl m)).act g
          (reverseTriple X.carrier Y.carrier W.carrier u) := by
  rw [outer_act_inr, outer_act_inl, outer_act_inl, ← reverseTriple_map,
    Algebra.TensorProduct.map_id]
  rfl

/-- Composition through the reduced zero locus is associative up to isomorphism when the middle
groups have normalised integrals. -/
theorem isReducedComposite_assoc [∀ k, Algebra.Smooth ℂ (b k).functions]
    [∀ l, Algebra.Smooth ℂ (c l).functions] [Finite κ] [Finite ν]
    {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ} (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {η : ∀ l, (c l).functions →ₗ[ℂ] ℂ} (hη : ∀ l, IsNormalizedIntegral (η l))
    {U : HamiltonianAlgebra (Sum.elim a c)} {V : HamiltonianAlgebra (Sum.elim b d)}
    {P Q : HamiltonianAlgebra (Sum.elim a d)} (hU : IsReducedComposite X Y U)
    (hP : IsReducedComposite U W P) (hV : IsReducedComposite Y W V)
    (hQ : IsReducedComposite X V Q) : P.Isomorphic Q := by
  obtain ⟨σ, hσ⟩ := exists_isSubquotient_triple hμ hη hU hP
  obtain ⟨τ, hτ⟩ := exists_isSubquotient_triple hη hμ (isReducedComposite_reverse hV)
    (isReducedComposite_reverse hQ)
  refine isomorphic_of_reverse (hσ.reverse.isomorphic hτ
    (reverseTriple X.carrier Y.carrier W.carrier)
    (reverseTriple_bracket X.poisson Y.poisson W.poisson) ?_ ?_ ?_ ?_ ?_)
  · rintro (m | i) g u
    exacts [reverseTriple_act_inr m g u, reverseTriple_act_inl i g u]
  · rintro (m | i) ξ <;> exact reverseTriple_tmul _ _ _
  exacts [reverseTriple_mem_tripleIdeal_iff, reverseTriple_mem_tripleFixed_iff,
    reverseTriple_mem_tripleFixed_iff]

end FurtherNotions.Hamiltonian
