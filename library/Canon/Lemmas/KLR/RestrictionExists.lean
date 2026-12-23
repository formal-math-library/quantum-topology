import Canon.Lemmas.KLR.K0.Comul
import Canon.Lemmas.KLR.RestrictionComul
import Canon.Lemmas.KLR.RestrictionDecomposition
import Canon.Lemmas.KLR.RestrictionOuter
import Canon.Lemmas.KLR.RestrictionRegular
import Canon.Lemmas.KLR.RestrictionShift
import Canon.Lemmas.KLR.Split
import Canon.Lemmas.GradedModule.OuterDecomposition
import Canon.Lemmas.GradedModule.RestrictProjective
import Canon.Lemmas.KTheory.OuterClass
import Canon.KLR.ParabolicInduction
import Canon.Lemmas.KLR.ParabolicGrading
import Canon.Lemmas.KLR.Spanning

/-!
# The map of Grothendieck groups induced by restriction exists

For the ring `R(ν)` of a symmetric form with `i · i > 0` and a symmetric matrix `Q` with nonzero
entries off the diagonal, as for a graph, the restriction of a finitely generated graded projective
`R(ν' + ν'')`-module to `R(ν') ⊗ R(ν'')` is a finite direct sum of outer tensor products of
finitely generated graded projective modules, and the sum of the classes of the factors depends
only on the module. Hence restriction induces a map
`K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` (Khovanov–Lauda I, Proposition 2.19 and §3.1).

## Main results

* `KLRAlgebra.isFGProjective_parabolicRes_obj`: restriction preserves finitely generated graded
  projective modules.
* `KLRAlgebra.exists_isRestrictionDecomposition_graph`: the restriction of a finitely generated
  graded projective module decomposes.
* `KLRAlgebra.sum_tmul_of_eq_of_isRestrictionDecomposition`: the sum of the classes of the
  factors is the same for two decompositions of isomorphic modules.
* `KLRAlgebra.K0.exists_isRestriction_graph`: the map induced by restriction exists.
* `KLRAlgebra.K0.exists_isComul_of_symm`, `KLRAlgebra.K0.exists_isComul_graph`: the
  comultiplication `[Res]` on `K₀(R)` exists.
-/

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct LaurentPolynomial

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace KLRAlgebra

open GradedModuleCatB KTheory

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Restriction from `R(ν' + ν'')` to `R(ν') ⊗ R(ν'')` takes finitely generated graded
projective modules to finitely generated graded projective modules, for a symmetric matrix `Q`
with nonzero entries off the diagonal and dots of positive degree. -/
theorem isFGProjective_parabolicRes_obj_of_symm (hpos : ∀ i, 0 < c i i)
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
    (ν' ν'' : Multiset I) {X : GradedModuleCatB (grading c Q (ν' + ν''))}
    (hX : isFGProjective _ X) :
    isFGProjective (Submodule.tensorGrading (grading c Q ν') (grading c Q ν''))
      ((parabolicRes c Q ν' ν'').obj X) :=
  isFGProjective_restrict_obj _ _ (isFGProjective_parabolicRes_regular_of_symm c Q hpos hQ ν' ν'')
    hX

/-- Restriction from `R(ν' + ν'')` to `R(ν') ⊗ R(ν'')` takes finitely generated graded
projective modules to finitely generated graded projective modules, for a graph. -/
theorem isFGProjective_parabolicRes_obj (G : SimpleGraph I) (ν' ν'' : Multiset I)
    {X : GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) (ν' + ν''))}
    (hX : isFGProjective _ X) :
    isFGProjective (Submodule.tensorGrading (grading (graphForm G) (graphDatum (k := k) G) ν')
        (grading (graphForm G) (graphDatum (k := k) G) ν''))
      ((parabolicRes (graphForm G) (graphDatum (k := k) G) ν' ν'').obj X) :=
  isFGProjective_parabolicRes_obj_of_symm _ _ (graphForm_self_pos G) (graphDatum_ne_zero_and_symm G)
    ν' ν'' hX

/-- The restriction of a finitely generated graded projective module over the ring of a symmetric
matrix `Q` with nonzero entries off the diagonal and dots of positive degree is a finite direct sum
of outer tensor products of finitely generated graded projective modules. -/
theorem exists_isRestrictionDecomposition_of_symm (hc : ∀ i j, c i j = c j i)
    (hpos : ∀ i, 0 < c i i)
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
    (ν' ν'' : Multiset I) (X : GradedModuleCatB (grading c Q (ν' + ν'')))
    (hX : isFGProjective _ X) :
    ∃ (n : ℕ) (M : Fin n → GradedModuleCatB (grading c Q ν'))
      (N : Fin n → GradedModuleCatB (grading c Q ν'')),
      (∀ a, isFGProjective _ (M a)) ∧ (∀ a, isFGProjective _ (N a)) ∧
      IsRestrictionDecomposition c Q X M N := by
  obtain ⟨m', hb', hf'⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν') fun i _ => hpos i
  obtain ⟨m'', hb'', hf''⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν'') fun i _ => hpos i
  obtain ⟨n, M, N, hM, hN, -, -, ⟨e⟩⟩ := exists_iso_biproduct_outer
    (isSplit c Q hc hpos ν') (isSplit c Q hc hpos ν'') ⟨m', hb'⟩ hf' ⟨m'', hb''⟩ hf''
    _ (isFGProjective_parabolicRes_obj_of_symm c Q hpos hQ ν' ν'' hX)
  exact ⟨n, M, N, hM, hN, (isRestrictionDecomposition_iff_nonempty_iso c Q X M N).2 ⟨e⟩⟩

/-- The restriction of a finitely generated graded projective module over the ring of a graph
is a finite direct sum of outer tensor products of finitely generated graded projective
modules. -/
theorem exists_isRestrictionDecomposition_graph (G : SimpleGraph I) (ν' ν'' : Multiset I)
    (X : GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) (ν' + ν'')))
    (hX : isFGProjective _ X) :
    ∃ (n : ℕ) (M : Fin n → GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) ν'))
      (N : Fin n → GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) ν'')),
      (∀ a, isFGProjective _ (M a)) ∧ (∀ a, isFGProjective _ (N a)) ∧
      IsRestrictionDecomposition (graphForm G) (graphDatum G) X M N :=
  exists_isRestrictionDecomposition_of_symm _ _ (instFactGraphFormSymm G).out (graphForm_self_pos G)
    (graphDatum_ne_zero_and_symm G) ν' ν'' X hX

/-- The sum of the classes of the factors of a restriction decomposition is the same for two
decompositions of isomorphic modules. -/
theorem sum_tmul_of_eq_of_isRestrictionDecomposition (hc : ∀ i j, c i j = c j i)
    (hpos : ∀ i, 0 < c i i) {ν' ν'' : Multiset I}
    {X Y : GradedModuleCatB (grading c Q (ν' + ν''))} (e : X ≅ Y) {n n' : ℕ}
    {M : Fin n → GradedModuleCatB (grading c Q ν')}
    {N : Fin n → GradedModuleCatB (grading c Q ν'')}
    {M' : Fin n' → GradedModuleCatB (grading c Q ν')}
    {N' : Fin n' → GradedModuleCatB (grading c Q ν'')}
    (hM : ∀ a, isFGProjective (grading c Q ν') (M a))
    (hN : ∀ a, isFGProjective (grading c Q ν'') (N a))
    (hM' : ∀ a, isFGProjective (grading c Q ν') (M' a))
    (hN' : ∀ a, isFGProjective (grading c Q ν'') (N' a))
    (h : IsRestrictionDecomposition c Q X M N) (h' : IsRestrictionDecomposition c Q Y M' N') :
    ∑ a, (GradedK0.of (M a) (hM a) : K₀ c Q ν') ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (N a) (hN a) : K₀ c Q ν'') =
      ∑ a, (GradedK0.of (M' a) (hM' a) : K₀ c Q ν') ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (N' a) (hN' a) : K₀ c Q ν'') := by
  obtain ⟨m', hb', hf'⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν') fun i _ => hpos i
  obtain ⟨m'', hb'', hf''⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν'') fun i _ => hpos i
  obtain ⟨e₁⟩ := (isRestrictionDecomposition_iff_nonempty_iso c Q X M N).1 h
  obtain ⟨e₂⟩ := (isRestrictionDecomposition_iff_nonempty_iso c Q Y M' N').1 h'
  exact sum_tmul_of_eq_of_iso_biproduct_outer (isSplit c Q hc hpos ν') (isSplit c Q hc hpos ν'')
    ⟨m', hb'⟩ hf' ⟨m'', hb''⟩ hf'' M N M' N' hM hN hM' hN'
    (e₁.symm ≪≫ (parabolicRes c Q ν' ν'').mapIso e ≪≫ e₂)

/-- The map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` induced by restriction exists, for a
symmetric matrix `Q` with nonzero entries off the diagonal and dots of positive degree
(Khovanov–Lauda I, §3.1). -/
theorem K0.exists_isRestriction_of_symm (hc : ∀ i j, c i j = c j i) (hpos : ∀ i, 0 < c i i)
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
    (ν' ν'' : Multiset I) : ∃ res, IsRestriction c Q ν' ν'' res :=
  K0.exists_isRestriction_of c Q ν' ν''
    (exists_isRestrictionDecomposition_of_symm c Q hc hpos hQ ν' ν'')
    (fun _ _ ⟨e⟩ _ _ _ hM hN _ _ _ hM' hN' h h' =>
      sum_tmul_of_eq_of_isRestrictionDecomposition _ _ hc hpos e hM hN hM' hN' h h')
    (fun _ _ _ _ _ _ _ _ h h' => h.prod h') (fun _ a _ _ _ h => h.shift a)

/-- The comultiplication `[Res]` on the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` exists for a
symmetric form with `i · i > 0` and a symmetric matrix `Q` with nonzero entries off the diagonal
(Khovanov–Lauda I, §3.1). -/
theorem K0.exists_isComul_of_symm [DecidableEq I] (hc : ∀ i j, c i j = c j i)
    (hpos : ∀ i, 0 < c i i)
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d)) :
    ∃ Δ, K0.IsComul c Q Δ :=
  K0.exists_isComul c Q fun ν' ν'' => K0.exists_isRestriction_of_symm c Q hc hpos hQ ν' ν''

/-- The map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` induced by restriction exists, for the
rings of a graph (Khovanov–Lauda I, §3.1). -/
theorem K0.exists_isRestriction_graph (G : SimpleGraph I) (k : Type v) [Field k]
    (ν' ν'' : Multiset I) :
    ∃ res, IsRestriction (graphForm G) (graphDatum (k := k) G) ν' ν'' res :=
  K0.exists_isRestriction_of_symm _ _ (instFactGraphFormSymm G).out (graphForm_self_pos G)
    (graphDatum_ne_zero_and_symm G) ν' ν''

/-- The comultiplication `[Res]` on the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the rings
of a graph exists (Khovanov–Lauda I, §3.1). -/
theorem K0.exists_isComul_graph [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k] :
    ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ :=
  K0.exists_isComul _ _ fun ν' ν'' => K0.exists_isRestriction_graph G k ν' ν''

end KLRAlgebra
