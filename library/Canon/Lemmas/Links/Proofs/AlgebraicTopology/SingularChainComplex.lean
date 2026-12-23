import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Absolute singular chains as relative singular chains

`Canon.singularChainComplex X` is the complex of integral singular chains of a space `X`.
`TopPair.singularChainComplex ℤ (X, A)` is the complex of integral singular chains of a pair of
spaces. The second is the quotient of the first by the chains of `A`, and the quotient map is an
isomorphism exactly when `A` is empty.

## Main results

* `Published.Links.SingularChainComplex.shortExact`: the chains of a pair are the chains of the
  space modulo those of the subspace.
* `Published.Links.SingularChainComplex.isIso_toRelative_iff`: the quotient map identifies the
  two complexes for the pairs `(X, ∅)` and for no others.
* `Published.Links.SingularChainComplex.iso`: the isomorphism for `(X, ∅)`, which is natural in
  the space by `Published.Links.SingularChainComplex.iso_naturality`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace Published.Links.SingularChainComplex

/-- The chain map between the complexes `Canon.singularChainComplex` that a continuous map
induces. -/
def chainMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Canon.singularChainComplex X ⟶ Canon.singularChainComplex Y :=
  (TopCat.singularChainComplex ℤ).map f

/-- The chain map of a continuous map composes singular simplices with that map. -/
theorem chainMap_toChain {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (σ : Canon.SingularSimplex X n) :
    (chainMap f).f n σ.toChain = Canon.SingularSimplex.toChain (f.hom.comp σ) := by
  change (ConcreteCategory.hom ((SSet.chainComplexMap (TopCat.toSSet.map f)
    (ModuleCat.of ℤ ℤ)).f n)) σ.toChain = _
  rw [Canon.SingularSimplex.toChain, Canon.SingularSimplex.chainHom,
    ← ConcreteCategory.comp_apply]
  erw [SSet.ι_chainComplexMap_f]
  rfl

/-- The map sending a chain of `X` to its class modulo the chains of `A`. -/
def toRelative (P : TopPair.{0}) :
    Canon.singularChainComplex P.fst ⟶ TopPair.singularChainComplex ℤ P :=
  cokernel.π _

/-- Chains of the subspace vanish in the relative complex. -/
theorem chainMap_toRelative (P : TopPair.{0}) : chainMap P.map ≫ toRelative P = 0 :=
  cokernel.condition _

/-- The relative chains `TopPair.singularChainComplex ℤ (X, A)` are the chains
`Canon.singularChainComplex X` modulo the chains `Canon.singularChainComplex A`: the sequence
`0 → S(A) → S(X) → S(X, A) → 0` is exact. -/
theorem shortExact (P : TopPair.{0}) :
    (ShortComplex.mk (chainMap P.map) (toRelative P) (chainMap_toRelative P)).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := by
    have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
    exact inferInstanceAs (Mono ((TopCat.singularChainComplex ℤ).map P.map))
  epi_g := coequalizer.π_epi

/-- The quotient map from `Canon.singularChainComplex X` to `TopPair.singularChainComplex ℤ (X, A)`
is an isomorphism of chain complexes exactly when `A` is empty. -/
theorem isIso_toRelative_iff (P : TopPair.{0}) : IsIso (toRelative P) ↔ IsEmpty P.snd := by
  constructor
  · intro h
    have h0 : chainMap P.map = 0 := by
      rw [← cancel_mono (toRelative P), chainMap_toRelative, zero_comp]
    refine ⟨fun a => one_ne_zero (α := ℤ) ?_⟩
    let σ : Canon.SingularSimplex P.snd 0 := ContinuousMap.const _ a
    have h1 := chainMap_toChain P.map σ
    rw [h0] at h1
    have h2 := Canon.evalChain_toChain (fun _ => (1 : ℤ)) (P.map.hom.comp σ)
    rw [← h1] at h2
    exact h2.symm.trans (map_zero _)
  · intro h
    have h0 : (TopCat.singularChainComplex ℤ).map P.map = 0 := by
      ext n : 1
      refine SSet.chainComplex_hom_ext fun x => ?_
      exact (h.false ((P.snd.toSSetObjEquiv _ x) (stdSimplex.vertex 0))).elim
    exact cokernel.π_of_zero h0

/-- The chain map between the complexes `TopPair.singularChainComplex ℤ` that a map of pairs
induces. -/
def relativeChainMap {P Q : TopPair.{0}} (φ : P ⟶ Q) :
    TopPair.singularChainComplex ℤ P ⟶ TopPair.singularChainComplex ℤ Q :=
  cokernel.map _ _ (chainMap (TopPair.Hom.snd φ)) (chainMap (TopPair.Hom.fst φ)) <| by
    rw [chainMap, chainMap, ← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]

/-- Passing to classes of chains is natural in the pair. -/
theorem toRelative_naturality {P Q : TopPair.{0}} (φ : P ⟶ Q) :
    toRelative P ≫ relativeChainMap φ = chainMap (TopPair.Hom.fst φ) ≫ toRelative Q :=
  cokernel.π_desc _ _ _

/-- The two complexes agree for the pair `(X, ∅)`: sending a chain of `X` to its class is an
isomorphism from `Canon.singularChainComplex X` to `TopPair.singularChainComplex ℤ (X, ∅)`. -/
def iso (X : TopCat.{0}) :
    Canon.singularChainComplex X ≅ TopPair.singularChainComplex ℤ (TopPair.incl.obj X) :=
  @asIso _ _ _ _ (toRelative (TopPair.incl.obj X))
    ((isIso_toRelative_iff (TopPair.incl.obj X)).2 (inferInstanceAs (IsEmpty PEmpty)))

/-- The isomorphism between the two complexes is natural in the space. -/
theorem iso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    chainMap f ≫ (iso Y).hom = (iso X).hom ≫ relativeChainMap (TopPair.incl.map f) :=
  (toRelative_naturality (TopPair.incl.map f)).symm

end Published.Links.SingularChainComplex
