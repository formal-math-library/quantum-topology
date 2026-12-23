/-
Topological Hopf subalgebras are the subalgebras that are topological Hopf algebras.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.FiniteBasis
import Canon.Lemmas.Hadic.TensorInjective
import Canon.Lemmas.Hadic.Transport

/-!
# Topological Hopf subalgebras as topological Hopf algebras

Let `A` be a topologically free topological Hopf algebra over `k⟦X⟧`.  A subalgebra `B` of `A` is a
topological Hopf subalgebra exactly when it is topologically free and carries the structure of a
topological Hopf algebra for which the inclusion of `B` in `A` is a map of Hopf algebras.

## Main results

* `Hadic.isTopologicalHopfSubalgebra_iff`
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The completed tensor product of two injective maps of algebras with topological bases is
injective. -/
theorem completedTensorMap_injective_of_isTopologicalBasis {A' B' : Type*} [Ring A']
    [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B'] {ι κ ι' κ' : Type*} {e : ι → A} {d : κ → B}
    {e' : ι' → A'} {d' : κ' → B'} (he : IsTopologicalBasis k e) (hd : IsTopologicalBasis k d)
    (he' : IsTopologicalBasis k e') (hd' : IsTopologicalBasis k d') {f : A →ₐ[k⟦X⟧] A'}
    {g : B →ₐ[k⟦X⟧] B'} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (completedTensorMap k f g) := by
  have e : (completedTensorMap k f g).toLinearMap =
      completionLinearMap k (TensorProduct.map f.toLinearMap g.toLinearMap) :=
    completedTensor_linearMap_ext k fun a b =>
      (completedTensorMap_tmul k f g a b).trans
        (completionLinearMap_map_tmul k f.toLinearMap g.toLinearMap a b).symm
  have h := completionLinearMap_map_injective_of_isTopologicalBasis k he he' hd hd' f.toLinearMap
    g.toLinearMap hf hg
  rwa [← e] at h

/-- The associativity map of the completed tensor product is natural, on `(a ⊗̂ b) ⊗̂ c`. -/
theorem completedTensorAssoc_completedTensorMap_tmul (f : B →ₐ[k⟦X⟧] A) (a b c : B) :
    completedTensorAssoc k A
        (completedTensorMap k (completedTensorMap k f f) f (tmul k (tmul k a b) c)) =
      completedTensorMap k f (completedTensorMap k f f)
        (completedTensorAssoc k B (tmul k (tmul k a b) c)) :=
  (completedTensorAssoc_tmul k A (f a) (f b) (f c)).trans
    (congrArg (completedTensorMap k f (completedTensorMap k f f))
      (completedTensorAssoc_tmul k B a b c)).symm

/-- The associativity map of the completed tensor product is natural. -/
theorem completedTensorAssoc_comp_completedTensorMap (f : B →ₐ[k⟦X⟧] A) :
    (completedTensorAssoc k A).comp (completedTensorMap k (completedTensorMap k f f) f) =
      (completedTensorMap k f (completedTensorMap k f f)).comp (completedTensorAssoc k B) := by
  refine completedTensor_algHom_ext k (A := completedTensor k B B) (B := B)
    (D := completedTensor k A (completedTensor k A A)) (fun x => ?_) fun c => ?_
  · have e : ((completedTensorAssoc k A).comp
        (completedTensorMap k (completedTensorMap k f f) f)).comp
          (inl k (completedTensor k B B) B) =
        ((completedTensorMap k f (completedTensorMap k f f)).comp
          (completedTensorAssoc k B)).comp (inl k (completedTensor k B B) B) := by
      refine completedTensor_algHom_ext k (A := B) (B := B)
        (D := completedTensor k A (completedTensor k A A)) (fun a => ?_) fun b => ?_
      · exact completedTensorAssoc_completedTensorMap_tmul f a 1 1
      · exact completedTensorAssoc_completedTensorMap_tmul f 1 b 1
    exact AlgHom.congr_fun e x
  · exact (congrArg (fun z : completedTensor k B B => completedTensorAssoc k A
        (completedTensorMap k (completedTensorMap k f f) f (tmul k z c)))
          (tmul_one_one k (A := B) (B := B)).symm).trans
      ((completedTensorAssoc_completedTensorMap_tmul f 1 1 c).trans
        (congrArg (fun z : completedTensor k B B => completedTensorMap k f
          (completedTensorMap k f f) (completedTensorAssoc k B (tmul k z c)))
            (tmul_one_one k (A := B) (B := B))))

/-- The bialgebra axioms pass to a topologically free subalgebra to which the coproduct
restricts. -/
theorem IsBialgebra.of_injective (hA : IsTopologicallyFree k A) (hB : IsTopologicallyFree k B)
    {i : B →ₐ[k⟦X⟧] A} (hi : Function.Injective i) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B}
    (hΔ : (completedTensorMap k i i).comp Δ' = Δ.comp i) (h : IsBialgebra k Δ ε) :
    IsBialgebra k Δ' (ε.comp i) := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  have hk := isTopologicalBasis_of_linearEquiv k (LinearEquiv.refl k⟦X⟧ k⟦X⟧)
  have hid : i.comp (AlgHom.id k⟦X⟧ B) = (AlgHom.id k⟦X⟧ A).comp i :=
    (AlgHom.comp_id i).trans (AlgHom.id_comp i).symm
  have hε : (AlgHom.id k⟦X⟧ k⟦X⟧).comp (ε.comp i) = ε.comp i := AlgHom.id_comp _
  have hx : ∀ x, completedTensorMap k i i (Δ' x) = Δ (i x) := fun x => AlgHom.congr_fun hΔ x
  refine ⟨AlgHom.ext fun x => ?_, fun x => ?_, fun x => ?_⟩
  · refine completedTensorMap_injective_of_isTopologicalBasis ht (ht.tmul ht) hs (hs.tmul hs) hi
      (completedTensorMap_injective_of_isTopologicalBasis ht ht hs hs hi hi) ?_
    exact (AlgHom.congr_fun (completedTensorAssoc_comp_completedTensorMap i) _).symm.trans <|
      (congrArg (completedTensorAssoc k A)
        (completedTensorMap_completedTensorMap_eq k hΔ hid (Δ' x))).trans <|
      (congrArg (fun z => completedTensorAssoc k A
        (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) z)) (hx x)).trans <|
      (h.coassoc.apply k (i x)).trans <|
      (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ) (hx x)).symm.trans
        (completedTensorMap_completedTensorMap_eq k hid hΔ (Δ' x)).symm
  · refine completedTensorMap_injective_of_isTopologicalBasis hk ht hk hs
      (f := AlgHom.id k⟦X⟧ k⟦X⟧) Function.injective_id hi ?_
    exact (completedTensorMap_completedTensorMap_eq k hε hid (Δ' x)).trans <|
      (congrArg (completedTensorMap k ε (AlgHom.id k⟦X⟧ A)) (hx x)).trans <|
      (h.counit_comul (i x)).trans
        (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ k⟦X⟧) i (1 : k⟦X⟧) x).symm
  · refine completedTensorMap_injective_of_isTopologicalBasis ht hk hs hk
      (g := AlgHom.id k⟦X⟧ k⟦X⟧) hi Function.injective_id ?_
    exact (completedTensorMap_completedTensorMap_eq k hid hε (Δ' x)).trans <|
      (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε) (hx x)).trans <|
      (h.comul_counit (i x)).trans
        (completedTensorMap_tmul k i (AlgHom.id k⟦X⟧ k⟦X⟧) x (1 : k⟦X⟧)).symm

/-- **Topological Hopf subalgebras**: a subalgebra `B` of a topologically free topological Hopf
algebra `A` is a topological Hopf subalgebra exactly when it is topologically free and is a
topological Hopf algebra whose counit, coproduct and antipode are those of `A` on the elements of
`B`. -/
theorem isTopologicalHopfSubalgebra_iff [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (hA : IsTopologicallyFree k A) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
    {S : A →ₗ[k⟦X⟧] A} (h : IsAntipode k Δ ε S) (B : Subalgebra k⟦X⟧ A) :
    IsTopologicalHopfSubalgebra k Δ S B ↔
      IsTopologicallyFree k B ∧ ∃ (_ : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B)
        (Δ' : B →ₐ[k⟦X⟧] completedTensor k B B) (S' : B →ₗ[k⟦X⟧] B),
          IsAntipode k Δ' (ε.comp B.val) S' ∧
            (∀ x, completedTensorMap k B.val B.val (Δ' x) = Δ x) ∧ ∀ x, (S' x : A) = S x := by
  constructor
  · intro hS
    have hB : IsTopologicallyFree k B := hS.isTopologicallyFree
    obtain ⟨s, hs⟩ := id hA
    obtain ⟨t, ht⟩ := id hB
    have := ht.isAdicComplete
    have hj : Function.Injective (completedTensorMap k B.val B.val) :=
      completedTensorMap_injective_of_isTopologicalBasis ht ht hs hs Subtype.val_injective
        Subtype.val_injective
    let e := AlgEquiv.ofInjective _ hj
    let Δ' : B →ₐ[k⟦X⟧] completedTensor k B B :=
      (e.symm : _ →ₐ[k⟦X⟧] _).comp ((Δ.comp B.val).codRestrict _ fun x => hS.comul_mem x x.2)
    have hΔ' : ∀ x, completedTensorMap k B.val B.val (Δ' x) = Δ x := fun x =>
      congrArg Subtype.val (e.apply_symm_apply ⟨Δ x, hS.comul_mem x x.2⟩)
    let S' : B →ₗ[k⟦X⟧] B := (S ∘ₗ B.val.toLinearMap).codRestrict (Subalgebra.toSubmodule B)
      fun x => hS.antipode_mem x x.2
    refine ⟨hB, this, Δ', S', ⟨h.isBialgebra.of_injective hA hB Subtype.val_injective
      (AlgHom.ext hΔ'), fun x => ⟨?_, ?_⟩, ?_, ?_⟩, hΔ', fun x => rfl⟩
    · refine Subtype.val_injective ((mulMap_completedTensorMap B.val (f := S') (f' := S)
        (g := LinearMap.id) (g' := LinearMap.id) (fun _ => rfl) (fun _ => rfl)
        (Δ' x)).symm.trans ?_)
      rw [hΔ']
      exact (h.mul_comul x).1
    · refine Subtype.val_injective ((mulMap_completedTensorMap B.val (f := LinearMap.id)
        (f' := LinearMap.id) (g := S') (g' := S) (fun _ => rfl) (fun _ => rfl)
        (Δ' x)).symm.trans ?_)
      rw [hΔ']
      exact (h.mul_comul x).2
    · exact fun x y hxy => Subtype.ext (h.bijective.1 (congrArg Subtype.val hxy))
    · intro x
      obtain ⟨y, hy, hyx⟩ := hS.exists_antipode_eq x x.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  · rintro ⟨hB, _, Δ', S', hS', hΔ', hSS'⟩
    refine ⟨hB, fun x hx => ⟨Δ' ⟨x, hx⟩, hΔ' ⟨x, hx⟩⟩, fun x hx => hSS' ⟨x, hx⟩ ▸ (S' ⟨x, hx⟩).2,
      fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hS'.bijective.2 ⟨x, hx⟩
    exact ⟨y, y.2, (hSS' y).symm.trans (congrArg Subtype.val hy)⟩

end Hadic
