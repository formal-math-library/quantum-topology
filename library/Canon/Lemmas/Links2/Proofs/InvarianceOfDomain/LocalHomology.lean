/-
The isomorphisms of local homology at a point that are used for the invariance of domain.
-/
import Canon.Lemmas.Links2.Proofs.LocalHomology.Maps
import Canon.Models.InvarianceOfDomain.Dimension
import Canon.Published2.LocalHomology

/-!
# Isomorphisms of local homology at a point

The proof of the invariance of dimension uses two isomorphisms of local homology groups: excision
to an open set `U` at a point `x` of it, and the isomorphism of a homeomorphism between open sets
`U` and `V` at corresponding points.  They are the official `LocalHomology.excisionIso` and
`LocalHomology.chartIso` for the subset `{x}`.

## Main results

* `Published2.Links.InvarianceOfDomain.lhIso_pointOpenEquiv`: the excision isomorphisms agree.
* `Published2.Links.InvarianceOfDomain.lhIso_localHomeoEquiv`: the isomorphisms of a homeomorphism
  between open sets agree.
-/

open CategoryTheory TopCat LocalHomologyPairs LocalHomologyTransport InvarianceOfDomain

namespace Published2.Links.InvarianceOfDomain

/-- The trace on `U` of a point of `U` is that point. -/
theorem preimage_val_singleton_subset {M : Type*} {U : Set M} (x : U) :
    Subtype.val ⁻¹' {(x : M)} ⊆ {x} :=
  fun _ h => Subtype.ext h

variable {M N : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]

/-- The closure of a point of an open set lies in its interior. -/
theorem closure_singleton_subset {U : Set M} (hU : IsOpen U) (x : U) :
    closure {(x : M)} ⊆ interior U := by
  simp [hU.interior_eq]

/-- Excision at a point is induced by the inclusion of the open set. -/
theorem pointOpenEquiv_apply {U : Set M} (hU : IsOpen U) (x : U) (k : ℕ) (a : LH ℤ U {x} k) :
    pointOpenEquiv hU x k a = lhMap ℤ (valMap U) (preimage_val_singleton_subset x) k a :=
  lhMap_lhMap ℤ _ _ _ (fun _ => rfl) _ _ _ k a

/-- **Excision at a point agrees**: for a point `x` of an open subset `U` of a T₁ space `M`, the
isomorphism `H_k(U, U ∖ x; ℤ) ≃ H_k(M, M ∖ x; ℤ)` of the proofs is the official excision isomorphism
`LocalHomology.excisionIso` for the subset `{x}` of `M`.  The trace of this subset on `U` is the
subset `{x}` of `U`, and the restriction between these equal subsets is the identity. -/
theorem lhIso_pointOpenEquiv {U : Set M} (hU : IsOpen U) (x : U) (k : ℕ) (a : LH ℤ U {x} k) :
    (LocalHomology.lhIso ℤ {(x : M)} k).hom (pointOpenEquiv hU x k a) =
      (Published2.LocalHomology.excisionIso ℤ (M := of M) (closure_singleton_subset hU x) k).hom
        (localHomologyRestrict ℤ (of U) (preimage_val_singleton_subset x) k
          ((LocalHomology.lhIso ℤ {x} k).hom a)) := by
  rw [pointOpenEquiv_apply, LocalHomology.lhIso_lhMap]
  have h : LocalHomology.complPairMap (valMap U) (preimage_val_singleton_subset x) =
      pairRestrict (of U) (Set.compl_subset_compl.2 (preimage_val_singleton_subset x)) ≫
        Published2.LocalHomology.pairMap (Y := of M) (A := (Subtype.val ⁻¹' {(x : M)} : Set U)ᶜ)
          (B := ({(x : M)}ᶜ : Set M)) (ofHom (valMap U)) fun _ hx => hx := rfl
  rw [h, Functor.map_comp]
  rfl

/-- A homeomorphism from a nonempty open subset of `M` onto an open subset of `N` is the restriction
of a partial homeomorphism from `M` to `N` to its source. -/
theorem exists_openPartialHomeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {U : Set M} {V : Set N} (hU : IsOpen U) (hV : IsOpen V) (h : U ≃ₜ V) (x : U) :
    ∃ e : OpenPartialHomeomorph M N, e.source = U ∧ ∀ y : U, e y = h y := by
  have : Nonempty U := ⟨x⟩
  have : Nonempty V := ⟨h x⟩
  let i := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  refine ⟨(i.symm.trans h.toOpenPartialHomeomorph).trans
    (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val), by simp [i], fun y => ?_⟩
  exact congrArg (fun z => (h z : N)) (i.left_inv (x := y) trivial)

/-- The isomorphism of local homology of a homeomorphism commutes with restriction. -/
theorem map_comp_localHomologyRestrict {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {K K' : Set X} {L L' : Set Y} (hKL : (h : C(X, Y)) ⁻¹' L ⊆ K) (hK : K' ⊆ K)
    (hL : L' ⊆ L) (hKL' : h '' K' = L') (n : ℤ) :
    (relativeSingularHomologyFunctor ℤ n).map (LocalHomology.complPairMap (h : C(X, Y)) hKL) ≫
        localHomologyRestrict ℤ (of Y) hL n =
      localHomologyRestrict ℤ (of X) hK n ≫
        (Published2.LocalHomology.homeomorphIso ℤ (M := of X) (N := of Y) h hKL' n).hom := by
  have hm : Set.MapsTo (isoOfHomeo (X := of X) (Y := of Y) h).hom K'ᶜ L'ᶜ := fun x hx hex => hx (by
    obtain ⟨y, hy, hxy⟩ := hKL'.symm.subset hex
    rwa [← h.injective hxy])
  have e : (Published2.LocalHomology.homeomorphIso ℤ (M := of X) (N := of Y) h hKL' n).hom =
      (relativeSingularHomologyFunctor ℤ n).map (Published2.LocalHomology.pairMap _ hm) := rfl
  rw [e, localHomologyRestrict, localHomologyRestrict, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- **The isomorphisms of a homeomorphism between open sets agree**: let `h` be a homeomorphism from
an open subset `U` of a T₁ space `M` onto an open subset `V` of a T₁ space `N`, and `x` a point of
`U`.  The isomorphism `H_k(M, M ∖ x; ℤ) ≃ H_k(N, N ∖ h(x); ℤ)` of the proofs is the official
`LocalHomology.chartIso`, for the subset `{x}`, of the partial homeomorphism `e` from `M` to `N`
that `h` is; there is such an `e` for every `h`, by `exists_openPartialHomeomorph`. -/
theorem lhIso_localHomeoEquiv {U : Set M} {V : Set N} (hU : IsOpen U) (hV : IsOpen V) (h : U ≃ₜ V)
    (x : U) (e : OpenPartialHomeomorph M N) (hs : e.source = U) (he : ∀ y : U, e y = h y) (k : ℕ)
    (a : LH ℤ M {(x : M)} k) :
    (LocalHomology.lhIso ℤ {(h x : N)} k).hom (localHomeoEquiv hU hV h x k a) =
      (Published2.LocalHomology.chartIso ℤ (M := of M) (F := of N) (A := {(x : M)})
        (B := {(h x : N)}) e (by simp [he]) (by simp [hs]) (by
          rw [closure_singleton, Set.singleton_subset_iff, ← he]
          exact e.map_source (hs ▸ x.2)) k).hom ((LocalHomology.lhIso ℤ {(x : M)} k).hom a) := by
  subst hs
  obtain rfl : V = e.target := by
    rw [← e.image_source_eq_target]
    ext y
    constructor
    · exact fun hy => ⟨h.symm ⟨y, hy⟩, (h.symm ⟨y, hy⟩).2, by rw [he, h.apply_symm_apply]⟩
    · rintro ⟨z, hz, rfl⟩
      rw [he ⟨z, hz⟩]
      exact (h _).2
  obtain rfl : h = e.toHomeomorphSourceTarget := Homeomorph.ext fun y => Subtype.ext (he y).symm
  obtain ⟨b, rfl⟩ := (pointOpenEquiv hU x k).surjective a
  rw [localHomeoEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, lhIso_pointOpenEquiv, homeoEquiv_apply, LocalHomology.lhIso_lhMap,
    lhIso_pointOpenEquiv, Published2.LocalHomology.chartIso, Iso.trans_hom, Iso.trans_hom,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.symm_hom, Iso.hom_inv_id_apply]
  exact congrArg (Published2.LocalHomology.excisionIso ℤ _ _).hom
    (ConcreteCategory.congr_hom (map_comp_localHomologyRestrict _ _ _ _ _ _) _)

end Published2.Links.InvarianceOfDomain
