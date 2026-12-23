/-
The isomorphisms of local homology of excision, homeomorphisms and charts agree.
-/
import Canon.Lemmas.Links2.LocalHomology.Iso
import Canon.Lemmas.Links2.Proofs.LocalHomology.Maps

/-!
# Isomorphisms of local homology: all singular chains and normalized singular chains

`LocalHomologyTransport` has the isomorphisms of local homology that excision, homeomorphisms and
charts give, on the homology of all singular chains.  `Published2.LocalHomology` has them on the
official relative homology.  The comparison `lhIso` of the two homology groups carries each of the
first isomorphisms to the official one.

## Main results

* `Published2.Links.LocalHomology.forget_map_pairMap`: the two maps of pairs of a map agree.
* `Published2.Links.LocalHomology.lhIso_homeoEquiv`: the isomorphisms of a homeomorphism agree.
* `Published2.Links.LocalHomology.lhIso_openEquiv`: the excision isomorphisms agree.
* `Published2.Links.LocalHomology.lhIso_univEquiv`: the isomorphisms between the absolute homology
  and the homology relative to the empty subspace agree.
* `Published2.Links.LocalHomology.lhIso_chartEquiv`: the isomorphisms of a chart agree.
-/

universe u

open CategoryTheory TopCat LocalHomologyPairs

namespace Published2.Links.LocalHomology

variable (R : Type u) [CommRing R] {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- **The maps of pairs agree**: the map of pairs `(M, M ∖ K) → (N, N ∖ L)` of a continuous map `f`
with `f ⁻¹' L ⊆ K`, as a map of arrows, is the official one. -/
theorem forget_map_pairMap (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) :
    (MorphismProperty.Arrow.forget TopCat.isEmbedding ⊤ ⊤).map
        (LocalHomologyTransport.pairMap f h) =
      Published2.LocalHomology.pairMap (X := of M) (Y := of N) (A := Kᶜ) (B := Lᶜ) (ofHom f)
        fun _ hx hfx => hx (h hfx) :=
  rfl

/-- **The isomorphisms of a homeomorphism agree**: for a homeomorphism `h` that carries `K` onto
`L`, the isomorphism `homeoEquiv` of local homology is the official one. -/
theorem lhIso_homeoEquiv (h : M ≃ₜ N) {K : Set M} {L : Set N} (hKL : h '' K = L) (k : ℕ)
    (a : LH R M K k) :
    (lhIso R L k).hom (LocalHomologyTransport.homeoEquiv R h hKL k a) =
      (Published2.LocalHomology.homeomorphIso R (M := of M) (N := of N) h hKL k).hom
        ((lhIso R K k).hom a) :=
  lhIso_lhMap R (h : C(M, N)) _ k a

/-- **The excision isomorphisms agree**: for an open set `U` that contains the closure of `K`, the
isomorphism `openEquiv` from the local homology of `U` to that of `M` is the official one. -/
theorem lhIso_openEquiv {U : Set M} (hU : IsOpen U) {K : Set M} (hK : closure K ⊆ U) (k : ℕ)
    (a : LH R U (Subtype.val ⁻¹' K) k) :
    (lhIso R K k).hom (LocalHomologyTransport.openEquiv R hU hK k a) =
      (Published2.LocalHomology.excisionIso R (M := of M) (hU.interior_eq.symm ▸ hK) k).hom
        ((lhIso R (Subtype.val ⁻¹' K : Set U) k).hom a) :=
  lhIso_lhMap R (LocalHomologyTransport.valMap U) _ k a

/-- The excision isomorphisms agree for a closed subset `K` of an open set `U`. -/
theorem lhIso_openEquivOfClosed {U : Set M} (hU : IsOpen U) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) (k : ℕ) (a : LH R U (Subtype.val ⁻¹' K) k) :
    (lhIso R K k).hom (LocalHomologyTransport.openEquivOfClosed R hU hK hKU k a) =
      (Published2.LocalHomology.excisionIso R (M := of M)
        ((hK.closure_eq.trans_subset hKU).trans_eq hU.interior_eq.symm) k).hom
        ((lhIso R (Subtype.val ⁻¹' K : Set U) k).hom a) :=
  lhIso_openEquiv R hU _ k a

/-- The excision isomorphisms agree for a compact subset `K` of an open set `U` of a Hausdorff
space. -/
theorem lhIso_openEquivOfCompact [T2Space M] {U : Set M} (hU : IsOpen U) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) (a : LH R U (Subtype.val ⁻¹' K) k) :
    (lhIso R K k).hom (LocalHomologyTransport.openEquivOfCompact R hU hK hKU k a) =
      (Published2.LocalHomology.excisionIso R (M := of M)
        ((hK.isClosed.closure_eq.trans_subset hKU).trans_eq hU.interior_eq.symm) k).hom
        ((lhIso R (Subtype.val ⁻¹' K : Set U) k).hom a) :=
  lhIso_openEquiv R hU _ k a

variable (M) in
/-- The isomorphism of the absolute homology with the homology relative to the empty subspace, and
the quotient by the chains of a subspace `A` that is the complement of `M`. -/
theorem homologyMap_π_comp_relativeSingularHomologyIso_inv {A : Set M} (h : Set.univᶜ = A) (k : ℕ) :
    HomologicalComplex.homologyMap
        (Limits.cokernel.π ((singularChainFunctor R).map (pair (of M) Set.univᶜ).hom)) k ≫
        (relativeSingularHomologyIso R (pair (of M) Set.univᶜ).hom k).inv ≫
          (relativeSingularHomologyFunctor R k).map (TopCat.pairRestrict (of M) h.subset) =
      HomologicalComplex.homologyMap
        (Limits.cokernel.π ((singularChainFunctor R).map (pair (of M) A).hom)) k ≫
        (relativeSingularHomologyIso R (pair (of M) A).hom k).inv := by
  subst h
  exact congrArg (_ ≫ _ ≫ ·) ((relativeSingularHomologyFunctor R k).map_id _) |>.trans (by simp)

/-- **The isomorphisms with the absolute homology agree**: the isomorphism `univEquiv` of
`H_k(M, M ∖ M; R)` with `H_k(M; R)`, followed by the official isomorphism with `H_k(M, ∅; R)`, is
the map of the identity of `M`. -/
theorem lhIso_univEquiv (k : ℕ) (a : LH R M Set.univ k) :
    (Published2.LocalHomology.absoluteIso R (of M) k).hom
        (LocalHomologyTransport.univEquiv R M k a) =
      (relativeSingularHomologyFunctor R k).map
        (TopCat.pairRestrict (of M) Set.compl_univ.subset) ((lhIso R Set.univ k).hom a) := by
  obtain ⟨z, rfl⟩ := (LocalHomologyTransport.univEquiv R M k).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom
    (homologyMap_π_comp_relativeSingularHomologyIso_inv R M Set.compl_univ k) z).symm

/-- **The isomorphisms of a chart agree**: for a chart `e` that carries `A` onto `B`, the
isomorphism `chartEquiv` of local homology is the official one. -/
theorem lhIso_chartEquiv {e : OpenPartialHomeomorph M N} {A : Set M} {B : Set N}
    (hA : closure A ⊆ e.source) (h : e '' A = B) (hB : closure B ⊆ e.target) (k : ℕ)
    (a : LH R M A k) :
    (lhIso R B k).hom (LocalHomologyTransport.chartEquiv R hA h hB k a) =
      (Published2.LocalHomology.chartIso R (M := of M) (F := of N) e h hA hB k).hom
        ((lhIso R A k).hom a) := by
  obtain ⟨c, rfl⟩ := (LocalHomologyTransport.openEquiv R e.open_source hA k).surjective a
  rw [lhIso_openEquiv, LocalHomologyTransport.chartEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact (lhIso_lhMap R (LocalHomologyTransport.chartMap e) _ k c).trans (ConcreteCategory.congr_hom
    (Published2.LocalHomology.excisionIso_hom_comp_chartIso_hom R (M := of M) (F := of N) e h hA hB
      k) ((lhIso R (Subtype.val ⁻¹' A : Set e.source) k).hom c)).symm

/-- The isomorphisms of a chart `e` agree at every point `x` of its source: `pointEquiv` is the
official isomorphism of the local homology at `x` with the local homology at `e x`. -/
theorem lhIso_pointEquiv [T2Space M] [T2Space N] {e : OpenPartialHomeomorph M N} {x : M}
    (hx : x ∈ e.source) (k : ℕ) (a : LH R M {x} k) :
    (lhIso R {e x} k).hom (LocalHomologyTransport.pointEquiv R hx k a) =
      (Published2.LocalHomology.chartIso R (M := of M) (F := of N) e Set.image_singleton
        (LocalHomologyTransport.closure_singleton_subset_source hx)
        (LocalHomologyTransport.closure_singleton_subset_target hx) k).hom
        ((lhIso R {x} k).hom a) :=
  lhIso_chartEquiv R _ _ _ k a

end Published2.Links.LocalHomology
