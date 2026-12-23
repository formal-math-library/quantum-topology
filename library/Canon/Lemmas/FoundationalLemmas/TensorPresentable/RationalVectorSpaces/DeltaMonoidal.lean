import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Monoidal
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Rational vector spaces with `n` compatible tensor products

Vector spaces over `ℚ`, with the tensor product over `ℚ` as each of `n` tensor products, form a
`Δⁿ`-monoidal infinity-category.  Its fibre over `I` is the nerve of the category of families of
vector spaces indexed by the cells of `I`, so it has equivalences that are not identities.

## Main results

* `RatVect.isDeltaMonoidal_of_isPullback_proj`: the `n` tensor products.
* `RatVect.nonempty_fibre_iso_nerve`: the fibres.
* `RatVect.exists_isInvertibleEdge_not_homotopic_id`: equivalences that are not identities.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite Limits

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

variable {n : ℕ} {C : SSet.{1}} {t : C ⟶ nerve Fam} {p : C ⟶ NDelta.{1} n}

/-- **Vector spaces over `ℚ` with the tensor product over `ℚ` as each of `n` tensor products** form
a `Δⁿ`-monoidal infinity-category. -/
theorem isDeltaMonoidal_of_isPullback_proj (sq : IsPullback t p proj (NDelta.cut.{1} n)) :
    IsDeltaMonoidal n p :=
  isDeltaMonoidal_of_isPullback_cut sq isSymmetricMonoidal_proj

/-- The fibre over `I` is the nerve of the category of families of vector spaces indexed by the
cells of `I`. -/
theorem nonempty_fibre_iso_nerve (sq : IsPullback t p proj (NDelta.cut.{1} n))
    (I : Fin n → SimplexCategory) :
    Nonempty (nerve (Fin (DeltaN.numCells I) → Vect) ≅ (fibre p (NDelta.pt I) : SSet.{1})) := by
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback_cut sq I
  exact ⟨fibreIso _ ≪≫ e.symm⟩

/-- An isomorphism of simplicial sets reflects the loops homotopic to the identity. -/
theorem nonempty_compStruct_id_of_map {X Y : SSet.{u}} (i : X ≅ Y) {x : X _⦋0⦌} {f : Edge x x}
    (h : Edge.CompStruct (f.map i.hom) (Edge.id _) (Edge.id _)) :
    Nonempty (Edge.CompStruct f (Edge.id x) (Edge.id x)) := by
  have hi : ∀ {m} (v : X _⦋m⦌), i.inv.app _ (i.hom.app _ v) = v :=
    fun v => Iso.hom_inv_id_app_apply i _ v
  have hid : ((Edge.id (i.hom.app _ x)).map i.inv).edge = (Edge.id x).edge :=
    (σ_naturality_apply i.inv 0 (i.hom.app _ x)).trans (congrArg (X.σ 0) (hi x))
  exact ⟨(h.map i.inv).ofEq (hi _) hid hid⟩

/-- Doubling is an isomorphism from the line to itself. -/
theorem isIso_double : IsIso (ModuleCat.ofHom ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ)) :=
  ⟨ModuleCat.ofHom ((2⁻¹ : ℚ) • LinearMap.id),
    ModuleCat.hom_ext (LinearMap.ext fun x => by simp),
    ModuleCat.hom_ext (LinearMap.ext fun x => by simp)⟩

/-- Doubling a rational number is an equivalence from the line to itself in the underlying
infinity-category that is not homotopic to the identity. -/
theorem exists_isInvertibleEdge_not_homotopic_id (sq : IsPullback t p proj (NDelta.cut.{1} n)) :
    ∃ (x : (deltaUnderlying n p : SSet.{1}) _⦋0⦌) (f : Edge x x),
      IsInvertibleEdge f ∧ IsEmpty (Edge.CompStruct f (Edge.id x) (Edge.id x)) := by
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  let f := ModuleCat.ofHom ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  have := isIso_double
  refine ⟨_, (nerve.edgeMk f).map (underlyingIso ≪≫ e.symm).hom,
    (isInvertibleEdge_edgeMk_of_isIso f).map (underlyingIso ≪≫ e.symm).hom, ⟨fun h => ?_⟩⟩
  have hf := nonempty_compStruct_id_of_map _ h
  rw [← nerve.edgeMk_id, nerve.nonempty_compStruct_iff] at hf
  have h1 := congrArg (fun g => ModuleCat.Hom.hom g (1 : ℚ)) hf
  norm_num [f] at h1

end FoundationalLemmas.TensorPresentable.RatVect

end
