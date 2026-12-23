import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The closure of the graph of a map on an open subscheme

For a map `φ` from an open subscheme `U` of `X` to a separated scheme `Q` over a base, the closure
of the graph is a closed subscheme of `X ×_S Q` containing `U` as a dense open subscheme, and `U`
is the whole preimage of `U` in it.  If `φ` factors as a universally closed map to an open `V` of
`Q`, `U` is also the whole preimage of `V`.

## Main results

* `LanglandsTheory.range_eq_preimage_of_isDominant`
* `LanglandsTheory.exists_graphClosure`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace LanglandsTheory

variable {U X X' Q V S T : Scheme.{u}}

/-- A dense open subscheme that is universally closed over an open `V` of the target of a
separated map is the whole preimage of `V`. -/
theorem range_eq_preimage_of_isDominant (j : U ⟶ X') [IsOpenImmersion j] [IsDominant j]
    (g : X' ⟶ T) [IsSeparated g] (v : V ⟶ T) [IsOpenImmersion v] (u : U ⟶ V)
    [UniversallyClosed u] (h : j ≫ g = u ≫ v) :
    Set.range j = g ⁻¹' Set.range v := by
  let l : U ⟶ pullback g v := pullback.lift j u h
  have hl : l ≫ pullback.fst g v = j := pullback.lift_fst _ _ _
  have hl' : l ≫ pullback.snd g v = u := pullback.lift_snd _ _ _
  have : UniversallyClosed (l ≫ pullback.snd g v) := hl'.symm ▸ inferInstance
  have := UniversallyClosed.of_comp_of_isSeparated l (pullback.snd g v)
  have hclosed : IsClosed (Set.range l) := l.isClosedMap.isClosed_range
  have hrange : Set.range (pullback.fst g v) = g ⁻¹' Set.range v :=
    Scheme.Pullback.range_fst g v
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨u y, by rw [← Scheme.Hom.comp_apply, ← h]; rfl⟩
  · obtain ⟨y, rfl⟩ := hrange.ge hx
    have hy : y ∈ closure (Set.range l) := by
      have hr : Set.range l = pullback.fst g v ⁻¹' Set.range j := by
        refine Set.Subset.antisymm ?_ fun z hz => ?_
        · rintro _ ⟨z, rfl⟩
          exact ⟨z, by rw [← Scheme.Hom.comp_apply, hl]⟩
        · obtain ⟨w, hw⟩ := hz
          refine ⟨w, (pullback.fst g v).isOpenEmbedding.injective ?_⟩
          rw [← Scheme.Hom.comp_apply, hl, hw]
      rw [hr, ← (pullback.fst g v).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
        (pullback.fst g v).continuous, j.denseRange.closure_eq]
      trivial
    rw [hclosed.closure_eq] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, by rw [← Scheme.Hom.comp_apply, hl]⟩

/-- **The closure of a graph.**  A map from a quasi-compact open `U` of `X` to a separated `Q`
over the base extends to a closed subscheme `X'` of `X ×_S Q` in which `U` is dense, open and the
whole preimage of `U`; it is also the whole preimage of every open of `Q` over which the map is
universally closed, if `X` is separated over the base. -/
theorem exists_graphClosure (a : X ⟶ S) (t : Q ⟶ S) [IsSeparated t] (i : U ⟶ X)
    [IsOpenImmersion i] [QuasiCompact i] (φ : U ⟶ Q) (w : i ≫ a = φ ≫ t) :
    ∃ (X' : Scheme.{u}) (j : U ⟶ X') (c : X' ⟶ pullback a t),
      IsOpenImmersion j ∧ IsDominant j ∧ IsClosedImmersion c ∧ j ≫ c = pullback.lift i φ w ∧
      Set.range j = (c ≫ pullback.fst a t) ⁻¹' Set.range i ∧
      ∀ [IsSeparated a] {V : Scheme.{u}} (v : V ⟶ Q) [IsOpenImmersion v] (φ' : U ⟶ V)
        [UniversallyClosed φ'], φ' ≫ v = φ →
          Set.range j = (c ≫ pullback.snd a t) ⁻¹' Set.range v := by
  let Γ := pullback.lift i φ w
  have hΓ : IsImmersion (Γ ≫ pullback.fst a t) := by
    rw [pullback.lift_fst]
    infer_instance
  have := IsImmersion.of_comp Γ (pullback.fst a t)
  have : QuasiCompact (Γ ≫ pullback.fst a t) := by
    rw [pullback.lift_fst]
    infer_instance
  have : QuasiCompact Γ := QuasiCompact.of_comp Γ (pullback.fst a t)
  have hfac : Γ.toImage ≫ Γ.imageι = Γ := Γ.toImage_imageι
  refine ⟨Γ.image, Γ.toImage, Γ.imageι, inferInstance, inferInstance, inferInstance, hfac, ?_, ?_⟩
  · exact range_eq_preimage_of_isDominant Γ.toImage (Γ.imageι ≫ pullback.fst a t) i (𝟙 U)
      (by rw [← Category.assoc, hfac, pullback.lift_fst, Category.id_comp])
  · intro _ V v _ φ' _ hv
    exact range_eq_preimage_of_isDominant Γ.toImage (Γ.imageι ≫ pullback.snd a t) v φ'
      (by rw [← Category.assoc, hfac, pullback.lift_snd, hv])

end LanglandsTheory

end
