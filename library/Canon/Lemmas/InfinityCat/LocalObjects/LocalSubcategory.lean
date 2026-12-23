import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.LocalObjects.Filtered
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalArrow
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The subcategory of local objects

Let `S` be a small set of edges of a cocomplete quasicategory with small fillers whose sources and
targets are `κ`-compact.  Every object has a local equivalence to an `S`-local object, the
`S`-local objects are closed under small `κ`-filtered colimits, and the inclusion of the full
subcategory on them has a left adjoint (Lurie, *Higher topos theory*, Proposition 5.5.4.15).

## Main results

* `InfinityCat.exists_localEquiv_isLocalObject`: the local object of an object.
* `InfinityCat.isLocalObject_of_isColimitCocone`: filtered colimits of local objects.
* `InfinityCat.exists_isLeftAdjoint_localSubcategory`: the left adjoint.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {κ : Cardinal.{w}} {S : Set (C _⦋1⦌)}

/-- Problems for edges between compact objects at the apex of a filtered colimit factor through
the diagram. -/
theorem exists_factor_prismRim (hκ : κ.IsRegular) {J : SSet.{u}} [∀ d, Small.{w} (J.obj d)]
    (hJ : SSet.IsCardinalFiltered.{w} κ J) {y : C _⦋0⦌} {h : J ⊗ Δ[1] ⟶ C}
    (hh : IsColimitCocone h y) (l : J ⟶ altSliceOver (SSet.yonedaEquiv.symm y))
    (hl : l ▷ Δ[1] ≫ altSliceOver.cocone y = h) {s : C _⦋1⦌}
    (hs : ∀ j, SSet.IsCardinalCompact.{w} κ ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j)) (n : ℕ)
    (g : (prismRim n : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm y))
    (hg : g ≫ altSliceOver.forget _ = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s) :
    ∃ (k : J _⦋0⦌) (G : (prismRim n : SSet.{u}) ⊗ Δ[1] ⟶
      altSliceOver (SSet.yonedaEquiv.symm y)),
      ι₀ ≫ G = g ∧ ι₁ ≫ G = SSet.const (l.app _ k) := by
  have := hJ.1
  refine exists_factor_of_isCardinalCompact (π := l) hκ hJ (hl.symm ▸ hh)
    (hasCardinalLT_nonDegenerate_of_finite hκ) g fun v => ?_
  rw [hg]
  exact hs _

/-- **The local object of an object.**  Every object has a local equivalence to an `S`-local
object. -/
theorem exists_localEquiv_isLocalObject (hκ : κ.IsRegular)
    (hC : ∀ U : SSet.{u}, (∀ d, Small.{w} (U.obj d)) → HasColimitsOfShape U C)
    (hfill : HasSmallFillers.{w} C) [Small.{w} S]
    (hS : ∀ s ∈ S, ∀ j, SSet.IsCardinalCompact.{w} κ
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j))
    (x : C _⦋0⦌) :
    ∃ (y : C _⦋0⦌) (e : Δ[1] ⟶ C), e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
      e.app _ (stdSimplex.obj₀Equiv.symm 1) = y ∧ IsLocalEquiv.{w} S e ∧ IsLocalObject S y := by
  obtain ⟨y, e, h₀, h₁, he, hy⟩ := exists_localEquiv_to_local hκ hC hfill S
    (fun J hJs hJf h y hh l hl s hs => exists_factor_prismRim hκ hJf hh l hl (hS s hs)) x
  exact ⟨y, e, h₀, h₁, he, (isLocalObject_iff_isOrth S y).2 hy⟩

/-- **Filtered colimits of local objects are local.** -/
theorem isLocalObject_of_isColimitCocone (hκ : κ.IsRegular)
    (hS : ∀ s ∈ S, ∀ j, SSet.IsCardinalCompact.{w} κ
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j))
    {J : SSet.{u}} [∀ d, Small.{w} (J.obj d)] (hJ : SSet.IsCardinalFiltered.{w} κ J)
    {h : J ⊗ Δ[1] ⟶ C} {y : C _⦋0⦌} (hh : IsColimitCocone h y)
    (hloc : ∀ k : J _⦋0⦌, IsLocalObject S ((ι₀ ≫ h).app _ k)) : IsLocalObject S y := by
  obtain ⟨l, hl, hlp⟩ := exists_lift_of_cocone (ι₀ ≫ h) h rfl hh.1
  refine (isLocalObject_iff_isOrth S y).2 fun s hs =>
    isOrth_of_values l s (exists_factor_prismRim hκ hJ hh l hl (hS s hs)) fun k => ?_
  rw [hlp]
  exact (isLocalObject_iff_isOrth S _).1 (hloc k) s hs

/-- An edge out of `x` to a local object that is a local equivalence is a universal arrow to
the inclusion of the local objects. -/
theorem IsLocalEquiv.isUniversalArrow {x : C _⦋0⦌}
    {d : (localSubcategory S : SSet.{u}) _⦋0⦌} (e : Edge x ((localSubcategory S).ι.app _ d))
    (he : IsLocalEquiv.{w} S (SSet.yonedaEquiv.symm e.edge)) :
    IsUniversalArrow (localSubcategory S).ι e :=
  isUniversalArrow_of_isOrth e fun y => he _ (isLocalFor_altSliceOver_forget _
    ((isLocalObject_iff_isOrth S _).1 ((vertex_mem_fullSubcomplex_iff _).1 y.2)))

/-- **The left adjoint of the inclusion of the local objects.** -/
theorem exists_isLeftAdjoint_localSubcategory (hκ : κ.IsRegular)
    (hC : ∀ U : SSet.{u}, (∀ d, Small.{w} (U.obj d)) → HasColimitsOfShape U C)
    (hfill : HasSmallFillers.{w} C) [Small.{w} S]
    (hS : ∀ s ∈ S, ∀ j, SSet.IsCardinalCompact.{w} κ
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j)) :
    ∃ L, IsLeftAdjoint L (localSubcategory S).ι := by
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D' : SSet.QCat.{u} :=
    ⟨(localSubcategory S : SSet.{u}), quasicategory_fullSubcomplex {Z | IsLocalObject S Z}⟩
  have : Quasicategory (localSubcategory S : SSet.{u}) := D'.property
  let G : D' ⟶ C' := ObjectProperty.homMk (localSubcategory S).ι
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects G fun x => by
    obtain ⟨y, e, h₀, h₁, he, hy⟩ := exists_localEquiv_isLocalObject hκ hC hfill hS x
    have hend : ∀ i j : Fin 2, stdSimplex.δ j =
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) →
        C.δ j (SSet.yonedaEquiv e) = e.app _ (stdSimplex.obj₀Equiv.symm i) := fun i j hij => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hij, const_comp, yonedaEquiv_const]
    let d : (localSubcategory S : SSet.{u}) _⦋0⦌ :=
      ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
    let ε : Edge x ((localSubcategory S).ι.app _ d) := Edge.mk (SSet.yonedaEquiv e)
      ((hend 0 1 KanHomotopy.const_zero_eq_δ_one.symm).trans h₀)
      ((hend 1 0 KanHomotopy.const_one_eq_δ_zero.symm).trans h₁)
    have hε : IsUniversalArrow (localSubcategory S).ι ε :=
      IsLocalEquiv.isUniversalArrow.{w} ε (by
        change IsLocalEquiv.{w} S (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
        rwa [Equiv.symm_apply_apply])
    exact ⟨underObjects.ofEdge ε, underObjects.isStronglyInitial_of_isUniversalArrow hε⟩
  exact ⟨F.hom, hF⟩

end InfinityCat
