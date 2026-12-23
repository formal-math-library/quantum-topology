import Canon.Lemmas.InfinityCat.PrRLimits.OrthTransfer
import Canon.Lemmas.InfinityCat.PrRLimits.OrthTransformation
import Canon.Lemmas.InfinityCat.PrRLimits.TestTransformation

/-!
# Local objects of a pullback of comma objects

Let `M` be the pullback over `C` of the arrows out of the values of `f : C ⟶ D` and `f' : C ⟶ D'`,
let `f` preserve colimits of small diagrams and let every object of `C` be a colimit of one with
values in a set `G`.  The objects of `M` whose first arrow is terminal are exactly those to whose
fat slices the test edges at the objects in `G` are orthogonal.  With the same for `f'` this
describes the pullback of two right adjoints as the local objects of `M` for a small set of edges
(Lurie, *Higher topos theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.exists_testEdges_isOrth_iff_isTerminalArrow`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D D' M : SSet.{u}} {f : C ⟶ D} {f' : C ⟶ D'} {a : M ⟶ arrowsFrom f}
  {b : M ⟶ arrowsFrom f'}

/-- An edge with ends initial over `a` and degenerate image in `D` is orthogonal to the fat slice
over an object with a terminal arrow. -/
theorem isOrth_of_isFinalOver [Quasicategory D] {z : M _⦋0⦌} {d : D _⦋0⦌} (e : Δ[1] ⟶ M)
    (hz : IsFinalOver (arrowsFrom.π f) (a.app _ z)) (he : ∀ k, IsInitialOver a (e.app _ k))
    (hd : e ≫ a ≫ arrowsFrom.π f = SSet.const d) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ M)) e
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  let v : Δ[0] ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let φ : Δ[0] ≅ (Subcomplex.range v : SSet.{u}) := asIso (Subcomplex.toRange v)
  have hv : φ.hom ≫ (Subcomplex.range v).ι = v := Subcomplex.toRange_ι v
  refine (congrArg (IsOrth _ e) hv).mp (IsOrth.iso_comp φ
    (IsOrth.altSliceOver_of_isInitialOver (p := a) he ?_))
  refine IsOrth.altSliceOver_of_isFinalOver (p := arrowsFrom.π f) hz ?_
  rw [Category.assoc, hd]
  refine cast (congrArg (IsOrth _ _) ?_) (IsOrth.iso_comp φ.symm
    ((LiftsHomotopiesFromOne.altSliceOver_forget _).isOrth_const_zero_const d))
  rw [Iso.symm_hom, Iso.inv_comp_eq]
  exact hv.symm

/-- **Local objects are those with terminal arrows.** -/
theorem exists_testEdges_isOrth_iff_isTerminalArrow [Quasicategory C] [Quasicategory D]
    [Quasicategory D'] [Quasicategory M]
    (sq : IsPullback a b (arrowsFrom.base f) (arrowsFrom.base f')) {x₀ : C _⦋0⦌}
    (h₀ : IsStronglyInitial x₀) (hf₀ : IsStronglyInitial (f.app _ x₀))
    (hex : ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α)
    (hf : ∀ (K : SSet.{u}), (∀ d, Small.{w} (K.obj d)) → PreservesColimitsOfShape K f)
    (G : Set (C _⦋0⦌)) [Small.{w} G]
    (hgen : ∀ x, ∃ (U : SSet.{u}) (h : U ⊗ Δ[1] ⟶ C), (∀ d, Small.{w} (U.obj d)) ∧
      IsColimitCocone h x ∧ ∀ k, (ι₀ ≫ h).app _ k ∈ G) :
    ∃ S : Set (M _⦋1⦌), Small.{w} S ∧ ∀ z : M _⦋0⦌,
      ((∀ s ∈ S, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ M))
          (SSet.yonedaEquiv.symm s)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) ↔
        IsTerminalArrow f ((arrowsFrom.base f).app _ (a.app _ z)) (vertexArrow (a.app _ z))) := by
  obtain ⟨T, w, hw, hTa, hTπ, hTcolim⟩ := exists_testTransformation sq h₀ hf₀
  refine ⟨(fun x => (w x).edge.edge) '' G, inferInstance, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine isTerminalArrow_of_isOrth a w hex z fun x => ?_
    rw [hw]
    obtain ⟨U, c, hU, hc, hk⟩ := hgen x
    obtain ⟨h₀', h₁'⟩ := hTcolim U c x hc (hf U hU c x hc)
    refine (LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_component_of_cocone T c hc.1
      ?_ ?_ fun k => ?_
    · have e : coneDesc c x hc.1 ≫ ι₀ ≫ T = coneDesc (c ≫ ι₀ ≫ T) _ h₀'.1 := by
        refine pushout.hom_ext ?_ ?_
        · rw [coneDesc, coneDesc, pushout.inl_desc_assoc, pushout.inl_desc]
        · rw [coneDesc, coneDesc, pushout.inr_desc_assoc, pushout.inr_desc, const_comp]
      exact e ▸ isOrth_coneBase _ _ h₀' h₀'.1 z
    · have e : coneDesc c x hc.1 ≫ ι₁ ≫ T = coneDesc (c ≫ ι₁ ≫ T) _ h₁'.1 := by
        refine pushout.hom_ext ?_ ?_
        · rw [coneDesc, coneDesc, pushout.inl_desc_assoc, pushout.inl_desc]
        · rw [coneDesc, coneDesc, pushout.inr_desc_assoc, pushout.inr_desc, const_comp]
      exact e ▸ isOrth_coneBase _ _ h₁' h₁'.1 z
    · rw [← hw]
      exact h _ ⟨_, hk k, rfl⟩
  · rintro s ⟨x, -, rfl⟩
    rw [hw]
    refine isOrth_of_isFinalOver (d := f.app _ x) _ (isFinalOver_π_of_isTerminalArrow h)
      (fun k => hTa _) ?_
    rw [Category.assoc, hTπ, lift_fst_assoc, const_comp]

end InfinityCat
