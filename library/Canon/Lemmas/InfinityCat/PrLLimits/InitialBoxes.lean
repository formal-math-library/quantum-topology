import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.PrLLimits.InitialCompact

/-!
# Sections of slices under vertices initial over a functor

Let `v` be initial over `f : M ⟶ X`.  The arrows out of `v` lift from the arrows out of `f v`, so
if over an edge of `M` sections of the slice under `v` extend, then so do sections of the slice
under `f v` over its image.  Hence free objects over a detecting set of `X` detect the edges
that `f` inverts.

## Main results

* `InfinityCat.IsInitialOver.solvesBoxes_map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open HomInitial (endMap)

/-- Extension of sections over an edge at a vertex initial over `f` gives it over the image edge
at the image vertex. -/
theorem IsInitialOver.solvesBoxes_map {M X : SSet.{u}} {f : M ⟶ X} {v : M _⦋0⦌}
    (hv : IsInitialOver f v) {x y : M _⦋0⦌} (e : Edge x y)
    (h : SolvesBoxes (altSlice.forget (SSet.const v : (Δ[0] : SSet.{u}) ⟶ M))
      (SSet.yonedaEquiv.symm e.edge)) :
    SolvesBoxes (altSlice.forget (SSet.const (f.app _ v) : (Δ[0] : SSet.{u}) ⟶ X))
      (SSet.yonedaEquiv.symm (e.map f).edge) := by
  intro B A a b ha hb hab
  let ε := SSet.yonedaEquiv.symm e.edge
  let p : (Δ[0] : SSet.{u}) ⟶ M := SSet.const v
  let p' : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (f.app _ v)
  have hε : SSet.yonedaEquiv.symm (e.map f).edge = ε ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [hε] at ha hb ⊢
  have hp : p ≫ f = p' := SSet.const_comp _ _
  obtain ⟨Ga, va, a₀, a₁, rfl⟩ := altSlice.exists_lift_eq a
  obtain ⟨Gb, vb, b₀, b₁, rfl⟩ := altSlice.exists_lift_eq b
  rw [altSlice.lift_forget'] at ha hb
  subst ha hb
  rw [altSlice.comp_lift, altSlice.comp_lift] at hab
  obtain ⟨habG, -⟩ := altSlice.eq_of_lift_eq hab
  -- lift the family at the end, then the given part compatibly
  obtain ⟨Cb, cb₀, cb₁, cbf, -⟩ := hv.exists_cylinder (⊥ : (Δ[0] ⊗ B : SSet.{u}).Subcomplex)
    (snd _ _ ≫ endMap 1 B ≫ fst _ _ ≫ ε) Gb (by rw [b₀, comp_const])
    (by rw [b₁]; simp only [Category.assoc])
    (fst _ _ ≫ Subcomplex.isInitialBot.to M) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (by ext d ⟨⟨_, hx⟩, _⟩; exact False.elim hx)
  let S : (Δ[0] ⊗ (Δ[1] ⊗ (A : SSet.{u})) : SSet.{u}).Subcomplex :=
    (Subcomplex.range (endMap 1 (A : SSet.{u}))).preimage (snd _ _)
  let j : (S : SSet.{u}) ⟶ Δ[0] ⊗ B := S.ι ≫ Δ[0] ◁ (snd _ _ ≫ A.ι)
  have hend : ∀ {d : SimplexCategoryᵒᵖ} (z : (S : SSet.{u}).obj d),
      z.1.2.1 = endSimplex d 1 := fun z => by
    obtain ⟨w, hw⟩ := z.2
    exact (congrArg Prod.fst hw).symm
  obtain ⟨Ca, ca₀, ca₁, caf, cac⟩ := hv.exists_cylinder S (snd _ _ ≫ fst _ _ ≫ ε) Ga
    (by rw [a₀, comp_const]) (by rw [a₁]; simp only [Category.assoc])
    (j ▷ Δ[1] ≫ Cb) (by rw [ι₀_comp_assoc, cb₀, comp_const])
    (by
      rw [ι₁_comp_assoc, cb₁]
      ext d z
      exact congrArg (ε.app d) (hend z).symm)
    (by
      rw [Category.assoc, cbf]
      ext d ⟨z, t⟩
      obtain ⟨⟨o, ⟨r, w⟩⟩, hz⟩ := z
      obtain rfl : r = endSimplex d 1 := hend ⟨(o, (r, w)), hz⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app habG d)
        (((o, w), t) : ((Δ[0] ⊗ (A : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj d)).symm)
  obtain ⟨l, hla, hlb, hl⟩ := h A (altSlice.lift Ca (fst _ _ ≫ ε) (by rw [ca₀, comp_const]) ca₁)
    (altSlice.lift Cb (endMap 1 B ≫ fst _ _ ≫ ε) (by rw [cb₀, comp_const]) cb₁)
    (altSlice.lift_forget' _ _ _ _) (altSlice.lift_forget' _ _ _ _)
    (by
      rw [altSlice.comp_lift, altSlice.comp_lift]
      congr 1
      ext d ⟨⟨o, w⟩, t⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app cac d)
        ((⟨(o, (endMap 1 (A : SSet.{u})).app d w), ⟨w, rfl⟩⟩, t) :
          ((S : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d))
  have hP : altSlice.postcomp f hp ≫ altSlice.forget p' = altSlice.forget p ≫ f := by
    ext d z
    exact SSet.yonedaEquiv_comp _ f
  refine ⟨l ≫ altSlice.postcomp f hp, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hla, altSlice.lift_postcomp]
    congr 1
  · rw [← Category.assoc, hlb, altSlice.lift_postcomp]
    congr 1
  · rw [Category.assoc, hP, reassoc_of% hl]

end InfinityCat
