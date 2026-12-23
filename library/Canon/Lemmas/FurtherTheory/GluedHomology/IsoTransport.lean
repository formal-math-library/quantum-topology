/-
Functors on symmetric monoidal ∞-categories that are full parts of one another or isomorphic.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# Functors on a full part and on an isomorphic ∞-category

Let `f : P ⟶ P'` be a map of simplicial sets over the nerve of pointed finite sets.  If `f` is an
isomorphism, precomposition with `f` is an isomorphism of the simplicial sets of symmetric monoidal
functors.  If `f` is the inclusion of a full part that contains `D'`, a functor on `P'` is, at an
object of the part, a left Kan extension of its restriction to `D'` exactly when its restriction to
the part is one.

## Main definitions and results

* `FurtherTheory.GluedHomology.isSymMonFunctor_iso_comp_iff`
* `FurtherTheory.GluedHomology.funTensorIso`: the isomorphism of the simplicial sets of symmetric
  monoidal functors.
* `FurtherTheory.GluedHomology.isLeftKanExtendedAt_comp_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

noncomputable section

namespace FurtherTheory.GluedHomology

variable {P P' V : SSet.{u}} {p : P ⟶ NFin.{u}} {p' : P' ⟶ NFin.{u}} (q : V ⟶ NFin.{u})

/-- The inverse of an isomorphism over a base is over the base. -/
theorem inv_comp_of_hom_comp {e : P ≅ P'} (he : e.hom ≫ p' = p) : e.inv ≫ p = p' := by
  rw [← he, e.inv_hom_id_assoc]

variable {q} in
/-- A map is a symmetric monoidal functor exactly when its composite with an isomorphism over
pointed finite sets is one. -/
theorem isSymMonFunctor_iso_comp_iff (e : P ≅ P') (he : e.hom ≫ p' = p) {F : P' ⟶ V} :
    IsSymMonFunctor p q (e.hom ≫ F) ↔ IsSymMonFunctor p' q F := by
  have key : ∀ {A B : SSet.{u}} {a : A ⟶ NFin.{u}} {b : B ⟶ NFin.{u}} (i : A ≅ B)
      (_ : i.hom ≫ b = a) {G : B ⟶ V}, IsSymMonFunctor b q G → IsSymMonFunctor a q (i.hom ≫ G) :=
    fun i hi G hG => ⟨by rw [Category.assoc, hG.1, hi], fun x hx =>
      hG.2 _ ((ChainFactorization.isSymMonFunctor_iso_over i hi).2 x hx)⟩
  refine ⟨fun h => ?_, key e he⟩
  have := key e.symm (inv_comp_of_hom_comp he) h
  rwa [Iso.symm_hom, e.inv_hom_id_assoc] at this

/-- Precomposition with an isomorphism over pointed finite sets, as an isomorphism of the
simplicial sets of symmetric monoidal functors. -/
def funTensorIso (e : P ≅ P') (he : e.hom ≫ p' = p) :
    (FunTensor p' q : SSet.{u}) ≅ (FunTensor p q : SSet.{u}) where
  hom := Subcomplex.lift _
    (range_pre_le_funTensor (ChainFactorization.isSymMonFunctor_iso_over e he) q)
  inv := Subcomplex.lift _ (range_pre_le_funTensor
    (ChainFactorization.isSymMonFunctor_iso_over e.symm (inv_comp_of_hom_comp he)) q)
  hom_inv_id := by
    rw [← cancel_mono (FunTensor p' q).ι]
    simp [Subcomplex.lift_ι_assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  inv_hom_id := by
    rw [← cancel_mono (FunTensor p q).ι]
    simp [Subcomplex.lift_ι_assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]

/-- The functor at a vertex of the simplicial set of symmetric monoidal functors is precomposed with
the isomorphism. -/
theorem homVertexEquiv_symm_funTensorIso (e : P ≅ P') (he : e.hom ≫ p' = p)
    (F : (FunTensor p' q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv P V).symm ((funTensorIso q e he).hom.app _ F).1 =
      e.hom ≫ (homVertexEquiv P' V).symm F.1 :=
  homVertexEquiv_symm_pre_app e.hom F.1

section LeftKanExtension

variable {q} {D : P.Subcomplex} {D' : P'.Subcomplex} {m : (underlying p : SSet.{u}) _⦋0⦌}
  {m' : (underlying p' : SSet.{u}) _⦋0⦌} (f : P ⟶ P') (hf : f ≫ p' = p)

/-- The cocone on a part over an object ends, after a map over pointed finite sets, at the image
of the object. -/
theorem ι₁_subcomplexOverCocone_comp_underlyingMap
    (hm : (underlyingMap f hf).app _ m = m') :
    ι₁ ≫ subcomplexOverCocone p D m ≫ underlyingMap f hf = SSet.const m' := by
  rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp, hm]

/-- Maps to the part over an object are determined by their cocones. -/
theorem subcomplexOver_hom_ext {K : SSet.{u}} {φ ψ : K ⟶ (subcomplexOver p D m : SSet.{u})}
    (h : (φ ▷ Δ[1]) ≫ subcomplexOverCocone p D m = (ψ ▷ Δ[1]) ≫ subcomplexOverCocone p D m) :
    φ = ψ := by
  refine (cancel_mono (subcomplexOver p D m).ι).1 (altSliceOver.hom_ext_cocone ?_)
  simpa only [subcomplexOverCocone, comp_whiskerRight_assoc, ← comp_whiskerRight_assoc] using h

/-- The map of the parts over objects given by a map over pointed finite sets. -/
def subcomplexOverMap (hD : D ≤ D'.preimage f)
    (hm : (underlyingMap f hf).app _ m = m') :
    (subcomplexOver p D m : SSet.{u}) ⟶ (subcomplexOver p' D' m' : SSet.{u}) :=
  Subcomplex.lift (altSliceOver.liftCocone _
    (ι₁_subcomplexOverCocone_comp_underlyingMap (D := D) f hf hm)) <| by
    rintro d _ ⟨k, rfl⟩
    have h : altSliceOver.liftCocone _
          (ι₁_subcomplexOverCocone_comp_underlyingMap (D := D) f hf hm) ≫ altSliceOver.forget _ =
        (subcomplexOver p D m).ι ≫ altSliceOver.forget _ ≫ underlyingMap f hf := by
      rw [altSliceOver.liftCocone_forget, ← Category.assoc, ι₀_subcomplexOverCocone, Category.assoc]
    have h' := congrArg (fun φ : (subcomplexOver p D m : SSet.{u}) ⟶ (underlying p' : SSet.{u}) =>
      (φ.app d k).1) h
    exact (congrArg (· ∈ D'.obj d) h').mpr (hD _ k.2)

/-- The map of the parts over objects is compatible with the tautological cocones. -/
theorem subcomplexOverMap_cocone (hD : D ≤ D'.preimage f)
    (hm : (underlyingMap f hf).app _ m = m') :
    (subcomplexOverMap f hf hD hm ▷ Δ[1]) ≫ subcomplexOverCocone p' D' m' =
      subcomplexOverCocone p D m ≫ underlyingMap f hf := by
  have h : subcomplexOverMap f hf hD hm ≫ (subcomplexOver p' D' m').ι = altSliceOver.liftCocone _
      (ι₁_subcomplexOverCocone_comp_underlyingMap f hf hm) := Subcomplex.lift_ι _ _
  rw [subcomplexOverCocone.eq_def p' D' m', ← comp_whiskerRight_assoc, h,
    altSliceOver.liftCocone_cocone]

variable (hfull : ∀ (d : SimplexCategoryᵒᵖ) (τ : P'.obj d),
  (∀ v : ⦋0⦌ ⟶ d.unop, P'.map v.op τ ∈ Set.range (f.app (op ⦋0⦌))) → τ ∈ Set.range (f.app d))

include hfull

/-- A map to the underlying ∞-category with vertices in a full part factors through the part. -/
theorem exists_comp_underlyingMap_eq [Mono f] {K : SSet.{u}} (c : K ⟶ (underlying p' : SSet.{u}))
    (hc : ∀ v : K _⦋0⦌, (c.app _ v).1 ∈ Set.range (f.app (op ⦋0⦌))) :
    ∃ c' : K ⟶ (underlying p : SSet.{u}), c' ≫ underlyingMap f hf = c := by
  have h : Subcomplex.range (c ≫ (underlying p').ι) ≤ Subcomplex.range f := by
    rintro d _ ⟨k, rfl⟩
    refine hfull d _ fun v => ?_
    rw [← NatTrans.naturality_apply]
    exact hc _
  let g : K ⟶ P := Subcomplex.lift _ h ≫ inv (Subcomplex.toRange f)
  have hg : g ≫ f = c ≫ (underlying p').ι := by
    have e : inv (Subcomplex.toRange f) ≫ f = (Subcomplex.range f).ι :=
      (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι f).symm
    rw [Category.assoc, e, Subcomplex.lift_ι]
  refine ⟨Subcomplex.lift g (range_le_fibre p _ _ ?_), ?_⟩
  · rw [← hf, ← Category.assoc, hg, Category.assoc, fibre_ι_comp, comp_const]
  · rw [← cancel_mono (underlying p').ι, Category.assoc, underlyingMap_ι, ← Category.assoc,
      Subcomplex.lift_ι, hg]

/-- If the full part contains `D'`, the morphisms from `D'` to an object of the full part are those
in the full part. -/
theorem isIso_subcomplexOverMap [Mono f] (hD : D = D'.preimage f)
    (hD' : ∀ x ∈ D'.obj (op ⦋0⦌), x ∈ Set.range (f.app (op ⦋0⦌)))
    (hm : (underlyingMap f hf).app _ m = m') : IsIso (subcomplexOverMap f hf hD.le hm) := by
  have hmono : Mono (underlyingMap f hf) := by
    have : Mono (underlyingMap f hf ≫ (underlying p').ι) := by
      rw [underlyingMap_ι]
      infer_instance
    exact mono_of_mono _ (underlying p').ι
  have h₀ : ∀ {d : SimplexCategoryᵒᵖ} (k : (subcomplexOver p' D' m' : SSet.{u}).obj d),
      ((ι₀ ≫ subcomplexOverCocone p' D' m').app d k).1 ∈ D'.obj d := fun {d} k => by
    rw [ι₀_subcomplexOverCocone]
    exact k.2
  obtain ⟨c, hc⟩ := exists_comp_underlyingMap_eq f hf hfull (subcomplexOverCocone p' D' m') <| by
    rintro ⟨k, ε⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective ε
    fin_cases i
    · exact hD' _ (h₀ k)
    · refine ⟨m.1, ?_⟩
      have h := congrArg (fun φ : (subcomplexOver p' D' m' : SSet.{u}) ⟶
        (underlying p' : SSet.{u}) => (φ.app _ k).1) (ι₁_subcomplexOverCocone p' D' m')
      exact (congrArg Subtype.val (hm.trans (InfinityCat.const_app_vertex m' k).symm)).trans h.symm
  have hc₁ : ι₁ ≫ c = SSet.const m := by
    rw [← cancel_mono (underlyingMap f hf), Category.assoc, hc, ι₁_subcomplexOverCocone, const_comp,
      hm]
  have hle : Subcomplex.range (altSliceOver.liftCocone c hc₁) ≤ subcomplexOver p D m := by
    rintro d _ ⟨k, rfl⟩
    have h := congrArg (fun φ : (subcomplexOver p' D' m' : SSet.{u}) ⟶ (underlying p : SSet.{u}) =>
      (φ.app d k).1) (altSliceOver.liftCocone_forget c hc₁)
    refine (congrArg (· ∈ D.obj d) h).mpr ?_
    rw [hD]
    have h' := h₀ k
    rw [← hc] at h'
    exact h'
  have hv : (Subcomplex.lift _ hle ▷ Δ[1]) ≫ subcomplexOverCocone p D m = c := by
    rw [subcomplexOverCocone, ← comp_whiskerRight_assoc, Subcomplex.lift_ι,
      altSliceOver.liftCocone_cocone]
  have hw := subcomplexOverMap_cocone f hf hD.le hm
  refine ⟨Subcomplex.lift _ hle, subcomplexOver_hom_ext ?_, subcomplexOver_hom_ext ?_⟩
  · rw [comp_whiskerRight_assoc, hv, MonoidalCategory.id_whiskerRight, Category.id_comp,
      ← cancel_mono (underlyingMap f hf), Category.assoc, hc, hw]
  · rw [comp_whiskerRight_assoc, hw, ← Category.assoc, hv, hc, MonoidalCategory.id_whiskerRight,
      Category.id_comp]

/-- **Left Kan extensions do not depend on the surroundings**: if `f` is the inclusion of a full
part that contains `D'`, a functor is, at an object of the part, a left Kan extension of its
restriction to `D'` exactly when its restriction to the part is one. -/
theorem isLeftKanExtendedAt_comp_iff [Mono f] (hD : D = D'.preimage f)
    (hD' : ∀ x ∈ D'.obj (op ⦋0⦌), x ∈ Set.range (f.app (op ⦋0⦌)))
    (hm : (underlyingMap f hf).app _ m = m') {F : P' ⟶ V} :
    IsLeftKanExtendedAt q p D (f ≫ F) m ↔ IsLeftKanExtendedAt q p' D' F m' := by
  have := isIso_subcomplexOverMap f hf hfull hD hD' hm
  let e := asIso (subcomplexOverMap f hf hD.le hm)
  have he : subcomplexOverCocone p D m ≫ (underlying p).ι ≫ f ≫ F =
      (e.hom ▷ Δ[1]) ≫ subcomplexOverCocone p' D' m' ≫ (underlying p').ι ≫ F := by
    rw [← Category.assoc (e.hom ▷ _)]
    refine Eq.trans ?_ (congrArg (· ≫ (underlying p').ι ≫ F)
      (subcomplexOverMap_cocone f hf hD.le hm).symm)
    rw [Category.assoc, underlyingMap_ι_assoc]
  have hx : ((f ≫ F).app _ m.1 : V _⦋0⦌) = F.app _ m'.1 := by
    rw [← hm]
    rfl
  constructor
  · rintro ⟨c, x, hc, hxc, hcol⟩
    refine ⟨(e.inv ▷ Δ[1]) ≫ c, x, ?_, hxc.trans hx, hcol.iso_comp e.symm⟩
    rw [Category.assoc, hc, he, ← comp_whiskerRight_assoc, e.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  · rintro ⟨c, x, hc, hxc, hcol⟩
    exact ⟨(e.hom ▷ Δ[1]) ≫ c, x, by rw [Category.assoc, hc, he], hxc.trans hx.symm,
      hcol.iso_comp e⟩

end LeftKanExtension

end FurtherTheory.GluedHomology

end
