import Canon.Lemmas.FurtherTheory.LeftKanExtension.EquivalentVertices
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.LocalObjects.OverContraction

/-!
# Left Kan extensions at one object

A functor is a left Kan extension of its restriction to a full subcategory at every object of that
subcategory (Lurie, *Higher topos theory*, Remark 4.3.2.3), and where it is one at an object it is
one at every equivalent object (Lemma 4.3.2.5).  There is no condition on the target.

## Main results

* `FurtherTheory.LeftKanExtension.isLeftKanExtendedAt_of_mem`: objects of the subcategory.
* `FurtherTheory.LeftKanExtension.isLeftKanExtendedAt_iff_of_isInvertibleEdge`: equivalent objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FurtherTheory.LeftKanExtension

variable {W C : SSet.{u}} [Quasicategory C] {x : W _⦋0⦌}

/-- The objects of a full subcategory over one of its own objects `x` contract onto the identity of
`x`, so that the value at `x` is a colimit over them. -/
theorem isColimitCocone_cocone_of_mem {D : W.Subcomplex}
    (hD : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : W.obj n),
      (∀ v : ⦋0⦌ ⟶ n.unop, W.map v.op s ∈ D.obj (op ⦋0⦌)) → s ∈ D.obj n)
    (hx : x ∈ D.obj (op ⦋0⦌)) (U : W ⟶ C) :
    IsColimitCocone ((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x))).ι ▷ Δ[1] ≫
      altSliceOver.cocone x ≫ U) (U.app _ x) := by
  let K := altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ W)
  let T := D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x))
  let c : (T : SSet.{u}) ⊗ Δ[1] ⟶ W := T.ι ▷ Δ[1] ≫ altSliceOver.cocone x
  have c₀ : ι₀ ≫ c = T.ι ≫ altSliceOver.forget _ := by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have c₁ : ι₁ ≫ c = SSet.const x := by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  let μ (Z : SSet.{u}) : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z ⊗ Δ[1] :=
    (α_ Z Δ[1] Δ[1]).hom ≫ Z ◁ altSliceOver.intervalJoin
  have μ₀ : ι₀ ≫ μ T = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.zero_le _)
  have μ₁ : ι₁ ≫ μ T = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _)
  have μ₀' : ι₀ ▷ Δ[1] ≫ μ T = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.zero_le _)
  have μ₁' : ι₁ ▷ Δ[1] ≫ μ T = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨r, t⟩
    exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.le_last _)
  obtain ⟨φ, hφ, hφf⟩ := exists_lift_of_cocone c (μ T ≫ c) (by rw [reassoc_of% μ₀])
    (by rw [reassoc_of% μ₁, c₁, comp_const])
  have hc : ∀ n z, c.app n z ∈ D.obj n := fun n z => hD _ fun v => by
    rw [← NatTrans.naturality_apply]
    obtain ⟨t, s⟩ := ((T : SSet.{u}) ⊗ Δ[1]).map v.op z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact (congrArg (fun k : (T : SSet.{u}) ⟶ W => k.app _ t ∈ D.obj _) c₀).mpr t.2
    · refine (congrArg (fun k : (T : SSet.{u}) ⟶ W => k.app _ t ∈ D.obj _) c₁).mpr ?_
      rwa [SSet.const_app_vertex]
  have hT : ∀ {Z : SSet.{u}} (f : Z ⟶ K), (∀ n z, (f ≫ altSliceOver.forget _).app n z ∈ D.obj n) →
      ∃ g : Z ⟶ T, g ≫ T.ι = f := fun f hf =>
    ⟨Subcomplex.lift f (by rintro n _ ⟨z, rfl⟩; exact hf n z), Subcomplex.lift_ι _ _⟩
  obtain ⟨H, hH⟩ := hT φ fun n z => hφf ▸ hc n z
  obtain ⟨w, hw, hwf⟩ := exists_lift_of_cocone (Z := Δ[0]) (z := x) (SSet.const x) (SSet.const x)
    (comp_const _ _) (comp_const _ _)
  obtain ⟨v, hv⟩ := hT w fun n z => by
    rw [hwf]
    exact D.map _ hx
  have hvc : v ▷ Δ[1] ≫ c = SSet.const x := by
    rw [← comp_whiskerRight_assoc, hv, hw]
  have hext : ∀ {Z : SSet.{u}} {f g : Z ⟶ T}, f ▷ Δ[1] ≫ c = g ▷ Δ[1] ≫ c → f = g := fun h => by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc] at h
    exact (cancel_mono T.ι).1 (altSliceOver.hom_ext_cocone h)
  have hHc : H ▷ Δ[1] ≫ c = μ T ≫ c := by rw [← comp_whiskerRight_assoc, hH, hφ]
  have hcof : IsCofinal v := by
    refine isCofinal_of_retraction v (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) H (hext ?_) (hext ?_) (hext ?_)
    · rw [comp_whiskerRight_assoc, hHc, reassoc_of% μ₀', id_whiskerRight, Category.id_comp]
    · rw [comp_whiskerRight_assoc, hHc, reassoc_of% μ₁', c₁, comp_whiskerRight_assoc, hvc,
        comp_const, comp_const]
    · have : v ▷ Δ[1] ▷ Δ[1] ≫ μ T = μ _ ≫ v ▷ Δ[1] := rfl
      rw [comp_whiskerRight_assoc, hHc, comp_whiskerRight_assoc, hvc, comp_const, reassoc_of% this,
        hvc, comp_const]
  have h₁ : ι₁ ≫ c ≫ U = SSet.const (U.app _ x) := by rw [reassoc_of% c₁, const_comp]
  refine (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal hcof h₁).1 ?_
  rw [reassoc_of% hvc, const_comp]
  exact isColimitCocone_const_stdSimplex_zero _

variable {P V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : P ⟶ NFin.{u}} {D : P.Subcomplex} {F : P ⟶ V}
  [Quasicategory (underlying q : SSet.{u})]

/-- **Lurie, *Higher topos theory*, Remark 4.3.2.3.**  A functor is a left Kan extension of its
restriction to a full subcategory at every object of the subcategory. -/
theorem isLeftKanExtendedAt_of_mem
    (hD : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : P.obj n),
      (∀ v : ⦋0⦌ ⟶ n.unop, P.map v.op s ∈ D.obj (op ⦋0⦌)) → s ∈ D.obj n)
    (hF : F ≫ q = p) {m : (underlying p : SSet.{u}) _⦋0⦌} (hm : m.1 ∈ D.obj (op ⦋0⦌)) :
    IsLeftKanExtendedAt q p D F m :=
  (isColimitCocone_subcomplexOverCocone_underlyingMap_iff m F hF).1
    (isColimitCocone_cocone_of_mem (D := D.preimage (underlying p).ι) (fun _ s h => hD s.1 h) hm
      (underlyingMap F hF))

/-- **Lurie, *Higher topos theory*, Lemma 4.3.2.5.**  Where a functor is a left Kan extension of
its restriction to a subcategory at an object, it is one at every equivalent object. -/
theorem isLeftKanExtendedAt_iff_of_isInvertibleEdge [Quasicategory (underlying p : SSet.{u})]
    (hF : F ≫ q = p) {m n : (underlying p : SSet.{u}) _⦋0⦌} {e : Edge m n}
    (he : IsInvertibleEdge e) : IsLeftKanExtendedAt q p D F m ↔ IsLeftKanExtendedAt q p D F n := by
  have h : ∀ {m n : (underlying p : SSet.{u}) _⦋0⦌} {e : Edge m n}, IsInvertibleEdge e →
      IsLeftKanExtendedAt q p D F m → IsLeftKanExtendedAt q p D F n := fun he h =>
    (isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ F hF).1
      (isColimitCocone_cocone_of_isInvertibleEdge (D.preimage (underlying p).ι)
        (underlyingMap F hF) he
        ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ F hF).2 h))
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ⟨h he, h (CoreKan.isInvertibleEdge_of_invStruct I.invStructInv)⟩

end FurtherTheory.LeftKanExtension
