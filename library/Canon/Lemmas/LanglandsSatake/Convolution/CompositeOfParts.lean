import Canon.Lemmas.LanglandsSatake.Convolution.ShiftedComposite
import Canon.Lemmas.CategoryTheory.Triangulated.CompactBoundedBelow
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Composites with classes into finitely many parts

Let `F₁` and `F` be exact functors whose derived functors have right adjoints `R₁` and `R`, let
`V` be an object, `m` a degree, and `z k : F V ⟶ N k` classes of degrees `j k`, `k` in a finite
type. Suppose the adjunct `V ⟶ R (⨁ (N k)[j k])` is invertible on cohomology in degree zero and
`R₁` takes the higher cohomology of the target to degrees at least `m`. Then composition with the
classes is a bijection from the classes `F₁ W ⟶ V` of degree `m` to the families of classes
`F F₁ W ⟶ N k` of degrees `j k + m`. The hypotheses pass from a whole to its direct summands.

## Main results

* `LanglandsSatake.bijective_shiftedHom_comp_parts`
* `LanglandsSatake.isIso_homology_homEquiv_of_retract`,
  `LanglandsSatake.map_endomorphism_of_commutes`: passing to summands.
-/

noncomputable section

open CategoryTheory Limits DerivedCategory

universe w w' w'' v v' v'' u u' u''

namespace LanglandsSatake

section ShiftedBiproduct

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  {κ : Type} [Fintype κ] (N : κ → D) (j : κ → ℤ) [HasBiproduct fun k => (N k)⟦j k⟧]

/-- Maps into a shifted sum of shifted parts are families of shifted maps into the parts. -/
theorem bijective_comp_shift_biproduct_π (X : D) (m : ℤ) :
    Function.Bijective fun g : X ⟶ (⨁ fun k => (N k)⟦j k⟧)⟦m⟧ => fun k =>
      g ≫ (biproduct.π (fun k => (N k)⟦j k⟧) k)⟦m⟧' ≫
        (shiftFunctorAdd' D (j k) m (j k + m) rfl).inv.app (N k) := by
  classical
  let f : κ → D := fun k => (N k)⟦j k⟧
  refine ⟨fun g g' h => ?_, fun x => ?_⟩
  · have hg : ∀ g : X ⟶ (⨁ f)⟦m⟧,
        g = ∑ k, (g ≫ (biproduct.π f k)⟦m⟧' ) ≫ (biproduct.ι f k)⟦m⟧' := fun g => by
      conv_lhs => rw [← Category.comp_id g, ← CategoryTheory.Functor.map_id,
        ← (show ∑ k, biproduct.π f k ≫ biproduct.ι f k = 𝟙 (⨁ f) from biproduct.total)]
      simp only [Category.assoc, ← Functor.map_comp, ← Preadditive.comp_sum, ← Functor.map_sum]
    rw [hg g, hg g']
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congr_fun h k
    simp only [← Category.assoc, cancel_mono] at hk
    rw [hk]
  · refine ⟨∑ k, x k ≫ (shiftFunctorAdd' D (j k) m (j k + m) rfl).hom.app (N k) ≫
      (biproduct.ι f k)⟦m⟧' , funext fun k => ?_⟩
    simp only [Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single k (fun i _ hi => ?_) (by simp)]
    · rw [← Functor.map_comp_assoc, biproduct.ι_π_self, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id_app, Category.comp_id]
    · rw [← Functor.map_comp_assoc, biproduct.ι_π_ne f hi, Functor.map_zero, zero_comp, comp_zero,
        comp_zero]

end ShiftedBiproduct

section Composite

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasDerivedCategory.{w''} C]
  (F₁ : A ⥤ B) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  {R₁ : DerivedCategory B ⥤ DerivedCategory A} (adj₁ : F₁.mapDerivedCategory ⊣ R₁)
  [R₁.CommShift ℤ] [R₁.IsTriangulated]
  (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C ⥤ DerivedCategory B} (adj : F.mapDerivedCategory ⊣ R) [R.CommShift ℤ]
  [adj.CommShift ℤ]

include adj₁ in
/-- **Classes followed by a universal family of classes into parts.** -/
theorem bijective_shiftedHom_comp_parts {κ : Type} [Fintype κ] {V : B} (m : ℤ) (N : κ → C)
    (j : κ → ℤ) [HasBiproduct fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧]
    (z : ∀ k, ShiftedHom ((singleFunctor C 0).obj (F.obj V)) ((singleFunctor C 0).obj (N k)) (j k))
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsGE 0] {b : ℤ}
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsLE b]
    (hX : ∀ i, 1 ≤ i → (R₁.obj ((singleFunctor B 0).obj ((homologyFunctor B i).obj
      (R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧))))).IsGE m)
    (hz : IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫ biproduct.lift z))))
    (W : A) :
    Function.Bijective fun y : ShiftedHom ((singleFunctor B 0).obj (F₁.obj W))
        ((singleFunctor B 0).obj V) m => fun k =>
      ShiftedHom.comp (((F.mapDerivedCategorySingleFunctor 0).inv.app (F₁.obj W) ≫
          y.map F.mapDerivedCategory ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app V)⟦m⟧' :
            ShiftedHom _ _ m)) (z k) (rfl : j k + m = j k + m) := by
  let S : ObjectProperty B := fun Y => (R₁.obj ((singleFunctor B 0).obj Y)).IsGE m
  have : S.IsClosedUnderIsomorphisms := ⟨fun e (h : (R₁.obj _).IsGE m) =>
    TStructure.t.isGE_of_iso (R₁.mapIso ((singleFunctor B 0).mapIso e)) m⟩
  have hzero : ∀ Y, IsZero Y → S Y := fun Y hY => by
    have h := R₁.map_isZero ((singleFunctor B 0).map_isZero hY)
    exact (isGE_iff _ m).2 fun i _ => (homologyFunctor A i).map_isZero h
  have h := bijective_composite_of_isIso_homology adj₁ adj S m (b := b) (fun _ hY => hY) hzero hX
    ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫ biproduct.lift z) hz
    ((singleFunctor A 0).obj W)
  let e₁ := (F₁.mapDerivedCategorySingleFunctor 0).app W
  let e₂ := F.mapDerivedCategory.mapIso e₁ ≪≫ (F.mapDerivedCategorySingleFunctor 0).app (F₁.obj W)
  have hb := ((bijective_comp_shift_biproduct_π (fun k => (singleFunctor C 0).obj (N k)) j _ m).comp
    (e₂.homCongr (Iso.refl _)).bijective).comp (h.comp (e₁.symm.homCongr (Iso.refl _)).bijective)
  refine (congrArg Function.Bijective (funext fun y => funext fun k => ?_)).mp hb
  dsimp [e₁, e₂, ShiftedHom.comp, ShiftedHom.map, Iso.homCongr]
  simp only [Functor.map_comp, Category.assoc, Category.comp_id]
  simp only [← Functor.map_comp_assoc, biproduct.lift_π]
  simp

end Composite

section Summands

variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E]

/-- A map between two objects restricts to an isomorphism of retracts respecting it. -/
theorem isIso_comp_of_retract {V X V' X' : D} (φ : V ⟶ X) [IsIso φ] (r : Retract V' V)
    (r' : Retract X' X) (h : r.r ≫ r.i ≫ φ = φ ≫ r'.r ≫ r'.i) :
    IsIso (r.i ≫ φ ≫ r'.r) := by
  refine ⟨r'.i ≫ inv φ ≫ r.r, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← reassoc_of% h, IsIso.hom_inv_id_assoc, r.retract_assoc, r.retract]
  · simp only [Category.assoc]
    rw [reassoc_of% h, IsIso.inv_hom_id_assoc, r'.retract_assoc, r'.retract]

variable {F : D ⥤ E} {R : E ⥤ D} (adj : F ⊣ R)

include adj

/-- The right adjoint carries an endomorphism of the identity to the one the left adjoint carries
to it. -/
theorem map_endomorphism_of_commutes (e : 𝟭 D ⟶ 𝟭 D) (e' : 𝟭 E ⟶ 𝟭 E)
    (h : ∀ Z, F.map (e.app Z) = e'.app (F.obj Z)) (Y : E) :
    R.map (e'.app Y) = e.app (R.obj Y) := by
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [adj.homEquiv_counit, adj.homEquiv_counit, h]
  exact (adj.counit.naturality _).trans (e'.naturality (adj.counit.app Y))

variable {A : Type u''} [Category.{v''} A] (H : D ⥤ A)

/-- The adjunct of a map between summands, seen on `H`, is invertible when that of the map is. -/
theorem isIso_homology_homEquiv_of_retract {V V' : D} {X X' : E} (ψ : F.obj V ⟶ X)
    [IsIso (H.map (adj.homEquiv V X ψ))] (r : Retract V' V) (r' : Retract X' X)
    (h : F.map (r.r ≫ r.i) ≫ ψ = ψ ≫ r'.r ≫ r'.i) :
    IsIso (H.map (adj.homEquiv V' X' (F.map r.i ≫ ψ ≫ r'.r))) := by
  have hφ : r.r ≫ r.i ≫ adj.homEquiv V X ψ = adj.homEquiv V X ψ ≫ R.map r'.r ≫ R.map r'.i := by
    rw [← Category.assoc, ← adj.homEquiv_naturality_left, h, adj.homEquiv_naturality_right,
      R.map_comp]
  have h' : (r.map H).r ≫ (r.map H).i ≫ H.map (adj.homEquiv V X ψ) =
      H.map (adj.homEquiv V X ψ) ≫ ((r'.map R).map H).r ≫ ((r'.map R).map H).i := by
    simp only [Retract.map_r, Retract.map_i, ← Functor.map_comp, hφ]
  have := isIso_comp_of_retract _ (r.map H) ((r'.map R).map H) h'
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  simpa using this

end Summands

end LanglandsSatake

end
