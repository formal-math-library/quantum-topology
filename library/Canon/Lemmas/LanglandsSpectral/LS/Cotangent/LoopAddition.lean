import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibreProductComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearFunctors
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.TensorComponents
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Loops with components given by a tensor product

When the loops at a section of a left fibration over a category have the components `M ⊗ V` on
objects `T V`, naturally in `V`, composition of loops is the addition of `M ⊗ V`.  Hence the
boundaries in a fibre product by paths at two sections are a cokernel.

## Main results

* `LanglandsSpectral.loopAtSection_eq_comp_iff_eq_add`.
* `LanglandsSpectral.π₀_mk_gluingBoundary_eq_iff_sub_mem`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat TensorProduct
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

variable {K : Type u} [CommRing K] {C : Type (u + 1)} [Category.{u} C]
  {T : ModuleCat.{u} K ⥤ C} {W : Over (nerve C : SSet.{u + 1})}
  {s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ W} {M : ModuleCat.{u} K}
  {φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct s s) (T.obj V))}

/-- **Composition of loops is addition.** -/
theorem loopAtSection_eq_comp_iff_eq_add (hW : leftFibrations W.hom)
    (hφ : IsTensorComponents T M φ) {V : ModuleCat.{u} K}
    {z₁ z₂ z₃ : (objectFibre (pathFibreProduct s s) (T.obj V)) _⦋0⦌} {t₁ t₂ t₃ : M ⊗[K] V}
    (h₁ : SSet.π₀.mk z₁ = φ V t₁) (h₂ : SSet.π₀.mk z₂ = φ V t₂) (h₃ : SSet.π₀.mk z₃ = φ V t₃) :
    loopAtSection s z₃ = loopAtSection s z₁ ≫ loopAtSection s z₂ ↔ t₃ = t₁ + t₂ := by
  have hB := leftFibrations_id (nerve C : SSet.{u + 1})
  have hP := pathFibreProduct.leftFibrations_hom s s hB hB hW
  have := fun b => InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have same := fun {b : (nerve C : SSet.{u + 1}) _⦋0⦌}
      {z z' : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌} =>
    π₀_mk_eq_iff_loopAtSection s hW (z := z) (z' := z')
  choose rep hrep using fun (U : ModuleCat.{u} K) (a : M ⊗[K] U) =>
    SSet.π₀.mk_surjective (φ U a)
  choose op' hop using fun (U : ModuleCat.{u} K) (a c : M ⊗[K] U) =>
    exists_loopAtSection_eq s (loopAtSection s (rep U a) ≫ loopAtSection s (rep U c))
  let m (U : ModuleCat.{u} K) (a c : M ⊗[K] U) : M ⊗[K] U :=
    (φ U).symm (SSet.π₀.mk (op' U a c))
  -- the operation on representatives
  have hm : ∀ {U : ModuleCat.{u} K} {z z' z'' : (objectFibre (pathFibreProduct s s) (T.obj U)) _⦋0⦌}
      {a c : M ⊗[K] U}, SSet.π₀.mk z = φ U a → SSet.π₀.mk z' = φ U c →
      (loopAtSection s z'' = loopAtSection s z ≫ loopAtSection s z' ↔
        SSet.π₀.mk z'' = φ U (m U a c)) := by
    intro U z z' z'' a c hz hz'
    rw [same.1 (hz.trans (hrep U a).symm), same.1 (hz'.trans (hrep U c).symm),
      Equiv.apply_symm_apply, same, hop]
  have hnat : ∀ (U U' : ModuleCat.{u} K) (f : U ⟶ U') (a c : M ⊗[K] U),
      f.hom.lTensor M (m U a c) = m U' (f.hom.lTensor M a) (f.hom.lTensor M c) := by
    intro U U' f a c
    obtain ⟨x, hx⟩ := Transports.exists_right hP (arrowClass (T.map f)) (rep U a)
    obtain ⟨y, hy⟩ := Transports.exists_right hP (arrowClass (T.map f)) (rep U c)
    obtain ⟨w, hw⟩ := Transports.exists_right hP (arrowClass (T.map f)) (op' U a c)
    refine (φ U').injective (Eq.trans ?_ ((hm (hφ U U' f a _ x (hrep U a) hx)
      (hφ U U' f c _ y (hrep U c) hy)).1 (loopAtSection_comp_of_transports s hW hx hy hw
        (hop U a c))))
    exact (hφ U U' f _ _ w (((φ U).apply_symm_apply _).symm) hw).symm
  -- the trivial loop is zero
  have hone : ∀ (U : ModuleCat.{u} K) (z : (objectFibre (pathFibreProduct s s) (T.obj U)) _⦋0⦌),
      loopAtSection s z = 𝟙 _ → SSet.π₀.mk z = φ U 0 := by
    intro U z hz
    obtain ⟨w, hw⟩ := Transports.exists_right hP (arrowClass (T.map (0 : U ⟶ U))) z
    obtain ⟨a, ha⟩ := (φ U).surjective (SSet.π₀.mk z)
    have hcls := loopAtSection_comp_of_transports s hW hw hw hw
      (by rw [hz]; exact (Category.comp_id _).symm)
    have := HigherCat.isIso_of_kanComplex (loopAtSection s w)
    have hid : loopAtSection s w = 𝟙 _ :=
      (cancel_epi (loopAtSection s w)).1 (hcls.symm.trans (Category.comp_id _).symm)
    rw [same.2 (hz.trans hid.symm), hφ U U 0 a z w ha.symm hw, ModuleCat.hom_zero,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hl : ∀ (U : ModuleCat.{u} K) (c : M ⊗[K] U), m U 0 c = c := by
    intro U c
    obtain ⟨z, hz⟩ := exists_loopAtSection_eq s
      (b := objectVertex (T.obj U)) (𝟙 (HigherCat.hoVertex (sectionValue s _)))
    refine (φ U).injective (Eq.trans ?_ (hrep U c))
    exact ((hm (hone U z hz) (hrep U c)).1 (by rw [hz]; exact (Category.id_comp _).symm)).symm
  have hr : ∀ (U : ModuleCat.{u} K) (c : M ⊗[K] U), m U c 0 = c := by
    intro U c
    obtain ⟨z, hz⟩ := exists_loopAtSection_eq s
      (b := objectVertex (T.obj U)) (𝟙 (HigherCat.hoVertex (sectionValue s _)))
    refine (φ U).injective (Eq.trans ?_ (hrep U c))
    exact ((hm (hrep U c) (hone U z hz)).1 (by rw [hz]; exact (Category.comp_id _).symm)).symm
  rw [hm h₁ h₂, h₃, (φ V).injective.eq_iff, eq_add_of_natural_of_unit M m hnat hl hr]

variable {X U : Over (nerve C : SSet.{u + 1})} {f : X ⟶ W} {g : U ⟶ W}
  {t : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ X} {t' : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ U}
  {M₁ M₂ : ModuleCat.{u} K}
  {φ₁ : ∀ V : ModuleCat.{u} K,
    M₁ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct t t) (T.obj V))}
  {φ₂ : ∀ V : ModuleCat.{u} K,
    M₂ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct t' t') (T.obj V))}
  {ρ₁ : M₁ ⟶ M} {ρ₂ : M₂ ⟶ M}

/-- **Boundaries are a cokernel**: two of them are in one component exactly when their elements
differ by images of the loops at the two sections. -/
theorem π₀_mk_gluingBoundary_eq_iff_sub_mem (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hW : leftFibrations W.hom) (h : t ≫ f = s) (h' : t' ≫ g = s)
    (hφ : IsTensorComponents T M φ)
    (hρ₁ : IsTensorComponentsMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) f
      (h.trans (Category.id_comp s).symm) (h.trans (Category.id_comp s).symm)) ρ₁ φ₁ φ)
    (hρ₂ : IsTensorComponentsMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) g
      (h'.trans (Category.id_comp s).symm) (h'.trans (Category.id_comp s).symm)) ρ₂ φ₂ φ)
    {V : ModuleCat.{u} K} {l l' : (objectFibre (pathFibreProduct s s) (T.obj V)) _⦋0⦌}
    {a a' : M ⊗[K] V} (hl : SSet.π₀.mk l = φ V a) (hl' : SSet.π₀.mk l' = φ V a') :
    SSet.π₀.mk ((overFibreMap (gluingBoundary h h') (objectVertex (T.obj V))).app _ l) =
        SSet.π₀.mk ((overFibreMap (gluingBoundary h h') (objectVertex (T.obj V))).app _ l') ↔
      a - a' ∈ LinearMap.range (ρ₁.hom.rTensor V) ⊔ LinearMap.range (ρ₂.hom.rTensor V) := by
  have := fun b => InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have val₁ : ∀ (z : (objectFibre (pathFibreProduct t t) (T.obj V)) _⦋0⦌) c,
      SSet.π₀.mk z = φ₁ V c → SSet.π₀.mk ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) f
        (h.trans (Category.id_comp s).symm) (h.trans (Category.id_comp s).symm))
          (objectVertex (T.obj V))).app _ z) = φ V (ρ₁.hom.rTensor V c) := fun z c hz => by
    rw [← hρ₁, ← hz, SSet.mapπ₀_mk]
  have val₂ : ∀ (z : (objectFibre (pathFibreProduct t' t') (T.obj V)) _⦋0⦌) c,
      SSet.π₀.mk z = φ₂ V c → SSet.π₀.mk ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) g
        (h'.trans (Category.id_comp s).symm) (h'.trans (Category.id_comp s).symm))
          (objectVertex (T.obj V))).app _ z) = φ V (ρ₂.hom.rTensor V c) := fun z c hz => by
    rw [← hρ₂, ← hz, SSet.mapπ₀_mk]
  rw [π₀_mk_gluingBoundary_eq_iff h h' hW hX hU]
  -- both composites have the class of one loop
  have key : ∀ z z' c c', SSet.π₀.mk z = φ₁ V c → SSet.π₀.mk z' = φ₂ V c' →
      (loopAtSection s l ≫ loopAtSection s ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) g
        (h'.trans (Category.id_comp s).symm) (h'.trans (Category.id_comp s).symm))
          (objectVertex (T.obj V))).app _ z') =
        loopAtSection s ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) f
          (h.trans (Category.id_comp s).symm) (h.trans (Category.id_comp s).symm))
            (objectVertex (T.obj V))).app _ z) ≫ loopAtSection s l' ↔
        a + ρ₂.hom.rTensor V c' = ρ₁.hom.rTensor V c + a') := by
    intro z z' c c' hz hz'
    obtain ⟨w, hw⟩ := SSet.π₀.mk_surjective (φ V (a + ρ₂.hom.rTensor V c'))
    rw [← (loopAtSection_eq_comp_iff_eq_add hW hφ hl (val₂ z' c' hz') hw).2 rfl]
    exact loopAtSection_eq_comp_iff_eq_add hW hφ (val₁ z c hz) hl' hw
  constructor
  · rintro ⟨z, z', e⟩
    obtain ⟨c, hc⟩ := (φ₁ V).surjective (SSet.π₀.mk z)
    obtain ⟨c', hc'⟩ := (φ₂ V).surjective (SSet.π₀.mk z')
    have e' := (key z z' c c' hc.symm hc'.symm).1 e
    rw [show a - a' = ρ₁.hom.rTensor V c + -ρ₂.hom.rTensor V c' by
      rw [← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, e'],
      Submodule.mem_sup]
    exact ⟨_, ⟨c, rfl⟩, _, neg_mem ⟨c', rfl⟩, rfl⟩
  · intro hmem
    obtain ⟨_, ⟨c, rfl⟩, y, hy, e⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c', hc'⟩ := neg_mem hy
    obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (φ₁ V c)
    obtain ⟨z', hz'⟩ := SSet.π₀.mk_surjective (φ₂ V c')
    refine ⟨z, z', (key z z' c c' hz hz').2 ?_⟩
    rw [hc', ← sub_eq_sub_iff_add_eq_add, ← e, sub_neg_eq_add]

end LanglandsSpectral

end
