import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.TensorComponents
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# The legs of the components of a gluing

When the components of the three fibrations under a gluing are tensor products, the pairs of
components of the legs with one image form the kernel of the difference tensored with the
argument, and every such pair comes from a component of the gluing.

## Main definitions

* `LanglandsSpectral.legsDifference`.

## Main results

* `LanglandsSpectral.eq_zero_of_sectionValue`: the values of a section are zero.
* `LanglandsSpectral.exists_natural_legs_of_gluing`: the map to the kernel is onto.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat TensorProduct
open HigherCat (IsHomotopyPullback hoPullback)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

variable {K : Type u} [CommRing K] {C : Type (u + 1)} [Category.{u} C]
  {T : ModuleCat.{u} K ⥤ C}

/-- The components of the values of a section are natural. -/
theorem componentsFunctor_map_sectionValue {D : Over (nerve C : SSet.{u + 1})}
    (hD : leftFibrations D.hom) (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D) {x y : C}
    (f : x ⟶ y) :
    (componentsFunctor hD).map f (SSet.π₀.mk (sectionValue s (objectVertex x))) =
      SSet.π₀.mk (sectionValue s (objectVertex y)) := by
  have hB := leftFibrations_id (nerve C : SSet.{u + 1})
  obtain ⟨z, hz⟩ := Transports.exists_right hB (arrowClass f) (identityFibrePoint (objectVertex x))
  rw [eq_identityFibrePoint z] at hz
  exact componentsFunctor_map_mk hD f (hz.map s)

/-- **The values of a section are zero.** -/
theorem eq_zero_of_sectionValue {D : Over (nerve C : SSet.{u + 1})} (hD : leftFibrations D.hom)
    (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D) {M : ModuleCat.{u} K}
    {φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ SSet.π₀ (objectFibre D (T.obj V))}
    (hφ : IsTensorComponents T M φ) (V : ModuleCat.{u} K) :
    φ V 0 = SSet.π₀.mk (sectionValue s (objectVertex (T.obj V))) := by
  obtain ⟨t, ht⟩ := (φ V).surjective (SSet.π₀.mk (sectionValue s (objectVertex (T.obj V))))
  have h := hφ.map_apply hD (0 : V ⟶ V) t
  rw [ht] at h
  refine Eq.trans ?_ (h.symm.trans (componentsFunctor_map_sectionValue hD s (T.map (0 : V ⟶ V))))
  simp

variable {D X U W : Over (nerve C : SSet.{u + 1})} {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W}
  {g : U ⟶ W} {M₁ M₂ M : ModuleCat.{u} K}

/-- The difference of two maps, on the pairs. -/
abbrev legsDifference (σ₁ : M₁ ⟶ M) (σ₂ : M₂ ⟶ M) : M₁ × M₂ →ₗ[K] M :=
  σ₁.hom.coprod (-σ₂.hom)

/-- The two entries of a tensor with pairs have one image exactly when the difference of the
tensor is zero. -/
theorem rTensor_legsDifference_eq_zero_iff (σ₁ : M₁ ⟶ M) (σ₂ : M₂ ⟶ M) {V : ModuleCat.{u} K}
    (t : (M₁ × M₂) ⊗[K] V) :
    (legsDifference σ₁ σ₂).rTensor V t = 0 ↔
      σ₁.hom.rTensor V ((TensorProduct.prodLeft K K M₁ M₂ V t).1) =
        σ₂.hom.rTensor V ((TensorProduct.prodLeft K K M₁ M₂ V t).2) := by
  have h : (legsDifference σ₁ σ₂).rTensor V t =
      σ₁.hom.rTensor V ((TensorProduct.prodLeft K K M₁ M₂ V t).1) -
        σ₂.hom.rTensor V ((TensorProduct.prodLeft K K M₁ M₂ V t).2) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy]; abel
    | tmul m v =>
      obtain ⟨m₁, m₂⟩ := m
      simp [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.neg_tmul]
  rw [h, sub_eq_zero]

variable {φ₁ : ∀ V : ModuleCat.{u} K, M₁ ⊗[K] V ≃ SSet.π₀ (objectFibre X (T.obj V))}
  {φ₂ : ∀ V : ModuleCat.{u} K, M₂ ⊗[K] V ≃ SSet.π₀ (objectFibre U (T.obj V))}
  {φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ SSet.π₀ (objectFibre W (T.obj V))}
  {σ₁ : M₁ ⟶ M} {σ₂ : M₂ ⟶ M}

/-- **The legs**: the pairs of components of the legs of a component of a gluing are the elements
of the kernel of the difference, naturally, and each one occurs. -/
theorem exists_natural_legs_of_gluing (hK : IsField K) (h : a ≫ f = c ≫ g)
    (hsq : ∀ V : ModuleCat.{u} K, IsHomotopyPullback (overFibreMap a (objectVertex (T.obj V)))
      (overFibreMap c (objectVertex (T.obj V))) (overFibreMap f (objectVertex (T.obj V)))
      (overFibreMap g (objectVertex (T.obj V))))
    (hD : leftFibrations D.hom) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (hφ₁ : IsTensorComponents T M₁ φ₁)
    (hφ₂ : IsTensorComponents T M₂ φ₂) (hσ₁ : IsTensorComponentsMap f σ₁ φ₁ φ)
    (hσ₂ : IsTensorComponentsMap g σ₂ φ₂ φ) :
    ∃ p : ∀ V : ModuleCat.{u} K, SSet.π₀ (objectFibre D (T.obj V)) →
        (LinearMap.ker (legsDifference σ₁ σ₂)) ⊗[K] V,
      (∀ (V V' : ModuleCat.{u} K) (r : V ⟶ V') (z : SSet.π₀ (objectFibre D (T.obj V))),
        p V' ((componentsFunctor hD).map (T.map r) z) = r.hom.lTensor _ (p V z)) ∧
      (∀ V, Function.Surjective (p V)) ∧
      ∀ V z z', p V z = p V z' ↔
        SSet.mapπ₀ (overFibreMap a (objectVertex (T.obj V))) z =
            SSet.mapπ₀ (overFibreMap a (objectVertex (T.obj V))) z' ∧
          SSet.mapπ₀ (overFibreMap c (objectVertex (T.obj V))) z =
            SSet.mapπ₀ (overFibreMap c (objectVertex (T.obj V))) z' := by
  let := hK.toField
  let N := LinearMap.ker (legsDifference σ₁ σ₂)
  let J (V : ModuleCat.{u} K) : N ⊗[K] V →ₗ[K] (M₁ × M₂) ⊗[K] V := N.subtype.rTensor V
  have hJ : ∀ V, Function.Injective (J V) := fun V =>
    Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype
  have hex : ∀ V : ModuleCat.{u} K, Function.Exact (J V) ((legsDifference σ₁ σ₂).rTensor V) :=
    fun V => Module.Flat.rTensor_exact V (LinearMap.exact_subtype_ker_map _)
  let A (V : ModuleCat.{u} K) := SSet.mapπ₀ (overFibreMap a (objectVertex (T.obj V)))
  let B (V : ModuleCat.{u} K) := SSet.mapπ₀ (overFibreMap c (objectVertex (T.obj V)))
  let P (V : ModuleCat.{u} K) := TensorProduct.prodLeft K K M₁ M₂ V
  have hcomm : ∀ V z, SSet.mapπ₀ (overFibreMap f (objectVertex (T.obj V))) (A V z) =
      SSet.mapπ₀ (overFibreMap g (objectVertex (T.obj V))) (B V z) := by
    intro V z
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
    simp only [A, B, SSet.mapπ₀_mk]
    rw [overFibreMap_app_comp a f h x, overFibreMap_app_comp c g rfl x]
  have hmem : ∀ (V : ModuleCat.{u} K) (z : SSet.π₀ (objectFibre D (T.obj V))),
      ∃ n, J V n = (P V).symm ((φ₁ V).symm (A V z), (φ₂ V).symm (B V z)) := by
    intro V z
    refine (hex V _).1 ((rTensor_legsDifference_eq_zero_iff σ₁ σ₂ _).2 ?_)
    rw [LinearEquiv.apply_symm_apply]
    refine (φ V).injective ?_
    rw [← hσ₁ V, ← hσ₂ V, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hcomm]
  choose p hp using hmem
  have hp₁ : ∀ V z, φ₁ V (P V (J V (p V z))).1 = A V z := fun V z => by
    rw [hp, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hp₂ : ∀ V z, φ₂ V (P V (J V (p V z))).2 = B V z := fun V z => by
    rw [hp, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨p, fun V V' r z => ?_, fun V n => ?_, fun V z z' => ?_⟩
  · refine hJ V' ((P V').injective ?_)
    have hnat : ∀ t : N ⊗[K] V, P V' (J V' (r.hom.lTensor N t)) =
        (r.hom.lTensor M₁ (P V (J V t)).1, r.hom.lTensor M₂ (P V (J V t)).2) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp [Prod.zero_eq_mk]
      | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
      | tmul m v =>
        obtain ⟨⟨m₁, m₂⟩, hm⟩ := m
        simp [P, J]
    rw [hnat]
    refine Prod.ext ((φ₁ V').injective ?_) ((φ₂ V').injective ?_)
    · exact ((hp₁ V' _).trans
        (NatTrans.naturality_apply (componentsMap hD hX a) (T.map r) z)).trans
        ((congrArg ((componentsFunctor hX).map (T.map r)) (hp₁ V z).symm).trans
          (hφ₁.map_apply hX r _))
    · exact ((hp₂ V' _).trans
        (NatTrans.naturality_apply (componentsMap hD hU c) (T.map r) z)).trans
        ((congrArg ((componentsFunctor hU).map (T.map r)) (hp₂ V z).symm).trans
          (hφ₂.map_apply hU r _))
  · obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective (φ₁ V (P V (J V n)).1)
    obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective (φ₂ V (P V (J V n)).2)
    have he := (rTensor_legsDifference_eq_zero_iff σ₁ σ₂ _).1 ((hex V _).2 ⟨n, rfl⟩)
    obtain ⟨z, hz₁, hz₂⟩ := exists_π₀_mk_of_gluing (hsq V) hX hU hW (x := x) (y := y) (by
      rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hx, hy, hσ₁ V, hσ₂ V]
      exact congrArg (φ V) he)
    refine ⟨SSet.π₀.mk z, hJ V ((P V).injective (Prod.ext ((φ₁ V).injective ?_)
      ((φ₂ V).injective ?_)))⟩
    · rw [hp₁]; exact ((SSet.mapπ₀_mk _ z).trans hz₁).trans hx
    · rw [hp₂]; exact ((SSet.mapπ₀_mk _ z).trans hz₂).trans hy
  · refine ⟨fun e => ?_, fun ⟨e₁, e₂⟩ => hJ V ?_⟩
    · exact ⟨((hp₁ V z).symm.trans (by rw [e])).trans (hp₁ V z'),
        ((hp₂ V z).symm.trans (by rw [e])).trans (hp₂ V z')⟩
    · rw [hp, hp]
      simp only [A, B, e₁, e₂]

end LanglandsSpectral

end
