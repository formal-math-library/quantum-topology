import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Preadditive.LiftToFinset

/-!
# Exactness at a coproduct is tested on finite partial coproducts

In a Grothendieck abelian category a short complex whose middle term is a small coproduct is
exact as soon as the cycles supported on finitely many summands are boundaries.

## Main results

* `CategoryTheory.ShortComplex.exact_of_forall_finset`
-/

universe w t v u

open CategoryTheory Limits CoproductsFromFiniteFiltered

namespace CategoryTheory.ShortComplex

attribute [local instance] IsFiltered.isConnected

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

private lemma exact_of_forall_cycles {J : Type w} [SmallCategory J] [IsFiltered J]
    (S : ShortComplex A) {F : J ⥤ A} (ι : ∀ j, F.obj j ⟶ S.X₂)
    (w : ∀ ⦃i j : J⦄ (f : i ⟶ j), F.map f ≫ ι j = ι i)
    (hc : IsColimit (Cocone.mk S.X₂
      { app := ι, naturality := fun _ _ f ↦ (w f).trans (Category.comp_id _).symm } : Cocone F))
    (h : ∀ (j : J) ⦃Z : A⦄ (z : Z ⟶ F.obj j), z ≫ ι j ≫ S.g = 0 →
      z ≫ ι j ≫ cokernel.π S.f = 0) :
    S.Exact := by
  let η : F ⟶ (Functor.const _).obj S.X₃ :=
    { app := fun j ↦ ι j ≫ S.g
      naturality := fun i j f ↦
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.g) (w f)).trans
          (Category.comp_id _).symm) }
  let T : ShortComplex (J ⥤ A) := ShortComplex.mk (kernel.ι η) η (kernel.condition η)
  have hT : T.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel η)
  let d : Cocone T.X₁ := colimit.cocone T.X₁
  have hd : IsColimit d := colimit.isColimit T.X₁
  let c : Cocone F := Cocone.mk S.X₂
    { app := ι, naturality := fun _ _ g ↦ (w g).trans (Category.comp_id _).symm }
  let f : d.pt ⟶ S.X₂ := hd.desc ((Cocone.precompose (kernel.ι η)).obj c)
  have hf : ∀ j, d.ι.app j ≫ f = (kernel.ι η).app j ≫ ι j := fun j ↦ hd.fac _ j
  have hE := colim.exact_mapShortComplex (S := T) hT hd hc (isColimitConstCocone J S.X₃)
    f S.g hf (fun j ↦ (Category.comp_id _).symm)
  have hzero : f ≫ cokernel.π S.f = 0 := hd.hom_ext fun j ↦ by
    rw [← Category.assoc, hf, Category.assoc, comp_zero]
    exact h j _ (NatTrans.congr_app (kernel.condition η) j)
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z z hz
  obtain ⟨Z', π, _, x, hx⟩ := hE.exact_up_to_refinements z hz
  refine (Limits.CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (cokernelIsCokernel S.f) z).1 ?_
  have hx' : π ≫ z = x ≫ f := hx
  have h2 : π ≫ z ≫ cokernel.π S.f = π ≫ 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cokernel.π S.f) hx').trans
      ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hzero).trans
        (comp_zero.trans comp_zero.symm))))
  exact (cancel_epi π).1 h2

/-- A short complex whose middle term is a small coproduct is exact if the cycles supported on
finitely many summands are boundaries up to refinements. -/
theorem exact_of_forall_finset {I : Type t} [Small.{w} I] {X : I → A} (S : ShortComplex A)
    {ι : ∀ i, X i ⟶ S.X₂} (hι : IsColimit (Cofan.mk S.X₂ ι))
    (h : ∀ (s : Finset I) ⦃Z : A⦄ (z : ∀ i : s, Z ⟶ X i.1), (∑ i : s, z i ≫ ι i.1) ≫ S.g = 0 →
      ∃ (Z' : A) (π : Z' ⟶ Z) (_ : Epi π) (x : Z' ⟶ S.X₁),
        π ≫ ∑ i : s, z i ≫ ι i.1 = x ≫ S.f) :
    S.Exact := by
  classical
  let σ : I ≃ Shrink.{w} I := equivShrink I
  let X' : Shrink.{w} I → A := fun j ↦ X (σ.symm j)
  let hι' : IsColimit (Cofan.mk S.X₂ fun j ↦ ι (σ.symm j)) :=
    (IsColimit.whiskerEquivalence hι (Discrete.equivalence σ.symm)).ofIsoColimit
      (Cocone.ext (Iso.refl _))
  let e : ∐ X' ≅ S.X₂ := (coproductIsCoproduct X').coconePointUniqueUpToIso hι'
  have he : ∀ j, Sigma.ι X' j ≫ e.hom = ι (σ.symm j) := fun j ↦
    (coproductIsCoproduct X').comp_coconePointUniqueUpToIso_hom hι' ⟨j⟩
  refine exact_of_forall_cycles S (F := liftToFinsetObj (Discrete.functor X'))
    (fun s ↦ Sigma.desc fun i ↦ ι (σ.symm i.1.as))
    (fun s t f ↦ Sigma.hom_ext _ _ fun i ↦ by
      erw [Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_desc])
    ((isColimitFiniteSubproductsCocone X').ofIsoColimit (Cocone.ext e fun s ↦
      Sigma.hom_ext _ _ fun i ↦ by
        erw [Sigma.ι_desc_assoc, Sigma.ι_desc]
        exact he _))
    (fun s Z z hz ↦ ?_)
  change Z ⟶ ∐ fun i : s ↦ X' i.1.as at z
  let τ : Discrete (Shrink.{w} I) ↪ I :=
    ⟨fun j ↦ σ.symm j.as, fun _ _ hab ↦ Discrete.ext (σ.symm.injective hab)⟩
  let ψ : (∐ fun i : s ↦ X' i.1.as) ≅ ⨁ fun i : s ↦ X' i.1.as :=
    (biproduct.isoCoproduct _).symm
  let comp : ∀ i : s, Z ⟶ X' i.1.as := fun i ↦ z ≫ ψ.hom ≫ biproduct.π _ i
  have hsum : z ≫ Sigma.desc (fun i : s ↦ ι (σ.symm i.1.as)) = ∑ i : s, comp i ≫ ι (τ i.1) := by
    have : z = ∑ i : s, comp i ≫ Sigma.ι (fun i : s ↦ X' i.1.as) i := by
      rw [← cancel_mono ψ.hom]
      simp only [comp, Preadditive.sum_comp, Category.assoc]
      simp only [ψ, Iso.symm_hom, biproduct.isoCoproduct_inv, Sigma.ι_desc]
      rw [← Preadditive.comp_sum, ← Preadditive.comp_sum]
      have htot : ∑ j : s, biproduct.π (fun i : s ↦ X' i.1.as) j ≫ biproduct.ι (fun i : s ↦ X' i.1.as) j =
          𝟙 (⨁ fun i : s ↦ X' i.1.as) := biproduct.hom_ext' _ _ fun k ↦ by
        rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single k]
        · simp
        · intro b _ hb
          rw [biproduct.ι_π_ne_assoc _ (Ne.symm hb), zero_comp]
        · simp
      rw [htot, Category.comp_id]
    conv_lhs => rw [this]
    simp [Preadditive.sum_comp, τ, X']
    rfl
  let E : s ≃ (s.map τ : Finset I) := Equiv.ofBijective
    (fun i ↦ ⟨τ i.1, Finset.mem_map_of_mem τ i.2⟩)
    ⟨fun a b hab ↦ Subtype.ext (τ.injective (congrArg Subtype.val hab)), fun y ↦ by
      obtain ⟨a, ha, hay⟩ := Finset.mem_map.1 y.2
      exact ⟨⟨a, ha⟩, Subtype.ext hay⟩⟩
  let zz : ∀ i : (s.map τ : Finset I), Z ⟶ X i.1 := fun i ↦
    comp (E.symm i) ≫ eqToHom (congrArg (fun a ↦ X a.1) (E.apply_symm_apply i))
  have hzz : ∑ i : (s.map τ : Finset I), zz i ≫ ι i.1 = ∑ i : s, comp i ≫ ι (τ i.1) := by
    refine (Equiv.sum_comp E fun i ↦ zz i ≫ ι i.1).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have key : ∀ (a b : s) (p : b = a),
        (comp b ≫ eqToHom (congrArg (fun a : s ↦ X (τ a.1)) p)) ≫ ι (τ a.1) =
          comp a ≫ ι (τ a.1) := by
      rintro a b rfl
      simp
    exact key i (E.symm (E i)) (E.symm_apply_apply i)
  have hz' : (∑ i : (s.map τ : Finset I), zz i ≫ ι i.1) ≫ S.g = 0 := by
    rw [hzz]
    exact (congrArg (· ≫ S.g) hsum.symm).trans ((Category.assoc _ _ _).trans hz)
  obtain ⟨Z', π, _, x, hx⟩ := h (s.map τ) zz hz'
  rw [hzz] at hx
  have hx' : π ≫ z ≫ Sigma.desc (fun i : s ↦ ι (σ.symm i.1.as)) = x ≫ S.f :=
    (congrArg (π ≫ ·) hsum).trans hx
  refine (cancel_epi π).1 ?_
  rw [comp_zero]
  calc _ = (π ≫ z ≫ Sigma.desc (fun i : s ↦ ι (σ.symm i.1.as))) ≫ cokernel.π S.f :=
        ((Category.assoc _ _ _).trans (congrArg (π ≫ ·) (Category.assoc _ _ _))).symm
    _ = 0 := by rw [hx', Category.assoc, cokernel.condition, comp_zero]

end CategoryTheory.ShortComplex
