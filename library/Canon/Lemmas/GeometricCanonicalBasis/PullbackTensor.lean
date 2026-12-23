import Canon.Lemmas.GeometricCanonicalBasis.ModulePullback
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Inverse images of presheaves of modules and tensor products

For a functor `F` between categories with finite products that preserves these, the inverse image of
presheaves of modules over presheaves of commutative rings is a monoidal functor. The tensor product
of the free presheaves of modules on two objects is the free one on their product, and the inverse
image takes the free one on `U` to the free one on `F U`; every presheaf of modules is a cokernel of
a map between sums of such.

## Main definitions and results

* `IsFreeOn M m`: the presheaf of modules `M` is free on the section `m`.
* `pushforwardLaxMonoidal`: the direct image is a lax monoidal functor.
* `pullbackMonoidal`: the inverse image is a monoidal functor.
-/

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite MonoidalCategory PresheafOfModules TensorProduct Functor

namespace ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

section Lax

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  {R : Cᵒᵖ ⥤ CommRingCat.{u}} {S : Dᵒᵖ ⥤ CommRingCat.{u}}
  (φ : R ⋙ forget₂ CommRingCat RingCat ⟶ F.op ⋙ S ⋙ forget₂ CommRingCat RingCat)
  (A B : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat))

/-- The map from the tensor product of two direct images to the direct image of the tensor product,
on the sections over an object. -/
def pushforwardTensorApp (U : Cᵒᵖ) :
    MonoidalCategory.tensorObj (C := ModuleCat (R.obj U)) (((pushforward φ).obj A).obj U)
      (((pushforward φ).obj B).obj U) ⟶ ((pushforward φ).obj (A ⊗ B)).obj U :=
  ModuleCat.MonoidalCategory.tensorLift (R := R.obj U)
    (M₁ := ((pushforward φ).obj A).obj U) (M₂ := ((pushforward φ).obj B).obj U)
    (M₃ := ((pushforward φ).obj (A ⊗ B)).obj U)
    (fun a b ↦ (show (A.obj (F.op.obj U) : Type u) from a) ⊗ₜ[S.obj (F.op.obj U)]
      (show (B.obj (F.op.obj U) : Type u) from b))
    (fun _ _ _ ↦ TensorProduct.add_tmul _ _ _)
    (fun r a b ↦ (TensorProduct.smul_tmul' (R := S.obj (F.op.obj U)) (M := A.obj (F.op.obj U))
      (N := B.obj (F.op.obj U)) (show S.obj (F.op.obj U) from (φ.app U).hom r) a b).symm)
    (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _)
    (fun r a b ↦ TensorProduct.tmul_smul (R := S.obj (F.op.obj U)) (M := A.obj (F.op.obj U))
      (N := B.obj (F.op.obj U)) (show S.obj (F.op.obj U) from (φ.app U).hom r) a b)

/-- The map from the tensor product of two direct images to the direct image of the tensor
product. -/
def pushforwardTensor :
    (pushforward φ).obj A ⊗ (pushforward φ).obj B ⟶ (pushforward φ).obj (A ⊗ B) where
  app U := pushforwardTensorApp φ A B U
  naturality _ := ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl

/-- The map from the presheaf of rings to the direct image of the presheaf of rings. -/
def pushforwardUnit : 𝟙_ (PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) ⟶
    (pushforward φ).obj (𝟙_ (PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat))) where
  app U := ModuleCat.homMk ((forget₂ RingCat AddCommGrpCat).map (φ.app U)) fun r ↦ by
    ext m
    exact ((φ.app U).hom.map_mul _ _).symm
  naturality f := by
    ext
    exact ConcreteCategory.congr_hom (φ.naturality f) _

/-- The direct image of presheaves of modules is a lax monoidal functor. -/
@[instance_reducible]
def pushforwardLaxMonoidal : (pushforward.{u} φ).LaxMonoidal where
  ε := pushforwardUnit φ
  μ := pushforwardTensor φ
  μ_natural_left _ _ := by
    ext1
    exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl
  μ_natural_right _ _ := by
    ext1
    exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl
  associativity _ _ _ := by
    ext1
    exact ModuleCat.MonoidalCategory.tensor_ext₃' fun _ _ _ ↦ rfl
  left_unitality _ := by
    ext1
    exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl
  right_unitality _ := by
    ext1
    exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl

end Lax

variable {C : Type (u + 1)} [Category.{u} C]

section Free

variable {R : Cᵒᵖ ⥤ RingCat.{u + 1}}

/-- A presheaf of modules `M` is free on the section `m` over `U` if every section over `U` of a
presheaf of modules is the image of `m` under exactly one morphism from `M`. -/
def IsFreeOn (M : PresheafOfModules.{u + 1} R) {U : C} (m : M.obj (op U)) : Prop :=
  ∀ N : PresheafOfModules.{u + 1} R,
    Function.Bijective fun f : M ⟶ N ↦ (f.app (op U) m : N.obj (op U))

/-- The free presheaf of modules on a representable presheaf is free. -/
theorem isFreeOn_free (U : C) : IsFreeOn ((free R).obj (uliftYoneda.{u + 1}.obj U))
    (freeYonedaEquiv (𝟙 _)) := by
  intro N
  convert (freeYonedaEquiv (M := N) (X := U)).bijective using 2 with f
  have := freeYonedaEquiv_comp (𝟙 _) f
  rw [Category.id_comp] at this
  exact this.symm

/-- Restriction of sections along an identity is the identity. -/
theorem restrictₛₗ_id (M : PresheafOfModules.{u + 1} R) {X : Cᵒᵖ} (m : M.obj X) :
    M.restrictₛₗ (𝟙 X) m = m :=
  ConcreteCategory.congr_hom (M.map_id X) m

variable {M N : PresheafOfModules.{u + 1} R}

/-- Morphisms of presheaves of modules commute with restriction of sections. -/
theorem app_restrictₛₗ (f : M ⟶ N) {X Y : Cᵒᵖ} (i : X ⟶ Y) (m : M.obj X) :
    f.app Y (M.restrictₛₗ i m) = N.restrictₛₗ i (f.app X m) :=
  naturality_apply f i m

variable {U : C} {m : M.obj (op U)} {n : N.obj (op U)}

/-- A morphism that takes a free section to a free section is an isomorphism. -/
theorem IsFreeOn.isIso (hm : IsFreeOn M m) (hn : IsFreeOn N n) (f : M ⟶ N)
    (hf : f.app (op U) m = n) : IsIso f := by
  obtain ⟨g, hg⟩ := (hn M).2 m
  refine ⟨g, (hm M).1 ?_, (hn N).1 ?_⟩
  · change g.app (op U) (f.app (op U) m) = m
    rw [hf]
    exact hg
  · change f.app (op U) (g.app (op U) n) = n
    exact (congrArg (f.app (op U)) hg).trans hf

/-- The sections of a free presheaf of modules over `W` have the restrictions of the free section
along the morphisms from `W` as a basis. -/
theorem IsFreeOn.exists_basis (hm : IsFreeOn M m) (W : C) :
    ∃ b : Module.Basis (W ⟶ U) (R.obj (op W)) (M.obj (op W)), ∀ a, b a = M.map a.op m := by
  obtain ⟨f, hf⟩ := (isFreeOn_free (R := R) U M).2 m
  have := (isFreeOn_free (R := R) U).isIso hm f hf
  let e : (uliftYoneda.{u + 1}.obj U).obj (op W) ≃ (W ⟶ U) := Equiv.ulift
  let b₀ : Module.Basis ((uliftYoneda.{u + 1}.obj U).obj (op W)) (R.obj (op W))
    (((free R).obj (uliftYoneda.{u + 1}.obj U)).obj (op W)) := Finsupp.basisSingleOne
  have : IsIso (f.app (op W)) := inferInstanceAs (IsIso ((evaluation R (op W)).map f))
  refine ⟨(b₀.reindex e).map (asIso (f.app (op W))).toLinearEquiv, fun a ↦ ?_⟩
  have h := naturality_apply f a.op (freeYonedaEquiv (𝟙 _))
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
  refine Eq.trans (congrArg (f.app (op W)) ?_) (h.trans (congrArg (M.map a.op) hf))
  change _ = (((free R).obj (uliftYoneda.{u + 1}.obj U)).map a.op).hom (ModuleCat.freeMk ⟨𝟙 U⟩)
  refine Eq.trans ?_ (ModuleCat.freeDesc_apply _ _).symm
  refine (congrFun Finsupp.coe_basisSingleOne _).trans ?_
  exact congrArg (fun x ↦ ModuleCat.freeMk (R := R.obj (op W))
    (X := (uliftYoneda.{u + 1}.obj U).obj (op W)) ⟨x⟩) (Category.comp_id a).symm

/-- The presheaf of rings is free on the section `1` over a terminal object. -/
theorem isFreeOn_unit {T : C} (hT : IsTerminal T) :
    IsFreeOn (PresheafOfModules.unit R) (U := T) (1 : R.obj (op T)) := by
  intro N
  have h : Function.Bijective fun s : N.sections ↦ s.eval (op T) := by
    refine ⟨fun s t hst ↦ ?_, fun x ↦ ⟨N.sectionsMk (fun X ↦ N.restrictₛₗ (hT.from X.unop).op x)
      fun X Y f ↦ ?_, ?_⟩⟩
    · ext X
      exact (PresheafOfModules.sections_property s (hT.from X.unop).op).symm.trans
        ((congrArg _ hst).trans (PresheafOfModules.sections_property t (hT.from X.unop).op))
    · refine (N.map_comp_apply (hT.from X.unop).op f x).symm.trans (N.congr_map_apply ?_ x)
      exact Quiver.Hom.unop_inj (hT.hom_ext _ _)
    · have h : (hT.from T).op = 𝟙 (op T) := congrArg Quiver.Hom.op (hT.hom_ext _ _)
      exact (N.congr_map_apply h x).trans (restrictₛₗ_id N x)
  exact h.comp (unitHomEquiv N).bijective

/-- A natural transformation between functors on presheaves of modules that preserve colimits is an
isomorphism if it is one at the free presheaves of modules on representable presheaves. -/
theorem isIso_app_of_free {E : Type*} [Category E] {G₁ G₂ : PresheafOfModules.{u + 1} R ⥤ E}
    [PreservesColimitsOfSize.{u + 1, u + 1} G₁] [PreservesColimitsOfSize.{u + 1, u + 1} G₂]
    (τ : G₁ ⟶ G₂) (h : ∀ U : C, IsIso (τ.app ((free R).obj (uliftYoneda.{u + 1}.obj U))))
    (M : PresheafOfModules.{u + 1} R) : IsIso (τ.app M) := by
  have h₁ (ι : Type (u + 1)) (X : ι → C) :
      IsIso (τ.app (∐ fun i ↦ (free R).obj (uliftYoneda.{u + 1}.obj (X i)))) := by
    let K := Discrete.functor fun i ↦ (free R).obj (uliftYoneda.{u + 1}.obj (X i))
    have (i : Discrete ι) : IsIso ((whiskerLeft K τ).app i) := h (X i.as)
    have : IsIso (whiskerLeft K τ) := NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit _ τ _ (colimit.isColimit _)
  obtain ⟨ι, X, π, hπ⟩ := exists_epi_sigma_free M
  obtain ⟨κ, Y, ρ, hρ⟩ := exists_epi_sigma_free (kernel π)
  have hM : IsColimit (CokernelCofork.ofπ (f := ρ ≫ kernel.ι π) π (by simp)) := by
    let T := ShortComplex.mk (ρ ≫ kernel.ι π) π (by simp)
    let T' := ShortComplex.mk (kernel.ι π) π (by simp)
    let ψ : T ⟶ T' := { τ₁ := ρ, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
    have : Epi ψ.τ₁ := hρ
    exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2
      (T'.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel
  let K := parallelPair (ρ ≫ kernel.ι π) 0
  have (i : WalkingParallelPair) : IsIso ((whiskerLeft K τ).app i) := by
    rcases i with _ | _
    · exact h₁ κ Y
    · exact h₁ ι X
  have : IsIso (whiskerLeft K τ) := NatIso.isIso_of_isIso_app _
  have : PreservesFiniteColimits G₁ := PreservesColimitsOfSize.preservesFiniteColimits G₁
  have : PreservesFiniteColimits G₂ := PreservesColimitsOfSize.preservesFiniteColimits G₂
  exact isIso_app_coconePt_of_preservesColimit _ τ _ hM

end Free

section Tensor

variable {R : Cᵒᵖ ⥤ CommRingCat.{u + 1}}
  {M N : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)} {U V P : C}
  {m : M.obj (op U)} {n : N.obj (op V)}

/-- The section `m ⊗ n` of a tensor product of presheaves of modules. -/
def tmulSection (m : M.obj (op P)) (n : N.obj (op P)) : (M ⊗ N).obj (op P) :=
  (show (M.obj (op P) : Type (u + 1)) from m) ⊗ₜ[R.obj (op P)]
    (show (N.obj (op P) : Type (u + 1)) from n)

/-- The restriction of a section `m ⊗ n`. -/
theorem restrictₛₗ_tmulSection {W : C} (c : W ⟶ P) (m : M.obj (op P)) (n : N.obj (op P)) :
    (M ⊗ N).restrictₛₗ c.op (tmulSection m n) =
      tmulSection (M.restrictₛₗ c.op m) (N.restrictₛₗ c.op n) :=
  rfl

/-- The tensor product of the free presheaves of modules on `U` and on `V` is the free one on
their product. -/
theorem IsFreeOn.tensor (hm : IsFreeOn M m) (hn : IsFreeOn N n) {p : P ⟶ U} {q : P ⟶ V}
    (h : IsLimit (BinaryFan.mk p q)) :
    IsFreeOn (M ⊗ N) (tmulSection (M.restrictₛₗ p.op m) (N.restrictₛₗ q.op n)) := by
  choose b hb using hm.exists_basis
  choose b' hb' using hn.exists_basis
  let t := tmulSection (M.restrictₛₗ p.op m) (N.restrictₛₗ q.op n)
  let l {W : C} (a : W ⟶ U) (a' : W ⟶ V) : W ⟶ P := (BinaryFan.IsLimit.lift' h a a').1
  have hl {W : C} (a : W ⟶ U) (a' : W ⟶ V) : l a a' ≫ p = a :=
    (BinaryFan.IsLimit.lift' h a a').2.1
  have hl' {W : C} (a : W ⟶ U) (a' : W ⟶ V) : l a a' ≫ q = a' :=
    (BinaryFan.IsLimit.lift' h a a').2.2
  have hmul {W : C} (a : W ⟶ U) (a' : W ⟶ V) : tmulSection (show M.obj (op W) from b W a)
      (show N.obj (op W) from b' W a') = (M ⊗ N).restrictₛₗ (l a a').op t := by
    have h₁ : b W a = M.restrictₛₗ (l a a').op (M.restrictₛₗ p.op m) := by
      rw [hb]
      conv_lhs => rw [← hl a a', op_comp]
      exact M.map_comp_apply p.op (l a a').op m
    have h₂ : b' W a' = N.restrictₛₗ (l a a').op (N.restrictₛₗ q.op n) := by
      rw [hb']
      conv_lhs => rw [← hl' a a', op_comp]
      exact N.map_comp_apply q.op (l a a').op n
    rw [restrictₛₗ_tmulSection, ← h₁, ← h₂]
  let B (W : C) := Module.Basis.tensorProduct (R := R.obj (op W)) (S := R.obj (op W))
    (M := (M.obj (op W) : Type (u + 1))) (N := (N.obj (op W) : Type (u + 1))) (b W) (b' W)
  have hB (W : C) (i : (W ⟶ U) × (W ⟶ V)) :
      B W i = (M ⊗ N).restrictₛₗ (l i.1 i.2).op t :=
    (Module.Basis.tensorProduct_apply _ _ _ _).trans (hmul i.1 i.2)
  refine fun Q ↦ ⟨fun f g hfg ↦ ?_, fun x ↦ ?_⟩
  · refine PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext ?_
    refine (B W.unop).ext fun i ↦ ?_
    rw [hB]
    refine (app_restrictₛₗ f _ _).trans (Eq.trans ?_ (app_restrictₛₗ g _ _).symm)
    exact congrArg (Q.restrictₛₗ _) hfg
  · let f (W : C) := (B W).constr (R.obj (op W)) (M' := (Q.obj (op W) : Type (u + 1)))
      fun i ↦ Q.restrictₛₗ (l i.1 i.2).op x
    have hf {W : C} (c : W ⟶ P) : f W ((M ⊗ N).restrictₛₗ c.op t) = Q.restrictₛₗ c.op x := by
      obtain ⟨i, rfl⟩ : ∃ i : (W ⟶ U) × (W ⟶ V), l i.1 i.2 = c :=
        ⟨(c ≫ p, c ≫ q), BinaryFan.IsLimit.hom_ext h (hl _ _) (hl' _ _)⟩
      exact (congrArg (f W) (hB W i).symm).trans ((B W).constr_basis _ _ i)
    refine ⟨{ app := fun W ↦ ModuleCat.ofHom (f W.unop), naturality := fun {W W'} i ↦ ?_ }, ?_⟩
    · refine ModuleCat.hom_ext ((B W.unop).ext fun j ↦ ?_)
      rw [hB]
      have h₁ := congrArg (f W'.unop) ((M ⊗ N).map_comp_apply (l j.1 j.2).op i t)
      have h₂ := Q.map_comp_apply (l j.1 j.2).op i x
      have h₃ := congrArg (Q.restrictₛₗ i) (hf (l j.1 j.2))
      exact h₁.symm.trans ((hf (i.unop ≫ l j.1 j.2)).trans (h₂.trans h₃.symm))
    · exact (congrArg (f P) (restrictₛₗ_id (M ⊗ N) _).symm).trans
        ((hf (𝟙 P)).trans (restrictₛₗ_id Q x))

end Tensor

section Pullback

variable {D : Type (u + 1)} [Category.{u} D] {F : C ⥤ D}

attribute [local instance] isRightAdjoint_pushforward

/-- The inverse image of a free presheaf of modules on `U` is a free one on `F U`. -/
theorem IsFreeOn.pullback {R : Cᵒᵖ ⥤ RingCat.{u + 1}} {S : Dᵒᵖ ⥤ RingCat.{u + 1}}
    (φ : R ⟶ F.op ⋙ S) {M : PresheafOfModules.{u + 1} R} {U : C} {m : M.obj (op U)}
    (hm : IsFreeOn M m) : IsFreeOn ((PresheafOfModules.pullback φ).obj M) (U := F.obj U)
      (((pullbackPushforwardAdjunction φ).unit.app M).app (op U) m) := fun N ↦
  (hm ((pushforward φ).obj N)).comp ((pullbackPushforwardAdjunction φ).homEquiv M N).bijective

variable {R : Cᵒᵖ ⥤ CommRingCat.{u + 1}} {S : Dᵒᵖ ⥤ CommRingCat.{u + 1}}
  (φ : R ⋙ forget₂ CommRingCat RingCat ⟶ F.op ⋙ S ⋙ forget₂ CommRingCat RingCat)
  (M N : PresheafOfModules.{u + 1} (R ⋙ forget₂ CommRingCat RingCat))

attribute [local instance] pushforwardLaxMonoidal

/-- The inverse image of presheaves of modules is an oplax monoidal functor. -/
@[instance_reducible]
def pullbackOplaxMonoidal : (PresheafOfModules.pullback.{u + 1} φ).OplaxMonoidal :=
  (pullbackPushforwardAdjunction φ).leftAdjointOplaxMonoidal

attribute [local instance] pullbackOplaxMonoidal

/-- The comparison of the inverse image of a tensor product with the tensor product of the inverse
images, as a natural transformation in the first factor. -/
def pullbackDeltaLeft : tensorRight N ⋙ PresheafOfModules.pullback.{u + 1} φ ⟶
    PresheafOfModules.pullback.{u + 1} φ ⋙
      tensorRight ((PresheafOfModules.pullback.{u + 1} φ).obj N) where
  app M := OplaxMonoidal.δ (PresheafOfModules.pullback.{u + 1} φ) M N
  naturality _ _ f := (OplaxMonoidal.δ_natural_left _ f N).symm

/-- The comparison of the inverse image of a tensor product with the tensor product of the inverse
images, as a natural transformation in the second factor. -/
def pullbackDeltaRight : tensorLeft M ⋙ PresheafOfModules.pullback.{u + 1} φ ⟶
    PresheafOfModules.pullback.{u + 1} φ ⋙
      tensorLeft ((PresheafOfModules.pullback.{u + 1} φ).obj M) where
  app N := OplaxMonoidal.δ (PresheafOfModules.pullback.{u + 1} φ) M N
  naturality _ _ f := (OplaxMonoidal.δ_natural_right _ M f).symm

variable {M N} in
/-- The inverse image preserves the tensor product of two free presheaves of modules. -/
theorem isIso_δ_of_isFreeOn {U V P : C} {m : M.obj (op U)} {n : N.obj (op V)} (hm : IsFreeOn M m)
    (hn : IsFreeOn N n) {p : P ⟶ U} {q : P ⟶ V} (h : IsLimit (BinaryFan.mk p q))
    (h' : IsLimit (BinaryFan.mk (F.map p) (F.map q))) :
    IsIso (OplaxMonoidal.δ (PresheafOfModules.pullback.{u + 1} φ) M N) := by
  refine ((hm.tensor hn h).pullback φ).isIso ((hm.pullback φ).tensor (hn.pullback φ) h') _ ?_
  have h₁ := congrArg (fun f ↦ f.app (op P)
    (tmulSection (M.restrictₛₗ p.op m) (N.restrictₛₗ q.op n)))
    ((pullbackPushforwardAdjunction φ).unit_app_tensor_comp_map_δ M N)
  have h₂ := app_restrictₛₗ ((pullbackPushforwardAdjunction φ).unit.app M) p.op m
  have h₃ := app_restrictₛₗ ((pullbackPushforwardAdjunction φ).unit.app N) q.op n
  exact h₁.trans (congrArg₂ (tmulSection (P := F.obj P)) h₂ h₃)

/-- The inverse image of presheaves of modules preserves colimits. -/
theorem isLeftAdjoint_pullback : (PresheafOfModules.pullback.{u + 1} φ).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction φ).isLeftAdjoint

attribute [local instance] isLeftAdjoint_pullback

/-- The inverse image of presheaves of modules preserves the unit for the tensor product. -/
theorem isIso_pullback_η [HasTerminal C] [PreservesLimit (Functor.empty.{0} C) F] :
    IsIso (OplaxMonoidal.η (PresheafOfModules.pullback.{u + 1} φ)) := by
  have h : IsTerminal (F.obj (⊤_ C)) := IsTerminal.isTerminalObj F _ terminalIsTerminal
  refine ((isFreeOn_unit terminalIsTerminal).pullback φ).isIso (isFreeOn_unit h) _ ?_
  have h₁ := congrArg (fun f ↦ f.app (op (⊤_ C)) (1 : R.obj (op (⊤_ C))))
    (pullbackPushforwardAdjunction φ).unit_app_unit_comp_map_η
  exact h₁.trans (map_one (φ.app (op (⊤_ C))).hom)

variable [HasBinaryProducts C] [PreservesLimitsOfShape (Discrete WalkingPair) F]

/-- The inverse image preserves tensor products with the free presheaf of modules on a representable
presheaf. -/
theorem isIso_pullback_δ_free (U : C) : IsIso (OplaxMonoidal.δ (PresheafOfModules.pullback φ)
    ((free (R ⋙ forget₂ CommRingCat RingCat)).obj (uliftYoneda.{u + 1}.obj U)) N) :=
  isIso_app_of_free (pullbackDeltaRight φ _) (fun V ↦ isIso_δ_of_isFreeOn φ (isFreeOn_free U)
    (isFreeOn_free V) (prodIsProd U V) (mapIsLimitOfPreservesOfIsLimit F _ _ (prodIsProd U V))) N

/-- The inverse image of presheaves of modules preserves tensor products if the functor between the
categories preserves products. -/
theorem isIso_pullback_δ :
    IsIso (OplaxMonoidal.δ (PresheafOfModules.pullback.{u + 1} φ) M N) :=
  isIso_app_of_free (pullbackDeltaLeft φ N) (isIso_pullback_δ_free φ N) M

/-- The inverse image of presheaves of modules is a monoidal functor if the functor between the
categories preserves finite products. -/
@[instance_reducible]
def pullbackMonoidal [HasTerminal C] [PreservesLimit (Functor.empty.{0} C) F] :
    (PresheafOfModules.pullback.{u + 1} φ).Monoidal :=
  have := isIso_pullback_η φ
  have := isIso_pullback_δ φ
  Functor.Monoidal.ofOplaxMonoidal _

end Pullback

end

end ComparisonTheorems.GeometricCanonicalBasis
