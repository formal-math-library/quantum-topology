import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GroupTensor

/-!
# Products of sections of presheaves of groups and of sheaves of `ℓ`-adic modules

## Main definitions

* `WebsterWilliamson.groupSection N m`: the tensor products of sections with the section `m`.

## Main results

* `WebsterWilliamson.groupTensor_hom_ext`, `WebsterWilliamson.exists_groupTensor_hom`: maps from a
  tensor product are bilinear maps on sections.
* `WebsterWilliamson.exists_groupTensor_const_iso`: the tensor product with the integers.
-/

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}

section Extension

variable {R : Type} [CommRing R] {A : ModuleCat.{0} ℤ} {B : ModuleCat.{0} R}

/-- A map from a group to a module extends to the extension of scalars. -/
theorem exists_extendScalars_hom (φ : A →+ B) :
    ∃ ψ : (ModuleCat.extendScalars (Int.castRingHom R)).obj A ⟶ B, ∀ a,
      ψ ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R)).unit.app A a) = φ a := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (Int.castRingHom R)
  have key {B' : ModuleCat.{0} ℤ} (φ : A →+ B') : ∃ ψ : A ⟶ B', ∀ a, ψ a = φ a :=
    ⟨ModuleCat.ofHom ⟨φ.toAddHom, fun c a ↦ by simpa using map_intCast_smul φ ℤ ℤ c a⟩,
      fun _ ↦ rfl⟩
  obtain ⟨ψ, hψ⟩ := key (B' := (ModuleCat.restrictScalars (Int.castRingHom R)).obj B) φ
  refine ⟨(adj.homEquiv _ _).symm ψ, fun a ↦ Eq.trans ?_ (hψ a)⟩
  exact ConcreteCategory.congr_hom ((adj.homEquiv_unit _ _ ((adj.homEquiv _ _).symm ψ)).symm.trans
    (Equiv.apply_symm_apply _ _)) a

end Extension

section Local

variable {R : Type} [CommRing R] {P K : Cᵒᵖ ⥤ ModuleCat.{0} R} {N N' : Sheaf J (ModuleCat.{0} R)}
  {c : K ⟶ N.obj} (hc : J.W c)

variable (P) in
include hc in
theorem W_whiskerLeft_toSheafify : J.W (P ◁ c ≫ toSheafify J (P ⊗ N.obj)) :=
  MorphismProperty.comp_mem _ _ _ (MorphismProperty.whiskerLeft_mem J.W _ _ hc) (J.W_toSheafify _)

include hc in
/-- A map from a tensor product with the sheaf of a presheaf is determined by its values at the
products of sections of the presheaves. -/
theorem sheafTensor_hom_ext_of_W {f g : ((sheafTensor J R).obj P).obj N ⟶ N'}
    (h : ∀ X (p : P.obj X) (n : K.obj X), f.hom.app X (tensorSection N p (c.app X n)) =
      g.hom.app X (tensorSection N p (c.app X n))) : f = g :=
  ObjectProperty.hom_ext _ ((W_whiskerLeft_toSheafify P hc N'.obj N'.property).1 (NatTrans.ext
    (funext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext' (h X)))))

include hc in
/-- Bilinear maps on the sections of presheaves define a map from the tensor product with the sheaf
of the second. -/
theorem exists_sheafTensor_hom_of_W (φ : ∀ X, P.obj X →ₗ[R] K.obj X →ₗ[R] N'.obj.obj X)
    (hφ : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : P.obj X) (n : K.obj X),
      φ Y (P.map f p) (K.map f n) = N'.obj.map f (φ X p n)) :
    ∃ f : ((sheafTensor J R).obj P).obj N ⟶ N', ∀ X (p : P.obj X) (n : K.obj X),
      f.hom.app X (tensorSection N p (c.app X n)) = φ X p n := by
  let η : P ⊗ K ⟶ N'.obj :=
    { app X := ModuleCat.ofHom (TensorProduct.lift (φ X))
      naturality _ _ f := ModuleCat.hom_ext (TensorProduct.ext' (hφ f)) }
  obtain ⟨t, ht⟩ := (W_whiskerLeft_toSheafify P hc N'.obj N'.property).2 η
  exact ⟨⟨t⟩, fun X p n ↦ congr(($ht).app X (p ⊗ₜ[R] n))⟩

end Local

variable {ℓ : ℕ} [Fact ℓ.Prime] {M M' : Cᵒᵖ ⥤ ModuleCat.{0} ℤ}
  {N N' : Sheaf J (ModuleCat.{0} ℤ_[ℓ])} {X Y : Cᵒᵖ}

/-- The tensor product of two sections. -/
def groupSection (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) (m : M.obj X) :
    N.obj.obj X →ₗ[ℤ_[ℓ]] (((groupTensor J ℓ).obj M).obj N).obj.obj X :=
  tensorSection N ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℤ_[ℓ])).unit.app _ m)

theorem groupSection_add (m m' : M.obj X) (n : N.obj.obj X) :
    groupSection N (m + m') n = groupSection N m n + groupSection N m' n := by
  have h := map_add ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℤ_[ℓ])).unit.app
    (M.obj X)).hom m m'
  exact (congrArg (tensorSection N · n) h).trans
    (DFunLike.congr_fun (map_add (tensorSection N) _ _) n)

theorem map_groupSection (f : X ⟶ Y) (m : M.obj X) (n : N.obj.obj X) :
    (((groupTensor J ℓ).obj M).obj N).obj.map f (groupSection N m n) =
      groupSection N (M.map f m) (N.obj.map f n) :=
  map_tensorSection f _ n

theorem groupTensor_map_groupSection (f : M ⟶ M') (m : M.obj X) (n : N.obj.obj X) :
    (((groupTensor J ℓ).map f).app N).hom.app X (groupSection N m n) =
      groupSection N (f.app X m) n :=
  sheafTensor_map_tensorSection _ _ n

theorem groupTensor_obj_map_groupSection (g : N ⟶ N') (m : M.obj X) (n : N.obj.obj X) :
    (((groupTensor J ℓ).obj M).map g).hom.app X (groupSection N m n) =
      groupSection N' m (g.hom.app X n) :=
  sheafTensor_obj_map_tensorSection g _ n

section Local

variable {K : Cᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ]} {c : K ⟶ N.obj} (hc : J.W c)

include hc in
/-- A map from a tensor product with the sheaf of a presheaf is determined by its values at the
products of sections of the presheaves. -/
theorem groupTensor_hom_ext_of_W {f g : ((groupTensor J ℓ).obj M).obj N ⟶ N'}
    (h : ∀ X (m : M.obj X) (n : K.obj X), f.hom.app X (groupSection N m (c.app X n)) =
      g.hom.app X (groupSection N m (c.app X n))) : f = g := by
  refine sheafTensor_hom_ext_of_W hc fun X p n ↦ ?_
  have key {A : ModuleCat.{0} ℤ} {P B B' : ModuleCat.{0} ℤ_[ℓ]} (i : A → P)
      (hi : ∀ φ ψ : P ⟶ B', (∀ a, φ (i a) = ψ (i a)) → φ = ψ) (t : P →ₗ[ℤ_[ℓ]] B) (f g : B ⟶ B')
      (h : ∀ a, f (t (i a)) = g (t (i a))) (p : P) : f (t p) = g (t p) :=
    ConcreteCategory.congr_hom (hi (ModuleCat.ofHom t ≫ f) (ModuleCat.ofHom t ≫ g) h) p
  exact key (A := M.obj X) _ (fun _ _ ↦ ModuleCat.ExtendScalars.hom_ext)
    (LinearMap.flip (tensorSection (P := M ⋙ ModuleCat.extendScalars _) N) (c.app X n))
    (f.hom.app X) (g.hom.app X) (h X · n) p

include hc in
/-- Bilinear maps on the sections of presheaves define a map from the tensor product with the sheaf
of the second. -/
theorem exists_groupTensor_hom_of_W (φ : ∀ X, M.obj X → K.obj X →ₗ[ℤ_[ℓ]] N'.obj.obj X)
    (h : ∀ X m m', φ X (m + m') = φ X m + φ X m')
    (hφ : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.obj X) (n : K.obj X),
      φ Y (M.map f m) (K.map f n) = N'.obj.map f (φ X m n)) :
    ∃ f : ((groupTensor J ℓ).obj M).obj N ⟶ N', ∀ X (m : M.obj X) (n : K.obj X),
      f.hom.app X (groupSection N m (c.app X n)) = φ X m n := by
  have key (X : Cᵒᵖ) := exists_extendScalars_hom
    (B := .of ℤ_[ℓ] (K.obj X →ₗ[ℤ_[ℓ]] N'.obj.obj X)) (AddMonoidHom.mk' (φ X) (h X))
  choose ψ hψ using key
  obtain ⟨f, hf⟩ := exists_sheafTensor_hom_of_W (P := M ⋙ ModuleCat.extendScalars _) hc
    (fun X ↦ (ψ X).hom) fun {X Y} f p n ↦ by
      have e : (ModuleCat.extendScalars _).map (M.map f) ≫ ψ Y ≫
            ModuleCat.ofHom (LinearMap.applyₗ (K.map f n)) =
          ψ X ≫ ModuleCat.ofHom (LinearMap.applyₗ n) ≫ N'.obj.map f :=
        ModuleCat.ExtendScalars.hom_ext fun m ↦
          (DFunLike.congr_fun (hψ Y (M.map f m)) (K.map f n)).trans ((hφ f m n).trans
            (congrArg (N'.obj.map f) (DFunLike.congr_fun (hψ X m) n).symm))
      exact ConcreteCategory.congr_hom e p
  exact ⟨f, fun X m n ↦ (hf X _ n).trans (DFunLike.congr_fun (hψ X m) n)⟩

end Local

/-- A map from a tensor product is determined by its values at the products of two sections. -/
theorem groupTensor_hom_ext {f g : ((groupTensor J ℓ).obj M).obj N ⟶ N'}
    (h : ∀ X (m : M.obj X) (n : N.obj.obj X), f.hom.app X (groupSection N m n) =
      g.hom.app X (groupSection N m n)) : f = g :=
  groupTensor_hom_ext_of_W (J.W.id_mem _) h

/-- Bilinear maps define a map from the tensor product. -/
theorem exists_groupTensor_hom (φ : ∀ X, M.obj X → N.obj.obj X →ₗ[ℤ_[ℓ]] N'.obj.obj X)
    (h : ∀ X m m', φ X (m + m') = φ X m + φ X m')
    (hφ : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.obj X) (n : N.obj.obj X),
      φ Y (M.map f m) (N.obj.map f n) = N'.obj.map f (φ X m n)) :
    ∃ f : ((groupTensor J ℓ).obj M).obj N ⟶ N', ∀ X (m : M.obj X) (n : N.obj.obj X),
      f.hom.app X (groupSection N m n) = φ X m n :=
  exists_groupTensor_hom_of_W (J.W.id_mem N.obj) φ h hφ

variable (J ℓ) in
/-- The tensor product with the integers. -/
theorem exists_groupTensor_const_iso :
    ∃ e : (groupTensor J ℓ).obj ((Functor.const _).obj (.of ℤ ℤ)) ≅ 𝟭 _, ∀ N X (m : ℤ)
      (n : N.obj.obj X), (e.hom.app N).hom.app X (groupSection N m n) = (m : ℤ_[ℓ]) • n := by
  let Z : Cᵒᵖ ⥤ ModuleCat.{0} ℤ := (Functor.const _).obj (.of ℤ ℤ)
  have h (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) := exists_groupTensor_hom (M := Z) (N := N) (N' := N)
    (fun X (m : ℤ) ↦ (m : ℤ_[ℓ]) • LinearMap.id)
    (fun X (m m' : ℤ) ↦ (congrArg (· • LinearMap.id) (Int.cast_add m m')).trans (add_smul _ _ _))
    fun f m n ↦ (map_smul (N.obj.map f).hom _ n).symm
  choose f hf using h
  let g (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) : N ⟶ ((groupTensor J ℓ).obj Z).obj N :=
    ⟨{ app X := ModuleCat.ofHom (groupSection (M := Z) N (1 : ℤ))
       naturality X Y f := ModuleCat.hom_ext (LinearMap.ext fun n ↦
        (map_groupSection (M := Z) f (1 : ℤ) n).symm) }⟩
  have hf' (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) (X : Cᵒᵖ) (m : ℤ) (n : N.obj.obj X) :
      (f N).hom.app X (groupSection (M := Z) N m n) = (m : ℤ_[ℓ]) • n := hf N X m n
  have hg (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) (X : Cᵒᵖ) (n : N.obj.obj X) :
      (g N).hom.app X n = groupSection (M := Z) N (1 : ℤ) n := rfl
  have comp {A B D : Sheaf J (ModuleCat.{0} ℤ_[ℓ])} (a : A ⟶ B) (b : B ⟶ D) {X : Cᵒᵖ}
      (x : A.obj.obj X) : (a ≫ b).hom.app X x = b.hom.app X (a.hom.app X x) := rfl
  have h₃ {N N' : Sheaf J (ModuleCat.{0} ℤ_[ℓ])} (t : N ⟶ N') :
      ((groupTensor J ℓ).obj Z).map t ≫ f N' = f N ≫ t := by
    refine groupTensor_hom_ext fun X m n ↦ ?_
    rw [comp, comp, groupTensor_obj_map_groupSection, hf, hf]
    exact (map_smul (t.hom.app X).hom _ n).symm
  have h₁ (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) : f N ≫ g N = 𝟙 _ := by
    refine groupTensor_hom_ext fun X m n ↦ ?_
    rw [comp, hf]
    have h := map_zsmul (AddMonoidHom.mk' (groupSection (M := Z) (X := X) N · n)
      fun m m' ↦ groupSection_add (M := Z) (X := X) m m' n) m (1 : ℤ)
    exact (map_smul (groupSection (M := Z) N (1 : ℤ)) _ n).trans
      ((Int.cast_smul_eq_zsmul ℤ_[ℓ] m _).trans (h.symm.trans
        (congrArg (groupSection (M := Z) (X := X) N · n) (mul_one (M := ℤ) m))))
  have h₂ (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) : g N ≫ f N = 𝟙 _ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext
      (LinearMap.ext fun n ↦ ?_)))
    exact (hf N X (1 : ℤ) n).trans ((congrArg (· • n) (Int.cast_one (R := ℤ_[ℓ]))).trans
      (one_smul _ n))
  exact ⟨NatIso.ofComponents (fun N ↦ ⟨f N, g N, h₁ N, h₂ N⟩) h₃, hf⟩

end WebsterWilliamson
