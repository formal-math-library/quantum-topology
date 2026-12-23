/-
The canonical algebra of a braided fusion category: its existence, its uniqueness, and its images.
-/
import Canon.Lemmas.CategoryTheory.PostcompTrace
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Links.TensorCategory.CanonicalCoend
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Published.TensorCategory.CanonicalAlgebra
import Canon.TensorCat.ProdBraided

/-!
# The canonical algebra of a braided fusion category

Let `T : A × A ⥤ A ⊠ A` be the external product of a braided fusion category `A` with itself.

* `Published.TensorCategory.CanonicalAlgebra.ofSimples`: the direct sum of the objects `X* ⊠ X` over
  the simple objects `X` is a canonical algebra.
* `Published.TensorCategory.CanonicalAlgebra.existsUnique_iso`: a canonical algebra is unique.
* `Published.TensorCategory.CanonicalAlgebra.finrank_hom_unit`: it is connected.
* `Published.TensorCategory.CanonicalAlgebra.isCommMonObj`: it is commutative for the reverse
  braiding of the first factor.
-/

open CategoryTheory MonoidalCategory Limits Pivotal TensorCat TensorCat.CanonicalAlgebra
open scoped MonObj

namespace Published.TensorCategory.CanonicalAlgebra

universe v

variable {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] [IsFusion k A]
  {P : Type*} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {T : A × A ⥤ P} [T.Monoidal]

section Simples

variable [MonoidalPreadditive A] [MonoidalLinear k A] {J : Type*} [Fintype J] {X : J → A}
  (X' : J → A) [∀ j, ExactPairing (X j) (X' j)] [HasBiproduct (summand T X X')]

/-- The direct sum of the objects `X* ⊠ X`, one for each simple object `X`, as a canonical
algebra. -/
noncomputable def ofSimples (hT : IsDeligneProduct k T)
    (h : CenterInduction.IsSplitSemisimple k X) : CanonicalAlgebra k T where
  X := coendObj T X X'
  mon := monObj T X' hT.isBilinear h
  isDeligneProduct := hT
  ι V _ := iota T X' h V (Vᘁ : A)
  dinatural V W _ _ f := iota_dinatural X' hT.isBilinear h V (Vᘁ : A) W (Wᘁ : A) f
  universal _ _ hg := existsUnique_iota_comp X' hT.isBilinear h hg
  mul_ι V W _ _ := (iota_tensorHom_iota_mul X' hT.isBilinear h V (Vᘁ : A) W (Wᘁ : A)).trans
    (mulIota_eq X' hT.isBilinear h V (Vᘁ : A) W (Wᘁ : A))
  one_eq := rfl

end Simples

/-- The canonical maps of a canonical algebra are jointly epimorphic. -/
theorem hom_ext (F : CanonicalAlgebra k T) {M : P} {f g : F.X ⟶ M}
    (h : ∀ (V : A) [HasRightDual V], F.ι V ≫ f = F.ι V ≫ g) : f = g := by
  obtain ⟨u, -, hu⟩ := F.universal M (fun V _ => F.ι V ≫ f) fun V W _ _ φ => by
    rw [← Category.assoc, F.dinatural, Category.assoc]
  exact (hu f fun V _ => rfl).trans (hu g fun V _ => (h V).symm).symm

/-- The canonical map of a canonical algebra, for any dual `V'` of `V`. -/
abbrev leg (F : CanonicalAlgebra k T) (V V' : A) [ExactPairing V V'] : T.obj (V', V) ⟶ F.X :=
  letI : HasRightDual V := ⟨V'⟩
  F.ι V

/-- The canonical maps are dinatural, for any duals. -/
theorem leg_dinatural (F : CanonicalAlgebra k T) (V V' W W' : A) [ExactPairing V V']
    [ExactPairing W W'] (f : V ⟶ W) :
    T.map (Prod.mkHom (rightMate V V' W W' f) (𝟙 V)) ≫ F.leg V V' =
      T.map (Prod.mkHom (𝟙 W') f) ≫ F.leg W W' :=
  letI : HasRightDual V := ⟨V'⟩
  letI : HasRightDual W := ⟨W'⟩
  F.dinatural V W f

/-- The product of two canonical maps, for any duals. -/
theorem leg_mul (F : CanonicalAlgebra k T) (V V' W W' : A) [ExactPairing V V'] [ExactPairing W W'] :
    (F.leg V V' ⊗ₘ F.leg W W') ≫ μ[F.X] = Functor.LaxMonoidal.μ T (V', V) (W', W) ≫
      T.map (Prod.mkHom (β_ V' W').hom (𝟙 (V ⊗ W))) ≫ F.leg (V ⊗ W) (W' ⊗ V') :=
  letI : HasRightDual V := ⟨V'⟩
  letI : HasRightDual W := ⟨W'⟩
  F.mul_ι V W

/-- A canonical algebra is the direct sum of the objects `X* ⊠ X` over the simple objects `X`, and
its canonical maps at the simple objects are the inclusions. -/
theorem exists_projection (F : CanonicalAlgebra k T) {J : Type*} [Fintype J] {X : J → A}
    (h : CenterInduction.IsSplitSemisimple k X) (X' : J → A) [∀ j, ExactPairing (X j) (X' j)] :
    ∃ π : ∀ j, F.X ⟶ T.obj (X' j, X j), ∑ j, π j ≫ F.leg (X j) (X' j) = 𝟙 F.X ∧
      (∀ j, F.leg (X j) (X' j) ≫ π j = 𝟙 _) ∧ ∀ i j, i ≠ j → F.leg (X i) (X' i) ≫ π j = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := F.isDeligneProduct.hasFiniteBiproducts
  have hE := F.isDeligneProduct.isBilinear
  obtain ⟨u, hu, -⟩ := F.universal _ (fun V _ => iota T X' h V (Vᘁ : A)) fun V W _ _ f =>
    iota_dinatural X' hE h V (Vᘁ : A) W (Wᘁ : A) f
  have hs : ∀ j, F.leg (X j) (X' j) ≫ u = inj T X X' j := fun j =>
    (@hu (X j) ⟨X' j⟩).trans (iota_family X' hE h j)
  obtain ⟨w, hw, -⟩ := existsUnique_iota_comp X' hE h F.dinatural
  have huw : u ≫ w = 𝟙 F.X := F.hom_ext fun V _ => by
    rw [← Category.assoc, hu, hw, Category.comp_id]
  have hs' : ∀ j, F.leg (X j) (X' j) = inj T X X' j ≫ w := fun j =>
    (@hw (X j) ⟨X' j⟩).symm.trans (congrArg (· ≫ w) (iota_family X' hE h j))
  refine ⟨fun j => u ≫ prj T X X' j, ?_, fun j => ?_, fun i j hij => ?_⟩
  · simp only [hs', Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [Category.assoc, prj_inj_total, Category.id_comp, huw]
  · rw [← Category.assoc, hs, biproduct.ι_π_self]
  · rw [← Category.assoc, hs, biproduct.ι_π_ne _ hij]

/-- The pairs `ι_V ⊗ ι_W` of a canonical algebra are jointly epimorphic. -/
theorem tensor_ext (F : CanonicalAlgebra k T) {M : P} {f g : F.X ⊗ F.X ⟶ M}
    (h : ∀ (V W : A) [HasRightDual V] [HasRightDual W],
      (F.ι V ⊗ₘ F.ι W) ≫ f = (F.ι V ⊗ₘ F.ι W) ≫ g) : f = g := by
  have := SimpleClass.finite_of_isFiniteAbelian k A
  have := Fintype.ofFinite (SimpleClass A)
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := A)
  obtain ⟨π, hπ, -⟩ := F.exists_projection (isSplitSemisimple_out k (C := A) inferInstance)
    fun s => s.outᘁ
  exact hom_ext_of_sum (sum_tensorHom_comp hπ hπ) fun _ => h _ _

/-- A canonical algebra is unique up to a unique isomorphism of algebras that respects the
canonical maps. -/
theorem existsUnique_iso (F F' : CanonicalAlgebra k T) :
    ∃! e : F.toMon ≅ F'.toMon, ∀ (V : A) [HasRightDual V], F.ι V ≫ e.hom.hom = F'.ι V := by
  obtain ⟨f, hf, -⟩ := F.universal F'.X (fun V _ => F'.ι V) F'.dinatural
  obtain ⟨g, hg, -⟩ := F'.universal F.X (fun V _ => F.ι V) F.dinatural
  have hone : η[F.X] ≫ f = η[F'.X] := by
    rw [F.one_eq, F'.one_eq, Category.assoc, hf]
  have hmul : μ[F.X] ≫ f = (f ⊗ₘ f) ≫ μ[F'.X] := F.tensor_ext fun V W _ _ => by
    have h : F.leg (V ⊗ W) (Wᘁ ⊗ Vᘁ) ≫ f = F'.leg (V ⊗ W) (Wᘁ ⊗ Vᘁ) :=
      @hf (V ⊗ W) ⟨(Wᘁ : A) ⊗ Vᘁ⟩
    rw [tensorHom_comp_tensorHom_assoc, hf, hf]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (F.leg_mul V Vᘁ W Wᘁ)).trans
      (Eq.trans ?_ (F'.leg_mul V Vᘁ W Wᘁ).symm))
    rw [Category.assoc, Category.assoc, h]
  let e : F.X ≅ F'.X := ⟨f, g, F.hom_ext fun V _ => by
    rw [← Category.assoc, hf, hg, Category.comp_id], F'.hom_ext fun V _ => by
    rw [← Category.assoc, hg, hf, Category.comp_id]⟩
  refine ⟨Mon.mkIso e hone hmul, hf, fun e' he' => ?_⟩
  ext1
  ext1
  exact F.hom_ext fun V _ => (he' V).trans (hf V).symm

/-- A canonical algebra is commutative, if `A ⊠ A` is braided by the reverse braiding of the first
factor and the braiding of the second one. -/
theorem isCommMonObj (F : CanonicalAlgebra k T) [BraidedCategory P]
    (hT : @IsProdBraided A _ _ (reverseBraiding A) A _ _ _ P _ _ _ T _) : IsCommMonObj F.X where
  mul_comm := F.tensor_ext fun V W _ _ => by
    have hd := F.leg_dinatural (V ⊗ W) (Wᘁ ⊗ Vᘁ) (W ⊗ V) (Vᘁ ⊗ Wᘁ) (β_ V W).hom
    have hβ : Functor.LaxMonoidal.μ T (Vᘁ, V) (Wᘁ, W) ≫
        T.map (Prod.mkHom (β_ (Wᘁ : A) Vᘁ).inv (β_ V W).hom) =
          (β_ (T.obj (Vᘁ, V)) (T.obj (Wᘁ, W))).hom ≫
            Functor.LaxMonoidal.μ T (Wᘁ, W) (Vᘁ, V) := hT Vᘁ Wᘁ V W
    rw [rightMate_braiding_hom] at hd
    refine Eq.trans ?_ (F.leg_mul V Vᘁ W Wᘁ).symm
    rw [BraidedCategory.braiding_naturality_assoc]
    refine (congrArg _ (F.leg_mul W Wᘁ V Vᘁ)).trans ?_
    rw [hd, ← reassoc_of% hβ]
    have h : T.map (Prod.mkHom (β_ (Wᘁ : A) Vᘁ).inv (β_ V W).hom) ≫
        T.map (Prod.mkHom (β_ (Wᘁ : A) Vᘁ).hom (𝟙 (W ⊗ V))) =
          T.map (Prod.mkHom (𝟙 ((Vᘁ : A) ⊗ Wᘁ)) (β_ V W).hom) :=
      (T.map_comp _ _).symm.trans
        (congrArg T.map (Prod.ext (Iso.inv_hom_id _) (Category.comp_id _)))
    rw [reassoc_of% h]

/-- In the Deligne product of a braided fusion category with itself, the direct sum of the objects
`X* ⊠ X`, one for each isomorphism class of simple objects `X`, is a canonical algebra, and its
canonical maps at the simple objects are the inclusions. -/
theorem exists_iso_biproduct [RightRigidCategory A] [HasFiniteBiproducts P] [Finite (SimpleClass A)]
    (hT : IsDeligneProduct k T) :
    ∃ F : CanonicalAlgebra k T, ∃ e : F.X ≅ ⨁ fun s : SimpleClass A => T.obj (s.outᘁ, s.out),
      ∀ s : SimpleClass A, F.ι s.out ≫ e.hom =
        biproduct.ι (fun s : SimpleClass A => T.obj (s.outᘁ, s.out)) s := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := Fintype.ofFinite (SimpleClass A)
  have h := isSplitSemisimple_out k (C := A) inferInstance
  exact ⟨ofSimples (fun s : SimpleClass A => s.outᘁ) hT h, Iso.refl _, fun s =>
    (Category.comp_id _).trans (iota_family (fun s : SimpleClass A => s.outᘁ) hT.isBilinear h s)⟩

/-- A canonical algebra is connected: up to a factor, its unit is the only morphism from the unit
object. -/
theorem finrank_hom_unit (F : CanonicalAlgebra k T) : Module.finrank k (𝟙_ P ⟶ F.X) = 1 := by
  have := SimpleClass.finite_of_isFiniteAbelian k A
  have := Fintype.ofFinite (SimpleClass A)
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := A)
  have hA : IsLocallyFinite k A := inferInstance
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  have := fun X Y : A => IsLocallyFinite.finite_hom (k := k) X Y
  have hT := F.isDeligneProduct
  obtain ⟨π, h₁, h₂, h₃⟩ := F.exists_projection (isSplitSemisimple_out k (C := A) inferInstance)
    fun s => s.outᘁ
  let e : (𝟙_ P ⟶ F.X) ≃ₗ[k] ∀ s : SimpleClass A, 𝟙_ P ⟶ T.obj (s.outᘁ, s.out) :=
    { toFun := fun φ s => φ ≫ π s
      map_add' := fun φ ψ => funext fun s => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c φ => funext fun s => Linear.smul_comp _ _ _ _ _ _
      invFun := fun ψ => ∑ s, ψ s ≫ F.ι s.out
      left_inv := fun φ => by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, h₁, Category.comp_id]
      right_inv := fun ψ => funext fun s => by
        change (∑ s, ψ s ≫ F.ι s.out) ≫ π s = ψ s
        rw [Preadditive.sum_comp, Finset.sum_eq_single s]
        · rw [Category.assoc, h₂, Category.comp_id]
        · intro i _ hi
          rw [Category.assoc, h₃ i s hi, comp_zero]
        · simp }
  have hs : ∀ s : SimpleClass A, Module.finrank k (𝟙_ P ⟶ T.obj (s.outᘁ, s.out)) =
      Module.finrank k (𝟙_ A ⟶ s.outᘁ) * Module.finrank k (𝟙_ A ⟶ s.out) := fun s =>
    (Linear.homCongr k (Functor.Monoidal.εIso T) (Iso.refl _)).finrank_eq.trans
      (hT.finrank_hom_obj (𝟙_ A) _ (𝟙_ A) _)
  have hfin : ∀ s : SimpleClass A, Module.Finite k (𝟙_ P ⟶ T.obj (s.outᘁ, s.out)) := fun s =>
    have := hT.finite_hom (𝟙_ A) s.outᘁ (𝟙_ A) s.out
    Module.Finite.equiv (Linear.homCongr k (Functor.Monoidal.εIso T)
      (Iso.refl (T.obj (s.outᘁ, s.out)))).symm
  have h1 : Simple (𝟙_ A) := IsFusion.simple_unit k A
  obtain ⟨u⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ A)
  let p : ExactPairing (SimpleClass.mk (𝟙_ A)).out (𝟙_ A) := exactPairingCongrLeft u
  let u' : (SimpleClass.mk (𝟙_ A)).outᘁ ≅ 𝟙_ A := rightDualIso inferInstance p
  have hone : Module.finrank k (𝟙_ A ⟶ 𝟙_ A) = 1 := finrank_endomorphism_simple_eq_one k (𝟙_ A)
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_eq_single (SimpleClass.mk (𝟙_ A))]
  · rw [hs, (Linear.homCongr k (Iso.refl (𝟙_ A)) u).finrank_eq,
      (Linear.homCongr k (Iso.refl (𝟙_ A)) u').finrank_eq, hone]
  · intro s _ h
    rw [hs, finrank_hom_simple_simple_eq_zero_of_not_iso k fun i => h
      (SimpleClass.eq_of_nonempty_out_iso ⟨i.symm ≪≫ u.symm⟩), mul_zero]
  · simp

section Image

variable {D : Type*} [Category D] [MonoidalCategory D] {E : A × A ⥤ D} [E.Monoidal] {Φ : P ⥤ D}
  [Φ.Monoidal]

/-- The image of a canonical map under a functor `Φ` on the Deligne product. -/
def mapLeg (F : CanonicalAlgebra k T) (e : T ⋙ Φ ≅ E) (V V' : A) [ExactPairing V V'] :
    E.obj (V', V) ⟶ Φ.obj F.X :=
  e.inv.app (V', V) ≫ Φ.map (F.leg V V')

omit [MonoidalCategory D] [E.Monoidal] [Φ.Monoidal] in
/-- The images of the canonical maps are dinatural. -/
theorem mapLeg_dinatural (F : CanonicalAlgebra k T) (e : T ⋙ Φ ≅ E) (V W : A) [HasRightDual V]
    [HasRightDual W] (f : V ⟶ W) :
    E.map (Prod.mkHom (rightAdjointMate f) (𝟙 V)) ≫ F.mapLeg e V (Vᘁ : A) =
      E.map (Prod.mkHom (𝟙 (Wᘁ : A)) f) ≫ F.mapLeg e W (Wᘁ : A) := by
  rw [mapLeg, mapLeg, NatTrans.naturality_assoc, NatTrans.naturality_assoc, Functor.comp_map,
    Functor.comp_map, ← Φ.map_comp, ← Φ.map_comp]
  exact congrArg (e.inv.app _ ≫ Φ.map ·) (F.dinatural V W f)

/-- The unit of the image of a canonical algebra. -/
theorem ε_comp_map_one (F : CanonicalAlgebra k T) (e : T ⋙ Φ ≅ E) [NatTrans.IsMonoidal e.hom] :
    Functor.LaxMonoidal.ε Φ ≫ Φ.map η[F.X] =
      Functor.LaxMonoidal.ε E ≫ F.mapLeg e (𝟙_ A) (𝟙_ A) :=
  (congrArg (Functor.LaxMonoidal.ε Φ ≫ Φ.map ·) F.one_eq).trans (ε_comp_map e _)

/-- The product of the images of two canonical maps. -/
theorem mapLeg_mul (F : CanonicalAlgebra k T) (e : T ⋙ Φ ≅ E) [NatTrans.IsMonoidal e.hom]
    (V V' W W' : A) [ExactPairing V V'] [ExactPairing W W'] :
    (F.mapLeg e V V' ⊗ₘ F.mapLeg e W W') ≫ Functor.LaxMonoidal.μ Φ F.X F.X ≫ Φ.map μ[F.X] =
      Functor.LaxMonoidal.μ E (V', V) (W', W) ≫ E.map (Prod.mkHom (β_ V' W').hom (𝟙 (V ⊗ W))) ≫
        F.mapLeg e (V ⊗ W) (W' ⊗ V') := by
  rw [mapLeg, mapLeg, ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc,
    ← Φ.map_comp, F.leg_mul]
  exact tensorHom_inv_comp e (V', V) (W', W) (W' ⊗ V', V ⊗ W) _ _

variable [Preadditive D] [Φ.Additive] {J : Type*} [Fintype J] {X : J → A}
  (X' : J → A) [∀ j, ExactPairing (X j) (X' j)]

omit [MonoidalCategory D] [E.Monoidal] [Φ.Monoidal] in
/-- The image of a canonical algebra is the direct sum of the objects `E (X*, X)` over the simple
objects `X`. -/
theorem exists_map_projection (F : CanonicalAlgebra k T) (e : T ⋙ Φ ≅ E)
    (h : CenterInduction.IsSplitSemisimple k X) :
    ∃ π : ∀ j, Φ.obj F.X ⟶ E.obj (X' j, X j),
      ∑ j, π j ≫ F.mapLeg e (X j) (X' j) = 𝟙 (Φ.obj F.X) ∧
        (∀ j, F.mapLeg e (X j) (X' j) ≫ π j = 𝟙 _) ∧
          ∀ i j, i ≠ j → F.mapLeg e (X i) (X' i) ≫ π j = 0 := by
  obtain ⟨π, h₁, h₂, h₃⟩ := F.exists_projection h X'
  have hπ (i j : J) : F.mapLeg e (X i) (X' i) ≫ Φ.map (π j) ≫ e.hom.app (X' j, X j) =
      e.inv.app (X' i, X i) ≫ Φ.map (F.leg (X i) (X' i) ≫ π j) ≫ e.hom.app (X' j, X j) := by
    rw [mapLeg, Category.assoc, Φ.map_comp, Category.assoc]
  refine ⟨fun j => Φ.map (π j) ≫ e.hom.app (X' j, X j), ?_, fun j => ?_, fun i j hij => ?_⟩
  · simp only [mapLeg, Category.assoc, Iso.hom_inv_id_app_assoc]
    simp only [← Φ.map_comp, ← Φ.map_sum, h₁, Φ.map_id]
  · rw [hπ, h₂, Φ.map_id]
    exact (congrArg (e.inv.app _ ≫ ·) (Category.id_comp _)).trans (e.inv_hom_id_app _)
  · rw [hπ, h₃ i j hij, Φ.map_zero, zero_comp, comp_zero]

variable [Linear k D] [MonoidalPreadditive D] [MonoidalPreadditive A] [MonoidalLinear k A]
  [HasBiproduct (summand E X X')]

/-- **Images of the canonical algebra.** A bilinear monoidal functor `E` on `A × A` is the composite
of the external product `T` and of a functor `Φ` on the Deligne product `A ⊠ A`. The direct sum of
the objects `E (X*, X)` over the simple objects `X`, as an algebra, is the image of the canonical
algebra under `Φ`. -/
theorem existsUnique_iso_image (F : CanonicalAlgebra k T) (hE : IsBilinear E k)
    (h : CenterInduction.IsSplitSemisimple k X) (e : T ⋙ Φ ≅ E) [NatTrans.IsMonoidal e.hom] :
    ∃! i : @Mon.mk D _ _ (coendObj E X X') (monObj E X' hE h) ≅ Φ.mapMon.obj F.toMon,
      ∀ (V : A) [HasRightDual V],
        iota E X' h V (Vᘁ : A) ≫ i.hom.hom = e.inv.app (Vᘁ, V) ≫ Φ.map (F.ι V) := by
  obtain ⟨u, hu, huu⟩ := existsUnique_iota_comp X' hE h (F.mapLeg_dinatural e)
  have hleg (V V' : A) [ExactPairing V V'] : iota E X' h V V' ≫ u = F.mapLeg e V V' := @hu V ⟨V'⟩
  have hi (j : J) : inj E X X' j ≫ u = F.mapLeg e (X j) (X' j) := by
    rw [← hleg, iota_family X' hE h]
  obtain ⟨π, h₁, h₂, h₃⟩ := F.exists_map_projection X' e h
  let v : Φ.obj F.X ⟶ coendObj E X X' := ∑ j, π j ≫ inj E X X' j
  have huv : u ≫ v = 𝟙 _ := map_coendObj_hom_ext X' (𝟭 D) fun i => by
    change inj E X X' i ≫ u ≫ v = inj E X X' i ≫ 𝟙 _
    rw [reassoc_of% hi, Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← Category.assoc, h₂, Category.id_comp]
    · intro j _ hj
      rw [← Category.assoc, h₃ i j hj.symm, zero_comp]
    · simp
  have hvu : v ≫ u = 𝟙 _ := by
    simp only [v, Preadditive.sum_comp, Category.assoc, hi, h₁]
  have hone : one E X' h ≫ u = Functor.LaxMonoidal.ε Φ ≫ Φ.map η[F.X] := by
    rw [F.ε_comp_map_one e, one, Category.assoc, hleg]
  have hmul : mul E X' h ≫ u = (u ⊗ₘ u) ≫ Functor.LaxMonoidal.μ Φ F.X F.X ≫ Φ.map μ[F.X] := by
    refine tensorHom_hom_ext X' fun i j => ?_
    rw [tensorHom_comp_tensorHom_assoc, hi, hi, F.mapLeg_mul, ← hleg, ← iota_family X' hE h,
      ← iota_family X' hE h, ← Category.assoc, iota_tensorHom_iota_mul X' hE h,
      mulIota_eq X' hE h]
    simp only [Category.assoc]
  refine ⟨Mon.mkIso ⟨u, v, huv, hvu⟩ hone hmul, hu, fun i' hi' => ?_⟩
  ext1
  ext1
  exact huu _ hi'

omit [MonoidalPreadditive A] [MonoidalLinear k A] [HasBiproduct (summand E X X')] in
/-- The image of a canonical algebra is the coend of the objects `E (V*, V)`. -/
theorem existsUnique_mapLeg_comp [HasFiniteBiproducts D] (F : CanonicalAlgebra k T)
    (hE : IsBilinear E k) (e : T ⋙ Φ ≅ E) [NatTrans.IsMonoidal e.hom] {M : D}
    {g : ∀ (V : A) [HasRightDual V], E.obj (Vᘁ, V) ⟶ M}
    (hg : ∀ (V W : A) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      E.map (Prod.mkHom (rightAdjointMate f) (𝟙 V)) ≫ g V =
        E.map (Prod.mkHom (𝟙 (Wᘁ : A)) f) ≫ g W) :
    ∃! u : Φ.obj F.X ⟶ M, ∀ (V : A) [HasRightDual V], F.mapLeg e V (Vᘁ : A) ≫ u = g V := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := SimpleClass.finite_of_isFiniteAbelian k A
  have := Fintype.ofFinite (SimpleClass A)
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := A)
  have h := isSplitSemisimple_out k (C := A) inferInstance
  let X' : SimpleClass A → A := fun s => s.outᘁ
  obtain ⟨i, hi, -⟩ := F.existsUnique_iso_image X' hE h e
  obtain ⟨c, hc, -⟩ := existsUnique_iota_comp X' hE h hg
  obtain ⟨π, hπ, -⟩ := F.exists_map_projection X' e h
  have hi' : i.hom.hom ≫ i.inv.hom ≫ c = c := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ c) (congrArg Mon.Hom.hom i.hom_inv_id)).trans (Category.id_comp _))
  have key (V : A) [HasRightDual V] : F.mapLeg e V (Vᘁ : A) ≫ i.inv.hom ≫ c = g V :=
    (congrArg (· ≫ i.inv.hom ≫ c) (hi V)).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (iota E X' h V Vᘁ ≫ ·) hi').trans (hc V)))
  exact ⟨i.inv.hom ≫ c, key, fun u hu => hom_ext_of_sum hπ fun s =>
    (hu s.out).trans (key s.out).symm⟩

end Image

end Published.TensorCategory.CanonicalAlgebra
