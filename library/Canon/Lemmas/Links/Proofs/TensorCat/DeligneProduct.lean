import Canon.Bridge.Proofs.TensorCat.TC.Product
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.TensorCat.FiniteModules.Deligne

/-!
# Deligne products: the universal property and the completion under direct sums

`Canon.IsDeligneProduct` says that a bifunctor of linear abelian categories is universal among
right exact bilinear ones. This is the notion `TensorCat.IsDeligneTensorProduct`, and the two
always agree. `TensorCat.IsDeligneProduct` says that a functor of two variables is a completion
under finite direct sums of the linear product. It agrees with the universal property on
semisimple categories whose simple objects have only scalar endomorphisms, and a field extension
shows that the condition on the endomorphisms cannot be left out.

## Main results

* `Published.Links.DeligneProduct.isDeligneTensorProduct_iff`
* `Published.Links.DeligneProduct.isDeligneProduct_iff`
* `Published.Links.DeligneProduct.isDeligneProduct_tensorFunctor_and_not`
-/

open CategoryTheory CategoryTheory.Limits TensorCat TensorProduct

universe w v u

namespace Published.Links.DeligneProduct

section Universal

variable {k : Type w} [Field k]
  {M : Type (max u v w)} [Category.{max v w} M] [Abelian M] [Linear k M]
  {N : Type (max u v w)} [Category.{max v w} N] [Abelian N] [Linear k N]
  {P : Type (max u v w)} [Category.{max v w} P] [Abelian P] [Linear k P] {B : M ⥤ N ⥤ P}

/-- The universal properties `TensorCat.IsDeligneTensorProduct` and `Canon.IsDeligneProduct` of
a bifunctor of linear abelian categories are equivalent. -/
theorem isDeligneTensorProduct_iff :
    IsDeligneTensorProduct k B ↔ Canon.IsDeligneProduct k B := by
  constructor
  · intro h
    refine ⟨isRightExactBilinear_iff_other.1 h.isRightExactBilinear, fun A _ _ _ F hF => ?_,
      fun A _ _ _ G G' hG hG' => ?_⟩
    · have := h.isEquivalence A
      let Φ := postcompBilinear k A B h.isRightExactBilinear
      let F' : (rightExactBilinear k M N A).FullSubcategory :=
        ⟨F, isRightExactBilinear_iff_other.2 hF⟩
      exact ⟨(Φ.objPreimage F').obj, isRightExactLinear_iff_other.1 (Φ.objPreimage F').property,
        ⟨(ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso F')⟩⟩
    · have := h.isEquivalence A
      let Φ := postcompBilinear k A B h.isRightExactBilinear
      let g : (rightExactLinear k P A).FullSubcategory := ⟨G, isRightExactLinear_iff_other.2 hG⟩
      let g' : (rightExactLinear k P A).FullSubcategory :=
        ⟨G', isRightExactLinear_iff_other.2 hG'⟩
      refine ⟨fun η θ e => ?_, fun β => ?_⟩
      · exact congrArg InducedCategory.Hom.hom
          (Φ.map_injective (X := g) (Y := g') (a₁ := ⟨η⟩) (a₂ := ⟨θ⟩) (InducedCategory.hom_ext e))
      · obtain ⟨η, hη⟩ := Φ.map_surjective (X := g) (Y := g') ⟨β⟩
        exact ⟨η.hom, congrArg (fun q : Φ.obj g ⟶ Φ.obj g' => q.hom) hη⟩
  · intro h
    refine ⟨isRightExactBilinear_iff_other.2 h.isRightExactBilinear, ⟨inferInstance, rfl⟩,
      fun L _ _ _ => ?_⟩
    have key := fun G G' : (rightExactLinear k P L).FullSubcategory =>
      h.map_bijective L G.obj G'.obj (isRightExactLinear_iff_other.1 G.property)
        (isRightExactLinear_iff_other.1 G'.property)
    refine
      { faithful := ⟨fun {G G'} η θ e => InducedCategory.hom_ext ((key G G').1 ?_)⟩
        full := ⟨fun {G G'} β => ?_⟩
        essSurj := ⟨fun F => ?_⟩ }
    · exact congrArg (fun q => q.hom) e
    · obtain ⟨η, hη⟩ := (key G G').2 β.hom
      exact ⟨⟨η⟩, InducedCategory.hom_ext hη⟩
    · obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_iso L F.obj (isRightExactBilinear_iff_other.1 F.property)
      exact ⟨⟨G, isRightExactLinear_iff_other.2 hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end Universal

section Semisimple

variable {k : Type w} [Field k]

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]

/-- Let `C` and `D` be semisimple locally finite categories over `k` whose simple objects have only
scalar endomorphisms. Then the completion of their linear product under finite direct sums is
semisimple and locally finite. -/
theorem isLocallyFinite_and_isSemisimple_deligneSum
    [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D] [IsSemisimple D]
    (hC : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hD : ∀ Y : D, Simple Y → ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y) :
    IsLocallyFinite k (DeligneSum k C D) ∧ IsSemisimple (DeligneSum k C D) := by
  have hT := DeligneSum.isDeligneProduct_box k C D
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have := hT.hasFiniteBiproducts
  let S : TensorCat.SimpleClass C × TensorCat.SimpleClass D → DeligneSum k C D :=
    fun p => (DeligneSum.box k C D).obj (p.1.out, p.2.out)
  have o : HomOrthogonal S :=
    hT.homOrthogonal TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (hC p.1.out inferInstance) (hD p.2.out inferInstance)
  have hschur := SemisimpleAbelian.eq_zero_or_isIso_of_split k S hs
    fun i j hij f => o.eq_zero hij f
  have hdec : ∀ X : DeligneSum k C D, ∃ (n : ℕ) (c : Fin n → TensorCat.SimpleClass C × TensorCat.SimpleClass D)
      (b : Bicone fun a => S (c a)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := fun X => by
    obtain ⟨DX⟩ := hT.nonempty_decomposition TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out (fun a => hC a.out inferInstance)
      (fun a => hD a.out inferInstance) (TensorCat.nonempty_decomposition_out k)
      (TensorCat.nonempty_decomposition_out k) X
    obtain ⟨b, hb, hbil⟩ := DX.exists_bicone
    exact ⟨DX.n, DX.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩
  exact ⟨SemisimpleAbelian.isLocallyFinite_of_family k S hschur
    (SemisimpleAbelian.finite_hom_of_split k S hs fun i j hij f => o.eq_zero hij f) hdec,
    SemisimpleAbelian.isSemisimple_of_family S hschur hdec⟩

end

variable {C : Type (max u v w)} [Category.{max v w} C] [Abelian C] [Linear k C]
  {D : Type (max u v w)} [Category.{max v w} D] [Abelian D] [Linear k D]
  {E : Type (max u v w)} [Category.{max v w} E] [Abelian E] [Linear k E] {T : C × D ⥤ E}

/-- **Deligne products of semisimple categories.** Let `C` and `D` be semisimple locally finite
categories over `k` whose simple objects have only scalar endomorphisms. A functor `C × D ⥤ E` to
a linear abelian category is a completion under finite direct sums (`TensorCat.IsDeligneProduct`)
if and only if it is universal among right exact bilinear functors (`Canon.IsDeligneProduct`). -/
theorem isDeligneProduct_iff
    [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D] [IsSemisimple D]
    (hC : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hD : ∀ Y : D, Simple Y → ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y) :
    TensorCat.IsDeligneProduct k T ↔ Canon.IsDeligneProduct k (Functor.curry.obj T) := by
  obtain ⟨_, _⟩ := isLocallyFinite_and_isSemisimple_deligneSum hC hD
  have h0 := DeligneSum.isDeligneProduct_box k C D
  rw [← isDeligneTensorProduct_iff.{w, v, u}]
  constructor
  · intro h
    obtain ⟨G, _, _, _, -⟩ := h0.exists_functor_isEquivalence h
    have : G.asEquivalence.functor.Additive := inferInstanceAs G.Additive
    have : G.asEquivalence.functor.Linear k := inferInstanceAs (G.Linear k)
    have := IsLocallyFinite.of_equivalence k G.asEquivalence
    have := IsSemisimple.of_isEquivalence G
    exact h.isDeligneTensorProduct
  · intro h
    obtain ⟨e, he, ⟨φ⟩⟩ := h0.isDeligneTensorProduct.exists_equivalence h
    have := he.1
    have := he.2.1
    have φ' : Functor.curry.obj (DeligneSum.box k C D ⋙ e.functor) ≅ Functor.curry.obj T := φ
    exact (h0.comp_isEquivalence e.functor).of_natIso
      ((Functor.currying.counitIso.app (DeligneSum.box k C D ⋙ e.functor)).symm ≪≫
        Functor.uncurry.mapIso φ' ≪≫ Functor.currying.counitIso.app T)

end Semisimple

section FieldExtension

open ModuleCat FiniteModules

/-- A non-zero object that is a finite direct sum has a non-zero summand as a retract. -/
theorem exists_retract {A : Type*} [Category* A] [Preadditive A] {n : ℕ} {F : Fin n → A}
    (b : Bicone F) (hb : b.IsBilimit) {Z : A} (e : b.pt ≅ Z) (hZ : 𝟙 Z ≠ 0) :
    ∃ (i : Fin n) (f : F i ⟶ Z) (g : Z ⟶ F i), f ≫ g = 𝟙 _ ∧ 𝟙 (F i) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 𝟙 (F i) ≠ 0 := by
    by_contra hcon
    refine hZ ?_
    have h0 : 𝟙 b.pt = 0 := by
      rw [← IsBilimit.total hb]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.id_comp (b.ι i), not_not.1 (not_exists.1 hcon i), zero_comp, comp_zero]
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, h0, zero_comp, comp_zero]
  exact ⟨i, b.ι i ≫ e.hom, e.inv ≫ b.π i, by simp, hi⟩

/-- In the tensor product over `k` of two modules over an extension field `L` of `k`, an element
`a` of `L` that is not in `k` acts differently on the two factors of a non-zero pure tensor. -/
theorem smul_tmul_ne_tmul_smul {k L : Type*} [Field k] [Field L] [Algebra k L] {X Y : Type*}
    [AddCommGroup X] [Module k X] [Module L X] [IsScalarTower k L X]
    [AddCommGroup Y] [Module k Y] [Module L Y] {a : L} (ha : a ∉ Set.range (algebraMap k L))
    {x : X} (hx : x ≠ 0) {y : Y} (hy : y ≠ 0) :
    (a • x) ⊗ₜ[k] y ≠ x ⊗ₜ[k] (a • y) := by
  intro h
  have hax : a • x ∉ Submodule.span k {x} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    refine ha ⟨c, ?_⟩
    rw [← algebraMap_smul L c x] at hc
    exact smul_left_injective L hx hc
  obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hax inferInstance
  have hφx : φ x = 0 := by
    have : φ x ∈ (Submodule.span k {x}).map φ :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self x)
    rwa [hφ', Submodule.mem_bot] at this
  have := congrArg (fun t => TensorProduct.lid k Y (φ.rTensor Y t)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφx, zero_smul] at this
  exact (smul_ne_zero hφ hy) this

variable (k L : Type v) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]

/-- The tensor square of a finite field extension is a noetherian ring. -/
theorem isNoetherianRing_tensor : IsNoetherianRing (L ⊗[k] L) :=
  IsNoetherianRing.of_finite k (L ⊗[k] L)

attribute [local instance] isNoetherianRing_tensor

/-- **The universal property does not give a completion in general.** Let `L` be a finite extension
of `k` other than `k`. The finite-dimensional vector spaces over `L` form a semisimple locally
finite category over `k`, and the tensor product over `k` of two of them, as a module over
`L ⊗ L`, is universal among right exact bilinear functors (`Canon.IsDeligneProduct`). But it is no
completion under finite direct sums (`TensorCat.IsDeligneProduct`): the module `L` over `L ⊗ L` is
no direct sum of such tensor products. -/
theorem isDeligneProduct_tensorFunctor_and_not (h : ¬ Function.Surjective (algebraMap k L)) :
    IsLocallyFinite k (FGModuleCat.{v} L) ∧ IsSemisimple (FGModuleCat.{v} L) ∧
      Canon.IsDeligneProduct k (tensorFunctor k (A := L) (B := L)) ∧
        ¬ TensorCat.IsDeligneProduct k
          (Functor.uncurry.obj (tensorFunctor k (A := L) (B := L))) := by
  refine ⟨isLocallyFinite k L, isSemisimple_iff_isSemisimpleRing.2 inferInstance,
    isDeligneTensorProduct_iff.{v, v, v + 1}.1 (isDeligneTensorProduct_tensorFunctor k L L),
    fun hT => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Set.range (algebraMap k L) := not_forall.1 h
  let _ : Module (L ⊗[k] L) L :=
    Module.compHom L (Algebra.TensorProduct.lmul' k : L ⊗[k] L →ₐ[k] L).toRingHom
  have hsmul : ∀ b c z : L, (b ⊗ₜ[k] c : L ⊗[k] L) • z = b * c * z := fun b c z => rfl
  have : Module.Finite (L ⊗[k] L) L := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨z ⊗ₜ 1, by rw [hsmul, mul_one, mul_one]⟩
  let Z : FGModuleCat.{v} (L ⊗[k] L) := FGModuleCat.of (L ⊗[k] L) L
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := hT.exists_biproduct Z
  have hZ : 𝟙 Z ≠ 0 := fun h1 =>
    one_ne_zero (congrArg (fun f : Z ⟶ Z => f.hom.hom (1 : L)) h1)
  obtain ⟨i, f, g, hfg, hne⟩ :
      ∃ (i : Fin n) (f : tensorObj k (X i) (Y i) ⟶ Z) (g : Z ⟶ tensorObj k (X i) (Y i)),
        f ≫ g = 𝟙 _ ∧ 𝟙 (tensorObj k (X i) (Y i)) ≠ 0 := exists_retract b hb e hZ
  obtain ⟨x, y, hxy⟩ : ∃ (x : X i) (y : Y i), tensorObj.tmul k x y ≠ 0 := by
    by_contra hcon
    refine hne (tensorObj_hom_ext k fun x y => ?_)
    exact not_not.1 (not_exists.1 (not_exists.1 hcon x) y)
  have hx : x ≠ 0 := fun h0 => hxy (by rw [h0]; exact TensorProduct.zero_tmul _ _)
  have hy : y ≠ 0 := fun h0 => hxy (by rw [h0]; exact TensorProduct.tmul_zero _ _)
  refine smul_tmul_ne_tmul_smul (k := k) ha hx hy ?_
  have hf : ∀ t : tensorObj k (X i) (Y i), g.hom.hom (f.hom.hom t) = t := fun t =>
    congrArg (fun q : tensorObj k (X i) (Y i) ⟶ tensorObj k (X i) (Y i) => q.hom.hom t) hfg
  have h1 : f.hom.hom (tensorObj.tmul k (a • x) y) =
      (a * f.hom.hom (tensorObj.tmul k x y) : L) := by
    have h := f.hom.hom.map_smul (a ⊗ₜ[k] (1 : L)) (tensorObj.tmul k x y)
    have e₁ : (a ⊗ₜ[k] (1 : L)) • tensorObj.tmul k x y = tensorObj.tmul k (a • x) y :=
      congrArg (tensorObj.tmul k (a • x)) (one_smul L y)
    rw [e₁] at h
    exact h.trans ((hsmul _ _ _).trans (by rw [mul_one]))
  have h2 : f.hom.hom (tensorObj.tmul k x (a • y)) =
      (a * f.hom.hom (tensorObj.tmul k x y) : L) := by
    have h := f.hom.hom.map_smul ((1 : L) ⊗ₜ[k] a) (tensorObj.tmul k x y)
    have e₂ : ((1 : L) ⊗ₜ[k] a) • tensorObj.tmul k x y = tensorObj.tmul k x (a • y) :=
      congrArg (fun x' => tensorObj.tmul k x' (a • y)) (one_smul L x)
    rw [e₂] at h
    exact h.trans ((hsmul _ _ _).trans (by rw [one_mul]))
  exact ((hf _).symm.trans (congrArg g.hom.hom (h1.trans h2.symm))).trans (hf _)

end FieldExtension

end Published.Links.DeligneProduct
