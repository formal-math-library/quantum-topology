/-
Comparison of two constructions of the induced objects of the Drinfeld centre.
-/
import Canon.Bridge.Proofs.Export.Category.CentreInduction
import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.Lemmas.Links3.Proofs.Category.CentralExpectation
import Canon.Published3.Category.CentreInduction

/-!
# Induction to the Drinfeld centre

Let `C` be a pivotal category with a finite splitting family `S` of simple objects.  The proofs give
the direct sum of the objects `(S i ⊗ X) ⊗ (S i)ᘁ` a half-braiding, for any isomorphisms of the
objects `S i` with their double duals whose traces are non-zero scalars.  The object of the Drinfeld
centre that arises is isomorphic to the value at `X` of the official induction functor
`Published3.DrinfeldCenter.induction`; on the summand `i` the isomorphism is the associator
multiplied by the dimension of `S i`.  The factor is there because the two half-braidings use bases
that are dual to one another in two different ways.

The proofs call an object `Y` of the centre induced from `X` when it has maps `i : X ⟶ Y` and
`p : Y ⟶ X` of the underlying objects that satisfy three equations.  These maps exist exactly when
`Y` is the value at `X`, with the unit `i`, of a left adjoint of the forgetful functor, and `i`
determines `p`.

## Main statements

* `exists_iso_inductionCarrier`, `exists_iso_induction`: the underlying objects, and the objects of
  the centre.
* `isInducedObject_iff`: the induced objects.
* `homEquiv_eq_ofBijective`: the bijection between the morphisms of the centre out of an induced
  object and the morphisms of `C` out of `X`.
-/

noncomputable section

universe w v u

namespace Published3.Links.CentreInduction

open CategoryTheory CategoryTheory.Limits MonoidalCategory ExactPairing CenterInduction Pivotal
open CategoryTheory.PivotalCategoryB (pivotalIso)

/-! ### Mates -/

section Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The mate of the mate of a morphism `q : A ⟶ U ⊗ B` is `q` with an evaluation of `U`. -/
private theorem rightMate_mateIncl {A B U : C} (q : A ⟶ U ⊗ B) :
    rightMate (Bᘁ : C) B ((Aᘁ : C) ⊗ U) ((Uᘁ : C) ⊗ A)
        (Canon.mateIncl (pivotalIso A) (pivotalIso B) q) =
      (Uᘁ : C) ◁ q ⊗≫ ε_ U (Uᘁ : C) ▷ B ⊗≫ 𝟙 B := by
  symm
  apply eq_rightMate_of_evaluation
  rw [ExactPairing.tensor_evaluation]
  have h : q ▷ (Bᘁ : C) ⊗≫ U ◁ ε_ (Bᘁ : C) B =
      A ◁ Canon.mateIncl (pivotalIso A) (pivotalIso B) q ⊗≫ ε_ (Aᘁ : C) A ▷ U ⊗≫ 𝟙 (U ⊗ 𝟙_ C) :=
    Canon.whiskerRight_ev_eq_mateIncl (pivotalIso A) (pivotalIso B) q
  calc
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ q ▷ (Bᘁ : C) ⊗≫ (ε_ U (Uᘁ : C) ▷ (B ⊗ (Bᘁ : C)) ≫
        𝟙_ C ◁ ε_ (Bᘁ : C) B) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (q ▷ (Bᘁ : C) ⊗≫ U ◁ ε_ (Bᘁ : C) B) ⊗≫ ε_ U (Uᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The component of the half-braiding. -/
private theorem pushR_dmap (V : C) {A B U : C} (q : A ⟶ U ⊗ B) (p : (Aᘁ : C) ⊗ U ⟶ (Bᘁ : C)) :
    (α_ A V (Aᘁ : C)).hom ▷ U ≫ pushR V U (Uᘁ : C) A (Aᘁ : C) U ≫
        U ◁ dmap V (rightMate (Bᘁ : C) B ((Aᘁ : C) ⊗ U) ((Uᘁ : C) ⊗ A)
          (Canon.mateIncl (pivotalIso A) (pivotalIso B) q)) p =
      Canon.DrinfeldCenter.strand V q p ≫ U ◁ (α_ B V (Bᘁ : C)).hom := by
  rw [rightMate_mateIncl]
  calc
    _ = 𝟙 _ ⊗≫ (η_ U (Uᘁ : C) ▷ A ≫ (U ⊗ (Uᘁ : C)) ◁ q) ▷ V ▷ ((Aᘁ : C) ⊗ U) ⊗≫
        U ◁ ε_ U (Uᘁ : C) ▷ B ▷ V ▷ ((Aᘁ : C) ⊗ U) ⊗≫ U ◁ B ◁ V ◁ p := by
      dsimp only [pushR, dmap]; monoidal
    _ = 𝟙 _ ⊗≫ q ▷ V ▷ ((Aᘁ : C) ⊗ U) ⊗≫
        (η_ U (Uᘁ : C) ▷ U ⊗≫ U ◁ ε_ U (Uᘁ : C)) ▷ B ▷ V ▷ ((Aᘁ : C) ⊗ U) ⊗≫
          U ◁ B ◁ V ◁ p := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'', Canon.DrinfeldCenter.strand, MonoidalCategory.tensorHom_def,
        Iso.trans_hom, whiskerRightIso_hom]
      monoidal

end Mates

/-! ### The half-braidings -/

section Induction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The canonical morphism to the induced object, for any way to write the identity as a sum of
morphisms that factor through members of the family. -/
private theorem iota_eq_sum {ι : Type*} {X X' : ι → C} [∀ i, ExactPairing (X i) (X' i)] (V : C)
    [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X) {Z Z' : C} [ExactPairing Z Z']
    {J : Type*} [Fintype J] {idx : J → ι} (a : ∀ j, X (idx j) ⟶ Z) (b : ∀ j, Z ⟶ X (idx j))
    (hab : ∑ j, b j ≫ a j = 𝟙 Z) :
    iota X' V h Z Z' = ∑ j, dmap V (rightMate (X (idx j)) (X' (idx j)) Z Z' (a j)) (b j) ≫
      inj X X' V (idx j) := by
  calc
    _ = dmap V (𝟙 Z') (∑ j, b j ≫ a j) ≫ iota X' V h Z Z' := by rw [hab, dmap_id, Category.id_comp]
    _ = _ := by
      rw [dmap_sum_right, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← iota_family X' V h (idx j)]
      have h1 := iota_dinatural X' V h (X (idx j)) (X' (idx j)) Z Z' (a j)
      have h2 : dmap V (𝟙 Z') (b j ≫ a j) = dmap V (𝟙 Z') (b j) ≫ dmap V (𝟙 Z') (a j) := by
        rw [dmap_comp, Category.id_comp]
      rw [h2, Category.assoc, ← h1, dmap_comp_assoc, Category.id_comp, Category.comp_id]

variable [RightRigidCategory C] [PivotalCategoryB C] {ι : Type*} {S : ι → C}

/-- The right trace of the inverse of the pivotal isomorphism of a member of the family is a
non-zero scalar, if this holds for some isomorphism with the double dual. -/
private theorem exists_dim_eq_smul (hS : IsSplittingFamily k S) (i : ι)
    (ψ : S i ≅ (((S i)ᘁ)ᘁ : C)) {δ : k} (hδ : Canon.rightQuantumTrace ψ.inv = δ • 𝟙 (𝟙_ C))
    (hδ0 : δ ≠ 0) :
    ∃ d : k, d ≠ 0 ∧ Canon.rightQuantumTrace (pivotalIso (S i)).inv = d • 𝟙 (𝟙_ C) := by
  obtain ⟨c, hc⟩ := hS.exists_smul_id_eq i (ψ.hom ≫ (pivotalIso (S i)).inv)
  have h' : (pivotalIso (S i)).inv = c • ψ.inv := by
    rw [← cancel_epi ψ.hom, ← hc]
    simp
  refine ⟨c * δ, mul_ne_zero (fun h0 => hS.id_ne_zero i ?_) hδ0, ?_⟩
  · rw [← (pivotalIso (S i)).hom_inv_id, h', h0, zero_smul, comp_zero]
  · rw [h', Canon.rightQuantumTrace_smul, hδ, smul_smul]

attribute [local instance] PivotalCategoryB.leftDualPairing

variable [Fintype ι] [HasFiniteBiproducts C]

/-- The half-braiding of the official induced object at a member of the family. -/
private theorem smul_braidComp (h : Canon.IsSplittingFamily k S)
    (h' : IsSplitSemisimple k fun i => ((S i)ᘁ : C)) (h1 : 𝟙 (𝟙_ C) ≠ 0) {d : ι → k}
    (hd : ∀ i, Canon.rightQuantumTrace (pivotalIso (S i)).inv = d i • 𝟙 (𝟙_ C))
    (hd0 : ∀ i, d i ≠ 0) (X U : C) (i : ι) :
    (d i • (α_ (S i) X ((S i)ᘁ : C)).hom) ▷ U ≫ braidComp S X h' U (Uᘁ : C) ((S i)ᘁ : C) (S i) =
      ∑ j, Canon.DrinfeldCenter.inductionBlock h X U i j ≫
        U ◁ ((d j • (α_ (S j) X ((S j)ᘁ : C)).hom) ≫ inj (fun i => ((S i)ᘁ : C)) S X j) := by
  have key := Canon.DrinfeldCenter.sum_mateProj_mateIncl h h1 hd U
    (fun j i => Module.finrank k (S i ⟶ U ⊗ S j)) (fun j i b => h.proj (U ⊗ S j) i b)
    (fun j i b => h.incl (U ⊗ S j) i b) (fun j => h.total (U ⊗ S j)) i
  have hab : ∑ x : Σ j, Fin (Module.finrank k (S i ⟶ U ⊗ S j)),
      Canon.mateProj (h.proj (U ⊗ S x.1) i x.2) ≫ (((d i)⁻¹ * d x.1) •
        Canon.mateIncl (pivotalIso (S i)) (pivotalIso (S x.1)) (h.incl (U ⊗ S x.1) i x.2)) =
          𝟙 (((S i)ᘁ : C) ⊗ U) := by
    rw [Fintype.sum_sigma]
    simp only [Linear.comp_smul, mul_smul, ← Finset.smul_sum]
    rw [key, smul_smul, inv_mul_cancel₀ (hd0 i), one_smul]
  rw [braidComp, iota_eq_sum X h' _ _ hab, Fintype.sum_sigma]
  simp only [whiskerLeft_sum, Preadditive.comp_sum, Canon.DrinfeldCenter.inductionBlock,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rightMate_smul, dmap_smul_left]
  have hb := pushR_dmap X (h.incl (U ⊗ S j) i b) (Canon.mateProj (h.proj (U ⊗ S j) i b))
  have hij : (d i)⁻¹ * d j * d i = d j := by rw [mul_right_comm, inv_mul_cancel₀ (hd0 i), one_mul]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, smul_smul, hij, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% hb]

/-- The isomorphism of the summands of the two induced objects: a multiple of the associator. -/
private def summandIso (S : ι → C) (X : C) {d : ι → k} (hd0 : ∀ i, d i ≠ 0) (i : ι) :
    Canon.DrinfeldCenter.inductionSummand X S i ≅ summand (fun i => ((S i)ᘁ : C)) S X i where
  hom := d i • (α_ (S i) X ((S i)ᘁ : C)).hom
  inv := (d i)⁻¹ • (α_ (S i) X ((S i)ᘁ : C)).inv
  hom_inv_id := by simp [smul_smul, hd0 i]
  inv_hom_id := by simp [smul_smul, hd0 i]

/-- The isomorphism of the underlying objects commutes with the half-braidings. -/
private theorem mapIso_summandIso_comm (h : Canon.IsSplittingFamily k S)
    (h' : IsSplitSemisimple k fun i => ((S i)ᘁ : C)) (h1 : 𝟙 (𝟙_ C) ≠ 0) {d : ι → k}
    (hd : ∀ i, Canon.rightQuantumTrace (pivotalIso (S i)).inv = d i • 𝟙 (𝟙_ C))
    (hd0 : ∀ i, d i ≠ 0) (X U : C) :
    (biproduct.mapIso (summandIso S X hd0)).hom ▷ U ≫ sigma S X h' U (Uᘁ : C) =
      (∑ i, ∑ j, biproduct.π _ i ▷ U ≫ Canon.DrinfeldCenter.inductionBlock h X U i j ≫
        U ◁ biproduct.ι _ j) ≫ U ◁ (biproduct.mapIso (summandIso S X hd0)).hom := by
  rw [biproduct.mapIso_hom]
  simp only [Preadditive.sum_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    biproduct.ι_map]
  rw [← Category.id_comp (biproduct.map _), ← Canon.DrinfeldCenter.total_biproduct,
    Preadditive.sum_comp, sum_whiskerRight, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := iota_whiskerRight_sigma S X h' U (Uᘁ : C) ((S i)ᘁ : C) (S i)
  rw [iota_family S X h' i] at hi
  rw [Category.assoc, biproduct.ι_map, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, hi, ← Preadditive.comp_sum]
  exact congrArg _ (smul_braidComp h h' h1 hd hd0 X U i)

/-- **The underlying object of the induced object.**  The direct sum of the objects
`(S i ⊗ X) ⊗ (S i)ᘁ` is isomorphic, by the associators, to the underlying object of the official
induced object. -/
theorem exists_iso_inductionCarrier (hS : IsSplittingFamily k S) (X : C) :
    ∃ e : Canon.DrinfeldCenter.inductionCarrier S X ≅
        (TensorCat.DrinfeldCenter.forget C).obj ((Published3.DrinfeldCenter.induction hS).obj X),
      ∀ i, biproduct.ι (Canon.DrinfeldCenter.inductionSummand X S) i ≫ e.hom =
        (α_ (S i) X ((S i)ᘁ : C)).hom ≫ biproduct.ι (fun i => S i ⊗ X ⊗ ((S i)ᘁ : C)) i :=
  ⟨biproduct.mapIso fun i => α_ (S i) X ((S i)ᘁ : C),
    fun i => biproduct.ι_map (fun i => (α_ (S i) X ((S i)ᘁ : C)).hom) i⟩

/-- **The induced object.**  For all isomorphisms `ψ i` of the objects `S i` with their double duals
whose right traces are non-zero scalars, the induced object of the proofs is isomorphic in the
Drinfeld centre to the official one.  On the summand `i` the isomorphism is the associator,
multiplied by the dimension of `S i`. -/
theorem exists_iso_induction (hS : IsSplittingFamily k S) (ψ : ∀ i, S i ≅ (((S i)ᘁ)ᘁ : C))
    {δ : ι → k} (h1 : 𝟙 (𝟙_ C) ≠ 0) (hδ : ∀ i, Canon.rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C))
    (hδ0 : ∀ i, δ i ≠ 0) (X : C) :
    ∃ (e : (Published3.DrinfeldCenter.induction hS).obj X ≅ Canon.DrinfeldCenter.inductionObj
        (C := C) (Export.isSplittingFamily_toOther hS) ψ δ X h1 hδ hδ0) (d : ι → k),
      (∀ i, PivotalCategoryB.dim (S i) = d i • 𝟙 (𝟙_ C)) ∧
      ∀ i, biproduct.ι (Canon.DrinfeldCenter.inductionSummand X S) i ≫
        (TensorCat.DrinfeldCenter.forget C).map e.inv =
          d i • ((α_ (S i) X ((S i)ᘁ : C)).hom ≫
            biproduct.ι (fun i => S i ⊗ X ⊗ ((S i)ᘁ : C)) i) := by
  choose d hd0 hd using fun i => exists_dim_eq_smul hS i (ψ i) (hδ i) (hδ0 i)
  let F : Center.Hom (Canon.DrinfeldCenter.inductionObj
      (C := C) (Export.isSplittingFamily_toOther hS) ψ δ X h1 hδ hδ0)
        ((Published3.DrinfeldCenter.induction hS).obj X) :=
    ⟨(biproduct.mapIso (summandIso S X hd0)).hom, fun U =>
      mapIso_summandIso_comm _ _ h1 hd hd0 X U⟩
  have : IsIso F.f := inferInstanceAs (IsIso (biproduct.mapIso (summandIso S X hd0)).hom)
  refine ⟨(Center.isoMk F).symm, d, fun i => ?_, fun i => ?_⟩
  · rw [← CentralExpectation.rightQuantumTrace_pivotalIso, hd]
  · exact (biproduct.ι_map (fun i => (summandIso S X hd0 i).hom) i).trans
      (Linear.smul_comp _ _ _ _ _ _)

end Induction

/-! ### Induced objects -/

section IsInduced

open Canon Canon.DrinfeldCenter

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {ι : Type w} [Fintype ι] {s : ι → C} {h : Canon.IsSplittingFamily k s} {u : ι} {e : s u ≅ 𝟙_ C}
  {ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)} {δ : ι → k}

/-- **Induced objects.**  An object `Y` of the Drinfeld centre is the value at `X` of a left adjoint
of the forgetful functor, with the unit `i`, exactly when it is induced from `X` in the sense of the
proofs, through `i` and some projection `p`.  There is only one such projection. -/
theorem isInducedObject_iff [HasFiniteBiproducts C] (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ j, rightQuantumTrace (ψ j).inv = δ j • 𝟙 (𝟙_ C)) (hδ0 : ∀ j, δ j ≠ 0)
    (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) {X : C} {Y : DrinfeldCenter C}
    (i : X ⟶ Y.1) :
    Center.IsInducedObject Y i ↔ ∃! p : Y.1 ⟶ X, IsInduced h e ψ δ X Y i p := by
  refine ⟨fun hY => ?_,
    fun ⟨p, H, _⟩ (Z : DrinfeldCenter C) => (H.homEquiv h1 hδ hu Z).bijective⟩
  obtain ⟨W, iW, pW, HW⟩ : ∃ (W : DrinfeldCenter C) (iW : X ⟶ W.1) (pW : W.1 ⟶ X),
      IsInduced h e ψ δ X W iW pW := ⟨_, _, _, isInduced_inductionObj h e ψ δ X h1 hδ hδ0 hu⟩
  obtain ⟨f, hf⟩ : ∃ f : Y ⟶ W, i ≫ f.f = iW := (hY W).2 iW
  obtain ⟨g, rfl⟩ : ∃ g : W ⟶ Y, iW ≫ g.f = i := (HW.homEquiv h1 hδ hu Y).surjective i
  have hgf : g ≫ f = 𝟙 W := (HW.homEquiv h1 hδ hu W).injective
    ((Category.assoc _ _ _).symm.trans (hf.trans (Category.comp_id iW).symm))
  have hfg : f ≫ g = 𝟙 Y := (hY Y).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g.f) hf).trans (Category.comp_id _).symm))
  have H : IsInduced h e ψ δ X Y (iW ≫ g.f) (f.f ≫ pW) :=
    .of_retract h e hu HW.incl_proj HW.braiding f g hfg
      ((congrArg (fun m : W ⟶ W => m.f) hgf).trans HW.average_eq_id.symm)
  refine ⟨_, H, fun p Hp => ?_⟩
  have := Export.CentreInduction.average_comp_proj (Z := Y) hu H.incl_proj H.braiding p
  rw [Hp.average_eq_id] at this
  exact this.symm.trans (Category.id_comp _)

/-- **The bijection of an induced object.**  The map from the morphisms out of an induced object `Y`
of the centre to the morphisms of `C` out of `X` is the bijection that makes `Y` the value at `X` of
a left adjoint of the forgetful functor. -/
theorem homEquiv_eq_ofBijective (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ j, rightQuantumTrace (ψ j).inv = δ j • 𝟙 (𝟙_ C))
    (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) {X : C} {Y : DrinfeldCenter C} {i : X ⟶ Y.1}
    {p : Y.1 ⟶ X} (H : IsInduced h e ψ δ X Y i p) (hY : Center.IsInducedObject Y i)
    (Z : DrinfeldCenter C) :
    (H.homEquiv h1 hδ hu Z).toEquiv = Equiv.ofBijective (fun f : Y ⟶ Z => i ≫ f.f) (hY Z) :=
  Equiv.ext fun _ => rfl

end IsInduced

end Published3.Links.CentreInduction
