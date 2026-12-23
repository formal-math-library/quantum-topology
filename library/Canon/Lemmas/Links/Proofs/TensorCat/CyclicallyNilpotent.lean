import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.Checks.TensorCat.CyclicChain
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.LaxImage
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Other.Proofs.Category.Fusion.Nilpotent
import Canon.Other.Proofs.Lemmas.Category.Grading.AdjointSubcategory

/-!
# Two definitions of cyclically nilpotent categories

`TensorCat.IsCyclicallyNilpotent` builds a category from the finite dimensional vector spaces by
faithful extensions by cyclic groups, up to tensor equivalence at every step.
`Canon.IsCyclicallyNilpotent` asks a semisimple tensor category for a chain of tensor
subcategories, from a trivial one to the whole category, in which every term is faithfully graded
by a cyclic group with the previous term as trivial component.

Both say the same of a fusion category, and more generally of a semisimple tensor category whose
unit object has only the scalars as endomorphisms. The first definition implies this condition, as
it starts from the vector spaces over the base field; a trivial category in the sense of the second
may have a larger division algebra as endomorphisms of its unit object.

## Main results

* `Published.Links.CyclicallyNilpotent.isCyclicallyNilpotent_iff`
* `Published.Links.CyclicallyNilpotent.isCyclicallyNilpotent_iff_of_isFusionCategory`
-/

universe g w v u

open CategoryTheory Limits MonoidalCategory

namespace Published.Links.CyclicallyNilpotent

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Canon.IsSemisimpleCategory C]

section Grading

variable {G : Type g} [Group G]

/-- Gradings in the sense of `TensorCat.Grading` and of `Canon.Grading` that have the same
components are faithful together. -/
theorem isFaithful_iff_of_component_eq {γ : TensorCat.Grading G C} {Γ : Canon.Grading C G}
    (h : γ.component = Γ.component) : γ.IsFaithful ↔ Γ.IsFaithful := by
  unfold TensorCat.Grading.IsFaithful
  rw [h]
  constructor
  · intro h g
    obtain ⟨X, hX, h0⟩ := h g
    obtain ⟨S, _, r, -⟩ := Canon.exists_simple_retract_comp_ne_zero
      fun h => h0 ((IsZero.iff_id_eq_zero X).2 h)
    exact ⟨_, Γ.degree_eq_of_component r hX⟩
  · intro h g
    obtain ⟨s, rfl⟩ := h g
    exact ⟨s.rep, (Γ.component_simple_iff _ _).2 (by rw [Canon.SimpleClass.mk_rep]),
      Simple.not_isZero _⟩

/-- The components of a `Canon.Grading` are those of a `TensorCat.Grading`. -/
theorem exists_component_eq_canon (Γ : Canon.Grading C G) :
    ∃ γ : TensorCat.Grading G C, γ.component = Γ.component := by
  refine ⟨TensorCat.Grading.ofTensorAdditive Γ.component Γ.component_tensor ?_ ?_ ?_, rfl⟩
  · intro g h hgh X Y hX hY f
    by_contra hf
    obtain ⟨S, _, r, hr⟩ := Canon.exists_simple_retract_comp_ne_zero hf
    exact hgh ((Γ.degree_eq_of_component r hX).symm.trans (hY S _ hr))
  · intro X
    obtain ⟨n, S, hS, b, hb, e⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    exact ⟨n, fun i => Γ.degree (@Canon.SimpleClass.mk C _ _ (S i) (hS i)), S, b, fun i =>
      have := hS i
      (Γ.component_simple_iff _ _).2 rfl, hb, e⟩
  · intro g n Y b hb hY Z _ f hf
    obtain ⟨i, hi⟩ : ∃ i, f ≫ b.π i ≠ 0 := by
      by_contra! hall
      refine hf ?_
      rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [reassoc_of% hall i, zero_comp]
    exact hY i Z _ hi

/-- The components of a `TensorCat.Grading` are those of a `Canon.Grading`. -/
theorem exists_component_eq_official (γ : TensorCat.Grading G C) :
    ∃ Γ : Canon.Grading C G, γ.component = Γ.component := by
  choose d hd using fun s : Canon.SimpleClass C => γ.exists_component_of_simple s.rep
  have hd' (X : C) [Simple X] : γ.component (d (Canon.SimpleClass.mk X)) X :=
    γ.of_iso (Canon.SimpleClass.rep_mk X).some (hd _)
  refine ⟨⟨d, fun X Y Z _ _ _ f hf =>
    γ.eq_of_hom_ne_zero (hd' Z) (γ.tensor_mem (hd' X) (hd' Y)) hf⟩, ?_⟩
  ext g X
  refine ⟨fun hX Z _ f hf => γ.eq_of_hom_ne_zero (hd' Z) hX hf, fun hX => ?_⟩
  obtain ⟨n, S, hS, b, ⟨hb⟩, ⟨e⟩⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
  refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun i => ?_)
  have := hS i
  have hi : d (Canon.SimpleClass.mk (S i)) = g := hX (S i) (b.ι i ≫ e.inv) fun h0 =>
    id_nonzero (S i) (by
      rw [← bicone_ι_π_self b i, ← Category.comp_id (b.ι i), ← e.inv_hom_id, reassoc_of% h0,
        zero_comp, zero_comp])
  exact hi ▸ hd' (S i)

end Grading

/-- A tensor subcategory of a tensor subcategory `S` of `C`, as a tensor subcategory of `C`. -/
def image (S : Canon.TensorSubcategory C) (T : Canon.TensorSubcategory S.prop.FullSubcategory) :
    Canon.TensorSubcategory C where
  prop X := ∃ hX : S.prop X, T.prop ⟨X, hX⟩
  prop_unit := ⟨S.prop_unit, T.prop_unit⟩
  prop_tensor X Y := fun ⟨hX, hX'⟩ ⟨hY, hY'⟩ =>
    ⟨S.prop_tensor X Y hX hY, T.prop_tensor _ _ hX' hY'⟩
  prop_rightDual X := fun ⟨hX, hX'⟩ => ⟨S.prop_rightDual X hX, T.prop_rightDual _ hX'⟩
  prop_leftDual X := fun ⟨hX, hX'⟩ => ⟨S.prop_leftDual X hX, T.prop_leftDual _ hX'⟩
  isClosedUnderSubobjects := ⟨fun {X Y} f _ ⟨hY, hY'⟩ => by
    have hX := S.prop.prop_of_mono f hY
    let f' : (⟨X, hX⟩ : S.prop.FullSubcategory) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk f
    have : Mono f' := S.prop.ι.mono_of_mono_map (inferInstanceAs (Mono f))
    exact ⟨hX, T.prop.prop_of_mono f' hY'⟩⟩
  isClosedUnderQuotients := ⟨fun {X Y} f _ ⟨hX, hX'⟩ => by
    have hY := S.prop.prop_of_epi f hX
    let f' : (⟨X, hX⟩ : S.prop.FullSubcategory) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk f
    have : Epi f' := S.prop.ι.epi_of_epi_map (inferInstanceAs (Epi f))
    exact ⟨hY, T.prop.prop_of_epi f' hX'⟩⟩
  isClosedUnderFiniteProducts := ⟨fun J _ => ⟨fun X ⟨p⟩ => by
    have hX : S.prop X := S.prop.prop_of_isLimit p.isLimit fun j => (p.prop_diag_obj j).1
    let F : Discrete J ⥤ S.prop.FullSubcategory :=
      S.prop.lift p.diag fun j => (p.prop_diag_obj j).1
    let c : Cone F :=
      { pt := ⟨X, hX⟩
        π := { app := fun j => ObjectProperty.homMk (p.π.app j)
               naturality := fun i j f => ObjectProperty.hom_ext _ (p.π.naturality f) } }
    have hc : IsLimit c := isLimitOfReflects S.prop.ι p.isLimit
    exact ⟨hX, T.prop.prop_of_isLimit hc fun j => (p.prop_diag_obj j).2⟩⟩⟩

/-- The trivial component of a faithful `TensorCat.Grading` of a tensor subcategory `S` of `C` is a
tensor subcategory of `C`, and the trivial component of a faithful `Canon.Grading` of `S`. -/
theorem exists_trivialComponent {G : Type g} [Group G] (S : Canon.TensorSubcategory C)
    {P Q : ObjectProperty C} (_ : Q.IsMonoidal) (hQ : S.prop = Q)
    (γ : TensorCat.Grading G Q.FullSubcategory) (hγ : γ.IsFaithful)
    (hP : ∀ X, P X ↔ ∃ hX : Q X, γ.component 1 ⟨X, hX⟩) :
    ∃ T : Canon.TensorSubcategory C, T.prop = P ∧ T ≤ S ∧
      ∃ Γ : Canon.Grading S.prop.FullSubcategory G, Γ.IsFaithful ∧
        ∀ X, Γ.component 1 X ↔ T.prop X.obj := by
  subst hQ
  obtain ⟨Γ, h⟩ := exists_component_eq_official γ
  refine ⟨image S Γ.trivialComponent, ?_, fun X hX => hX.1, Γ,
    (isFaithful_iff_of_component_eq h).1 hγ, fun X => ⟨fun h => ⟨X.property, h⟩, fun h => h.2⟩⟩
  ext X
  rw [hP X, h]
  rfl

variable (k : Type w) [Field k] [Linear k C]

omit [MonoidalPreadditive C] [RigidCategory C] [Canon.IsSemisimpleCategory C] in
/-- The unit object of a tensor subcategory has the endomorphisms of the unit object of `C`. -/
theorem finrank_end_unit (Q : ObjectProperty C) [Q.IsMonoidal] :
    Module.finrank k (𝟙_ Q.FullSubcategory ⟶ 𝟙_ Q.FullSubcategory) =
      Module.finrank k (𝟙_ C ⟶ 𝟙_ C) :=
  (InducedCategory.homLinearEquiv (R := k) (F := ObjectProperty.FullSubcategory.obj)
    (X := 𝟙_ Q.FullSubcategory) (Y := 𝟙_ Q.FullSubcategory)).finrank_eq

/-- A tensor subcategory that is tensor equivalent to the finite dimensional vector spaces is
trivial, and its unit object has only the scalars as endomorphisms. -/
theorem isTrivialTensorCategory_of_isTensorEquivalent (S : Canon.TensorSubcategory C)
    {Q : ObjectProperty C} (_ : Q.IsMonoidal) (hQ : S.prop = Q)
    (h : TensorCat.IsTensorEquivalent k Q.FullSubcategory (FGModuleCat.{w} k)) :
    Canon.IsTrivialTensorCategory S.prop.FullSubcategory ∧
      Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := by
  subst hQ
  obtain ⟨F, hM, hF, hE⟩ := id h
  have := hF.additive
  have := hF.linear
  have h1 : Simple (𝟙_ (FGModuleCat.{w} k)) := TensorCat.fgModuleCat_simple_field
  have h2 : Simple (𝟙_ S.prop.FullSubcategory) := by
    have : Simple (F.obj (𝟙_ S.prop.FullSubcategory)) :=
      Simple.of_iso (Functor.Monoidal.εIso F).symm
    exact (simple_obj_iff F _).1 this
  refine ⟨⟨h2, fun X hX => ?_⟩, ?_⟩
  · obtain ⟨n, p, i, hsum⟩ := TensorCat.exists_sum_comp_eq_id_of_isTensorEquivalent_vec h X
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra! hall
      refine id_nonzero X ?_
      rw [← hsum]
      exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_comp]
    have := isIso_of_hom_simple hj
    exact ⟨asIso (p j)⟩
  · have : TensorCat.IsFusion k (FGModuleCat.{w} k) := TensorCat.fgModuleCat_isFusion
    have : TensorCat.IsFusion k S.prop.FullSubcategory := h.symm.isFusion
    rw [← finrank_end_unit k S.prop]
    exact (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ S.prop.FullSubcategory)))
      TensorCat.IsFusion.unit_end).finrank_eq.symm.trans (Module.finrank_self k)

/-- A trivial tensor subcategory is tensor equivalent to the finite dimensional vector spaces, if
the unit object has only the scalars as endomorphisms. -/
theorem isTensorEquivalent_of_isTrivialTensorCategory [MonoidalLinear k C]
    (hk : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) (S : Canon.TensorSubcategory C)
    (h : Canon.IsTrivialTensorCategory S.prop.FullSubcategory) :
    TensorCat.IsTensorEquivalent k S.prop.FullSubcategory (FGModuleCat.{w} k) := by
  rw [← finrank_end_unit k S.prop] at hk
  have hfin : Module.Finite k (𝟙_ S.prop.FullSubcategory ⟶ 𝟙_ S.prop.FullSubcategory) :=
    Module.finite_of_finrank_eq_succ hk
  have hsum (X : S.prop.FullSubcategory) : ∃ (n : ℕ) (i : Fin n → (𝟙_ S.prop.FullSubcategory ⟶ X))
      (p : Fin n → (X ⟶ 𝟙_ S.prop.FullSubcategory)), ∑ j, p j ≫ i j = 𝟙 X := by
    obtain ⟨n, T, p, s, hT, -, htot⟩ :=
      (Canon.IsSemisimpleCategory.isSemisimpleObject X).exists_total
    have e (j : Fin n) : T j ≅ 𝟙_ S.prop.FullSubcategory := (h.2 (T j) (hT j)).some
    refine ⟨n, fun j => (e j).inv ≫ s j, fun j => p j ≫ (e j).hom, ?_⟩
    rw [← htot]
    simp
  have : Canon.IsFusionCategory k S.prop.FullSubcategory :=
    { finiteDimensional_hom := fun X Y => by
        obtain ⟨n, i, p, hX⟩ := hsum X
        obtain ⟨m, i', p', hY⟩ := hsum Y
        let φ : (X ⟶ Y) →ₗ[k] Fin n → Fin m →
            (𝟙_ S.prop.FullSubcategory ⟶ 𝟙_ S.prop.FullSubcategory) :=
          { toFun := fun f a b => i a ≫ f ≫ p' b
            map_add' := fun f f' => by ext; simp
            map_smul' := fun c f => by ext; simp }
        refine Module.Finite.of_injective φ ((injective_iff_map_eq_zero φ).2 fun f hf => ?_)
        rw [← Category.id_comp f, ← Category.comp_id f, ← hX, ← hY]
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
        have hab : i a ≫ f ≫ p' b = 0 := congrFun (congrFun hf a) b
        rw [reassoc_of% hab, zero_comp, comp_zero]
      finite_simpleClass := by
        refine @Finite.of_subsingleton _ ⟨fun s t => Canon.SimpleClass.eq_of_iso ?_⟩
        exact (h.2 s.rep inferInstance).some ≪≫ (h.2 t.rep inferInstance).some.symm
      finrank_end_unit := hk }
  have := TensorCat.IsFusion.of_otherFusionCategory k S.prop.FullSubcategory
  exact TensorCat.isTensorEquivalent_fgModuleCat_of_forall_sum k hsum

variable (C) in
/-- A semisimple tensor category is cyclically nilpotent in the sense of
`TensorCat.IsCyclicallyNilpotent` exactly when it is so in the sense of
`Canon.IsCyclicallyNilpotent` and its unit object has only the scalars as endomorphisms. -/
theorem isCyclicallyNilpotent_iff [MonoidalLinear k C] :
    TensorCat.IsCyclicallyNilpotent k C ↔
      Canon.IsCyclicallyNilpotent C ∧ Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := by
  constructor
  · intro h
    obtain ⟨n, P, hM, h0, hn, hs⟩ := Checks.CyclicChain.hasCyclicChain h
    have key : ∀ d i, i + d = n → ∃ S : Canon.TensorSubcategory C, S.prop = P i := by
      intro d
      induction d with
      | zero =>
        rintro i rfl
        exact ⟨⊤, funext fun X => propext ⟨fun _ => hn X, fun _ => trivial⟩⟩
      | succ d ih =>
        intro i hi
        obtain ⟨S, hS⟩ := ih (i + 1) (by omega)
        obtain ⟨G, _, _, γ, hγ, h1⟩ := hs i (by omega)
        obtain ⟨T, hT, -⟩ := exists_trivialComponent S (hM (i + 1)) hS γ hγ h1
        exact ⟨T, hT⟩
    choose S hS using fun i : Fin (n + 1) => key (n - i) i (by omega)
    obtain ⟨h2, h3⟩ := isTrivialTensorCategory_of_isTensorEquivalent k (S 0) (hM 0) (hS 0) h0
    refine ⟨⟨n, S, h2, ?_, fun i => ?_⟩, h3⟩
    · refine Canon.TensorSubcategory.ext ?_
      rw [hS]
      exact funext fun X => propext ⟨fun _ => trivial, fun _ => hn X⟩
    · obtain ⟨G, _, hG, γ, hγ, h1⟩ := hs i i.2
      obtain ⟨T, hT, hle, Γ, hΓ⟩ :=
        exists_trivialComponent (S i.succ) (hM (i + 1)) (hS _) γ hγ h1
      obtain rfl : T = S i.castSucc := Canon.TensorSubcategory.ext (hT.trans (hS i.castSucc).symm)
      exact ⟨hle, G, inferInstance, hG, Γ, hΓ⟩
  · rintro ⟨⟨n, S, h0, hn, hs⟩, hk⟩
    have key (i : Fin (n + 1)) : TensorCat.IsCyclicallyNilpotent k (S i).prop.FullSubcategory := by
      induction i using Fin.induction with
      | zero => exact .vec _ (isTensorEquivalent_of_isTrivialTensorCategory k hk (S 0) h0)
      | succ i ih =>
        obtain ⟨hle, G, _, hG, Γ, hΓ, h1⟩ := hs i
        have : IsCyclic G := hG
        obtain ⟨γ, hγ⟩ := exists_component_eq_canon Γ
        refine .extension _ (S i.castSucc).prop.FullSubcategory G γ
          ((isFaithful_iff_of_component_eq hγ).2 hΓ) ?_ ih
        let E : (S i.castSucc).prop.FullSubcategory ⥤ (S i.succ).prop.FullSubcategory :=
          (S i.succ).prop.lift (S i.castSucc).prop.ι fun X => hle X.obj X.property
        let _ : E.Monoidal := TensorCat.SubcategoryLift.monoidal _ _ fun X => hle X.obj X.property
        have : E.Additive := TensorCat.SubcategoryLift.additive _ _ fun X => hle X.obj X.property
        have : E.Linear k := TensorCat.SubcategoryLift.linear _ _ fun X => hle X.obj X.property
        refine TensorCat.SubcategoryLift.isTensorEquivalent (γ.component 1) E (fun X => ?_)
          fun Y hY => ?_
        · rw [hγ]
          exact (h1 _).2 X.property
        · rw [hγ] at hY
          exact ⟨⟨Y.obj, (h1 _).1 hY⟩, ⟨Iso.refl _⟩⟩
    refine TensorCat.IsCyclicallyNilpotent.of_isTensorEquivalent k (key (Fin.last n))
      (Checks.CyclicChain.isTensorEquivalent_of_forall _ fun X => ?_).symm
    rw [hn]
    trivial

/-- A fusion category is cyclically nilpotent in the sense of `TensorCat.IsCyclicallyNilpotent`
exactly when it is so in the sense of `Canon.IsCyclicallyNilpotent`. -/
theorem isCyclicallyNilpotent_iff_of_isFusionCategory (D : Type u) [Category.{v} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    [Canon.IsFusionCategory k D] :
    TensorCat.IsCyclicallyNilpotent k D ↔ Canon.IsCyclicallyNilpotent D :=
  (isCyclicallyNilpotent_iff D k).trans
    (and_iff_left (Canon.IsFusionCategory.finrank_end_unit (k := k) (C := D)))

end Published.Links.CyclicallyNilpotent
