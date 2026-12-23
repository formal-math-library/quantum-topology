import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Idempotents in bounded below derived categories

In a triangulated category with countable powers every idempotent splits: the image of an idempotent
of `X` is the kernel of a split epimorphism from the countable power of `X` to itself. The bounded
below derived category of an abelian category with enough injectives and countable products has
countable powers, since the power of a complex of injective objects can be formed termwise.

## Main results

* `isIdempotentComplete_of_hasProduct`
* the instance `IsIdempotentComplete (DerivedCategory.Plus A)`
-/

open CategoryTheory Limits Pretriangulated Preadditive

namespace ComparisonTheorems.GeometricCanonicalBasis

section Powers

variable {C D : Type*} [Category* C] [Category* D]

/-- Idempotents split in a pretriangulated category in which every object has a countable power. -/
theorem isIdempotentComplete_of_hasProduct [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [∀ X : C, HasProduct fun _ : ℕ => X] : IsIdempotentComplete C where
  idempotents_split X e he := by
    let P := ∏ᶜ fun _ : ℕ => X
    let π (n : ℕ) : P ⟶ X := Pi.π _ n
    let i : X ⟶ P := Pi.lift fun | 0 => 𝟙 X | _ + 1 => 0
    let g : P ⟶ P := Pi.lift fun n => π n ≫ (𝟙 X - e) + π (n + 1) ≫ e
    let s : P ⟶ P := Pi.lift fun
      | 0 => π 0 ≫ (𝟙 X - e)
      | n + 1 => π (n + 1) ≫ (𝟙 X - e) + π n ≫ e
    have hi : i ≫ π 0 = 𝟙 X := by simp [i, π]
    have hsg : s ≫ g = 𝟙 P := Pi.hom_ext _ _ fun n => by cases n <;> simp [s, g, π, he]
    have hgs : π 0 ≫ e ≫ i = 𝟙 P - g ≫ s := Pi.hom_ext _ _ fun n => by
      cases n <;> simp [s, g, π, he, i]
    obtain ⟨Y, k, d, hT⟩ := distinguished_cocone_triangle₁ g
    have hgd : g ≫ d = 0 := comp_distTriang_mor_zero₂₃ _ hT
    have : Mono k := Triangle.mono₁ _ hT <| show d = 0 by
      rw [← Category.id_comp d, ← hsg, Category.assoc, hgd, comp_zero]
    have hkg : k ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h0 : (π 0 ≫ e ≫ i) ≫ g = 0 := by
      rw [hgs, sub_comp, Category.assoc, hsg, Category.id_comp, Category.comp_id, sub_self]
    obtain ⟨r : P ⟶ Y, hr : π 0 ≫ e ≫ i = r ≫ k⟩ := Triangle.coyoneda_exact₂ _ hT _ h0
    refine ⟨Y, k ≫ π 0, i ≫ r, ?_, ?_⟩
    · have h1 : k ≫ π 0 ≫ e ≫ i = k := by simp [hgs, reassoc_of% hkg]
      rw [← cancel_mono k, Category.id_comp, Category.assoc, Category.assoc, Category.assoc, ← hr,
        reassoc_of% hi, h1]
    · rw [Category.assoc, ← Category.assoc r, ← hr, Category.assoc, Category.assoc, hi,
        reassoc_of% hi, Category.comp_id]

/-- An object whose morphisms correspond to sequences of morphisms to `X` is a countable power of
`X`. -/
theorem hasProduct_of_bijective {X P : C} (π : ℕ → (P ⟶ X))
    (h : ∀ Z : C, Function.Bijective fun (f : Z ⟶ P) n => f ≫ π n) :
    HasProduct fun _ : ℕ => X := by
  choose l hl using fun s : Fan fun _ : ℕ => X => (h s.pt).2 s.proj
  exact ⟨⟨Fan.mk P π, Fan.IsLimit.mk _ l (fun s => congr_fun (hl s))
    fun s m hm => (h s.pt).1 ((funext hm).trans (hl s).symm)⟩⟩

/-- An essentially surjective functor that is fully faithful on the morphisms to `X` and to its
countable power `P` preserves the countable power. -/
theorem hasProduct_of_functor (F : C ⥤ D) [F.EssSurj] {X P : C} (π : ℕ → (P ⟶ X))
    (h : ∀ Z : C, Function.Bijective fun (f : Z ⟶ P) n => f ≫ π n)
    (hP : ∀ Z, Function.Bijective (F.map : (Z ⟶ P) → _))
    (hX : ∀ Z, Function.Bijective (F.map : (Z ⟶ X) → _)) : HasProduct fun _ : ℕ => F.obj X := by
  refine hasProduct_of_bijective (fun n => F.map (π n)) fun Z => ⟨fun f g hfg => ?_, fun t => ?_⟩
  all_goals let e := F.objObjPreimageIso Z
  · obtain ⟨f', hf⟩ := (hP _).2 (e.hom ≫ f)
    obtain ⟨g', hg⟩ := (hP _).2 (e.hom ≫ g)
    have hfg' : f' = g' := (h _).1 (funext fun n => (hX _).1 (by
      simpa [hf, hg] using congr(e.hom ≫ $(congr_fun hfg n))))
    rw [← cancel_epi e.hom, ← hf, ← hg, hfg']
  · choose t' ht using fun n => (hX _).2 (e.hom ≫ t n)
    obtain ⟨f, hf⟩ := (h _).2 t'
    refine ⟨e.inv ≫ F.map f, funext fun n => ?_⟩
    rw [← cancel_epi e.hom, ← ht, ← hf]
    simp

end Powers

section PowerComplex

variable {A : Type*} [Category* A] [Preadditive A] [HasProductsOfShape ℕ A]
  (K : CochainComplex A ℤ)

/-- The countable power of a complex. -/
noncomputable def powerComplex : CochainComplex A ℤ where
  X i := ∏ᶜ fun _ : ℕ => K.X i
  d i j := Limits.Pi.map fun _ => K.d i j
  shape i j h := Pi.hom_ext _ _ fun n => by simp [K.shape i j h]
  d_comp_d' i j k _ _ := Pi.hom_ext _ _ fun n => by simp

/-- The projections of a countable power of a complex. -/
noncomputable def powerComplexπ (n : ℕ) : powerComplex K ⟶ K where
  f _ := Pi.π _ n
  comm' _ _ _ := (Pi.map_π (fun _ => K.d _ _) n).symm

variable {K}

/-- Morphisms to a term of the countable power of a complex agree if their components do. -/
theorem powerComplex_hom_ext {Z : A} {i : ℤ} {f g : Z ⟶ (powerComplex K).X i}
    (h : ∀ n, f ≫ (powerComplexπ K n).f i = g ≫ (powerComplexπ K n).f i) : f = g :=
  Pi.hom_ext _ _ h

/-- The morphism to a term of a countable power with given components. -/
noncomputable def powerComplexLift {Z : A} {i : ℤ} (f : ℕ → (Z ⟶ K.X i)) :
    Z ⟶ (powerComplex K).X i := Pi.lift f

/-- The components of `powerComplexLift f` are the members of `f`. -/
@[reassoc (attr := simp)]
theorem powerComplexLift_π {Z : A} {i : ℤ} (f : ℕ → (Z ⟶ K.X i)) (n : ℕ) :
    powerComplexLift f ≫ (powerComplexπ K n).f i = f n := Pi.lift_π f n

/-- The termwise countable power of a complex is a power up to homotopy. -/
theorem bijective_powerComplex (Z : HomotopyCategory A (.up ℤ)) :
    Function.Bijective fun (f : Z ⟶ (HomotopyCategory.quotient A (.up ℤ)).obj (powerComplex K))
      (n : ℕ) => f ≫ (HomotopyCategory.quotient A (.up ℤ)).map (powerComplexπ K n) := by
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    have h' (n : ℕ) : Homotopy (f ≫ powerComplexπ K n) (g ≫ powerComplexπ K n) :=
      HomotopyCategory.homotopyOfEq _ _ (by simpa using congr_fun h n)
    refine HomotopyCategory.eq_of_homotopy _ _
      { hom := fun i j => powerComplexLift fun n => (h' n).hom i j
        zero := fun i j hij => powerComplex_hom_ext fun n => by simp [(h' n).zero i j hij]
        comm := fun i => powerComplex_hom_ext fun n => ?_ }
    have hi : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
    simpa [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl), prevD_eq _ hi,
      ← HomologicalComplex.Hom.comm] using (h' n).comm i
  · choose g hg using fun n => (HomotopyCategory.quotient _ _).map_surjective (f n)
    refine ⟨(HomotopyCategory.quotient _ _).map
      { f := fun i => powerComplexLift fun n => (g n).f i
        comm' := fun i j _ => powerComplex_hom_ext fun n => by
          simp [← HomologicalComplex.Hom.comm] }, funext fun n => ?_⟩
    rw [← hg]
    refine ((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans ?_
    congr 1
    ext i
    simp

end PowerComplex

variable {A : Type*} [Category* A] [Abelian A] [HasProductsOfShape ℕ A]

instance (K : CochainComplex A ℤ) [∀ i, Injective (K.X i)] (i : ℤ) :
    Injective ((powerComplex K).X i) :=
  inferInstanceAs (Injective (∏ᶜ fun _ : ℕ => K.X i))

instance (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyGE n] : (powerComplex K).IsStrictlyGE n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  rw [IsZero.iff_id_eq_zero]
  exact powerComplex_hom_ext fun m => (K.isZero_of_isStrictlyGE n i hi).eq_of_tgt _ _

variable [HasDerivedCategory A]

/-- In the derived category a bounded below complex of injective objects has a countable power. -/
theorem hasProduct_Q_obj (K : CochainComplex A ℤ) [∀ i, Injective (K.X i)] (n : ℤ)
    [K.IsStrictlyGE n] : HasProduct fun _ : ℕ => DerivedCategory.Plus.Q.obj ⟨K, n, ‹_›⟩ := by
  let P : CochainComplex.Plus A := ⟨powerComplex K, n, inferInstance⟩
  let π (m : ℕ) : P ⟶ ⟨K, n, ‹_›⟩ := ObjectProperty.homMk (powerComplexπ K m)
  have hK := CochainComplex.isKInjective_of_injective K n
  have hP := CochainComplex.isKInjective_of_injective (powerComplex K) n
  refine hasProduct_of_functor DerivedCategory.Plus.Qh
    (fun m => (HomotopyCategory.Plus.quotient A).map (π m))
    (fun Z => ⟨fun f g h => ?_, fun t => ?_⟩)
    (fun Z => DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ hP)
    (fun Z => DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ hK)
  · exact ObjectProperty.hom_ext _ ((bijective_powerComplex _).1
      (funext fun n => congr($(congr_fun h n).hom)))
  · obtain ⟨f, hf⟩ := (bijective_powerComplex _).2 fun n => (t n).hom
    exact ⟨ObjectProperty.homMk f, funext fun n => ObjectProperty.hom_ext _ (congr_fun hf n)⟩

variable [EnoughInjectives A]

instance (X : DerivedCategory.Plus A) : HasProduct fun _ : ℕ => X := by
  obtain ⟨n, hn⟩ := X.property
  have : X.IsGE n := ⟨hn.1⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X n
  let K := (InjectiveObject.ι A).mapCochainComplexPlus.obj L
  have (i : ℤ) : Injective (K.obj.X i) := inferInstanceAs (Injective ((InjectiveObject.ι A).obj _))
  have : K.obj.IsStrictlyGE n := by
    rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι A)] at hL
  have := hasProduct_Q_obj K.obj n
  exact hasLimit_of_iso (F := Discrete.functor fun _ : ℕ => DerivedCategory.Plus.Q.obj K)
    (Discrete.natIso fun _ => e)

instance : IsIdempotentComplete (DerivedCategory.Plus A) := isIdempotentComplete_of_hasProduct

end ComparisonTheorems.GeometricCanonicalBasis
