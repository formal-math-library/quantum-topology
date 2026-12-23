/-
Composites of three complexes as total complexes over the middle one.
-/
import Canon.Lemmas.FoamCategories.Complexes.Associativity
import Canon.Lemmas.Homology.MapBifunctorMap
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Tactic.Abel

/-!
# Composites of three complexes by the terms of the middle one

Let `K₁`, `K₂`, `K₃` be bounded cochain complexes and `F`, `G` additive bifunctors.  Sending an
object `Z` to the composite `F (K₁, G (Z, K₃))` is a functor to complexes
(`FoamCat.middleFunctor`), and the composite `F (K₁, G (K₂, K₃))` is the total complex of this
functor on `K₂`: its columns are the composites with the terms of the middle complex
(`FoamCat.middleIso`).

## Main definitions

* `FoamCat.middleFunctor`, `FoamCat.middleIso`.
-/

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace FoamCat

variable {C₁ C₂ C₃ C₂₃ D : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₂₃]
  [Category D] [Preadditive C₁] [Preadditive C₂] [Preadditive C₃] [Preadditive C₂₃]
  [Preadditive D] [HasFiniteCoproducts D]
  (F : C₁ ⥤ C₂₃ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  (G : C₂ ⥤ C₃ ⥤ C₂₃) [G.Additive] [∀ X, (G.obj X).Additive]
  {K₁ : CochainComplex C₁ ℤ} {K₃ : CochainComplex C₃ ℤ}
  (h₁ : K₁.IsBounded) (h₃ : K₃.IsBounded)

omit [Preadditive C₂] [G.Additive] in
/-- The image of a bounded complex under an additive functor is bounded. -/
theorem isBounded_middleColumn (Z : C₂) (h₃ : K₃.IsBounded) :
    (((G.obj Z).mapHomologicalComplex (up ℤ)).obj K₃).IsBounded :=
  h₃.subset fun _ hb hz => hb ((G.obj Z).map_isZero hz)

omit [G.Additive] [Preadditive C₂] in
include h₁ h₃ in
/-- The composite with an object exists. -/
theorem hasMapBifunctor_middle (Z : C₂) :
    HasMapBifunctor K₁ (((G.obj Z).mapHomologicalComplex (up ℤ)).obj K₃) F (up ℤ) :=
  hasMapBifunctor_of_isBounded F h₁ (isBounded_middleColumn G Z h₃)

/-- An object goes to its composite with the outer complexes. -/
def middleFunctor : C₂ ⥤ CochainComplex D ℤ where
  obj Z :=
    haveI := hasMapBifunctor_middle F G h₁ h₃ Z
    mapBifunctor K₁ (((G.obj Z).mapHomologicalComplex (up ℤ)).obj K₃) F (up ℤ)
  map {Z Z'} φ :=
    haveI := hasMapBifunctor_middle F G h₁ h₃ Z
    haveI := hasMapBifunctor_middle F G h₁ h₃ Z'
    mapBifunctorMap (𝟙 K₁) ((NatTrans.mapHomologicalComplex (G.map φ) (up ℤ)).app K₃) F (up ℤ)
  map_id Z := by
    have := hasMapBifunctor_middle F G h₁ h₃ Z
    ext n i b h
    simp
  map_comp {Z Z' Z''} φ ψ := by
    have := hasMapBifunctor_middle F G h₁ h₃ Z
    have := hasMapBifunctor_middle F G h₁ h₃ Z'
    have := hasMapBifunctor_middle F G h₁ h₃ Z''
    ext n i b h
    simp
    exact (F.obj (K₁.X i)).map_comp_assoc _ _ _

instance middleFunctor_additive : (middleFunctor F G h₁ h₃).Additive where
  map_add {Z Z' φ ψ} := by
    have := hasMapBifunctor_middle F G h₁ h₃ Z
    have := hasMapBifunctor_middle F G h₁ h₃ Z'
    ext n : 1
    rw [HomologicalComplex.add_f_apply]
    apply mapBifunctor.hom_ext
    intro i b h
    erw [Preadditive.comp_add]
    simp [middleFunctor]
    erw [(F.obj (K₁.X i)).map_add]
    exact Preadditive.add_comp _ _ _ _ _ _

variable {K₂ : CochainComplex C₂ ℤ}

/-- The bicomplex with the composites with the terms of the middle complex as columns. -/
abbrev middleBicomplex (K₂ : CochainComplex C₂ ℤ) : HomologicalComplex₂ D (up ℤ) (up ℤ) :=
  ((middleFunctor F G h₁ h₃).mapHomologicalComplex (up ℤ)).obj K₂

/-- The inclusion of a summand of a column. -/
def ιMiddle (i a b q : ℤ) (h : i + b = q) :
    (F.obj (K₁.X i)).obj ((G.obj (K₂.X a)).obj (K₃.X b)) ⟶
      ((middleBicomplex F G h₁ h₃ K₂).X a).X q :=
  haveI := hasMapBifunctor_middle F G h₁ h₃ (K₂.X a)
  ιMapBifunctor K₁ (((G.obj (K₂.X a)).mapHomologicalComplex (up ℤ)).obj K₃) F (up ℤ) i b q h

/-- Maps out of a column are equal when they are on its summands. -/
theorem middleColumn_hom_ext {A : D} {a q : ℤ}
    {f g : ((middleBicomplex F G h₁ h₃ K₂).X a).X q ⟶ A}
    (h : ∀ i b (hib : i + b = q),
      ιMiddle F G h₁ h₃ i a b q hib ≫ f = ιMiddle F G h₁ h₃ i a b q hib ≫ g) : f = g :=
  haveI := hasMapBifunctor_middle F G h₁ h₃ (K₂.X a)
  mapBifunctor.hom_ext h

/-- A map out of a column. -/
def middleDesc {A : D} {a q : ℤ}
    (f : ∀ i b, i + b = q → ((F.obj (K₁.X i)).obj ((G.obj (K₂.X a)).obj (K₃.X b)) ⟶ A)) :
    ((middleBicomplex F G h₁ h₃ K₂).X a).X q ⟶ A :=
  haveI := hasMapBifunctor_middle F G h₁ h₃ (K₂.X a)
  mapBifunctorDesc f

/-- A map out of a column on a summand. -/
theorem ιMiddle_middleDesc {A : D} {a q : ℤ}
    (f : ∀ i b, i + b = q → ((F.obj (K₁.X i)).obj ((G.obj (K₂.X a)).obj (K₃.X b)) ⟶ A))
    (i b : ℤ) (h : i + b = q) :
    ιMiddle F G h₁ h₃ i a b q h ≫ middleDesc F G h₁ h₃ f = f i b h :=
  haveI := hasMapBifunctor_middle F G h₁ h₃ (K₂.X a)
  ι_mapBifunctorDesc _ _ _ _

/-- The total complex of the columns exists. -/
theorem hasTotal_middleBicomplex (h₂ : K₂.IsBounded) :
    (middleBicomplex F G h₁ h₃ K₂).HasTotal (up ℤ) := by
  intro n
  let S : Set ℤ := Set.image2 (· + ·) {i | ¬ IsZero (K₁.X i)} {b | ¬ IsZero (K₃.X b)}
  refine hasCoproduct_of_isZero_of_finite _
    {p | ¬ IsZero (K₂.X p.1.1) ∧ p.1.2 ∈ S} ?_ ?_
  · exact Set.Finite.preimage Subtype.val_injective.injOn
      (Set.Finite.prod h₂ (Set.Finite.image2 _ h₁ h₃))
  · rintro ⟨⟨a, q⟩, haq⟩ h
    by_cases ha : IsZero (K₂.X a)
    · exact (eval D (up ℤ) q).map_isZero ((middleFunctor F G h₁ h₃).map_isZero ha)
    · refine (IsZero.iff_id_eq_zero _).2
        (middleColumn_hom_ext F G h₁ h₃ (a := a) (q := q) fun i b hib => ?_)
      refine IsZero.eq_of_src (isZero_obj_obj F ?_) _ _
      by_contra hc
      rw [not_or] at hc
      exact h ⟨ha, i, hc.1, b, fun hb => hc.2 ((G.obj _).map_isZero hb), hib⟩

section Total

variable [(middleBicomplex F G h₁ h₃ K₂).HasTotal (up ℤ)]

omit [HasFiniteCoproducts D] in
/-- The degree of a summand of a composite of three complexes. -/
theorem tripleDegree {i a b n : ℤ} (h : i + a + b = n) :
    ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (i, a, b) = n :=
  h

/-- The inclusion of a summand of the total complex of the columns. -/
def ιColumns (i a b n : ℤ)
    (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (i, a, b) = n) :
    (F.obj (K₁.X i)).obj ((G.obj (K₂.X a)).obj (K₃.X b)) ⟶
      ((middleBicomplex F G h₁ h₃ K₂).total (up ℤ)).X n :=
  ιMiddle F G h₁ h₃ i a b (i + b) rfl ≫
    (middleBicomplex F G h₁ h₃ K₂).ιTotal (up ℤ) a (i + b) n
      (show a + (i + b) = n by
        have h₀ : i + a + b = n := h
        omega)

/-- A summand of a column inside the total complex. -/
theorem ιMiddle_ιTotal (i a b q n : ℤ) (hq : i + b = q)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (a, q) = n) :
    ιMiddle F G h₁ h₃ i a b q hq ≫ (middleBicomplex F G h₁ h₃ K₂).ιTotal (up ℤ) a q n h =
      ιColumns F G h₁ h₃ i a b n (tripleDegree (by
        have h₀ : a + q = n := h
        omega)) := by
  subst hq
  rfl

/-- A summand is included through its column. -/
theorem ιColumns_eq (i a b n : ℤ)
    (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (i, a, b) = n) :
    ιColumns F G h₁ h₃ i a b n h = ιMiddle F G h₁ h₃ i a b (i + b) rfl ≫
      (middleBicomplex F G h₁ h₃ K₂).ιTotal (up ℤ) a (i + b) n
        (show a + (i + b) = n by
          have h₀ : i + a + b = n := h
          omega) :=
  rfl

/-- The differential along the middle complex on a summand. -/
theorem ιColumns_D₁ (i a b n : ℤ)
    (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (i, a, b) = n) :
    ιColumns F G h₁ h₃ i a b n h ≫ (middleBicomplex F G h₁ h₃ K₂).D₁ (up ℤ) n (n + 1) =
      (F.obj (K₁.X i)).map ((G.map (K₂.d a (a + 1))).app (K₃.X b)) ≫
        ιColumns F G h₁ h₃ i (a + 1) b (n + 1)
          (tripleDegree (by have h₀ : i + a + b = n := h; omega)) := by
  have h₀ : i + a + b = n := h
  have := hasMapBifunctor_middle F G h₁ h₃ (K₂.X a)
  have := hasMapBifunctor_middle F G h₁ h₃ (K₂.X (a + 1))
  rw [ιColumns_eq, Category.assoc, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.d₁_eq _ (up ℤ) (show (up ℤ).Rel a (a + 1) from rfl) (i + b) (n + 1)
      (show a + 1 + (i + b) = n + 1 by omega),
    show ε₁ (up ℤ) (up ℤ) (up ℤ) (a, i + b) = 1 from rfl, one_smul, ← Category.assoc]
  have e : ιMiddle F G h₁ h₃ i a b (i + b) rfl ≫
      ((middleBicomplex F G h₁ h₃ K₂).d a (a + 1)).f (i + b) =
      (F.obj (K₁.X i)).map ((G.map (K₂.d a (a + 1))).app (K₃.X b)) ≫
        ιMiddle F G h₁ h₃ i (a + 1) b (i + b) rfl := by
    refine (ι_mapBifunctorMap (𝟙 K₁) _ F (up ℤ) i b (i + b) rfl).trans ?_
    simp [ιMiddle]
    rfl
  rw [e, Category.assoc, ιMiddle_ιTotal]

/-- The differential of a column on a summand. -/
theorem ιColumns_D₂ (i a b n : ℤ)
    (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (i, a, b) = n) :
    ιColumns F G h₁ h₃ i a b n h ≫ (middleBicomplex F G h₁ h₃ K₂).D₂ (up ℤ) n (n + 1) =
      a.negOnePow • ((F.map (K₁.d i (i + 1))).app ((G.obj (K₂.X a)).obj (K₃.X b)) ≫
          ιColumns F G h₁ h₃ (i + 1) a b (n + 1)
            (tripleDegree (by have h₀ : i + a + b = n := h; omega)) +
        i.negOnePow • ((F.obj (K₁.X i)).map ((G.obj (K₂.X a)).map (K₃.d b (b + 1))) ≫
          ιColumns F G h₁ h₃ i a (b + 1) (n + 1)
            (tripleDegree (by have h₀ : i + a + b = n := h; omega)))) := by
  have h₀ : i + a + b = n := h
  have := hasMapBifunctor_middle F G h₁ h₃ (K₂.X a)
  rw [ιColumns_eq, Category.assoc, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₂_eq _ (up ℤ) a (show (up ℤ).Rel (i + b) (i + b + 1) from rfl) (n + 1)
      (show a + (i + b + 1) = n + 1 by omega),
    Linear.comp_units_smul, show ε₂ (up ℤ) (up ℤ) (up ℤ) (a, i + b) = a.negOnePow from rfl,
    ← Category.assoc]
  have e : ιMiddle F G h₁ h₃ i a b (i + b) rfl ≫
      ((middleBicomplex F G h₁ h₃ K₂).X a).d (i + b) (i + b + 1) =
      (F.map (K₁.d i (i + 1))).app ((G.obj (K₂.X a)).obj (K₃.X b)) ≫
          ιMiddle F G h₁ h₃ (i + 1) a b (i + b + 1) (by omega) +
        i.negOnePow • ((F.obj (K₁.X i)).map ((G.obj (K₂.X a)).map (K₃.d b (b + 1))) ≫
          ιMiddle F G h₁ h₃ i a (b + 1) (i + b + 1) (by omega)) := by
    refine (ιMapBifunctor_comp_d F (up ℤ) K₁ _
      (show (up ℤ).Rel i (i + 1) from rfl) (show (up ℤ).Rel b (b + 1) from rfl) (i + b) (i + b + 1)
      rfl (show i + 1 + b = i + b + 1 by omega) (show i + (b + 1) = i + b + 1 by omega)).trans ?_
    rw [show ε₁ (up ℤ) (up ℤ) (up ℤ) (i, b) = 1 from rfl, one_smul]
    rfl
  rw [e, Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
    ιMiddle_ιTotal, ιMiddle_ιTotal]

variable [HasMapBifunctor K₂ K₃ G (up ℤ)]
  [HasMapBifunctor K₁ (mapBifunctor K₂ K₃ G (up ℤ)) F (up ℤ)]
  [HasGoodTrifunctor₂₃Obj F G K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ)]

/-- The composite with a complex is the total complex of the composites with its terms. -/
def middleIso : mapBifunctor K₁ (mapBifunctor K₂ K₃ G (up ℤ)) F (up ℤ) ≅
    (middleBicomplex F G h₁ h₃ K₂).total (up ℤ) :=
  Hom.isoOfComponents
    (fun n =>
      { hom := mapBifunctor₂₃.mapBifunctor₂₃Desc (up ℤ) fun i a b h =>
          (i * a).negOnePow • ιColumns F G h₁ h₃ i a b n h
        inv := (middleBicomplex F G h₁ h₃ K₂).totalDesc fun a q haq =>
          middleDesc F G h₁ h₃ fun i b hib => (i * a).negOnePow •
            mapBifunctor₂₃.ι F G K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ) i a b n
              (tripleDegree (by
                have e₁ : a + q = n := haq
                omega))
        hom_inv_id := by
          apply mapBifunctor₂₃.hom_ext (c₁₂ := up ℤ)
          intro i a b h
          rw [mapBifunctor₂₃.ι_mapBifunctor₂₃Desc_assoc, Linear.units_smul_comp, ιColumns_eq,
            Category.assoc, HomologicalComplex₂.ι_totalDesc, ιMiddle_middleDesc, smul_smul,
            Int.units_mul_self, one_smul, Category.comp_id]
        inv_hom_id := by
          apply HomologicalComplex₂.total.hom_ext
          intro a q haq
          rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.comp_id]
          apply middleColumn_hom_ext
          intro i b hib
          rw [← Category.assoc, ιMiddle_middleDesc, Linear.units_smul_comp,
            mapBifunctor₂₃.ι_mapBifunctor₂₃Desc, smul_smul, Int.units_mul_self, one_smul,
            ιMiddle_ιTotal] })
    fun n n' hn => by
      obtain rfl : n + 1 = n' := hn
      apply mapBifunctor₂₃.hom_ext (c₁₂ := up ℤ)
      intro i a b h
      have h₀ : i + a + b = n := h
      rw [mapBifunctor₂₃.d_eq _ _ _ _ _ (up ℤ)]
      simp only [mapBifunctor₂₃.ι_mapBifunctor₂₃Desc_assoc, Preadditive.comp_add,
        Preadditive.add_comp, mapBifunctor₂₃.ι_D₁_assoc, mapBifunctor₂₃.ι_D₂_assoc,
        mapBifunctor₂₃.ι_D₃_assoc, HomologicalComplex₂.total_d, Linear.units_smul_comp,
        ιColumns_D₁, ιColumns_D₂]
      rw [mapBifunctor₂₃.d₁_eq _ _ _ _ _ _ _ _ (show (up ℤ).Rel i (i + 1) from rfl),
        mapBifunctor₂₃.d₂_eq _ _ _ _ _ _ _ _ _ (show (up ℤ).Rel a (a + 1) from rfl),
        mapBifunctor₂₃.d₃_eq _ _ _ _ _ _ _ _ _ _ (show (up ℤ).Rel b (b + 1) from rfl),
        mapBifunctor₂₃.ιOrZero_eq F G K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ) (i + 1) a b (n + 1)
          (tripleDegree (show i + 1 + a + b = n + 1 by omega)),
        mapBifunctor₂₃.ιOrZero_eq F G K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ) i (a + 1) b (n + 1)
          (tripleDegree (show i + (a + 1) + b = n + 1 by omega)),
        mapBifunctor₂₃.ιOrZero_eq F G K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ) i a (b + 1) (n + 1)
          (tripleDegree (show i + a + (b + 1) = n + 1 by omega))]
      simp only [Linear.units_smul_comp, Category.assoc,
        mapBifunctor₂₃.ι_mapBifunctor₂₃Desc, Linear.comp_units_smul, smul_add, smul_smul,
        show ∀ u v : ℤ, ε₁ (up ℤ) (up ℤ) (up ℤ) (u, v) = 1 from fun _ _ => rfl,
        show ∀ u v : ℤ, ε₂ (up ℤ) (up ℤ) (up ℤ) (u, v) = u.negOnePow from fun _ _ => rfl,
        one_mul, mul_one]
      rw [add_mul, one_mul, mul_add, mul_one,
        Int.negOnePow_add, Int.negOnePow_add]
      simp only [mul_assoc, mul_comm]
      rw [← mul_assoc i.negOnePow i.negOnePow, Int.units_mul_self, one_mul]
      abel

end Total

end FoamCat
