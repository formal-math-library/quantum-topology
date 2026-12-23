/-
A contravariant additive functor on bounded complexes, with the degrees negated.
-/
import Canon.Lemmas.FoamCategories.Complexes.Composite
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Contravariant functors and composites of complexes

An additive functor `G : Cᵒᵖ ⥤ D` gives a complex from a complex with the degrees negated.  This
keeps homotopy equivalences, and it carries composites to composites, with no sign, when the
functors commute with the two bifunctors.

## Main results

* `FoamCat.negatedComplex`, `FoamCat.negatedHomotopyEquiv`.
* `FoamCat.nonempty_negatedCompositeIso`: the composite of negated complexes is the negated
  composite.
-/

open CategoryTheory Limits HomologicalComplex Opposite

noncomputable section

namespace FoamCat

section One

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  (G : Cᵒᵖ ⥤ D) [G.Additive]

/-- The complex with `G (K^{-p})` in degree `p`. -/
def negatedComplex (K : CochainComplex C ℤ) : CochainComplex D ℤ :=
  (G.mapHomologicalComplex _).obj ((CochainComplex.opEquivalence C).functor.obj (op K))

/-- A map of complexes gives one the other way. -/
def negatedMap {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    negatedComplex G L ⟶ negatedComplex G K :=
  (G.mapHomologicalComplex _).map ((CochainComplex.opEquivalence C).functor.map φ.op)

/-- Composites go to composites in the other order. -/
theorem negatedMap_comp {K L M : CochainComplex C ℤ} (φ : K ⟶ L) (ψ : L ⟶ M) :
    negatedMap G (φ ≫ ψ) = negatedMap G ψ ≫ negatedMap G φ := by
  rw [negatedMap, op_comp, Functor.map_comp, Functor.map_comp]
  rfl

/-- Identities go to identities. -/
theorem negatedMap_id (K : CochainComplex C ℤ) : negatedMap G (𝟙 K) = 𝟙 _ := by
  ext p
  exact G.map_id _

/-- A homotopy gives a homotopy. -/
def negatedHomotopy {K L : CochainComplex C ℤ} {φ ψ : K ⟶ L} (h : Homotopy φ ψ) :
    Homotopy (negatedMap G φ) (negatedMap G ψ) :=
  G.mapHomotopy (CochainComplex.homotopyOp h)

/-- Homotopy equivalent complexes give homotopy equivalent complexes. -/
def negatedHomotopyEquiv {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L) :
    HomotopyEquiv (negatedComplex G K) (negatedComplex G L) where
  hom := negatedMap G e.inv
  inv := negatedMap G e.hom
  homotopyHomInvId := (Homotopy.ofEq (negatedMap_comp G e.hom e.inv).symm).trans
    ((negatedHomotopy G e.homotopyHomInvId).trans (Homotopy.ofEq (negatedMap_id G K)))
  homotopyInvHomId := (Homotopy.ofEq (negatedMap_comp G e.inv e.hom).symm).trans
    ((negatedHomotopy G e.homotopyInvHomId).trans (Homotopy.ofEq (negatedMap_id G L)))

/-- A bounded complex gives a bounded complex. -/
theorem isBounded_negatedComplex {K : CochainComplex C ℤ} (h : K.IsBounded) :
    (negatedComplex G K).IsBounded :=
  (h.preimage (neg_injective (G := ℤ)).injOn).subset fun _ hp hz => hp (G.map_isZero hz.op)

end One

section Composite

variable {C₁ C₂ C₃ D₁ D₂ D₃ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category D₁]
  [Category D₂] [Category D₃] [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  [Preadditive D₁] [Preadditive D₂] [Preadditive D₃]
  {G₁ : C₁ᵒᵖ ⥤ D₁} [G₁.Additive] {G₂ : C₂ᵒᵖ ⥤ D₂} [G₂.Additive]
  {G₃ : C₃ᵒᵖ ⥤ D₃} [G₃.Additive]
  {F : C₁ ⥤ C₂ ⥤ C₃} [F.Additive] [∀ X, (F.obj X).Additive]
  {F' : D₁ ⥤ D₂ ⥤ D₃} [F'.Additive] [∀ X, (F'.obj X).Additive]
  (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
  [HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [HasMapBifunctor (negatedComplex G₁ K) (negatedComplex G₂ L) F' (ComplexShape.up ℤ)]
  (α : ∀ X Y, (F'.obj (G₁.obj (op X))).obj (G₂.obj (op Y)) ≅ G₃.obj (op ((F.obj X).obj Y)))

/-- The projection of the composite in degree `j` to the summand of first degree `a`. -/
def totalProj (j a b : ℤ) (h : a + b = j) :
    (mapBifunctor K L F (ComplexShape.up ℤ)).X j ⟶ (F.obj (K.X a)).obj (L.X b) :=
  mapBifunctorDesc fun a' b' h' => if ha : a' = a then
    eqToHom (by
      have hb : a' + b' = j := h'
      obtain rfl : b' = b := by omega
      subst ha
      rfl) else 0

/-- A summand meets the projection to itself in the identity. -/
theorem ι_totalProj_self (j a b : ℤ) (h : a + b = j) :
    ιMapBifunctor K L F (ComplexShape.up ℤ) a b j h ≫ totalProj K L j a b h = 𝟙 _ :=
  (ι_mapBifunctorDesc _ _ _ _).trans (dif_pos rfl)

/-- A summand meets the projection to another one in zero. -/
theorem ι_totalProj_ne {j a b a' b' : ℤ} (h : a + b = j) (h' : a' + b' = j) (hne : a' ≠ a) :
    ιMapBifunctor K L F (ComplexShape.up ℤ) a' b' j h' ≫ totalProj K L j a b h = 0 :=
  (ι_mapBifunctorDesc _ _ _ _).trans (dif_neg hne)

/-- The differential followed by a projection. -/
theorem d_totalProj {j j' a b : ℤ} (hj : j + 1 = j') (h : a + b = j') :
    (mapBifunctor K L F (ComplexShape.up ℤ)).d j j' ≫ totalProj K L j' a b h =
      totalProj K L j (a - 1) b (by omega) ≫ (F.map (K.d (a - 1) a)).app (L.X b) +
        totalProj K L j a (b - 1) (by omega) ≫
          (a.negOnePow • (F.obj (K.X a)).map (L.d (b - 1) b)) := by
  refine mapBifunctor.hom_ext fun p q hpq => ?_
  have hq : p + q = j := hpq
  have hp₁ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
  have hq₁ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  show ιMapBifunctor _ _ _ _ p q j hpq ≫ (mapBifunctor.D₁ _ _ _ _ j j' +
    mapBifunctor.D₂ _ _ _ _ j j') ≫ _ = _
  rw [← Category.assoc, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ hp₁ q j' (by simp; omega),
    mapBifunctor.d₂_eq _ _ _ _ p hq₁ j' (by simp; omega), Preadditive.comp_add,
    Preadditive.add_comp, Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc,
    Category.assoc, Linear.comp_units_smul, Linear.comp_units_smul]
  congr 1
  · by_cases ha : p = a - 1
    · subst ha
      obtain rfl : q = b := by omega
      have e : a - 1 + 1 = a := sub_add_cancel a 1
      rw [← Category.assoc _ (totalProj _ _ _ _ _ _), ι_totalProj_self, Category.id_comp]
      have key : ∀ x (hx : x = a) (hxq : x + q = j'), (F.map (K.d (a - 1) x)).app (L.X q) ≫
          ιMapBifunctor K L F (ComplexShape.up ℤ) x q j' hxq ≫ totalProj K L j' a q h =
          (F.map (K.d (a - 1) a)).app (L.X q) := by
        intro x hx hxq
        subst hx
        rw [ι_totalProj_self]
        exact Category.comp_id _
      rw [key _ e]
      exact one_smul _ _
    · rw [← Category.assoc _ (totalProj _ _ _ _ _ _), ι_totalProj_ne _ _ _ _ ha, zero_comp,
        ι_totalProj_ne _ _ _ _ (by omega), comp_zero, smul_zero]
  · by_cases ha : p = a
    · subst ha
      obtain rfl : q = b - 1 := by omega
      rw [← Category.assoc _ (totalProj _ _ _ _ _ _), ι_totalProj_self, Category.id_comp]
      have key : ∀ y (hy : y = b) (hxy : p + y = j'), (F.obj (K.X p)).map (L.d (b - 1) y) ≫
          ιMapBifunctor K L F (ComplexShape.up ℤ) p y j' hxy ≫ totalProj K L j' p b h =
          (F.obj (K.X p)).map (L.d (b - 1) b) := by
        intro y hy hxy
        subst hy
        rw [ι_totalProj_self]
        exact Category.comp_id _
      rw [key _ (sub_add_cancel b 1)]
      rfl
    · simp only [ι_totalProj_ne K L (F := F) _ _ ha, comp_zero, smul_zero]
      rw [← Category.assoc, ι_totalProj_ne K L (F := F) _ _ ha, zero_comp, smul_zero]

section Comparison

variable (α : ∀ X Y, (F'.obj (G₁.obj (op X))).obj (G₂.obj (op Y)) ≅ G₃.obj (op ((F.obj X).obj Y)))
  (hα₁ : ∀ {X X' : C₁} (f : X ⟶ X') (Y : C₂),
    (F'.map (G₁.map f.op)).app (G₂.obj (op Y)) ≫ (α X Y).hom =
      (α X' Y).hom ≫ G₃.map ((F.map f).app Y).op)
  (hα₂ : ∀ (X : C₁) {Y Y' : C₂} (g : Y ⟶ Y'),
    (F'.obj (G₁.obj (op X))).map (G₂.map g.op) ≫ (α X Y).hom =
      (α X Y').hom ≫ G₃.map ((F.obj X).map g).op)

/-- The comparison in one degree: the summands go to the projections turned round. -/
def negatedCompositeDesc (j : ℤ) :
    (mapBifunctor (negatedComplex G₁ K) (negatedComplex G₂ L) F' (ComplexShape.up ℤ)).X j ⟶
      (negatedComplex G₃ (mapBifunctor K L F (ComplexShape.up ℤ))).X j :=
  mapBifunctorDesc fun a b h => (α (K.X (-a)) (L.X (-b))).hom ≫
    G₃.map (totalProj K L (-j) (-a) (-b) (by
      have : a + b = j := h
      omega)).op

/-- The comparison on one summand. -/
theorem ι_negatedCompositeDesc (a b j : ℤ) (h : a + b = j) :
    ιMapBifunctor (negatedComplex G₁ K) (negatedComplex G₂ L) F' (ComplexShape.up ℤ) a b j h ≫
        negatedCompositeDesc K L α j =
      (α (K.X (-a)) (L.X (-b))).hom ≫ G₃.map (totalProj K L (-j) (-a) (-b) (by omega)).op :=
  ι_mapBifunctorDesc _ _ _ _

omit [Preadditive D₁] [Preadditive D₂] [G₁.Additive] [G₂.Additive] [F'.Additive]
  [∀ X, (F'.obj X).Additive]
  [HasMapBifunctor (negatedComplex G₁ K) (negatedComplex G₂ L) F' (ComplexShape.up ℤ)] in
include hα₁ hα₂ in
/-- The differential on one summand, turned round. -/
theorem negatedSummand_comm (a b j j' : ℤ) (hj : j + 1 = j') (hab : a + b = j) :
    ((α (K.X (-a)) (L.X (-b))).hom ≫ G₃.map (totalProj K L (-j) (-a) (-b) (by omega)).op) ≫
        G₃.map (((mapBifunctor K L F (ComplexShape.up ℤ)).d (-j') (-j)).op) =
      (F'.map (G₁.map (K.d (-(a + 1)) (-a)).op)).app (G₂.obj (op (L.X (-b)))) ≫
          (α (K.X (-(a + 1))) (L.X (-b))).hom ≫
            G₃.map (totalProj K L (-j') (-(a + 1)) (-b) (by omega)).op +
        a.negOnePow • ((F'.obj (G₁.obj (op (K.X (-a))))).map (G₂.map (L.d (-(b + 1)) (-b)).op) ≫
          (α (K.X (-a)) (L.X (-(b + 1)))).hom ≫
            G₃.map (totalProj K L (-j') (-a) (-(b + 1)) (by omega)).op) := by
  rw [Category.assoc, ← G₃.map_comp, ← op_comp,
    d_totalProj K L (show -j' + 1 = -j by omega), op_add, G₃.map_add, Preadditive.comp_add]
  congr 1
  · have key : ∀ (x : ℤ) (hx : x = -(a + 1)) (hb : x + -b = -j'),
        (α (K.X (-a)) (L.X (-b))).hom ≫
          G₃.map (totalProj K L (-j') x (-b) hb ≫ (F.map (K.d x (-a))).app (L.X (-b))).op =
        (F'.map (G₁.map (K.d (-(a + 1)) (-a)).op)).app (G₂.obj (op (L.X (-b)))) ≫
          (α (K.X (-(a + 1))) (L.X (-b))).hom ≫
            G₃.map (totalProj K L (-j') (-(a + 1)) (-b) (by omega)).op := by
      rintro x rfl hb
      rw [op_comp, G₃.map_comp, ← Category.assoc, ← hα₁, Category.assoc]
    exact key _ (by omega) _
  · have key : ∀ (y : ℤ) (hy : y = -(b + 1)) (hb : -a + y = -j'),
        (α (K.X (-a)) (L.X (-b))).hom ≫
          G₃.map (totalProj K L (-j') (-a) y hb ≫
            ((-a).negOnePow • (F.obj (K.X (-a))).map (L.d y (-b)))).op =
        a.negOnePow • ((F'.obj (G₁.obj (op (K.X (-a))))).map
            (G₂.map (L.d (-(b + 1)) (-b)).op) ≫
          (α (K.X (-a)) (L.X (-(b + 1)))).hom ≫
            G₃.map (totalProj K L (-j') (-a) (-(b + 1)) (by omega)).op) := by
      rintro y rfl hb
      rw [Linear.comp_units_smul, Units.smul_def, op_zsmul, G₃.map_zsmul,
        Preadditive.comp_zsmul, ← Units.smul_def, Int.negOnePow_neg, op_comp, G₃.map_comp,
        ← Category.assoc, ← hα₂, Category.assoc]
    exact key _ (by omega) _

include hα₁ hα₂ in
/-- The comparison commutes with the differentials. -/
theorem negatedCompositeDesc_comm (j j' : ℤ) (hj : j + 1 = j') :
    negatedCompositeDesc K L α j ≫
        (negatedComplex G₃ (mapBifunctor K L F (ComplexShape.up ℤ))).d j j' =
      (mapBifunctor (negatedComplex G₁ K) (negatedComplex G₂ L) F' (ComplexShape.up ℤ)).d j j' ≫
        negatedCompositeDesc K L α j' := by
  refine mapBifunctor.hom_ext fun a b h => ?_
  have hab : a + b = j := h
  have h₁ : (a + 1) + b = j' := by omega
  have h₂ : a + (b + 1) = j' := by omega
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (ι_negatedCompositeDesc K L α a b j hab)).trans
      (negatedSummand_comm K L α hα₁ hα₂ a b j j' hj hab))).trans ?_
  refine Eq.symm (Eq.trans (Category.assoc _ _ _).symm ?_)
  change (ιMapBifunctor _ _ _ _ a b j h ≫ (mapBifunctor.D₁ _ _ F' (ComplexShape.up ℤ) j j' +
      mapBifunctor.D₂ _ _ F' (ComplexShape.up ℤ) j j')) ≫ negatedCompositeDesc K L α j' = _
  rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl) b j' h₁,
    mapBifunctor.d₂_eq _ _ _ _ a (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl) j' h₂,
    Preadditive.add_comp, Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc,
    Category.assoc, ι_negatedCompositeDesc K L α _ _ _ h₁,
    ι_negatedCompositeDesc K L α _ _ _ h₂]
  exact congrArg₂ (· + ·) (one_smul _ _) rfl

variable {K L}

/-- The comparison is bijective in every degree for a bounded first factor. -/
theorem isIso_negatedCompositeDesc (hK : K.IsBounded) (j : ℤ) :
    IsIso (negatedCompositeDesc K L α j) := by
  classical
  let S : Finset ℤ := hK.toFinset.image fun p => -p
  have hS : ∀ a, a ∉ S → IsZero (K.X (-a)) := fun a ha => by
    by_contra hz
    exact ha (Finset.mem_image.2 ⟨-a, (Set.Finite.mem_toFinset _).2 hz, neg_neg a⟩)
  have htot : ∑ a ∈ S, totalProj K L (-j) (-a) (-(j - a)) (by omega) ≫
      ιMapBifunctor K L F (ComplexShape.up ℤ) (-a) (-(j - a)) (-j)
        (show -a + -(j - a) = -j by omega) = 𝟙 _ := by
    refine mapBifunctor.hom_ext fun p q h => ?_
    have hq : p + q = -j := h
    rw [Preadditive.comp_sum, Category.comp_id]
    by_cases hp : -p ∈ S
    · rw [Finset.sum_eq_single (-p)]
      · have key : ∀ x y (hx : x = p) (hy : y = q) (hxy : x + y = -j),
            ιMapBifunctor K L F (ComplexShape.up ℤ) p q (-j) h ≫ totalProj K L (-j) x y hxy ≫
              ιMapBifunctor K L F (ComplexShape.up ℤ) x y (-j) hxy =
            ιMapBifunctor K L F (ComplexShape.up ℤ) p q (-j) h := by
          intro x y hx hy hxy
          subst hx hy
          rw [← Category.assoc, ι_totalProj_self, Category.id_comp]
        exact key _ _ (neg_neg p) (by omega) _
      · intro a _ ha
        rw [← Category.assoc, ι_totalProj_ne K L (F := F) _ _ (by omega), zero_comp]
      · exact fun hn => absurd hp hn
    · refine (isZero_obj_obj F (Or.inl ?_)).eq_of_src _ _
      have := hS _ hp
      rwa [neg_neg] at this
  refine ⟨∑ a ∈ S, G₃.map (ιMapBifunctor K L F (ComplexShape.up ℤ) (-a) (-(j - a)) (-j)
      (show -a + -(j - a) = -j by omega)).op ≫ (α (K.X (-a)) (L.X (-(j - a)))).inv ≫
    ιMapBifunctor (negatedComplex G₁ K) (negatedComplex G₂ L) F' (ComplexShape.up ℤ) a (j - a) j
      (add_sub_cancel a j), ?_, ?_⟩
  · have cancel : ∀ {A B T Z : D₃} (e : A ≅ B) (u : B ⟶ T) (v : T ⟶ B) (w : A ⟶ Z),
        u ≫ v = 𝟙 B → (e.hom ≫ u) ≫ v ≫ e.inv ≫ w = w := fun e u v w huv => by
      rw [Category.assoc, reassoc_of% huv, e.hom_inv_id_assoc]
    have vanish : ∀ {A B T B' Z : D₃} (e : A ⟶ B) (u : B ⟶ T) (v : T ⟶ B') (w : B' ⟶ Z),
        u ≫ v = 0 → (e ≫ u) ≫ v ≫ w = 0 := fun e u v w huv => by
      rw [Category.assoc, reassoc_of% huv, zero_comp, comp_zero]
    refine mapBifunctor.hom_ext fun a b h => ?_
    have hb : a + b = j := h
    obtain rfl : b = j - a := by omega
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ι_negatedCompositeDesc K L α a _ j hb)).trans (Preadditive.comp_sum _ _ _))).trans ?_
    by_cases ha : a ∈ S
    · refine (Finset.sum_eq_single a ?_ (fun hn => absurd ha hn)).trans
        ((cancel _ _ _ _ ?_).trans (Category.comp_id _).symm)
      · intro a' _ ha'
        refine vanish _ _ _ _ ?_
        refine (G₃.map_comp _ _).symm.trans ?_
        rw [← op_comp, ι_totalProj_ne K L (F := F) _ _ (by omega), op_zero, G₃.map_zero]
      · refine (G₃.map_comp _ _).symm.trans ?_
        rw [← op_comp, ι_totalProj_self, op_id, G₃.map_id]
    · exact (isZero_obj_obj F' (Or.inl (G₁.map_isZero (hS _ ha).op))).eq_of_src _ _
  · have e := congrArg G₃.rightOp.map htot
    rw [G₃.rightOp.map_sum, G₃.rightOp.map_id] at e
    replace e := congrArg Quiver.Hom.unop e
    rw [unop_sum] at e
    refine ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_)).trans e
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (ι_negatedCompositeDesc K L α a _ j (add_sub_cancel a j))).trans
        (Iso.inv_hom_id_assoc _ _)))).trans ?_)
    exact (G₃.map_comp _ _).symm

include hα₁ hα₂ in
/-- **Negated complexes respect composites**, for a bounded first factor. -/
theorem nonempty_negatedCompositeIso (hK : K.IsBounded) :
    Nonempty (mapBifunctor (negatedComplex G₁ K) (negatedComplex G₂ L) F' (ComplexShape.up ℤ) ≅
      negatedComplex G₃ (mapBifunctor K L F (ComplexShape.up ℤ))) := by
  have : ∀ j, IsIso (negatedCompositeDesc K L α j) := isIso_negatedCompositeDesc α hK
  exact ⟨Hom.isoOfComponents (fun j => asIso (negatedCompositeDesc K L α j))
    fun j j' hj => negatedCompositeDesc_comm K L α hα₁ hα₂ j j' hj⟩

end Comparison

end Composite

end FoamCat

end
