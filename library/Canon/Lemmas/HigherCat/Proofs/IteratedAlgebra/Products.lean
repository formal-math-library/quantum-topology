import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Rectification.SpecialObjects

/-!
# Products of (∞,k)-categories, level by level

A finite family of maps out of a complete k-fold Segal space consists of the projections of a
product in the homotopy category exactly when, at every level, the map into the product of the
levels is a weak homotopy equivalence.

## Main results

* `HigherCat.forall_bijective_comp_map_iff`: finite families.
* `HigherCat.forall_unique_hom_iff`, `HigherCat.forall_bijective_comp_map_pair_iff`: the empty
  family and pairs.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace HigherCat

/-- A map into an empty product is a weak equivalence exactly when the map to the point is one. -/
theorem isWeakEquivalence_piLift_of_isEmpty_iff {ι : Type} [IsEmpty ι] {A : SSet.{u}}
    {B : ι → SSet.{u}} (f : ∀ i, A ⟶ B i) :
    IsWeakEquivalence (Pi.lift f) ↔ IsWeakEquivalence (toUnit A) := by
  have : IsIso (toUnit (∏ᶜ B)) :=
    ⟨Pi.lift isEmptyElim, Pi.hom_ext _ _ isEmptyElim, toUnit_unique _ _⟩
  rw [← toUnit_unique (Pi.lift f ≫ toUnit _) (toUnit A)]
  exact ⟨fun h => h.comp (isWeakEquivalence_of_isIso _),
    fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h⟩

/-- A map into a product of two is a weak equivalence exactly when the map into the tensor product
is one. -/
theorem isWeakEquivalence_piLift_bool_iff {A : SSet.{u}} {B : Bool → SSet.{u}}
    (f : ∀ i, A ⟶ B i) :
    IsWeakEquivalence (Pi.lift f) ↔ IsWeakEquivalence (lift (f false) (f true)) := by
  have : IsIso (lift (Pi.π B false) (Pi.π B true)) :=
    ⟨Pi.lift (Bool.rec (fst _ _) (snd _ _)), Pi.hom_ext _ _ (by rintro (_ | _) <;> simp),
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
  have e : Pi.lift f ≫ lift (Pi.π B false) (Pi.π B true) = lift (f false) (f true) := by
    simp [comp_lift]
  rw [← e]
  exact ⟨fun h => h.comp (isWeakEquivalence_of_isIso _),
    fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h⟩

variable {k : ℕ} {H : Type*} [Category H] (G : InftyNCat.{u} k ⥤ H)
  [G.IsLocalization (levelwiseWeakEquivalences k)]

/-- Maps become the projections of a product in the homotopy category exactly when every level
is the product of the levels. -/
theorem forall_bijective_comp_map_iff {ι : Type} [Finite ι] {A : InftyNCat.{u} k}
    {B : ι → InftyNCat.{u} k} (f : ∀ i, A ⟶ B i) :
    (∀ Y : H, Function.Bijective fun (g : Y ⟶ G.obj A) (i : ι) => g ≫ G.map (f i)) ↔
      ∀ b : Fin k → SimplexCategory,
        IsWeakEquivalence (Pi.lift fun i => (f i).hom.app (op b)) := by
  have : PreservesFiniteProducts G :=
    CategoryTheory.Localization.preservesFiniteProducts G (levelwiseWeakEquivalences k)
  have hlevel (b : Fin k → SimplexCategory) : IsWeakEquivalence ((Pi.lift f).hom.app (op b)) ↔
      IsWeakEquivalence (Pi.lift fun i => (f i).hom.app (op b)) := by
    have e : (Pi.lift f).hom.app (op b) ≫ piComparison (InftyNCat.level k (op b)) B =
        Pi.lift fun i => (f i).hom.app (op b) :=
      map_lift_piComparison (InftyNCat.level k (op b)) B _ f
    rw [← e]
    exact ⟨fun h => h.comp (isWeakEquivalence_of_isIso _),
      fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h⟩
  have hP := isLimitFanMkObjOfIsLimit G B (fun i => Pi.π B i) (productIsProduct _)
  have hπ (Y : H) : Function.Bijective fun (g : Y ⟶ G.obj (∏ᶜ B)) i => g ≫ G.map (Pi.π B i) :=
    ⟨fun g g' hg => Fan.IsLimit.hom_ext hP _ _ fun i => congrFun hg i,
      fun t => ⟨hP.lift (Fan.mk Y t), funext fun i => hP.fac (Fan.mk Y t) ⟨i⟩⟩⟩
  constructor
  · intro h b
    have : IsIso (G.map (Pi.lift f)) :=
      CobordismGeneral.Models.isIso_of_bijective_comp _ _ hπ fun Y => by
        simp only [← G.map_comp, Pi.lift_π]
        exact h Y
    have hw : levelwiseWeakEquivalences k (Pi.lift f) :=
      CobordismGeneral.Models.mem_levelwiseWeakEquivalences_of_isIso_map G _
    exact (hlevel b).1 (hw b)
  · intro h Y
    have : IsIso (G.map (Pi.lift f)) :=
      Localization.inverts G (levelwiseWeakEquivalences k) _ fun b => (hlevel b).2 (h b)
    have e : (fun (g : Y ⟶ G.obj A) i => g ≫ G.map (f i)) =
        (fun g i => g ≫ G.map (Pi.π B i)) ∘ (· ≫ G.map (Pi.lift f)) := by
      funext g i
      simp [← G.map_comp]
    rw [e]
    exact (hπ Y).comp ((asIso (G.map (Pi.lift f))).homToEquiv).bijective

/-- An (∞,k)-category becomes terminal in the homotopy category exactly when its levels are weakly
contractible. -/
theorem forall_unique_hom_iff (A : InftyNCat.{u} k) :
    (∀ Y : H, Nonempty (Unique (Y ⟶ G.obj A))) ↔
      ∀ b : Fin k → SimplexCategory, IsWeakEquivalence (toUnit (A.obj.obj (op b))) := by
  let f : ∀ i : PEmpty, A ⟶ PEmpty.elim i := fun i => i.elim
  have h (Y : H) : Nonempty (Unique (Y ⟶ G.obj A)) ↔
      Function.Bijective fun (g : Y ⟶ G.obj A) (i : PEmpty) => g ≫ G.map (f i) :=
    ⟨fun ⟨_⟩ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩,
      fun hb => ⟨(Equiv.ofBijective _ hb).unique⟩⟩
  exact (forall_congr' h).trans ((forall_bijective_comp_map_iff G f).trans
    (forall_congr' fun b => isWeakEquivalence_piLift_of_isEmpty_iff _))

/-- Two maps become the projections of a product in the homotopy category exactly when every level
is the product of the levels. -/
theorem forall_bijective_comp_map_pair_iff {A B C : InftyNCat.{u} k} (f : A ⟶ B) (g : A ⟶ C) :
    (∀ Y : H, Function.Bijective fun h : Y ⟶ G.obj A => (h ≫ G.map f, h ≫ G.map g)) ↔
      ∀ b : Fin k → SimplexCategory,
        IsWeakEquivalence (lift (f.hom.app (op b)) (g.hom.app (op b))) := by
  let F : ∀ i : Bool, A ⟶ (Bool.rec B C i : InftyNCat.{u} k) := Bool.rec f g
  refine Iff.trans (forall_congr' fun Y => ?_) ((forall_bijective_comp_map_iff G F).trans
    (forall_congr' fun b => isWeakEquivalence_piLift_bool_iff _))
  let e : ((i : Bool) → Y ⟶ G.obj (Bool.rec B C i)) ≃ (Y ⟶ G.obj B) × (Y ⟶ G.obj C) :=
    { toFun := fun t => (t false, t true)
      invFun := fun t => Bool.rec t.1 t.2
      left_inv := fun t => funext (by rintro (_ | _) <;> rfl)
      right_inv := fun _ => rfl }
  exact e.comp_bijective fun (h : Y ⟶ G.obj A) (i : Bool) => h ≫ G.map (F i)

end HigherCat
