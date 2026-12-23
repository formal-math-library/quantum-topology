import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Amitsur
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Čech complexes of injective presheaves

For a map `p : V ⟶ U` the fibre product with `V` is an endofunctor of the objects over `U`. Its
Amitsur complexes are the Čech complexes of `p`. For an injective presheaf of abelian groups or of
modules they are exact in positive degrees.

## Main definitions

* `fibreProduct`: the fibre product with `V` on the objects over `U`.

## Main results

* `exists_amitsur_eq_of_injective`: exactness for injective presheaves of abelian groups.
* `exists_amitsur_eq_of_injective_module`: exactness for injective presheaves of modules.
-/

universe u

open CategoryTheory Limits Opposite StatementNotions.EtaleCohomology.FunctorComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (u + 1)} [Category.{u} C] (P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1})

/-- The families of sections of a presheaf over all objects with a map to a given object. -/
def families : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj E := .of (∀ (W : C) (_ : W ⟶ E.unop), P.obj (op W))
  map g := AddCommGrpCat.ofHom
    { toFun x W f := x W (f ≫ g.unop)
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ funext fun W ↦ funext fun f ↦
    congr_arg (x W) (Category.comp_id f)
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ funext fun W ↦ funext fun _ ↦
    congr_arg (x W) (Category.assoc _ _ _).symm

/-- The restrictions of a section to all objects. -/
def toFamilies : P ⟶ families P where
  app _ := AddCommGrpCat.ofHom
    { toFun x _ f := P.map f.op x
      map_zero' := funext fun _ ↦ funext fun f ↦ map_zero (P.map f.op).hom
      map_add' _ _ := funext fun _ ↦ funext fun f ↦ map_add (P.map f.op).hom _ _ }
  naturality _ _ g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ funext fun _ ↦
    funext fun f ↦ (ConcreteCategory.congr_hom (P.map_comp g f.op) x).symm

variable {P} in
/-- A section is determined by its restrictions to all objects. -/
lemma toFamilies_injective (E : Cᵒᵖ) : Function.Injective ((toFamilies P).app E) := fun x y h ↦ by
  have h1 : P.map (𝟙 E) x = P.map (𝟙 E) y := congr_fun (congr_fun h E.unop) (𝟙 _)
  rwa [P.map_id] at h1

section Cover

variable [HasPullbacks C] {U V : C} (p : V ⟶ U)

/-- The fibre product with `V` on the objects over `U`. -/
def fibreProduct : (Over U)ᵒᵖ ⥤ (Over U)ᵒᵖ := (Over.pullback p ⋙ Over.map p).op

/-- The projection of the fibre product. -/
def toFibreProduct : 𝟭 (Over U)ᵒᵖ ⟶ fibreProduct p := NatTrans.op (Over.mapPullbackAdj p).counit

variable {P} {E E' : Over U}

open scoped Classical in
/-- The value of the retraction for a map to `E` and its composition with the map to `U`. -/
def retractionApply (x : (families P).obj (op (pullback E.hom p))) {W : C} (f : W ⟶ E.left)
    {h : W ⟶ U} (e : f ≫ E.hom = h) : P.obj (op W) :=
  if H : ∃ v : W ⟶ V, v ≫ p = h then
    x W (pullback.lift f H.choose (e.trans H.choose_spec.symm)) else 0

variable {p} {W : C} {h : W ⟶ U}

/-- The value of the retraction does not depend on the name of the map to `U`. -/
lemma retractionApply_eq (x : (families P).obj (op (pullback E.hom p))) (f : W ⟶ E.left)
    (e : f ≫ E.hom = h) : retractionApply p x f rfl = retractionApply p x f e := by
  subst e
  rfl

/-- The retraction takes zero to zero. -/
lemma retractionApply_zero (f : W ⟶ E.left) (e : f ≫ E.hom = h) :
    retractionApply p (0 : (families P).obj _) f e = 0 := by
  unfold retractionApply
  split_ifs <;> rfl

/-- The retraction is additive. -/
lemma retractionApply_add (x y : (families P).obj (op (pullback E.hom p))) (f : W ⟶ E.left)
    (e : f ≫ E.hom = h) :
    retractionApply p (x + y) f e = retractionApply p x f e + retractionApply p y f e := by
  unfold retractionApply
  split_ifs
  · rfl
  · exact (add_zero _).symm

/-- The retraction is natural in the object over `U`. -/
lemma retractionApply_map (g : E' ⟶ E) (x : (families P).obj (op (pullback E.hom p)))
    (f : W ⟶ E'.left) (e : f ≫ E'.hom = h) :
    retractionApply p (E := E') ((((Over.forget U).op ⋙ families P).map
      ((fibreProduct p).map g.op) : _ ⟶ _) x) f e =
      retractionApply p x (f ≫ g.left) (by rw [Category.assoc, Over.w, e]) := by
  unfold retractionApply
  split_ifs with H
  · refine congr_arg (x W) (pullback.hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
  · rfl

/-- On families that come from `E`, the retraction is the identity at each map that lifts to `V`. -/
lemma retractionApply_toObj (x : (families P).obj (op E.left)) (f : W ⟶ E.left)
    (e : f ≫ E.hom = h) (H : ∃ v, v ≫ p = h) :
    retractionApply p (E := E) ((((Over.forget U).op ⋙ families P).map
      (toObj (toFibreProduct p) (op E)) : _ ⟶ _) x) f e = x W f := by
  refine (dif_pos H).trans (congr_arg (x W) ?_)
  have h1 : ((Over.mapPullbackAdj p).counit.app E).left = pullback.fst E.hom p := by simp
  exact (congr_arg (pullback.lift f H.choose (e.trans H.choose_spec.symm) ≫ ·) h1).trans
    (pullback.lift_fst f H.choose _)

variable (p P) in
/-- The retraction of families of sections to a fibre product. -/
def familiesRetraction : fibreProduct p ⋙ (Over.forget U).op ⋙ families P ⟶
    (Over.forget U).op ⋙ families P where
  app E := AddCommGrpCat.ofHom
    { toFun x _ f := retractionApply p (E := E.unop) x f rfl
      map_zero' := funext fun _ ↦ funext fun f ↦ retractionApply_zero f rfl
      map_add' x y := funext fun _ ↦ funext fun f ↦ retractionApply_add x y f rfl }
  naturality E _ g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    funext fun _ ↦ funext fun f ↦ (retractionApply_map g.unop x f rfl).trans
      (retractionApply_eq (E := E.unop) x _ _).symm

/-- The Amitsur complex of a direct summand of the presheaf of its families of sections is exact in
positive degrees. -/
theorem exists_amitsur_eq_of_families {s : families P ⟶ P} (hs : toFamilies P ≫ s = 𝟙 P) (q : ℕ)
    {E : (Over U)ᵒᵖ} {y : ((Over.forget U).op ⋙ P).obj (power (fibreProduct p) E (q + 1))}
    (hy : amitsur (toFibreProduct p) (q + 1) ((Over.forget U).op ⋙ P) E y = 0) :
    ∃ x, amitsur (toFibreProduct p) q ((Over.forget U).op ⋙ P) E x = y := by
  refine exists_amitsur_eq_of_retraction
    (Functor.whiskerLeft (fibreProduct p ⋙ (Over.forget U).op) (toFamilies P) ≫
      familiesRetraction P p ≫ Functor.whiskerLeft (Over.forget U).op s) (fun E x ↦ ?_) q hy
  let E' := (fibreProduct p).obj E
  let f := toObj (toFibreProduct p) E'
  have h1 : (familiesRetraction P p).app E' (((Over.forget U).op ⋙ families P).map f
      ((toFamilies P).app (op E'.unop.left) x)) = (toFamilies P).app (op E'.unop.left) x :=
    funext fun _ ↦ funext fun g ↦ retractionApply_toObj _ g rfl
      ⟨g ≫ pullback.snd E.unop.hom p, Category.assoc _ _ _⟩
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op E'.unop.left)) x
  refine Eq.trans (congr_arg (s.app _) ?_) h2
  refine Eq.trans (congr_arg ((familiesRetraction P p).app E') ?_) h1
  exact NatTrans.naturality_apply (toFamilies P) f.unop.left.op x

/-- The Amitsur complex of an injective presheaf is exact in positive degrees. -/
theorem exists_amitsur_eq_of_injective [Injective P] (q : ℕ) {E : (Over U)ᵒᵖ}
    {y : ((Over.forget U).op ⋙ P).obj (power (fibreProduct p) E (q + 1))}
    (hy : amitsur (toFibreProduct p) (q + 1) ((Over.forget U).op ⋙ P) E y = 0) :
    ∃ x, amitsur (toFibreProduct p) q ((Over.forget U).op ⋙ P) E x = y := by
  have (E : Cᵒᵖ) : Mono ((toFamilies P).app E) :=
    (AddCommGrpCat.mono_iff_injective _).2 (toFamilies_injective E)
  have : Mono (toFamilies P) := NatTrans.mono_of_mono_app _
  exact exists_amitsur_eq_of_families (Injective.comp_factorThru (𝟙 P) (toFamilies P)) q hy

end Cover

section Module

variable {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (M : PresheafOfModules.{u + 1} R)

instance (E : Cᵒᵖ) : SMul (R.obj E) ((families M.presheaf).obj E) :=
  ⟨fun r x W f ↦ R.map f.op r • (x W f : M.obj (op W))⟩

instance (E : Cᵒᵖ) : Module (R.obj E) ((families M.presheaf).obj E) where
  one_smul x := funext fun W ↦ funext fun f ↦
    (congr_arg (· • (x W f : M.obj (op W))) (map_one (R.map f.op).hom)).trans (one_smul _ _)
  mul_smul r s x := funext fun W ↦ funext fun f ↦
    (congr_arg (· • (x W f : M.obj (op W))) (map_mul (R.map f.op).hom r s)).trans (mul_smul _ _ _)
  smul_zero r := funext fun W ↦ funext fun f ↦ smul_zero (A := M.obj (op W)) (R.map f.op r)
  smul_add r x y := funext fun W ↦ funext fun f ↦
    smul_add (A := M.obj (op W)) (R.map f.op r) (x W f) (y W f)
  add_smul r s x := funext fun W ↦ funext fun f ↦
    (congr_arg (· • (x W f : M.obj (op W))) (map_add (R.map f.op).hom r s)).trans (add_smul _ _ _)
  zero_smul x := funext fun W ↦ funext fun f ↦
    (congr_arg (· • (x W f : M.obj (op W))) (map_zero (R.map f.op).hom)).trans (zero_smul _ _)

/-- The families of sections of a presheaf of modules. -/
def moduleFamilies : PresheafOfModules.{u + 1} R :=
  .ofPresheaf (families M.presheaf) fun _ _ g r x ↦ funext fun W ↦ funext fun f ↦
    congr_arg (· • (x W (f ≫ g.unop) : M.obj (op W)))
      (ConcreteCategory.congr_hom (R.map_comp g f.op) r)

/-- The restrictions of a section of a presheaf of modules to all objects. -/
def toModuleFamilies : M ⟶ moduleFamilies M :=
  PresheafOfModules.homMk (toFamilies M.presheaf)
    fun _ r m ↦ funext fun _ ↦ funext fun f ↦ M.map_smul f.op r m

/-- The Amitsur complex of an injective presheaf of modules is exact in positive degrees. -/
theorem exists_amitsur_eq_of_injective_module [HasPullbacks C] {U V : C} {p : V ⟶ U} [Injective M]
    (q : ℕ) {E : (Over U)ᵒᵖ}
    {y : ((Over.forget U).op ⋙ M.presheaf).obj (power (fibreProduct p) E (q + 1))}
    (hy : amitsur (toFibreProduct p) (q + 1) ((Over.forget U).op ⋙ M.presheaf) E y = 0) :
    ∃ x, amitsur (toFibreProduct p) q ((Over.forget U).op ⋙ M.presheaf) E x = y := by
  have : Mono (toModuleFamilies M) :=
    PresheafOfModules.mono_of_injective fun E ↦ toFamilies_injective (P := M.presheaf) E
  exact exists_amitsur_eq_of_families
    (s := (PresheafOfModules.toPresheaf R).map (Injective.factorThru (𝟙 M) (toModuleFamilies M)))
    (congr_arg (PresheafOfModules.toPresheaf R).map (Injective.comp_factorThru _ _)) q hy

end Module

end ComparisonTheorems.GeometricCanonicalBasis
