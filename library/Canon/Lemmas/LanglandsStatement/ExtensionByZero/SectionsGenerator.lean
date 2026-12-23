import Canon.Lemmas.LanglandsStatement.CoveredConcentration
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeStalks
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Extensions out of extensions by zero and the sections over an open

The free sheaf on an open `U` represents the sections over `U`, and its sections over `U` are
free on the universal one. Restricted to a locally closed `Z`, its extensions by `O` form a module
over the ring of `U`, and composition gives a natural map from `Ext^q(M_Z, O)` to the maps from the
sections of `M` over `U` to that module.

## Main definitions

* `LanglandsStatement.sectionHom`, `LanglandsStatement.generatorMul`.
* `LanglandsStatement.pullExt`: the pullback of an extension along the image of a map.
* `LanglandsStatement.localExtModule`: the module.
* `LanglandsStatement.localThetaFun`: the comparison, at a section.
* `LanglandsStatement.localThetaHom`: the comparison, as a map of modules.
-/

universe t w u

open CategoryTheory Abelian Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (U : Opens X)

/-- The map out of the free sheaf on the open given by a section. -/
def sectionHom {M : SheafOfModules.{u} R} (s : M.val.obj (op U)) : freeOn R U ⟶ M :=
  (freeOnEquiv U M).symm s

theorem sectionHom_app {M : SheafOfModules.{u} R} (s : M.val.obj (op U)) :
    (sectionHom U s).val.app (op U) (freeOnSection R U) = s := by
  rw [app_freeOnSection, sectionHom, AddEquiv.apply_symm_apply]

theorem sectionHom_ext {M : SheafOfModules.{u} R} {f g : freeOn R U ⟶ M}
    (h : f.val.app (op U) (freeOnSection R U) = g.val.app (op U) (freeOnSection R U)) : f = g :=
  (freeOnEquiv U M).injective (by rw [← app_freeOnSection, ← app_freeOnSection, h])

theorem sectionHom_comp {M M' : SheafOfModules.{u} R} (s : M.val.obj (op U)) (f : M ⟶ M') :
    sectionHom U s ≫ f = sectionHom U (f.val.app (op U) s) :=
  sectionHom_ext U (by
    rw [sectionHom_app]
    exact congrArg (f.val.app (op U)) (sectionHom_app U s))

/-- Right multiplication on the generator by an element of the ring of the open. -/
def generatorMul (a : R.obj.obj (op U)) : freeOn R U ⟶ freeOn R U :=
  sectionHom U (a • freeOnSection R U)

theorem generatorMul_sectionHom {M : SheafOfModules.{u} R} (a : R.obj.obj (op U))
    (s : M.val.obj (op U)) : generatorMul U a ≫ sectionHom U s = sectionHom U (a • s) := by
  rw [generatorMul, sectionHom_comp]
  refine congrArg (sectionHom U) ?_
  exact (((sectionHom U s).val.app (op U)).hom.map_smul a _).trans
    (congrArg (a • ·) (sectionHom_app U s))

theorem generatorMul_one : generatorMul (R := R) U 1 = 𝟙 _ :=
  sectionHom_ext U (by rw [generatorMul, one_smul, sectionHom_app]; rfl)

theorem generatorMul_mul (a b : R.obj.obj (op U)) :
    generatorMul U (a * b) = generatorMul U a ≫ generatorMul U b := by
  rw [show generatorMul U b = sectionHom U (b • freeOnSection R U) from rfl,
    generatorMul_sectionHom, smul_smul]
  rfl

theorem sectionHom_add {M : SheafOfModules.{u} R} (s s' : M.val.obj (op U)) :
    sectionHom U (s + s') = sectionHom U s + sectionHom U s' :=
  sectionHom_ext U (by
    rw [sectionHom_app]
    exact (congrArg₂ (· + ·) (sectionHom_app U s) (sectionHom_app U s')).symm)

theorem generatorMul_zero : generatorMul (R := R) U 0 = 0 :=
  sectionHom_ext U (by rw [generatorMul, zero_smul, sectionHom_app]; rfl)

theorem generatorMul_add (a b : R.obj.obj (op U)) :
    generatorMul U (a + b) = generatorMul U a + generatorMul U b := by
  rw [generatorMul, add_smul, sectionHom_add, generatorMul, generatorMul]

variable (R) in
/-- The map from the generator to the sheaf of rings given by the unit section. -/
def generatorToUnit : freeOn R U ⟶ SheafOfModules.unit R :=
  sectionHom U (show (SheafOfModules.unit R).val.obj (op U) from (1 : R.obj.obj (op U)))

theorem generatorToUnit_restrictSection {V : Opens X} (h : V ≤ U) :
    (generatorToUnit R U).val.app (op V) (restrictSection _ h (freeOnSection R U)) =
      (1 : R.obj.obj (op V)) :=
  (PresheafOfModules.naturality_apply (generatorToUnit R U).val (homOfLE h).op _).trans
    ((congrArg _ (sectionHom_app U _)).trans (map_one (R.obj.map (homOfLE h).op).hom))

theorem generatorToUnit_smul {V : Opens X} (h : V ≤ U) (a : R.obj.obj (op V)) :
    (generatorToUnit R U).val.app (op V) (a • restrictSection _ h (freeOnSection R U)) = a :=
  (((generatorToUnit R U).val.app (op V)).hom.map_smul a _).trans
    ((congrArg (a • ·) (generatorToUnit_restrictSection U h)).trans (mul_one a))

/-- The unit of sheafification on the free module. -/
def generatorUnit : (PresheafOfModules.free R.obj).obj (yoneda.obj U) ⟶
    (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj (freeOn R U).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app _

theorem generatorUnit_freeMk {V : Opens X} (h : V ⟶ U) :
    (generatorUnit U).app (op V) (ModuleCat.freeMk h) =
      (freeOn R U).val.map h.op (freeOnSection R U) := by
  have h₁ : freeOnSection R U =
      (generatorUnit U).app (op U) (ModuleCat.freeMk (𝟙 U)) := by
    refine (congrArg PresheafOfModules.freeYonedaEquiv
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_id _)).trans ?_
    have h₂ := PresheafOfModules.freeYonedaEquiv_symm_app _ U
      (PresheafOfModules.freeYonedaEquiv (generatorUnit (R := R) U))
    rw [Equiv.symm_apply_apply] at h₂
    exact h₂.symm
  rw [h₁]
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply (generatorUnit U) h.op _)
  refine congrArg _ ?_
  refine (congrArg ModuleCat.freeMk (Category.comp_id h).symm).trans ?_
  symm
  erw [ModuleCat.freeDesc_apply]
  rfl

theorem presheaf_map_smul (M : SheafOfModules.{u} R) {V W : Opens X} (i : V ⟶ W)
    (a : R.obj.obj (op W)) (s : M.val.obj (op W)) :
    M.val.presheaf.map i.op (a • s) =
      R.obj.map i.op a • (show M.val.obj (op V) from M.val.presheaf.map i.op s) :=
  PresheafOfModules.map_smul M.val i.op a s

/-- The sections of the free sheaf over an open inside its open form the free module on the
restriction of its universal section. -/
theorem bijective_smul_restrictSection {V : Opens X} (h : V ≤ U) :
    Function.Bijective fun a : R.obj.obj (op V) =>
      a • restrictSection (freeOn R U) h (freeOnSection R U) := by
  refine ⟨fun a b hab => ?_, fun t => ⟨(generatorToUnit R U).val.app (op V) t, ?_⟩⟩
  · exact (generatorToUnit_smul U h a).symm.trans
      ((congrArg _ hab).trans (generatorToUnit_smul U h b))
  · have hloc := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
      (toSheafify (Opens.grothendieckTopology X)
        ((PresheafOfModules.free R.obj).obj (yoneda.obj U)).presheaf) (U := op V) t
    refine TopCat.Presheaf.section_ext ((SheafOfModules.toTopSheaf R).obj (freeOn R U)) V _ _
      fun x hx => ?_
    obtain ⟨W, i, ⟨z, hz⟩, hxW⟩ := hloc x hx
    have hz' : (generatorUnit U).app (op W) z = (freeOn R U).val.presheaf.map i.op t := hz
    obtain ⟨b, hb⟩ : ∃ b : R.obj.obj (op W),
        z = b • (show ((PresheafOfModules.free R.obj).obj (yoneda.obj U)).obj (op W) from
          ModuleCat.freeMk (i ≫ homOfLE h)) := by
      clear hz hz'
      induction z using Finsupp.induction_linear with
      | zero => exact ⟨0, by erw [zero_smul]; rfl⟩
      | add f g hf hg =>
        obtain ⟨p, rfl⟩ := hf
        obtain ⟨q, rfl⟩ := hg
        exact ⟨p + q, (add_smul p q _).symm⟩
      | single j r =>
        obtain rfl : j = i ≫ homOfLE h := Subsingleton.elim (α := W ⟶ U) _ _
        exact ⟨r, (Finsupp.smul_single_one _ _).symm⟩
    have ht : (freeOn R U).val.presheaf.map i.op t =
        b • restrictSection (freeOn R U) (i.le.trans h) (freeOnSection R U) := by
      rw [← hz', hb]
      exact (((generatorUnit U).app (op W)).hom.map_smul b _).trans
        (congrArg (b • ·) (generatorUnit_freeMk U (i ≫ homOfLE h)))
    have h' : (freeOn R U).val.presheaf.map i.op
        ((show R.obj.obj (op V) from (generatorToUnit R U).val.app (op V) t) •
          restrictSection (freeOn R U) h (freeOnSection R U)) =
        (freeOn R U).val.presheaf.map i.op t := by
      refine (presheaf_map_smul _ _ _ _).trans (Eq.trans ?_ ht.symm)
      refine congrArg₂ (· • ·) ?_ (restrictSection_restrictSection _ i.le h _)
      refine (PresheafOfModules.naturality_apply (generatorToUnit R U).val i.op t).symm.trans ?_
      refine (congrArg ((generatorToUnit R U).val.app (op W)) ht).trans ?_
      exact generatorToUnit_smul U (i.le.trans h) b
    have g₁ := TopCat.Presheaf.germ_res_apply (freeOn R U).val.presheaf i x hxW
    exact (g₁ _).symm.trans ((congrArg _ h').trans (g₁ _))

/-- The sections of the free sheaf over its open form the free module on its section. -/
theorem bijective_smul_freeOnSection :
    Function.Bijective fun a : R.obj.obj (op U) => a • freeOnSection R U := by
  have := bijective_smul_restrictSection (R := R) U le_rfl
  simpa only [restrictSection_self] using this

section

universe v₁ v₂ u₁ u₂

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ]
  [Abelian ℬ] [HasExt.{w} ℬ] (F : 𝒜 ⥤ ℬ) {M N P : 𝒜} {O : ℬ} {q : ℕ}

/-- The pullback of an extension along the image of a map. -/
def pullExt (f : M ⟶ N) (x : Ext (F.obj N) O q) : Ext (F.obj M) O q :=
  (Ext.mk₀ (F.map f)).comp x (zero_add q)

theorem pullExt_id (x : Ext (F.obj M) O q) : pullExt F (𝟙 M) x = x := by
  rw [pullExt, F.map_id, Ext.mk₀_id_comp]

theorem pullExt_comp (f : M ⟶ N) (g : N ⟶ P) (x : Ext (F.obj P) O q) :
    pullExt F (f ≫ g) x = pullExt F f (pullExt F g x) := by
  rw [pullExt, F.map_comp, pullExt, pullExt, Ext.mk₀_comp_mk₀_assoc]

variable [Preadditive 𝒜] [F.Additive]

theorem pullExt_zero (x : Ext (F.obj N) O q) : pullExt F (0 : M ⟶ N) x = 0 := by
  rw [pullExt, F.map_zero, Ext.mk₀_zero, Ext.zero_comp]

theorem pullExt_add (f g : M ⟶ N) (x : Ext (F.obj N) O q) :
    pullExt F (f + g) x = pullExt F f x + pullExt F g x := by
  rw [pullExt, F.map_add, Ext.mk₀_add, Ext.add_comp, pullExt, pullExt]

omit [F.Additive] in
theorem pullExt_smul {k : Type*} [CommRing k] [Linear k 𝒜] [Linear k ℬ] [F.Linear k] (c : k)
    (f : M ⟶ N) (x : Ext (F.obj N) O q) : pullExt F (c • f) x = c • pullExt F f x := by
  rw [pullExt, F.map_smul, Ext.mk₀_smul, Ext.smul_comp, pullExt]

end

section

variable [HasExt.{w} (SheafOfModules.{u} R)] {Z : Set X} (hZ : IsLocallyClosed Z)
  (O : SheafOfModules.{u} R) (q : ℕ)

/-- Extensions of the restricted generator. -/
def LocalExt : Type w :=
  Ext ((extendByZero hZ).obj (freeOn R U)) O q

instance : AddCommGroup (LocalExt U hZ O q) :=
  Ext.instAddCommGroup

instance : Module (R.obj.obj (op U)) (LocalExt U hZ O q) where
  smul a := pullExt (extendByZero hZ) (generatorMul U a)
  one_smul x := (congrArg (pullExt _ · x) (generatorMul_one U)).trans (pullExt_id _ x)
  mul_smul a b x :=
    (congrArg (pullExt _ · x) (generatorMul_mul U a b)).trans (pullExt_comp _ _ _ x)
  smul_zero _ := Ext.comp_zero _ _ _ _ (zero_add q)
  smul_add _ _ _ := Ext.comp_add _ _ _ (zero_add q)
  add_smul a b x := (congrArg (pullExt _ · x) (generatorMul_add U a b)).trans (pullExt_add _ _ _ x)
  zero_smul x := (congrArg (pullExt _ · x) (generatorMul_zero U)).trans (pullExt_zero _ x)

theorem localExt_smul (a : R.obj.obj (op U)) (x : LocalExt U hZ O q) :
    (a • x : LocalExt U hZ O q) =
      (Ext.mk₀ ((extendByZero hZ).map (generatorMul U a))).comp x (zero_add q) :=
  rfl

/-- The extensions of the restricted generator, as a module over the ring of the open. -/
def localExtModule : ModuleCat.{w} (R.obj.obj (op U)) :=
  ModuleCat.of _ (LocalExt U hZ O q)

/-- The value of the comparison at a section. -/
def localThetaFun {M : SheafOfModules.{u} R} (x : Ext ((extendByZero hZ).obj M) O q)
    (s : M.val.obj (op U)) : LocalExt U hZ O q :=
  pullExt (extendByZero hZ) (sectionHom U s) x

theorem localThetaFun_add {M : SheafOfModules.{u} R} (x : Ext ((extendByZero hZ).obj M) O q)
    (s s' : M.val.obj (op U)) :
    localThetaFun U hZ O q x (s + s') =
      localThetaFun U hZ O q x s + localThetaFun U hZ O q x s' :=
  (congrArg (pullExt _ · x) (sectionHom_add U s s')).trans (pullExt_add _ _ _ x)

theorem localThetaFun_smul {M : SheafOfModules.{u} R} (x : Ext ((extendByZero hZ).obj M) O q)
    (a : R.obj.obj (op U)) (s : M.val.obj (op U)) :
    localThetaFun U hZ O q x (a • s) = a • localThetaFun U hZ O q x s :=
  (congrArg (pullExt _ · x) (generatorMul_sectionHom U a s).symm).trans (pullExt_comp _ _ _ x)

theorem localThetaFun_comp {M M' : SheafOfModules.{u} R} (f : M ⟶ M')
    (x : Ext ((extendByZero hZ).obj M') O q) (s : M.val.obj (op U)) :
    localThetaFun U hZ O q ((Ext.mk₀ ((extendByZero hZ).map f)).comp x (zero_add q)) s =
      localThetaFun U hZ O q x (f.val.app (op U) s) :=
  (pullExt_comp _ _ f x).symm.trans (congrArg (pullExt _ · x) (sectionHom_comp U s f))

/-- The comparison is bijective on the generator, in terms of values at its section. -/
theorem localThetaFun_generator (x : Ext ((extendByZero hZ).obj (freeOn R U)) O q) :
    localThetaFun U hZ O q x (freeOnSection R U) = x := by
  have h : sectionHom U (freeOnSection R U) = 𝟙 _ :=
    sectionHom_ext U ((sectionHom_app U _).trans rfl)
  exact (congrArg (pullExt _ · x) h).trans (pullExt_id _ x)

end

variable [HasExt.{u} (SheafOfModules.{u} R)] {Z : Set X} (hZ : IsLocallyClosed Z)
  {O : SheafOfModules.{u} R} (q : ℕ)

/-- The comparison at an extension, as a map of modules. -/
def localThetaHom {M : SheafOfModules.{u} R} (x : Ext.{u} ((extendByZero hZ).obj M) O q) :
    (SheafOfModules.evaluation R (op U)).obj M ⟶ localExtModule U hZ O q :=
  ModuleCat.ofHom (X := M.val.obj (op U)) (Y := LocalExt U hZ O q)
    { toFun := localThetaFun U hZ O q x
      map_add' := localThetaFun_add U hZ O q x
      map_smul' := localThetaFun_smul U hZ O q x }

theorem localThetaHom_add {M : SheafOfModules.{u} R}
    (x y : Ext.{u} ((extendByZero hZ).obj M) O q) :
    localThetaHom U hZ q (x + y) = localThetaHom U hZ q x + localThetaHom U hZ q y :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => Ext.comp_add _ _ _ (zero_add q))

theorem localThetaHom_comp {M M' : SheafOfModules.{u} R} (f : M ⟶ M')
    (x : Ext.{u} ((extendByZero hZ).obj M') O q) :
    localThetaHom U hZ q ((Ext.mk₀ ((extendByZero hZ).map f)).comp x (zero_add q)) =
      (SheafOfModules.evaluation R (op U)).map f ≫ localThetaHom U hZ q x :=
  ModuleCat.hom_ext (LinearMap.ext (localThetaFun_comp U hZ O q f x))

/-- The comparison is bijective on the generator. -/
theorem bijective_localThetaHom :
    Function.Bijective (localThetaHom U hZ q (M := freeOn R U) (O := O)) := by
  refine ⟨fun x y h => ?_, fun φ => ⟨φ.hom (freeOnSection R U),
    ModuleCat.hom_ext (LinearMap.ext fun t => ?_)⟩⟩
  · exact (localThetaFun_generator U hZ O q x).symm.trans
      ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (freeOnSection R U)).trans
        (localThetaFun_generator U hZ O q y))
  · obtain ⟨a, rfl⟩ := (bijective_smul_freeOnSection (R := R) U).2 t
    exact (localThetaFun_smul U hZ O q _ a _).trans
      ((congrArg (a • ·) (localThetaFun_generator U hZ O q _)).trans (φ.hom.map_smul a _).symm)

end LanglandsStatement
