/-
Modules on a diagram of graded rings are compatible families of graded modules.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation

/-!
# Modules on a diagram of graded rings as families of graded modules

The modules on a diagram of graded rings are the linear functors out of the category
`GradedRingDiagram.Site` of opens and weights.  This file compares them with the families of graded
modules in the usual sense: a module over the functions on each open, graded by the integers, and
restrictions to smaller opens that are semilinear and keep the weights.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.GradedSystem X`: the category of these families.
* `AlgebraicGeometry.GradedRingDiagram.toGradedSystem X`: the family of a linear functor.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isEquivalence_toGradedSystem`: it is an equivalence.
-/

open CategoryTheory DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P]

/-- A family of graded modules on a diagram of graded rings: for each open a module over the
functions on it, graded by the integers, and restrictions to smaller opens which keep the
weights. -/
structure GradedSystem (X : GradedRingDiagram P) where
  /-- The sections on an open. -/
  sec : P → Type
  [addCommGroup : ∀ U, AddCommGroup (sec U)]
  [complexModule : ∀ U, Module ℂ (sec U)]
  [module : ∀ U, Module (X.ring U) (sec U)]
  [isScalarTower : ∀ U, IsScalarTower ℂ (X.ring U) (sec U)]
  /-- The sections of one weight. -/
  part : ∀ U, ℤ → Submodule ℂ (sec U)
  isInternal : ∀ U, DirectSum.IsInternal (part U)
  smul_mem : ∀ {U i j f x}, f ∈ X.piece U i → x ∈ part U j → f • x ∈ part U (i + j)
  /-- The restriction to a smaller open. -/
  res : ∀ {U V : P} (h : U ≤ V), sec U →ₛₗ[(X.res h).toRingHom] sec V
  res_mem : ∀ {U V : P} (h : U ≤ V) {d x}, x ∈ part U d → res h x ∈ part V d
  res_self : ∀ {U : P} (x : sec U), res le_rfl x = x
  res_trans : ∀ {U V W : P} (h : U ≤ V) (h' : V ≤ W) (x : sec U),
    res h' (res h x) = res (h.trans h') x

namespace GradedSystem

variable {X : GradedRingDiagram P}

instance (F : GradedSystem X) (U : P) : AddCommGroup (F.sec U) := F.addCommGroup U

instance (F : GradedSystem X) (U : P) : Module ℂ (F.sec U) := F.complexModule U

instance (F : GradedSystem X) (U : P) : Module (X.ring U) (F.sec U) := F.module U

instance (F : GradedSystem X) (U : P) : IsScalarTower ℂ (X.ring U) (F.sec U) := F.isScalarTower U

/-- A map of families of graded modules: linear maps on each open which keep the weights and commute
with the restrictions. -/
@[ext]
structure Hom (F G : GradedSystem X) where
  /-- The map of the sections on an open. -/
  app : ∀ U, F.sec U →ₗ[X.ring U] G.sec U
  app_mem : ∀ {U d x}, x ∈ F.part U d → app U x ∈ G.part U d
  app_res : ∀ {U V : P} (h : U ≤ V) (x : F.sec U), app V (F.res h x) = G.res h (app U x)

instance : Category (GradedSystem X) where
  Hom := Hom
  id F := ⟨fun _ => LinearMap.id, fun hx => hx, fun _ _ => rfl⟩
  comp f g := ⟨fun U => g.app U ∘ₗ f.app U, fun hx => g.app_mem (f.app_mem hx), fun h x =>
    (congrArg _ (f.app_res h x)).trans (g.app_res h _)⟩

end GradedSystem

variable {X : GradedRingDiagram P}

/-! ### The family of a linear functor -/

/-- The sum of the sections of all weights is direct. -/
theorem isInternal_range_totOf (M : X.Modules) (U : P) :
    DirectSum.IsInternal fun d => LinearMap.range (totOf M U d) := by
  have hinj (d : ℤ) : Function.Injective (totOf M U d) := DirectSum.of_injective d
  let e : Tot M U ≃ₗ[ℂ] ⨁ d, LinearMap.range (totOf M U d) :=
    DFinsupp.mapRange.linearEquiv fun d => LinearEquiv.ofInjective (totOf M U d) (hinj d)
  have h : DirectSum.coeLinearMap (fun d => LinearMap.range (totOf M U d)) ∘ₗ e.toLinearMap =
      LinearMap.id := by
    refine DirectSum.linearMap_ext ℂ fun d => LinearMap.ext fun x => ?_
    refine (congrArg (DirectSum.coeLinearMap _) (DFinsupp.mapRange_single
      (hf := fun d => map_zero (LinearEquiv.ofInjective (totOf M U d) (hinj d))))).trans ?_
    exact DirectSum.coeLinearMap_lof _ _ _
  have h' : ⇑(DirectSum.coeLinearMap fun d => LinearMap.range (totOf M U d)) = e.symm :=
    funext fun x => (congrArg _ (e.apply_symm_apply x).symm).trans
      (LinearMap.congr_fun h (e.symm x))
  exact (congrArg Function.Bijective h').mpr e.symm.bijective

/-- Restriction keeps the weights. -/
theorem totRes_totOf {M : X.Modules} {U V : P} (h : U ≤ V) {d : ℤ}
    (x : M.obj.obj (⟨U, d⟩ : X.Site)) :
    totRes M h (totOf M U d x) = totOf M V d (M.obj.map (homComponent h d d 1) x) := by
  show DirectSum.toModule ℂ ℤ (Tot M V) _ (totOf M U d x) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- The family of graded modules of a linear functor. -/
def gradedSystemObj (M : X.Modules) : GradedSystem X where
  sec := Tot M
  part U d := LinearMap.range (totOf M U d)
  isInternal := isInternal_range_totOf M
  smul_mem {U i j f x} hf := by
    rintro ⟨x, rfl⟩
    exact ⟨_, (smul_totOf (add_comm j i) hf x).symm⟩
  res h := totRes M h
  res_mem {U V} h d x := by
    rintro ⟨x, rfl⟩
    exact ⟨_, (totRes_totOf h x).symm⟩
  res_self := totRes_self
  res_trans := totRes_trans

variable (X) in
/-- **The family of graded modules of a linear functor**: on each open the sum of the sections of
all weights. -/
def toGradedSystem : X.Modules ⥤ GradedSystem X where
  obj := gradedSystemObj
  map {M N} φ := ⟨fun U => totMap U φ, by
    rintro U d _ ⟨x, rfl⟩
    exact ⟨_, (totMapLin_totOf φ d x).symm⟩, fun h x => totRes_totMap h φ x⟩
  map_id M := GradedSystem.Hom.ext <| funext fun U => LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => totMapLin_apply (𝟙 M) y d
  map_comp {M N L} φ ψ := GradedSystem.Hom.ext <| funext fun U => LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => by
      show totMapLin U (φ ≫ ψ) y d = totMapLin U ψ (totMapLin U φ y) d
      rw [totMapLin_apply, totMapLin_apply, totMapLin_apply]
      rfl

instance : (toGradedSystem X).Faithful where
  map_injective {M N φ ψ} h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
      (LinearMap.ext fun x => DirectSum.of_injective (β := fun d => N.obj.obj ⟨A.pos, d⟩) A.wt ?_)))
    exact (totMapLin_totOf φ A.wt x).symm.trans ((LinearMap.congr_fun
      (congrFun (congrArg GradedSystem.Hom.app h) A.pos) (totOf M A.pos A.wt x)).trans
        (totMapLin_totOf ψ A.wt x))

/-- Nothing leads from an open to one that is not inside it. -/
theorem Site.hom_eq_zero {A B : X.Site} (h : ¬A.pos ≤ B.pos) (f : A ⟶ B) : f = 0 :=
  Subtype.ext (f.2.2 h)

instance : (toGradedSystem X).Full where
  map_surjective {M N} f := by
    let c (A : X.Site) : M.obj.obj A →ₗ[ℂ] N.obj.obj A :=
      DirectSum.component ℂ ℤ (fun d => N.obj.obj (⟨A.pos, d⟩ : X.Site)) A.wt ∘ₗ
        (f.app A.pos).restrictScalars ℂ ∘ₗ totOf M A.pos A.wt
    have hc (A : X.Site) (x : M.obj.obj A) :
        f.app A.pos (totOf M A.pos A.wt x) = totOf N A.pos A.wt (c A x) := by
      obtain ⟨y, hy⟩ := f.app_mem (d := A.wt) ⟨x, rfl⟩
      have : c A x = y :=
        (congrArg (DirectSum.component ℂ ℤ (fun d => N.obj.obj (⟨A.pos, d⟩ : X.Site)) A.wt)
          hy.symm).trans (DirectSum.component.lof_self ..)
      rw [this]
      exact hy.symm
    refine ⟨ObjectProperty.homMk
      { app := fun A => ModuleCat.ofHom (c A)
        naturality := fun A B a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_) }, ?_⟩
    · show c B (M.obj.map a x) = N.obj.map a (c A x)
      by_cases h : A.pos ≤ B.pos
      · refine DirectSum.of_injective (β := fun d => N.obj.obj (⟨B.pos, d⟩ : X.Site)) B.wt ?_
        refine (hc B _).symm.trans (Eq.trans ?_ (smul_totRes_totOf h a (c A x)))
        rw [← smul_totRes_totOf h a x]
        refine ((f.app B.pos).map_smul a.1 _).trans (congrArg (a.1 • ·) ?_)
        exact (f.app_res h _).trans (congrArg (totRes N h) (hc A x))
      · rw [Site.hom_eq_zero h a, Functor.map_zero, Functor.map_zero]
        exact map_zero (c B)
    · refine GradedSystem.Hom.ext (funext fun U => LinearMap.ext fun (y : Tot M U) => ?_)
      induction y using DirectSum.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add y z hy hz =>
        exact (map_add _ y z).trans ((congrArg₂ _ hy hz).trans (map_add _ y z).symm)
      | of d x => exact (totMapLin_totOf _ d x).trans (hc ⟨U, d⟩ x).symm

/-! ### The linear functor of a family -/

variable (F : GradedSystem X)

namespace GradedSystem

/-- Restrictions are linear over the complex numbers. -/
theorem res_smul {U V : P} (h : U ≤ V) (r : ℂ) (x : F.sec U) : F.res h (r • x) = r • F.res h x := by
  rw [← algebraMap_smul (X.ring U) r x, map_smulₛₗ, ← algebraMap_smul (X.ring V) r (F.res h x)]
  exact congrArg (· • F.res h x) ((X.res h).commutes r)

open scoped Classical in
/-- The restriction followed by the multiplication by a homogeneous function. -/
def act {A B : X.Site} (a : A ⟶ B) : F.part A.pos A.wt →ₗ[ℂ] F.part B.pos B.wt :=
  if h : A.pos ≤ B.pos then
    { toFun := fun x => ⟨a.1 • F.res h x, by
        have := F.smul_mem a.2.1 (F.res_mem h x.2)
        rwa [sub_add_cancel] at this⟩
      map_add' := fun x y => Subtype.ext (by
        show a.1 • F.res h (x.1 + y.1) = a.1 • F.res h x.1 + a.1 • F.res h y.1
        rw [map_add, smul_add])
      map_smul' := fun r x => Subtype.ext (by
        show a.1 • F.res h (r • x.1) = r • a.1 • F.res h x.1
        rw [F.res_smul, smul_comm]) }
  else 0

variable {F}

theorem act_coe {A B : X.Site} (a : A ⟶ B) (h : A.pos ≤ B.pos) (x : F.part A.pos A.wt) :
    (F.act a x : F.sec B.pos) = a.1 • F.res h x.1 := by
  rw [act, dif_pos h]
  rfl

theorem act_of_not_le {A B : X.Site} (a : A ⟶ B) (h : ¬A.pos ≤ B.pos) : F.act a = 0 := by
  rw [act, dif_neg h]

theorem act_zero {A B : X.Site} : F.act (0 : A ⟶ B) = 0 := by
  by_cases h : A.pos ≤ B.pos
  · exact LinearMap.ext fun x => Subtype.ext ((act_coe 0 h x).trans (zero_smul (X.ring B.pos) _))
  · exact act_of_not_le 0 h

variable (F)

/-- The linear functor of a family of graded modules: the sections of each weight. -/
def toModules : X.Modules where
  obj :=
    { obj := fun A => ModuleCat.of ℂ (F.part A.pos A.wt)
      map := fun a => ModuleCat.ofHom (F.act a)
      map_id := fun A => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        refine (act_coe (𝟙 A) le_rfl x).trans ?_
        rw [F.res_self]
        exact one_smul (X.ring A.pos) x.1))
      map_comp := fun {A B D} a b => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        show (F.act (a ≫ b) x : F.sec D.pos) = F.act b (F.act a x)
        by_cases hBD : B.pos ≤ D.pos
        · by_cases hAB : A.pos ≤ B.pos
          · rw [act_coe (a ≫ b) (hAB.trans hBD), act_coe b hBD, act_coe a hAB, map_smulₛₗ,
              F.res_trans, Site.comp_coe_eq a b hBD, smul_smul, mul_comm]
            rfl
          · rw [Site.hom_eq_zero hAB a, Limits.zero_comp, act_zero, act_zero]
            exact (congrArg Subtype.val (map_zero (F.act b))).symm
        · rw [Site.hom_eq_zero hBD b, Limits.comp_zero, act_zero, act_zero]
          rfl)) }
  property A B r a b := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
    show (F.act (r • a + b) x : F.sec B.pos) = r • (F.act a x : F.sec B.pos) + F.act b x
    by_cases h : A.pos ≤ B.pos
    · rw [act_coe _ h, act_coe _ h, act_coe _ h, ← smul_assoc, ← add_smul]
      rfl
    · rw [act_of_not_le _ h, act_of_not_le _ h, act_of_not_le _ h]
      simp))

variable {F}

/-- The action of the functions on the linear functor of a family. -/
theorem toModules_map {U V : P} {d e : ℤ} (a : (⟨U, d⟩ : X.Site) ⟶ ⟨V, e⟩) (h : U ≤ V)
    (x : F.part U d) : Subtype.val (p := (· ∈ F.part V e)) (F.toModules.obj.map a x) =
      a.1 • F.res h x.1 :=
  act_coe a h x

end GradedSystem

instance : (toGradedSystem X).EssSurj where
  mem_essImage F := by
    let e (U : P) : Tot F.toModules U ≃ₗ[ℂ] F.sec U :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap (F.part U)) (F.isInternal U)
    have he (U : P) (d : ℤ) (x : F.part U d) : e U (totOf F.toModules U d x) = x :=
      DirectSum.coeLinearMap_lof (F.part U) d x
    have hsmul (U : P) (f : X.ring U) (y : Tot F.toModules U) : e U (f • y) = f • e U y := by
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
      | of d x =>
        induction f using piece_induction with
        | hadd a b ha hb => simp only [add_smul, map_add, ha, hb]
        | hpiece i a ha =>
          refine (congrArg (e U) (smul_totOf rfl ha x)).trans ((he U (d + i) _).trans ?_)
          refine (GradedSystem.toModules_map _ le_rfl x).trans ?_
          rw [F.res_self]
          exact congrArg (a • ·) (he U d x).symm
    have hres {U V : P} (h : U ≤ V) (y : Tot F.toModules U) :
        e V (totRes F.toModules h y) = F.res h (e U y) := by
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero (totRes _ h), map_zero, map_zero, map_zero]
      | add y z hy hz => simp only [map_add, hy, hz]
      | of d x =>
        refine (congrArg (e V) (totRes_totOf h x)).trans ((he V d _).trans ?_)
        refine (GradedSystem.toModules_map _ h x).trans ?_
        rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), one_smul]
        exact congrArg (F.res h) (he U d x).symm
    have hinv {U : P} (x : F.sec U) : e U ((e U).symm x) = x := (e U).apply_symm_apply x
    let f : (toGradedSystem X).obj F.toModules ⟶ F :=
      ⟨fun U => { e U with map_smul' := hsmul U }, by
        rintro U d _ ⟨x, rfl⟩
        exact (he U d x).symm ▸ x.2, hres⟩
    let g : F ⟶ (toGradedSystem X).obj F.toModules :=
      ⟨fun U =>
        { toFun := (e U).symm
          map_add' := map_add _
          map_smul' := fun a x => (e U).injective ((hinv _).trans
            ((congrArg (a • ·) (hinv x)).symm.trans (hsmul U a _).symm)) },
        fun {U d x} hx => ⟨⟨x, hx⟩, (e U).injective ((he U d ⟨x, hx⟩).trans (hinv x).symm)⟩,
        fun {U V} h x => (e V).injective ((hinv _).trans
          ((congrArg (F.res h) (hinv x)).symm.trans (hres h _).symm))⟩
    exact ⟨F.toModules, ⟨⟨f, g, GradedSystem.Hom.ext (funext fun U => LinearMap.ext fun y =>
      (e U).symm_apply_apply y), GradedSystem.Hom.ext (funext fun U => LinearMap.ext fun y =>
        (e U).apply_symm_apply y)⟩⟩⟩

/-- **The modules on a diagram of graded rings are the compatible families of graded modules.** -/
instance isEquivalence_toGradedSystem : (toGradedSystem X).IsEquivalence where

end AlgebraicGeometry.GradedRingDiagram

end
