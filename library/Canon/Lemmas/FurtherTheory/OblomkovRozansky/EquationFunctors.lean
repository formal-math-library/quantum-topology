import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationAdjunction
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The adjoints of the restriction to the zeros of an equation

On the homotopy categories the restriction to the zeros of an equation has the push-forward as its
right adjoint.  The push-forward has a right adjoint too: the restriction, twisted by the character
of the equation, in odd degree.

## Main results

* `FurtherTheory.Equation.exists_adjoints`: both adjunctions.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

/-- Two functors have a common adjoint, a right adjoint of the first and a left adjoint of the
second, once there are universal maps from the first and to the second that correspond to each
other. -/
theorem exists_adjoints_of_bijective {C D : Type*} [Category* C] [Category* D] {L T : C ⥤ D}
    (P : D → C) (c : ∀ Y, L.obj (P Y) ⟶ Y) (u : ∀ Y, Y ⟶ T.obj (P Y))
    (hc : ∀ X Y, Function.Bijective fun f : X ⟶ P Y => L.map f ≫ c Y)
    (hu : ∀ Y X, Function.Bijective fun f : P Y ⟶ X => u Y ≫ T.map f)
    (h : ∀ {Y Y' : D} (g : Y ⟶ Y'), ∃ f : P Y ⟶ P Y',
      L.map f ≫ c Y' = c Y ≫ g ∧ u Y ≫ T.map f = g ≫ u Y') :
    ∃ J : D ⥤ C, Nonempty (L ⊣ J) ∧ Nonempty (J ⊣ T) := by
  choose m hm hm' using fun Y Y' => h (Y := Y) (Y' := Y')
  let J : D ⥤ C :=
    { obj := P
      map := fun {Y Y'} g => m Y Y' g
      map_id := fun Y => (hc _ _).1 (by simp [hm])
      map_comp := fun {Y Y' Y''} g g' => (hc _ _).1 (by
        simp only [hm, Functor.map_comp, Category.assoc, reassoc_of% hm Y Y' g]) }
  refine ⟨J, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => (Equiv.ofBijective _ (hc X Y)).symm
      homEquiv_naturality_left_symm := fun f g => by simp [J]
      homEquiv_naturality_right := fun {X Y Y'} f g => ?_ }⟩, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X => Equiv.ofBijective _ (hu Y X)
      homEquiv_naturality_left_symm := fun {Y Y' X} f g => ?_
      homEquiv_naturality_right := fun f g => by simp }⟩⟩
  · rw [Equiv.symm_apply_eq]
    have := (Equiv.ofBijective _ (hc X Y)).apply_symm_apply f
    simp only [Equiv.ofBijective_apply] at this ⊢
    rw [Functor.map_comp, Category.assoc, hm, reassoc_of% this]
  · rw [Equiv.symm_apply_eq]
    have := (Equiv.ofBijective _ (hu Y' X)).apply_symm_apply g
    simp only [Equiv.ofBijective_apply] at this ⊢
    rw [Functor.map_comp, reassoc_of% hm', this]

namespace Equation

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
  (E : Equation Z S) {F : S.Point → ℂ}

/-! ### Restriction of factorizations -/

theorem comap_incl {W : Type*} [AddCommGroup W] (m : Finset (Root n ℓ) → S.Point → W) :
    E.incl.comap m = fun T z => m T (E.toFun z) := by
  funext T
  have h : T.map (Root.mapCopy E.incl.copies) = T := Finset.map_refl
  conv_lhs => rw [← h]
  exact Forms.comap_apply_map _ _ _

theorem res_valueC {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (L : W →ₗ[ℂ] W') (m : S.cochains W) : E.res (valueC L m) = valueC L (E.res m) :=
  Subtype.ext (funext fun T => funext fun z => by simp)

theorem res_surjective {W : Type*} [AddCommGroup W] [Module ℂ W] :
    Function.Surjective (E.res (W := W)) := fun m =>
  ⟨⟨fun T => E.liftMap (m.2 T), fun T => E.liftMap_mem (m.2 T)⟩,
    Subtype.ext (funext fun T => funext fun z =>
      (E.coe_res _ T z).trans (E.liftMap_toFun (m.2 T) z))⟩

section Restriction

variable (N : MixedFactorization S F) {N' : MixedFactorization S F}

/-- The restriction of cochains, with values in the restricted factorization. -/
def resObj : S.cochains N.carrier →ₗ[ℂ] Z.cochains (E.incl.pullbackObj N).carrier :=
  E.res

theorem resObj_surjective : Function.Surjective (E.resObj N) :=
  E.res_surjective

theorem resObj_cochainTotal (m : S.cochains N.carrier) :
    cochainTotal (E.incl.pullbackObj N) (E.resObj N m) = E.resObj N (cochainTotal N m) := by
  have h := E.res_actC (isHomogeneousFor_top N.homogeneous).regular
    (isHomogeneousFor_top (E.incl.pullbackObj N).homogeneous).regular
    (fun T z => congrFun (congrFun (E.comap_incl N.diff) T) z) (σ := N.sign) (σ' := N.sign) m
  exact ((map_add E.res (ceC N.rational m) _).trans
    (congrArg₂ (· + ·) (E.res_ceC N.rational m) h)).symm

variable {N}

theorem resObj_cochainMap (f : N ⟶ N') (m : S.cochains N.carrier) :
    cochainMap (E.incl.pullbackMap f) (E.resObj N m) = E.resObj N' (cochainMap f m) :=
  (E.res_actC f.homogeneous.regular (E.incl.pullbackMap f).homogeneous.regular
    (fun T z => congrFun (congrFun (E.comap_incl f.field) T) z) (σ := N.sign) (σ' := N'.sign)
      m).symm

variable (N) in
/-- Operators on a restricted factorization extend. -/
theorem exists_lift_from {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} (h : IsParityRep R₀ ρ σ) {p : ℤ}
    {A : Z.cochains (E.incl.pullbackObj N).carrier →ₗ[ℂ] Z.cochains W}
    (hA : IsFormMap ⊤ p (E.incl.pullbackObj N).rep (E.incl.pullbackObj N).sign ρ σ A) :
    ∃ B : S.cochains N.carrier →ₗ[ℂ] S.cochains W, IsFormMap ⊤ p N.rep N.sign ρ σ B ∧
      ∀ m, E.res (B m) = A (E.resObj N m) :=
  E.exists_lift (isParityRep_rep N) h hA

end Restriction

/-! ### The counit -/

section Counit

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
  (M : MixedFactorization Z fun z => F (E.toFun z))

theorem exists_counit : ∃ ε : E.incl.pullbackObj (E.koszul M hF hF') ⟶ M,
    ∀ m, cochainMap ε (E.resObj _ m) = E.res (valueC (E.koszulFst M hF hF') m) := by
  have h : ∀ m, valueC (E.koszulFst M hF hF') (E.resObj _ m) =
      E.res (valueC (E.koszulFst M hF hF') m) := fun m => (E.res_valueC _ m).symm
  refine ⟨homOfCochainMap (X := E.incl.pullbackObj (E.koszul M hF hF')) (Y := M)
    (valueC (E.koszulFst M hF hF')) (isFormMap_valueC (fun _ _ => rfl) fun _ => rfl) fun m => ?_,
    fun m => (cochainMap_homOfCochainMap _ _ _).trans (h m)⟩
  obtain ⟨m, rfl⟩ := E.resObj_surjective _ m
  refine (congrArg _ (E.resObj_cochainTotal _ m)).trans ((h _).trans ?_)
  rw [koszulFst_total, map_add, res_mulC_fn, add_zero, res_liftTotal]
  exact congrArg _ (h m).symm

/-- The projection of the restricted push-forward to the factorization. -/
def counit : E.incl.pullbackObj (E.koszul M hF hF') ⟶ M :=
  (E.exists_counit hF hF' M).choose

theorem cochainMap_counit (m : S.cochains (E.koszul M hF hF').carrier) :
    cochainMap (E.counit hF hF' M) (E.resObj _ m) = E.res (valueC (E.koszulFst M hF hF') m) :=
  (E.exists_counit hF hF' M).choose_spec m

variable {M} {N : MixedFactorization S F}

/-- A map on the zeros comes from a map to the push-forward. -/
theorem exists_comp_counit (g : E.incl.pullbackObj N ⟶ M) :
    ∃ f : N ⟶ E.koszul M hF hF', E.incl.pullbackMap f ≫ E.counit hF hF' M = g := by
  obtain ⟨A, hA, e⟩ := E.exists_lift_from N (isParityRep_rep M) (isFormMap_cochainMap g)
  obtain ⟨f, hf⟩ := E.exists_toKoszul (hF := hF) (hF' := hF') hA fun m => by
    rw [res_liftTotal, e, e, ← resObj_cochainTotal, cochainMap_cochainTotal]
  refine ⟨f, cochainMap_injective fun m => ?_⟩
  obtain ⟨m, rfl⟩ := E.resObj_surjective N m
  rw [cochainMap_comp, resObj_cochainMap, cochainMap_counit, hf, e]

/-- Maps to the push-forward are homotopic once they are so on the zeros. -/
theorem homotopic_of_comp_counit {f f' : N ⟶ E.koszul M hF hF'}
    (h : EquivariantFactorization.homotopic (E.incl.pullbackMap f ≫ E.counit hF hF' M)
      (E.incl.pullbackMap f' ≫ E.counit hF hF' M)) :
    EquivariantFactorization.homotopic f f' := by
  obtain ⟨k, hk, e⟩ := (homotopic_iff _ _).1 h
  obtain ⟨A, hA, eA⟩ := E.exists_lift_from N (isParityRep_rep M) hk
  refine E.homotopic_of_koszulFst hA fun m => ?_
  have h₁ := e (E.resObj N m)
  rw [cochainMap_comp, cochainMap_comp, resObj_cochainMap, resObj_cochainMap, cochainMap_counit,
    cochainMap_counit, ← map_sub, ← map_sub, resObj_cochainTotal, ← eA, ← eA, ← res_liftTotal,
    ← map_add] at h₁
  exact h₁

end Counit

/-! ### The twisted restriction -/

/-- The restriction to the zeros, tensored with the line dual to that of the equation. -/
def dualPullback : MixedFactorization S F ⥤
    MixedFactorization Z fun z => F (E.toFun z) :=
  E.incl.pullback ⋙ characterTwist E.twist E.twist_mem ⋙ shiftParity 1

section Dual

variable (N : MixedFactorization S F) {N' : MixedFactorization S F}

/-- The restriction of cochains, with values in the twisted restriction. -/
def resDual : S.cochains N.carrier →ₗ[ℂ] Z.cochains (E.dualPullback.obj N).carrier :=
  E.res

theorem resDual_mulC_fn (m : S.cochains N.carrier) : E.resDual N (mulC E.fn m) = 0 :=
  E.res_mulC_fn m

theorem resDual_cochainTotal (m : S.cochains N.carrier) :
    cochainTotal (E.dualPullback.obj N) (E.resDual N m) = E.resDual N (cochainTotal N m) :=
  Subtype.ext ((congrFun (totalOp_pow_smul 1 _) _).trans
    ((EquivariantFactorization.twist_total (X := E.incl.pullbackObj N)
      (twistCharacter E.twist E.twist_mem) _).trans
        (congrArg Subtype.val (E.resObj_cochainTotal N m))))

variable {N}

theorem resDual_cochainMap (f : N ⟶ N') (m : S.cochains N.carrier) :
    cochainMap (E.dualPullback.map f) (E.resDual N m) = E.resDual N' (cochainMap f m) :=
  Subtype.ext ((congrFun (act_pow_smul 1 _) _).trans
    (congrArg Subtype.val (E.resObj_cochainMap f m)))

variable (N) in
theorem line_dual : twistRep E.line (twistRep (twistCharacter E.twist E.twist_mem) N.rep) = N.rep :=
  MonoidHom.ext fun h => LinearMap.ext fun w => by
    rw [twistRep_apply, twistRep_apply, smul_smul]
    show (((E.twist h)⁻¹ : ℂˣ) * (E.twist h : ℂ)) • _ = _
    simp

variable (N) in
/-- Operators to a twisted restriction extend. -/
theorem exists_lift_dual {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} (h : IsParityRep R₀ ρ σ) {p : ℤ}
    {A : Z.cochains W →ₗ[ℂ] Z.cochains (E.dualPullback.obj N).carrier}
    (hA : IsFormMap ⊤ p ρ σ (E.dualPullback.obj N).rep (E.dualPullback.obj N).sign A) :
    ∃ B : S.cochains W →ₗ[ℂ] S.cochains N.carrier,
      IsFormMap ⊤ p (twistRep E.line ρ) (-σ) N.rep N.sign B ∧
        ∀ m, E.resDual N (B m) = A (E.res m) := by
  obtain ⟨B, hB, e⟩ := E.exists_lift h
    (isParityRep_rep ((characterTwist E.twist E.twist_mem ⋙ shiftParity 1).obj N)) hA
  have hB' := E.isFormMap_line hB
  have hσ : -((-1 : ℂ) ^ 1 • N.sign) = N.sign := by rw [pow_one, neg_smul, one_smul, neg_neg]
  refine ⟨B, ?_, e⟩
  rw [← hσ, ← E.line_dual N]
  exact hB'

end Dual

/-! ### The unit -/

section Unit

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
  (M : MixedFactorization Z fun z => F (E.toFun z))

theorem exists_unit : ∃ η : M ⟶ E.dualPullback.obj (E.koszul M hF hF'),
    ∀ m, cochainMap η (E.res m) = E.resDual _ (valueC (E.koszulInr M hF hF') m) := by
  let L : M.carrier →ₗ[ℂ] (E.dualPullback.obj (E.koszul M hF hF')).carrier := E.koszulInr M hF hF'
  have h : ∀ m, valueC L (E.res m) = E.resDual _ (valueC (E.koszulInr M hF hF') m) := fun m =>
    (E.res_valueC _ m).symm
  refine ⟨homOfCochainMap (valueC L) (isFormMap_valueC (fun g w => ?_) fun w => ?_) fun m => ?_,
    fun m => (cochainMap_homOfCochainMap _ _ _).trans (h m)⟩
  · refine Prod.ext (((congrArg ((E.twist g : ℂ) • ·) (map_zero (M.rep g))).trans
      (smul_zero _)).symm) ?_
    show M.rep g w = (E.twist g : ℂ) • (((E.twist g)⁻¹ : ℂˣ) : ℂ) • M.rep g w
    rw [smul_smul, Units.mul_inv, one_smul]
  · refine Prod.ext (((congrArg (((-1 : ℂ) ^ 1) • ·) (map_zero M.sign)).trans
      (smul_zero _)).symm) ?_
    show M.sign w = (-1 : ℂ) ^ 1 • -M.sign w
    rw [pow_one, neg_smul, one_smul, neg_neg]
  · obtain ⟨m, rfl⟩ := E.res_surjective m
    rw [h, resDual_cochainTotal, total_koszulInr, ← res_liftTotal, h, valueC_mulC, map_add,
      resDual_mulC_fn, zero_add]

/-- The inclusion of a factorization in the twisted restriction of its push-forward. -/
def unit : M ⟶ E.dualPullback.obj (E.koszul M hF hF') :=
  (E.exists_unit hF hF' M).choose

theorem cochainMap_unit (m : S.cochains M.carrier) :
    cochainMap (E.unit hF hF' M) (E.res m) = E.resDual _ (valueC (E.koszulInr M hF hF') m) :=
  (E.exists_unit hF hF' M).choose_spec m

variable {M} {N : MixedFactorization S F}

/-- A map to a twisted restriction comes from a map from the push-forward. -/
theorem exists_unit_comp (g : M ⟶ E.dualPullback.obj N) :
    ∃ f : E.koszul M hF hF' ⟶ N, E.unit hF hF' M ≫ E.dualPullback.map f = g := by
  obtain ⟨A, hA, e⟩ := E.exists_lift_dual N (isParityRep_rep M) (isFormMap_cochainMap g)
  obtain ⟨f, hf⟩ := E.exists_fromKoszul (hF := hF) (hF' := hF') hA fun m => by
    show E.resDual N _ = E.resDual N _
    rw [e, ← resDual_cochainTotal, e, ← cochainMap_cochainTotal, res_liftTotal]
  refine ⟨f, cochainMap_injective fun m => ?_⟩
  obtain ⟨m, rfl⟩ := E.res_surjective m
  rw [cochainMap_comp, cochainMap_unit, resDual_cochainMap, hf, e]

/-- Maps from the push-forward are homotopic once they are so after the inclusion. -/
theorem homotopic_of_unit_comp {f f' : E.koszul M hF hF' ⟶ N}
    (h : EquivariantFactorization.homotopic (E.unit hF hF' M ≫ E.dualPullback.map f)
      (E.unit hF hF' M ≫ E.dualPullback.map f')) :
    EquivariantFactorization.homotopic f f' := by
  obtain ⟨k, hk, e⟩ := (homotopic_iff _ _).1 h
  obtain ⟨A, hA, eA⟩ := E.exists_lift_dual N (isParityRep_rep M) hk
  refine E.homotopic_of_koszulInr hA fun m => ?_
  have h₁ := e (E.res m)
  rw [cochainMap_comp, cochainMap_comp, cochainMap_unit, resDual_cochainMap, resDual_cochainMap,
    ← map_sub, ← eA, resDual_cochainTotal, ← res_liftTotal, ← eA, ← map_add] at h₁
  exact h₁

end Unit

/-! ### Both adjunctions -/

section Adjunctions

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)

/-- A map on the zeros pushes forward, compatibly with the projection and the inclusion. -/
theorem exists_koszulMap {M M' : MixedFactorization Z fun z => F (E.toFun z)} (g : M ⟶ M') :
    ∃ f : E.koszul M hF hF' ⟶ E.koszul M' hF hF',
      E.incl.pullbackMap f ≫ E.counit hF hF' M' = E.counit hF hF' M ≫ g ∧
        E.unit hF hF' M ≫ E.dualPullback.map f = g ≫ E.unit hF hF' M' := by
  obtain ⟨A, hA, e⟩ := E.exists_lift (isParityRep_rep M) (isParityRep_rep M')
    (isFormMap_cochainMap g)
  obtain ⟨f, hf⟩ := E.exists_toKoszul (hF := hF) (hF' := hF')
    (hA.comp (E.isFormMap_koszulFst M hF hF')) fun m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, res_liftTotal, e, e, koszulFst_total,
        map_add, res_mulC_fn, add_zero, res_liftTotal, cochainMap_cochainTotal]
  have hr : ∀ m, cochainMap f (valueC (E.koszulInr M hF hF') m) =
      valueC (E.koszulInr M' hF hF') (A m) := fun m => by
    have h₁ : ∀ m, valueC (E.koszulFst M' hF hF')
        (cochainMap f (valueC (E.koszulInr M hF hF') m)) = 0 := fun m => by
      rw [hf, LinearMap.comp_apply, koszulFst_inr, map_zero]
    refine E.koszul_ext ((h₁ m).trans (E.koszulFst_inr _).symm) ?_
    have h₂ := congrArg (valueC (E.koszulFst M' hF hF'))
      (cochainMap_cochainTotal f (valueC (E.koszulInr M hF hF') m))
    rw [total_koszulInr, map_add, map_add, h₁, add_zero, hf, LinearMap.comp_apply, koszulFst_inl,
      koszulFst_total, h₁, map_zero, zero_add, hA.map_mul, hA.map_sign, zpow_zero, one_smul] at h₂
    have h₃ := congrArg (signC M'.sign) (E.mulC_fn_injective h₂)
    rw [signC_signC M'.sign_sign, signC_signC M'.sign_sign] at h₃
    exact h₃.symm.trans (E.koszulSnd_inr _).symm
  refine ⟨f, cochainMap_injective fun m => ?_, cochainMap_injective fun m => ?_⟩
  · obtain ⟨m, rfl⟩ := E.resObj_surjective _ m
    rw [cochainMap_comp, resObj_cochainMap, cochainMap_counit, hf, cochainMap_comp,
      cochainMap_counit, LinearMap.comp_apply, e]
  · obtain ⟨m, rfl⟩ := E.res_surjective m
    rw [cochainMap_comp, cochainMap_unit, resDual_cochainMap, hr, cochainMap_comp, ← e,
      cochainMap_unit]

include hF hF' in
/-- The restriction to the zeros of an equation has a right adjoint.  That has a right adjoint too,
the restriction tensored with a line in odd degree. -/
theorem exists_adjoints : ∃ J : LargeHomotopyCategory Z (fun z => F (E.toFun z)) (split := false) ⥤
    LargeHomotopyCategory S F (split := false), Nonempty (E.incl.pullbackHomotopy ⊣ J) ∧
      Nonempty (J ⊣ E.incl.pullbackHomotopy ⋙ characterTwistHomotopy E.twist E.twist_mem ⋙
        shiftParityHomotopy 1) := by
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  let q' : MixedFactorization Z (fun z => F (E.toFun z)) ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  refine exists_adjoints_of_bijective (fun M => q.obj (E.koszul M.as hF hF'))
    (fun M => q'.map (E.counit hF hF' M.as)) (fun M => q'.map (E.unit hF hF' M.as))
    (fun N M => ⟨fun f f' h => ?_, fun g => ?_⟩) (fun M N => ⟨fun f f' h => ?_, fun g => ?_⟩)
    fun {M M'} g => ?_
  · obtain ⟨f, rfl⟩ := q.map_surjective f
    obtain ⟨f', rfl⟩ := q.map_surjective f'
    exact CategoryTheory.Quotient.sound _ (E.homotopic_of_comp_counit hF hF'
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h))
  · obtain ⟨g, rfl⟩ := q'.map_surjective g
    obtain ⟨f, rfl⟩ := E.exists_comp_counit hF hF' g
    exact ⟨q.map f, rfl⟩
  · obtain ⟨f, rfl⟩ := q.map_surjective f
    obtain ⟨f', rfl⟩ := q.map_surjective f'
    exact CategoryTheory.Quotient.sound _ (E.homotopic_of_unit_comp hF hF'
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h))
  · obtain ⟨g, rfl⟩ := q'.map_surjective g
    obtain ⟨f, rfl⟩ := E.exists_unit_comp hF hF' g
    exact ⟨q.map f, rfl⟩
  · obtain ⟨g, rfl⟩ := q'.map_surjective g
    obtain ⟨f, h, h'⟩ := E.exists_koszulMap hF hF' g
    exact ⟨q.map f, congrArg q'.map h, congrArg q'.map h'⟩

end Adjunctions

end Equation

end FurtherTheory
