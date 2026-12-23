import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationOperators
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Cone

/-!
# The push-forward from the zeros of an equation

A factorization on the zeros of an equation extends to an operator on the larger space whose square
is the potential up to a multiple of the equation.  With a second copy of its space, the generator
of the Koszul complex of the equation, the error is corrected.

## Main definitions

* `FurtherTheory.Equation.koszul`: the push-forward of a factorization.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}

section Value

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'}

/-- A linear map, applied to the values of cochains. -/
def valueC (L : W →ₗ[ℂ] W') : S.cochains W →ₗ[ℂ] S.cochains W' where
  toFun m := ⟨fun T z => L (m.1 T z), fun T => linearMap_comp_mem_regularMaps L (m.2 T)⟩
  map_add' m m' := Subtype.ext (funext fun T => funext fun z => map_add L (m.1 T z) (m'.1 T z))
  map_smul' c m := Subtype.ext (funext fun T => funext fun z => map_smul L c (m.1 T z))

@[simp] theorem coe_valueC (L : W →ₗ[ℂ] W') (m : S.cochains W) (T : Finset (Root n ℓ))
    (z : S.Point) : (valueC L m).1 T z = L (m.1 T z) :=
  rfl

theorem valueC_mulC (L : W →ₗ[ℂ] W') (g : S.ring) (m : S.cochains W) :
    valueC L (mulC g m) = mulC g (valueC L m) :=
  Subtype.ext (funext fun _ => funext fun _ => map_smul L _ _)

theorem isFormMap_valueC {L : W →ₗ[ℂ] W'} (hρ : ∀ h w, L (ρ h w) = ρ' h (L w))
    (hσ : ∀ w, L (σ w) = σ' (L w)) : IsFormMap ⊤ 0 ρ σ ρ' σ' (valueC (S := S) L) where
  map_ext a m := Subtype.ext (funext fun T => funext fun z => by
    rw [coe_valueC, coe_extC, ext_coeff, zpow_zero, one_smul, coe_extC, ext_coeff]
    split_ifs <;> simp)
  map_mul g m := Subtype.ext (funext fun T => funext fun z => by simp)
  map_sign m := Subtype.ext (funext fun T => funext fun z => by simp [Forms.totalSign, hσ])
  map_weight s _ m := Subtype.ext (funext fun T => funext fun z => by simp [hρ])

theorem ceC_valueC (h : IsRationalRep R₀ ρ) (h' : IsRationalRep R₀ ρ') {L : W →ₗ[ℂ] W'}
    (hρ : ∀ (a : Root n ℓ) t w,
      L (ρ (rootSubgroup (G := G) a t) w) = ρ' (rootSubgroup (G := G) a t) (L w))
    (m : S.cochains W) : ceC h' (valueC L m) = valueC L (ceC h m) :=
  Subtype.ext (ceOn_pointwise h h' (L := fun _ => L) (fun w => const_mem_regularMaps (L w))
    (fun a t _ => hρ a t) Finset.univ m.2)

/-- A function that the root subgroups fix has no differential. -/
theorem gradC_eq_zero {g : S.ring}
    (hg : ∀ (a : Root n ℓ) t z, g.1 (rootSubgroup (G := G) a t • z) = g.1 z) :
    (gradC g : Module.End ℂ (S.cochains W)) = 0 := by
  have h : ∀ a, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a g.1 = 0 := fun a => by
    rw [BorelSpace.lie, show (fun t => S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
      (rootSubgroup a t) g.1) = fun _ => g.1 from funext fun t => funext fun z => by
        rw [mapRep_apply, rootSubgroup_inv, hg]
        rfl]
    exact curveDeriv_const _
  refine Finset.sum_eq_zero fun a _ => LinearMap.ext fun m => ?_
  refine Subtype.ext ?_
  rw [Module.End.mul_apply, coe_extC]
  have h0 : (mulC (⟨S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a g.1, regularMaps_complex.1
      (lie_mem_regularMaps isRationalRep_trivial a (regularMaps_complex.2 g.2))⟩ : S.ring) m).1 =
      0 := funext fun T => funext fun z =>
    (congrArg (· • m.1 T z) (congrFun (h a) z)).trans (zero_smul ℂ _)
  rw [h0]
  exact funext fun T => funext fun z => by
    rw [ext_coeff]
    simp

end Value

namespace Equation

variable (E : Equation Z S)

theorem gradC_fn {W : Type*} [AddCommGroup W] [Module ℂ W] :
    (gradC E.fn : Module.End ℂ (S.cochains W)) = 0 :=
  gradC_eq_zero fun a t z => by
    refine (E.eqn_smul _ z).trans ?_
    rw [character_rootSubgroup E.character_mem, Units.val_one, one_mul]
    rfl

variable {F : S.Point → ℂ} (M : MixedFactorization Z fun z => F (E.toFun z))

/-- The differential and the corrections of a factorization on the zeros, extended to the larger
space. -/
def liftDiff : S.Field M.carrier M.carrier :=
  E.liftField M.diff (isHomogeneousFor_top M.homogeneous).regular

theorem isHomogeneousFor_liftDiff : IsHomogeneousFor S ⊤ M.rep M.sign M.rep M.sign 1
    (E.liftDiff M) :=
  isHomogeneousFor_liftField (isHomogeneousFor_top M.homogeneous)

/-- The extended differential and corrections of a factorization on the zeros, as a total
operator. -/
def liftTotal : Module.End ℂ (S.cochains M.carrier) :=
  totalC M.rational M.sign (E.isHomogeneousFor_liftDiff M).regular

theorem res_liftTotal (m : S.cochains M.carrier) :
    E.res (E.liftTotal M m) = cochainTotal M (E.res m) := by
  rw [liftTotal, totalC_apply, map_add, E.res_ceC]
  exact congrArg (_ + ·) (E.res_actC (E.isHomogeneousFor_liftDiff M).regular (isHomogeneousFor_top
    M.homogeneous).regular (fun T z => (E.liftField_toFun M.diff _ T z).symm) m)

theorem liftTotal_mulC {g : S.ring} (hg : (gradC g : Module.End ℂ (S.cochains M.carrier)) = 0)
    (m : S.cochains M.carrier) : E.liftTotal M (mulC g m) = mulC g (E.liftTotal M m) := by
  rw [liftTotal, totalC_mulC M.rational M.sign_sign _ (E.isHomogeneousFor_liftDiff M).parity, hg,
    LinearMap.zero_apply, zero_add]

theorem liftTotal_signC (m : S.cochains M.carrier) :
    E.liftTotal M (signC M.sign m) = -signC M.sign (E.liftTotal M m) :=
  totalC_signC (isParityRep_rep M) _ (E.isHomogeneousFor_liftDiff M).parity m

theorem isFormMap_liftTotal_sub :
    IsFormMap ⊤ 1 M.rep M.sign M.rep M.sign (E.liftTotal M - ceC M.rational) := by
  have e : E.liftTotal M - ceC M.rational =
      actC M.sign M.sign _ (E.isHomogeneousFor_liftDiff M).regular :=
    LinearMap.ext fun m => add_sub_cancel_left (ceC M.rational m) _
  rw [e]
  exact isFormMap_actC (isParityRep_rep M) (isParityRep_rep M) (E.isHomogeneousFor_liftDiff M)

theorem isFormMap_liftTotal_comp :
    IsFormMap ⊤ 2 M.rep M.sign M.rep M.sign (E.liftTotal M ∘ₗ E.liftTotal M) := by
  have h := isParityRep_rep M
  have hA := E.isFormMap_liftTotal_sub M
  have e : E.liftTotal M ∘ₗ E.liftTotal M =
      (ceC M.rational ∘ₗ (E.liftTotal M - ceC M.rational) -
        (-1 : ℂ) ^ (1 : ℤ) • (E.liftTotal M - ceC M.rational) ∘ₗ ceC M.rational) +
      (E.liftTotal M - ceC M.rational) ∘ₗ (E.liftTotal M - ceC M.rational) := by
    have h0 : ceC M.rational ∘ₗ ceC M.rational = (0 : Module.End ℂ (S.cochains M.carrier)) :=
      LinearMap.ext fun m => Subtype.ext (ceOn_ceOn M.rational m.2)
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, h0, zpow_one]
    module
  rw [e]
  exact (hA.commutator_ceC h h).add (hA.comp hA)

/-- Multiplication by a function of weight `μ²`. -/
theorem isFormMap_mulC {g : S.ring} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    (hg : ∀ (h : EquivGroup G n ℓ) z, g.1 (h • z) = (h.2.2.2 : ℂ) ^ 2 * g.1 z) :
    IsFormMap ⊤ 2 ρ σ ρ σ (mulC g) where
  map_ext a m := by
    rw [mulC_extC, Even.neg_one_zpow (by decide), one_smul]
  map_mul g' m := Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _)
  map_sign m := by
    rw [mulC_signC, Even.neg_one_zpow (by decide), one_smul]
  map_weight s _ m := Subtype.ext (funext fun T => funext fun z => by
    have h := hg (strongIncl G n ℓ s) ((strongIncl G n ℓ s)⁻¹ • z)
    rw [smul_inv_smul] at h
    rw [coe_mulC, coe_weightC, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, coe_weightC,
      coe_mulC, h, _root_.map_smul]
    show _ = ((s.2.2.2 : ℂ) ^ (2 : ℕ)) • _
    rw [show ((strongIncl G n ℓ s).2.2.2 : ℂ) = (s.2.2.2 : ℂ) from rfl]
    module)

/-- The error of the extended operator, divided by the equation. -/
theorem exists_curvature (hF : F ∈ S.ring) :
    ∃ H : Module.End ℂ (S.cochains M.carrier), ∀ m,
      mulC E.fn (H m) = E.liftTotal M (E.liftTotal M m) - mulC ⟨F, hF⟩ m := by
  refine E.exists_div (E.liftTotal M ∘ₗ E.liftTotal M - mulC ⟨F, hF⟩) fun m => ?_
  rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, E.res_liftTotal, E.res_liftTotal]
  refine sub_eq_zero.2 (Subtype.ext ((cochainTotal_cochainTotal M _).trans
    (funext fun T => funext fun z => ?_)))
  rw [coe_res, coe_res, coe_mulC]

theorem isParityRep_line {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} (h : IsParityRep R₀ ρ σ) :
    IsParityRep R₀ (twistRep E.line ρ) (-σ) where
  rational := isRationalRep_twistRep h.rational
  sign_sign w := by simp [h.sign_sign]
  sign_rep g w := by simp [twistRep_apply, h.sign_rep]

theorem isParityRep_pair {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} (h : IsParityRep R₀ ρ σ) :
    IsParityRep R₀ (ρ.prod (twistRep E.line ρ)) (σ.prodMap (-σ)) where
  rational w := mk_mem_regularMaps (h.rational w.1) ((E.isParityRep_line h).rational w.2)
  sign_sign w := Prod.ext (h.sign_sign w.1) ((E.isParityRep_line h).sign_sign w.2)
  sign_rep g w := Prod.ext (h.sign_rep g w.1) ((E.isParityRep_line h).sign_rep g w.2)

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)

/-- The error of the extended operator, divided by the equation. -/
def curvature : Module.End ℂ (S.cochains M.carrier) :=
  (E.exists_curvature M hF).choose

theorem mulC_curvature (m : S.cochains M.carrier) : mulC E.fn (E.curvature M hF m) =
    E.liftTotal M (E.liftTotal M m) - mulC ⟨F, hF⟩ m :=
  (E.exists_curvature M hF).choose_spec m

theorem curvature_signC (m : S.cochains M.carrier) :
    E.curvature M hF (signC M.sign m) = signC M.sign (E.curvature M hF m) :=
  E.mulC_fn_injective (by
    rw [mulC_curvature, E.liftTotal_signC, map_neg, E.liftTotal_signC, neg_neg, mulC_signC ⟨F, hF⟩,
      mulC_signC E.fn, mulC_curvature, map_sub])

theorem curvature_mulC_fn (m : S.cochains M.carrier) :
    E.curvature M hF (mulC E.fn m) = mulC E.fn (E.curvature M hF m) :=
  E.mulC_fn_injective (by
    rw [mulC_curvature, mulC_curvature, E.liftTotal_mulC M E.gradC_fn,
      E.liftTotal_mulC M E.gradC_fn, map_sub]
    exact congrArg _ (Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _)))

include hF' in
theorem gradC_potential {W : Type*} [AddCommGroup W] [Module ℂ W] :
    (gradC ⟨F, hF⟩ : Module.End ℂ (S.cochains W)) = 0 :=
  gradC_eq_zero fun a t z => (hF' _ z).trans (by simp [rootSubgroup])

include hF' in
theorem curvature_liftTotal (m : S.cochains M.carrier) :
    E.curvature M hF (E.liftTotal M m) = E.liftTotal M (E.curvature M hF m) :=
  E.mulC_fn_injective (by
    rw [mulC_curvature, ← E.liftTotal_mulC M E.gradC_fn, mulC_curvature, map_sub,
      E.liftTotal_mulC M (gradC_potential hF hF')])

/-- The total operator of the push-forward: the extended operator on both copies, the equation from
the second copy to the first, and the error from the first to the second. -/
def koszulTotal : Module.End ℂ (S.cochains (M.carrier × M.carrier)) :=
  valueC (LinearMap.inl ℂ _ _) ∘ₗ (E.liftTotal M ∘ₗ valueC (LinearMap.fst ℂ _ _) +
      mulC E.fn ∘ₗ signC M.sign ∘ₗ valueC (LinearMap.snd ℂ _ _)) +
    valueC (LinearMap.inr ℂ _ _) ∘ₗ (E.liftTotal M ∘ₗ valueC (LinearMap.snd ℂ _ _) -
      signC M.sign ∘ₗ E.curvature M hF ∘ₗ valueC (LinearMap.fst ℂ _ _))

theorem fst_koszulTotal (m : S.cochains (M.carrier × M.carrier)) :
    valueC (LinearMap.fst ℂ _ _) (E.koszulTotal M hF m) =
      E.liftTotal M (valueC (LinearMap.fst ℂ _ _) m) +
        mulC E.fn (signC M.sign (valueC (LinearMap.snd ℂ _ _) m)) :=
  Subtype.ext (funext fun T => funext fun z => by simp [koszulTotal])

theorem snd_koszulTotal (m : S.cochains (M.carrier × M.carrier)) :
    valueC (LinearMap.snd ℂ _ _) (E.koszulTotal M hF m) =
      E.liftTotal M (valueC (LinearMap.snd ℂ _ _) m) -
        signC M.sign (E.curvature M hF (valueC (LinearMap.fst ℂ _ _) m)) :=
  Subtype.ext (funext fun T => funext fun z => by simp [koszulTotal])

theorem pair_ext {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {m m' : S.cochains (W × W')}
    (h₁ : valueC (LinearMap.fst ℂ _ _) m = valueC (LinearMap.fst ℂ _ _) m')
    (h₂ : valueC (LinearMap.snd ℂ _ _) m = valueC (LinearMap.snd ℂ _ _) m') : m = m' :=
  Subtype.ext (funext fun T => funext fun z => Prod.ext
    (congrFun (congrFun (congrArg Subtype.val h₁) T) z)
    (congrFun (congrFun (congrArg Subtype.val h₂) T) z))

include hF' in
theorem koszulTotal_koszulTotal (m : S.cochains (M.carrier × M.carrier)) :
    E.koszulTotal M hF (E.koszulTotal M hF m) = mulC ⟨F, hF⟩ m := by
  refine pair_ext ?_ ?_
  · rw [fst_koszulTotal, fst_koszulTotal, snd_koszulTotal, map_add, map_sub, map_sub,
      signC_signC M.sign_sign, mulC_curvature, E.liftTotal_mulC M E.gradC_fn, E.liftTotal_signC]
    rw [valueC_mulC]
    simp only [map_neg]
    abel
  · rw [snd_koszulTotal, snd_koszulTotal, fst_koszulTotal, map_add, map_sub, map_add,
      E.liftTotal_signC, E.curvature_liftTotal M hF hF', valueC_mulC, E.curvature_mulC_fn,
      E.curvature_signC, ← mulC_signC, signC_signC M.sign_sign, mulC_curvature]
    abel

/-- A form map stays one when both sides are tensored with the line of the equation. -/
theorem isFormMap_line {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
    {A : S.cochains W →ₗ[ℂ] S.cochains W'} (hA : IsFormMap ⊤ p ρ σ ρ' σ' A) :
    IsFormMap ⊤ p (twistRep E.line ρ) (-σ) (twistRep E.line ρ') (-σ') A where
  toIsFormLinear := hA.toIsFormLinear
  map_sign m := by rw [signC_neg, signC_neg, map_neg, hA.map_sign, smul_neg]
  map_weight s hs m := by
    rw [weightC_line, weightC_line, _root_.map_smul, hA.map_weight s hs, smul_comm]

/-- The equation as a map of degree one from its line. -/
theorem isFormMap_fn_signC {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} (h : IsParityRep R₀ ρ σ) :
    IsFormMap ⊤ 1 (twistRep E.line ρ) (-σ) ρ σ (mulC E.fn ∘ₗ signC σ) where
  map_ext a m := by
    simp only [LinearMap.comp_apply, signC_extC, map_neg, mulC_extC, zpow_one]
    module
  map_mul g m := by
    rw [LinearMap.comp_apply, ← mulC_signC]
    exact Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _)
  map_sign m := by
    simp only [LinearMap.comp_apply, signC_neg, map_neg, signC_signC h.sign_sign, mulC_signC,
      zpow_one]
    module
  map_weight s _ m := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightC_line, weightC_mulC_fn,
      _root_.map_smul, _root_.map_smul, signC_weightC h.sign_rep, smul_smul, zpow_one, mul_comm]

theorem fst_koszulTotal_sub (m : S.cochains (M.carrier × M.carrier)) :
    valueC (LinearMap.fst ℂ _ _) ((E.koszulTotal M hF - ceC (E.isParityRep_pair
        (isParityRep_rep M)).rational : Module.End ℂ (S.cochains (M.carrier × M.carrier))) m) =
      (E.liftTotal M - ceC M.rational : Module.End ℂ (S.cochains M.carrier))
          (valueC (LinearMap.fst ℂ _ _) m) +
        mulC E.fn (signC M.sign (valueC (LinearMap.snd ℂ _ _) m)) := by
  rw [LinearMap.sub_apply, map_sub, fst_koszulTotal, ← ceC_valueC _ M.rational fun _ _ _ => rfl,
    LinearMap.sub_apply]
  abel

theorem snd_koszulTotal_sub (m : S.cochains (M.carrier × M.carrier)) :
    valueC (LinearMap.snd ℂ _ _) ((E.koszulTotal M hF - ceC (E.isParityRep_pair
        (isParityRep_rep M)).rational : Module.End ℂ (S.cochains (M.carrier × M.carrier))) m) =
      (E.liftTotal M - ceC M.rational : Module.End ℂ (S.cochains M.carrier))
          (valueC (LinearMap.snd ℂ _ _) m) -
        signC M.sign (E.curvature M hF (valueC (LinearMap.fst ℂ _ _) m)) := by
  have hc : valueC (LinearMap.snd ℂ _ _)
      (ceC (E.isParityRep_pair (isParityRep_rep M)).rational m) =
        ceC M.rational (valueC (LinearMap.snd ℂ _ _) m) :=
    (ceC_valueC _ (E.isParityRep_line (isParityRep_rep M)).rational (fun _ _ _ => rfl) m).symm.trans
      (Subtype.ext (ce_twistRep S _))
  rw [LinearMap.sub_apply, map_sub, snd_koszulTotal, hc, LinearMap.sub_apply]
  abel

include hF' in
theorem isFormMap_koszulTotal_sub :
    IsFormMap ⊤ 1 (M.rep.prod (twistRep E.line M.rep)) (M.sign.prodMap (-M.sign))
      (M.rep.prod (twistRep E.line M.rep)) (M.sign.prodMap (-M.sign))
      (E.koszulTotal M hF - ceC (E.isParityRep_pair (isParityRep_rep M)).rational) := by
  have h := isParityRep_rep M
  have h₁ : IsFormMap ⊤ 0 (M.rep.prod (twistRep E.line M.rep)) (M.sign.prodMap (-M.sign)) M.rep
      M.sign (valueC (S := S) (LinearMap.fst ℂ M.carrier M.carrier)) :=
    isFormMap_valueC (fun _ _ => rfl) fun _ => rfl
  have h₂ : IsFormMap ⊤ 0 (M.rep.prod (twistRep E.line M.rep)) (M.sign.prodMap (-M.sign))
      (twistRep E.line M.rep) (-M.sign)
      (valueC (S := S) (LinearMap.snd ℂ M.carrier M.carrier)) :=
    isFormMap_valueC (fun _ _ => rfl) fun _ => rfl
  have i₁ : IsFormMap ⊤ 0 M.rep M.sign (M.rep.prod (twistRep E.line M.rep))
      (M.sign.prodMap (-M.sign)) (valueC (S := S) (LinearMap.inl ℂ M.carrier M.carrier)) :=
    isFormMap_valueC (fun _ _ => Prod.ext rfl (by simp)) fun _ => Prod.ext rfl (by simp)
  have i₂ : IsFormMap ⊤ 0 (twistRep E.line M.rep) (-M.sign) (M.rep.prod (twistRep E.line M.rep))
      (M.sign.prodMap (-M.sign)) (valueC (S := S) (LinearMap.inr ℂ M.carrier M.carrier)) :=
    isFormMap_valueC (fun _ _ => Prod.ext (by simp) rfl) fun _ => Prod.ext (by simp) rfl
  have hl := E.isFormMap_liftTotal_sub M
  have hH : IsFormMap ⊤ 2 M.rep M.sign M.rep M.sign (mulC E.fn ∘ₗ E.curvature M hF) := by
    have e : mulC E.fn ∘ₗ E.curvature M hF =
        E.liftTotal M ∘ₗ E.liftTotal M + (-1 : ℂ) • mulC ⟨F, hF⟩ :=
      LinearMap.ext fun m => by
        rw [LinearMap.comp_apply, mulC_curvature]
        simp [sub_eq_add_neg]
    rw [e]
    exact (E.isFormMap_liftTotal_comp M).add ((isFormMap_mulC hF').smul _)
  have e : E.koszulTotal M hF - ceC (E.isParityRep_pair h).rational =
      (valueC (LinearMap.inl ℂ _ _) ∘ₗ (E.liftTotal M - ceC M.rational) ∘ₗ
          valueC (LinearMap.fst ℂ _ _) +
        valueC (LinearMap.inl ℂ _ _) ∘ₗ (mulC E.fn ∘ₗ signC M.sign) ∘ₗ
          valueC (LinearMap.snd ℂ _ _)) +
      (valueC (LinearMap.inr ℂ _ _) ∘ₗ (E.liftTotal M - ceC M.rational) ∘ₗ
          valueC (LinearMap.snd ℂ _ _) +
        (-1 : ℂ) • valueC (LinearMap.inr ℂ _ _) ∘ₗ (signC M.sign ∘ₗ E.curvature M hF) ∘ₗ
          valueC (LinearMap.fst ℂ _ _)) := by
    refine LinearMap.ext fun m => pair_ext ?_ ?_
    · rw [fst_koszulTotal_sub]
      exact Subtype.ext (funext fun T => funext fun z => by simp)
    · rw [snd_koszulTotal_sub]
      exact Subtype.ext (funext fun T => funext fun z => by simp [sub_eq_add_neg])
  rw [e]
  exact ((i₁.comp (hl.comp h₁)).add (i₁.comp ((E.isFormMap_fn_signC h).comp h₂))).add
    ((i₂.comp ((E.isFormMap_line hl).comp h₂)).add
      ((i₂.comp ((isFormMap_signC_comp hH h).comp h₁)).smul _))

theorem valueC_constC {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (L : W →ₗ[ℂ] W') (w : W) : valueC L (constC w : S.cochains W) = constC (L w) :=
  Subtype.ext (funext fun T => funext fun z => by
    by_cases h : T = ∅ <;> simp [Forms.single, h])

theorem liftTotal_sub_constC (w : M.carrier) :
    ((E.liftTotal M - ceC M.rational : Module.End ℂ (S.cochains M.carrier)) (constC w)).1 =
      fun T z => E.liftDiff M T z w := by
  refine (congrArg Subtype.val (add_sub_cancel_left (ceC M.rational (constC w)) _)).trans ?_
  exact coe_actC_constC _ _ w

theorem koszulTotal_filtered :
    ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ (M.carrier × M.carrier)), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
      (∀ k h, ∀ w ∈ Φ k, M.rep.prod (twistRep E.line M.rep) h w ∈ Φ k) ∧
      (∀ k, ∀ w ∈ Φ k, M.sign.prodMap (-M.sign) w ∈ Φ k) ∧
      ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, operatorField (E.koszulTotal M hF -
        ceC (E.isParityRep_pair (isParityRep_rep M)).rational) T z w ∈ Φ (k + 1) := by
  obtain ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := M.filtered
  have hN' : ∀ k, N ≤ k → ∀ w ∈ Φ k, w = 0 := fun k hk w hw =>
    (Submodule.mem_bot ℂ).1 (hN ▸ ha hk hw)
  refine ⟨N + N, fun k => (Φ k).prod (Φ (k - N)), ?_, ?_, fun i j hij => ?_, fun k h w hw => ?_,
    fun k w hw => ?_, fun T hT z k w hw => ?_⟩
  · simp [h0]
  · refine eq_bot_iff.2 fun w hw => Prod.ext (hN' _ (Nat.le_add_right N N) _ hw.1) (hN' _ ?_ _ hw.2)
    rw [Nat.add_sub_cancel_left]
  · exact Submodule.prod_mono (ha hij) (ha (Nat.sub_le_sub_right hij N))
  · exact ⟨hr k h _ hw.1, Submodule.smul_mem _ _ (hr _ h _ hw.2)⟩
  · exact ⟨hs k _ hw.1, Submodule.neg_mem _ (hs _ _ hw.2)⟩
  · have e₁ := congrFun₂ (congrArg Subtype.val (E.fst_koszulTotal_sub M hF (constC w))) T z
    have e₂ := congrFun₂ (congrArg Subtype.val (E.snd_koszulTotal_sub M hF (constC w))) T z
    rw [valueC_constC, valueC_constC, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
      liftTotal_sub_constC, coe_mulC, coe_signC, Forms.totalSign, coe_constC,
      Forms.single_apply_ne hT, Pi.zero_apply, map_zero, smul_zero, smul_zero, add_zero] at e₁
    rw [valueC_constC, valueC_constC, AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply,
      liftTotal_sub_constC] at e₂
    have hl : ∀ k, ∀ w ∈ Φ k, E.liftDiff M T z w ∈ Φ (k + 1) := fun k w hw =>
      E.liftMap_mem_of_forall ((isHomogeneousFor_top M.homogeneous).regular T w)
        (fun z => hd T hT z k w hw) z
    refine ⟨?_, ?_⟩
    · exact (congrArg (· ∈ Φ (k + 1)) e₁).mpr (hl k _ hw.1)
    · refine (congrArg (· ∈ Φ (k + 1 - N)) e₂).mpr ?_
      rcases lt_or_ge k N with hk | hk
      · rw [Nat.sub_eq_zero_of_le hk, h0]
        exact Submodule.mem_top
      · rw [Nat.sub_add_comm hk, LinearMap.fst_apply, hN' k hk _ hw.1, map_zero, map_zero, map_zero]
        exact sub_mem (hl _ _ hw.2) (Submodule.zero_mem _)

/-- The push-forward of a factorization from the zeros of an equation. -/
def koszul : MixedFactorization S F :=
  ofTotal (E.isParityRep_pair (isParityRep_rep M)) (E.koszulTotal M hF)
    (E.isFormMap_koszulTotal_sub M hF hF')
    (fun m => congrArg Subtype.val (E.koszulTotal_koszulTotal M hF hF' m))
    (E.koszulTotal_filtered M hF)

theorem cochainTotal_koszul (m : S.cochains (M.carrier × M.carrier)) :
    cochainTotal (E.koszul M hF hF') m = E.koszulTotal M hF m :=
  cochainTotal_ofTotal (E.isParityRep_pair (isParityRep_rep M)) (E.koszulTotal M hF)
    (E.isFormMap_koszulTotal_sub M hF hF')
    (fun m => congrArg Subtype.val (E.koszulTotal_koszulTotal M hF hF' m))
    (E.koszulTotal_filtered M hF) m

/-- The projection of the push-forward to the factorization. -/
def koszulFst : (E.koszul M hF hF').carrier →ₗ[ℂ] M.carrier :=
  LinearMap.fst ℂ M.carrier M.carrier

/-- The projection of the push-forward to the line of the equation. -/
def koszulSnd : (E.koszul M hF hF').carrier →ₗ[ℂ] M.carrier :=
  LinearMap.snd ℂ M.carrier M.carrier

/-- The inclusion of the factorization in its push-forward. -/
def koszulInl : M.carrier →ₗ[ℂ] (E.koszul M hF hF').carrier :=
  LinearMap.inl ℂ M.carrier M.carrier

/-- The inclusion of the line of the equation in the push-forward. -/
def koszulInr : M.carrier →ₗ[ℂ] (E.koszul M hF hF').carrier :=
  LinearMap.inr ℂ M.carrier M.carrier

end Equation

end FurtherTheory
