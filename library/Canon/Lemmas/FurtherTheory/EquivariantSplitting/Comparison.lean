import Canon.Lemmas.FurtherTheory.EquivariantSplitting.ConstantField
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.StrictForm

/-!
# Maps between a factorization and its strict form

The values at the identity are a map from the strict form to the factorization that commutes with
the total operators.  The orbit maps are a section of it that is linear over the forms, and the
contraction along the vector field of the unipotent radical is a homogeneous field of degree `-1`.

## Main definitions

* `FurtherTheory.EquivariantSplitting.valueField`: the values at the identity.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {σ : W →ₗ[ℂ] W}

section Unipotent

variable (hR : IsAlgebraicGroup R₀)

theorem signC_orbitC (h : IsParityRep R₀ ρ σ) (w : W) :
    signC σ (orbitC (n := n) (ℓ := ℓ) hR h.rational w) = orbitC hR h.rational (σ w) :=
  Subtype.ext (funext fun T => funext fun u => by
    rw [coe_signC, coe_orbitC, coe_orbitC, Forms.totalSign]
    by_cases hT : T = ∅ <;> simp [Forms.single, hT, h.sign_rep])

/-- The orbit maps commute with the group. -/
theorem coindRep_orbitC (hρ : IsRationalRep R₀ ρ) (g : EquivGroup G n ℓ) (w : W) :
    coindRep hR ρ g (orbitC hR hρ w) = orbitC hR hρ (ρ g w) :=
  Subtype.ext (funext fun T => funext fun u => by
    rw [coindRep_apply, pullForm_apply, coe_orbitC, coe_orbitC]
    by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self, Forms.single_apply_self, coe_rightMove, Finset.prod_empty,
        one_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc,
        mul_inv_cancel_left]
    · simp [Forms.single_apply_ne hT])

theorem signC_contrC (φ : Root n ℓ → (unipotentSpace (n := n) (ℓ := ℓ) hR).ring)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    signC σ (contrC φ m) = -contrC φ (signC σ m) := by
  simp only [contrC, LinearMap.sum_apply, Module.End.mul_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Subtype.ext (funext fun T => funext fun u => ?_)
  by_cases h : a ∈ T
  · simp [Forms.totalSign, Forms.int, h]
  · simp only [coe_signC, Forms.totalSign, coe_mulC, coe_intC, Forms.int, if_neg h,
      Finset.card_insert_of_notMem h, map_smul, Submodule.coe_neg, Pi.neg_apply]
    module

theorem torusProj_strongIncl (s : StrongGroup G n ℓ) :
    torusProj (strongIncl G n ℓ s) = strongIncl G n ℓ s := by
  rw [torusProj, MonoidHom.comp_apply, torusPart_strongIncl]

theorem borelMat_conj (s : StrongGroup G n ℓ) (y : EquivGroup G n ℓ) (k : Fin ℓ) :
    borelMat n (((strongIncl G n ℓ s)⁻¹ * y * strongIncl G n ℓ s).2.1 k) =
      Matrix.diagonal (fun i => (s.2.1 k i : ℂ)⁻¹) * borelMat n (y.2.1 k) *
        Matrix.diagonal fun i => (s.2.1 k i : ℂ) := by
  have h : ((strongIncl G n ℓ s)⁻¹ * y * strongIncl G n ℓ s).2.1 k =
      borelDiag (s.2.1⁻¹ k) * y.2.1 k * borelDiag (s.2.1 k) := by
    rw [← map_inv]
    rfl
  rw [h, map_mul, map_mul, borelMat_borelDiag, borelMat_borelDiag]
  simp

theorem coneField_rightMove (s : StrongGroup G n ℓ) (a : Root n ℓ) (u : unipotents G n ℓ) :
    (coneField hR a).1 (rightMove (strongIncl G n ℓ s) u) =
      (s.2.1 a.copy a.col : ℂ) * (s.2.1 a.copy a.row : ℂ)⁻¹ * (coneField hR a).1 u := by
  have h₁ : (rightMove (strongIncl G n ℓ s) u).1 =
      (strongIncl G n ℓ s)⁻¹ * u.1 * strongIncl G n ℓ s := by
    rw [coe_rightMove, torusProj_strongIncl]
  have h₂ : (rightMove (strongIncl G n ℓ s) u).1⁻¹ =
      (strongIncl G n ℓ s)⁻¹ * u.1⁻¹ * strongIncl G n ℓ s := by
    rw [h₁]
    group
  have h₃ : coneMat (rightMove (strongIncl G n ℓ s) u) a.copy =
      Matrix.diagonal (fun i => (s.2.1 a.copy i : ℂ)⁻¹) * coneMat u a.copy *
        Matrix.diagonal fun i => (s.2.1 a.copy i : ℂ) := by
    have hd : Matrix.diagonal (fun i => (s.2.1 a.copy i : ℂ)) *
        Matrix.diagonal (fun i : Fin n => (i : ℂ)) *
          Matrix.diagonal (fun i => (s.2.1 a.copy i : ℂ)⁻¹) =
        Matrix.diagonal fun i : Fin n => (i : ℂ) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [mul_comm (s.2.1 a.copy i : ℂ), mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
    rw [coneMat, h₂, h₁, borelMat_conj, borelMat_conj, coneMat]
    conv_rhs => rw [← hd]
    simp only [mul_assoc]
  show -coneMat (rightMove (strongIncl G n ℓ s) u) a.copy a.row a.col =
    _ * -coneMat u a.copy a.row a.col
  rw [h₃, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem contrC_coindRep (s : StrongGroup G n ℓ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    contrC (coneField hR) (coindRep hR ρ (strongIncl G n ℓ s) m) =
      (s.2.2.2 : ℂ)⁻¹ • coindRep hR ρ (strongIncl G n ℓ s) (contrC (coneField hR) m) := by
  simp only [contrC, LinearMap.sum_apply, Module.End.mul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Subtype.ext (funext fun T => funext fun u => ?_)
  have h₁ : (intC a (coindRep hR ρ (strongIncl G n ℓ s) m)).1 =
      (rootWeight G a s : ℂ) • (coindRep hR ρ (strongIncl G n ℓ s) (intC a m)).1 := by
    have := pullForm_int (fun a => (rootWeight G a (torusPart (strongIncl G n ℓ s)) : ℂ))
      (fun u : unipotents G n ℓ => rightMove (strongIncl G n ℓ s) u)
      (ρ (torusProj (strongIncl G n ℓ s))) a m.1
    rw [torusPart_strongIncl] at this
    rw [coe_intC, coindRep_apply, coindRep_apply, torusPart_strongIncl, ← this]
    rfl
  have h₂ : (coindRep hR ρ (strongIncl G n ℓ s) (mulC (coneField hR a) (intC a m))).1 T u =
      (coneField hR a).1 (rightMove (strongIncl G n ℓ s) u) •
        (coindRep hR ρ (strongIncl G n ℓ s) (intC a m)).1 T u := by
    rw [coindRep_apply, coindRep_apply, pullForm_apply, pullForm_apply, coe_mulC, map_smul,
      smul_comm]
  rw [coe_mulC, h₁, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    h₂, coneField_rightMove, smul_smul, smul_smul]
  congr 1
  simp only [rootWeight, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

theorem curve_rightMove_mem (a : Root n ℓ) {f : unipotents G n ℓ → W}
    (hf : f ∈ regularMaps (unipotentRing G n ℓ) W) :
    (fun t => f (rightMove (rootSubgroup a t) 1)) ∈ regularMaps polyRing W :=
  comp_mem_regularMaps (fun t : ℂ => rightMove (rootSubgroup (G := G) a t) 1)
    (fun b hb => comp_prodMk_mem (R₁ := equivGroupRing (⊤ : Subalgebra ℂ (G → ℂ)) n ℓ)
      (α := fun t : ℂ => rootSubgroup (G := G) a t) (β := fun _ => (1 : unipotents G n ℓ))
      (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf)
      (fun b _ => polyRing.algebraMap_mem (b 1)) (rightMove_mem_prodRing hb)) hf

theorem rightMove_rootSubgroup_one (a : Root n ℓ) (t : ℂ) :
    rightMove (rootSubgroup (G := G) a t) 1 = leftMove (rootSubgroup a t) 1 :=
  Subtype.ext (by
    rw [coe_rightMove, coe_leftMove_rootSubgroup, torusProj, MonoidHom.comp_apply,
      torusPart_rootSubgroup]
    simp)

/-- At the identity, the infinitesimal left and right translations agree up to the sign. -/
theorem lie_one_add (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : unipotents G n ℓ → W}
    (hf : f ∈ regularMaps (unipotentRing G n ℓ) W) :
    (curveDeriv fun t => f (rightMove (rootSubgroup a t) 1)) +
        (unipotentSpace (n := n) (ℓ := ℓ) hR).lie ρ a f (1 : unipotents G n ℓ) =
      curveDeriv fun t => ρ (rootSubgroup a t) (f 1) := by
  have hc : ∀ w, (fun t => ρ (rootSubgroup a t) w) ∈ regularMaps polyRing W := fun w =>
    comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup (G := G) a t)
      (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf) (hρ w)
  refine (regularMaps_induction (P := fun f : unipotents G n ℓ → W =>
    f ∈ regularMaps (unipotentRing G n ℓ) W ∧
      (curveDeriv fun t => f (rightMove (rootSubgroup a t) 1)) +
        (unipotentSpace (n := n) (ℓ := ℓ) hR).lie ρ a f (1 : unipotents G n ℓ) =
      curveDeriv fun t => ρ (rootSubgroup a t) (f 1)) hf (fun g hg w => ?_) fun f g hf hg => ?_).2
  · refine ⟨smul_vec_mem_regularMaps hg w, ?_⟩
    have hg' := curve_rightMove_mem a (regularMaps_complex.2 hg)
    have h₁ := curveDeriv_linearMap (LinearMap.toSpanSingleton ℂ W w) hg'
    have h₂ : (unipotentSpace (n := n) (ℓ := ℓ) hR).lie ρ a (fun u => g u • w)
        (1 : unipotents G n ℓ) =
        curveDeriv fun t => g (rightMove (rootSubgroup a (-1 * t)) 1) • ρ (rootSubgroup a t) w := by
      have h := curveDeriv_linearMap
        (LinearMap.proj (1 : unipotents G n ℓ) : (unipotents G n ℓ → W) →ₗ[ℂ] W)
        (curve_mem (S := unipotentSpace (n := n) (ℓ := ℓ) hR) hρ a (smul_vec_mem_regularMaps hg w))
      refine h.symm.trans (congrArg curveDeriv (funext fun t => ?_))
      show ρ (rootSubgroup a t) (g (leftMove (rootSubgroup a t)⁻¹ 1) • w) = _
      rw [map_smul, rootSubgroup_inv, ← rightMove_rootSubgroup_one, neg_one_mul]
    have h₃ := curveDeriv_bilinear (LinearMap.lsmul ℂ W)
      (c := fun t => g (rightMove (rootSubgroup a (-1 * t)) 1))
      (comp_mem_regularMaps (fun t : ℂ => -1 * t) (fun _ => comp_mul_mem_polyRing (-1)) hg') (hc w)
    have h₄ := curveDeriv_scale (-1) hg'
    have h₅ : (curveDeriv fun t => ρ (rootSubgroup a t) (g 1 • w)) =
        g 1 • curveDeriv fun t => ρ (rootSubgroup a t) w := by
      rw [← curveDeriv_smul _ (hc w)]
      exact congrArg curveDeriv (funext fun t => map_smul _ _ _)
    simp only [LinearMap.lsmul_apply] at h₃
    rw [h₂, h₃, h₄, h₅]
    simp only [LinearMap.toSpanSingleton_apply] at h₁
    rw [h₁, mul_zero, rootSubgroup_zero, rightMove_one, map_one, Module.End.one_apply]
    module
  · refine ⟨add_mem hf.1 hg.1, ?_⟩
    have h₁ := curveDeriv_add (curve_rightMove_mem a hf.1) (curve_rightMove_mem a hg.1)
    have h₂ := curveDeriv_add (hc (f 1)) (hc (g 1))
    have h₃ := congrFun (lie_add (S := unipotentSpace (n := n) (ℓ := ℓ) hR) hρ a hf.1 hg.1)
      (1 : unipotents G n ℓ)
    have h₄ : (curveDeriv fun t => ρ (rootSubgroup a t) ((f + g) 1)) =
        curveDeriv ((fun t => ρ (rootSubgroup a t) (f 1)) + fun t => ρ (rootSubgroup a t) (g 1)) :=
      congrArg curveDeriv (funext fun t => map_add _ _ _)
    rw [h₄, h₂, ← hf.2, ← hg.2, h₃, Pi.add_apply]
    refine Eq.trans (congrArg (· + _) h₁) ?_
    abel

end Unipotent

section Fields

variable {Γ : Subgroup (StrongGroup G n ℓ)} (h : IsParityRep R₀ ρ σ) {d : S.Field W W}
  (hd : IsHomogeneousFor S Γ ρ σ ρ σ 1 d)

/-- The differential of the strict form is a homogeneous field without corrections. -/
theorem isHomogeneous_strictDiff :
    IsHomogeneousFor S Γ (coindRep S.isAlgebraic ρ) (signC σ) (coindRep S.isAlgebraic ρ) (signC σ) 1
      (Forms.single ∅ (strictDiff h.rational σ hd.regular)) :=
  isHomogeneous_single (strictDiff_regular h hd)
    (fun z m => by rw [strictDiff_signC h hd, zpow_one, neg_smul, one_smul, neg_neg])
    fun s hs z m => by
      rw [strictDiff_smul h hd _ (by rwa [torusPart_strongIncl]), zpow_one]
      rfl

/-- The orbit maps are a homogeneous field of degree zero. -/
theorem isHomogeneous_orbitC :
    IsHomogeneousFor S Γ ρ σ (coindRep S.isAlgebraic ρ) (signC σ) 0
      (Forms.single ∅ fun _ => orbitC S.isAlgebraic h.rational) :=
  isHomogeneous_single (fun _ => const_mem_regularMaps _)
    (fun _ w => by rw [signC_orbitC _ h, zpow_zero, one_smul])
    fun s _ _ w => by rw [coindRep_orbitC, zpow_zero, one_smul]

/-- The contraction is a homogeneous field of degree `-1`. -/
theorem isHomogeneous_contrC :
    IsHomogeneousFor S Γ (coindRep S.isAlgebraic ρ) (signC σ) (coindRep S.isAlgebraic ρ)
      (signC σ) (-1) (Forms.single ∅ fun _ => contrC (coneField S.isAlgebraic)) :=
  isHomogeneous_single (fun _ => const_mem_regularMaps _)
    (fun _ m => by
      rw [signC_contrC]
      simp)
    fun s _ _ m => by rw [contrC_coindRep, zpow_neg_one]

/-- The values at the identity of the forms on the unipotent radical, as a field of operators. -/
def valueField : S.Field ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) W :=
  fun T _ =>
    { toFun := fun m => m.1 T (1 : unipotents G n ℓ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem valueField_apply (T : Finset (Root n ℓ)) (z : S.Point)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    valueField (W := W) T z m = m.1 T (1 : unipotents G n ℓ) :=
  rfl

theorem valueField_regular (T : Finset (Root n ℓ))
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    (fun z => valueField (W := W) T z m) ∈ regularMaps S.ring W :=
  const_mem_regularMaps _

theorem isHomogeneous_valueField :
    IsHomogeneousFor S Γ (coindRep S.isAlgebraic ρ) (signC σ) ρ σ 0 valueField where
  regular := valueField_regular
  parity T z m := by
    rw [valueField_apply, valueField_apply, coe_signC, Forms.totalSign, smul_smul, zero_add,
      zpow_natCast, ← mul_pow]
    simp
  equivariant s _ T z m := by
    have h₁ : rightMove (strongIncl G n ℓ s) 1 = 1 := Subtype.ext (by
      rw [coe_rightMove, torusProj_strongIncl]
      simp)
    rw [valueField_apply, valueField_apply, coindRep_apply, pullForm_apply, h₁,
      torusPart_strongIncl, torusProj_strongIncl, monomialWeight, MonoidHom.finsetProd_apply,
      Units.coe_prod, zpow_zero, mul_one]

variable (S) in
/-- The values at the identity, as a map of cochains. -/
def evalC (σ : W →ₗ[ℂ] W) :
    S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) →ₗ[ℂ] S.cochains W :=
  actC (signC σ) σ valueField valueField_regular

theorem coe_evalC_constC (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    (evalC S σ (constC m)).1 = fun T _ => m.1 T (1 : unipotents G n ℓ) :=
  coe_actC_constC _ _ _

include h in
theorem isFormMap_evalC :
    IsFormMap Γ 0 (coindRep S.isAlgebraic ρ) (signC σ) ρ σ (evalC S σ) :=
  isFormMap_actC (isParityRep_coindRep S.isAlgebraic h) h isHomogeneous_valueField

/-- The total operator of the strict form. -/
def strictTotal :
    Module.End ℂ (S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W)) :=
  totalC (isParityRep_coindRep S.isAlgebraic h).rational (signC σ)
    (isHomogeneous_strictDiff h hd).regular

/-- The differential of the constant form of the values at the identity. -/
theorem ce_value (hρ : IsRationalRep R₀ ρ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    S.ce ρ (fun T _ => m.1 T (1 : unipotents G n ℓ)) =
      (∑ a, Forms.ext a fun T _ => (curveDeriv fun t =>
        coindRep S.isAlgebraic ρ (rootSubgroup a t) m).1 T (1 : unipotents G n ℓ)) +
      fun T _ => (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).ce ρ m.1 T
        (1 : unipotents G n ℓ) := by
  have hE : ∀ x : Finset (Root n ℓ) → unipotents G n ℓ → W,
      (fun T (_ : S.Point) => x T (1 : unipotents G n ℓ)) =
        pullForm (fun _ => 1) (fun _ : S.Point => (1 : unipotents G n ℓ)) LinearMap.id x := by
    intro x
    funext T z
    simp
  have hlie : ∀ a, (S.lieForm ρ a fun T _ => m.1 T (1 : unipotents G n ℓ)) =
      (fun T _ => (curveDeriv fun t =>
        coindRep S.isAlgebraic ρ (rootSubgroup a t) m).1 T (1 : unipotents G n ℓ)) +
      fun T _ => (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).lieForm ρ a m.1 T
        (1 : unipotents G n ℓ) := by
    intro a
    funext T z
    rw [lieForm, lie_const hρ, ← lie_one_add S.isAlgebraic hρ a (m.2 T)]
    refine congrArg (· + _) (Eq.trans (congrArg curveDeriv (funext fun t => ?_))
      (curveDeriv_linearMap (valueField T z) (comp_mem_regularMaps (R' := polyRing)
        (fun t : ℂ => rootSubgroup (G := G) a t)
        (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf)
        (isRationalRep_coindRep S.isAlgebraic hρ m))))
    rw [valueField_apply, coindRep_apply, pullForm_apply, torusProj, MonoidHom.comp_apply,
      torusPart_rootSubgroup]
    simp
  have hbr : ∀ a, (S.bracketForm a fun T _ => m.1 T (1 : unipotents G n ℓ)) =
      fun T _ => (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).bracketForm a m.1 T
        (1 : unipotents G n ℓ) := by
    intro a
    rw [hE, hE, bracketForm, bracketForm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pullForm_ext, pullForm_ext, ← pullForm_int, one_smul, one_smul, one_smul]
  have hext : ∀ a, (fun T (_ : S.Point) => Forms.ext a
      ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).lieForm ρ a m.1) T
        (1 : unipotents G n ℓ)) = Forms.ext a fun T _ =>
      (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).lieForm ρ a m.1 T
        (1 : unipotents G n ℓ) := by
    intro a
    rw [hE, hE, pullForm_ext, one_smul]
  rw [ce, ceOn, ce, ceOn]
  simp only [Finset.mem_univ, Finset.filter_true, hlie, hbr, Forms.ext_add, ← hext]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine congrArg _ ?_
  funext T z
  simp [Finset.sum_apply]

/-- The values at the identity commute with the total operators. -/
theorem evalC_comp_strictTotal :
    evalC S σ ∘ₗ strictTotal h hd = totalC h.rational σ hd.regular ∘ₗ evalC S σ := by
  have h' := isParityRep_coindRep (n := n) (ℓ := ℓ) S.isAlgebraic h
  refine (isFormMap_evalC h).comm_of_const h' h (isHomogeneous_strictDiff h hd) hd fun m =>
    Subtype.ext ?_
  have h₁ : (evalC S σ (actC (signC σ) (signC σ) _ (isHomogeneous_strictDiff h hd).regular
      (constC m))).1 = fun T z => (strictDiff h.rational σ hd.regular z m).1 T
        (1 : unipotents G n ℓ) := by
    have e : (actC (signC σ) (signC σ) _ (isHomogeneous_strictDiff h hd).regular (constC m)).1 =
        Forms.single ∅ fun z => strictDiff h.rational σ hd.regular z m := by
      rw [coe_actC_constC]
      funext T z
      by_cases hT : T = ∅ <;> simp [Forms.single, hT]
    rw [evalC, coe_actC, e, act, Forms.mul_single_empty]
    rfl
  rw [totalC_apply, map_add, Submodule.coe_add, h₁, ceC_constC, map_sum,
    AddSubmonoidClass.coe_finsetSum]
  simp only [(isFormMap_evalC (Γ := Γ) h).map_ext, zpow_zero, one_smul, coe_extC, coe_evalC_constC]
  rw [totalC_apply, Submodule.coe_add, coe_ceC, coe_evalC_constC, ce_value h.rational, add_assoc]
  refine congrArg _ (funext fun T => funext fun z => ?_)
  show _ + (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).act σ σ (orbitField d z) m.1 T
    (1 : unipotents G n ℓ) = _ + S.act σ σ d (evalC S σ (constC m)).1 T z
  refine congrArg _ ?_
  rw [coe_evalC_constC, act, act, Forms.mul, Forms.mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [orbitField, Subgroup.coe_one, one_smul]

end Fields

end FurtherTheory.EquivariantSplitting
