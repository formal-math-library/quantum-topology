import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Comparison
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Nilpotent

/-!
# The Laplacian of the strict form

The commutator of the total operator of the strict form with the contraction of the unipotent
radical, plus the projection to the orbit maps, is invertible: up to operators that raise the
filtration of the factorization or the degree of a form it is the Lie derivative along the
contraction, plus the projection to the orbit maps.

## Main definitions

* `FurtherTheory.EquivariantSplitting.laplacian`: this operator.

## Main results

* `FurtherTheory.EquivariantSplitting.bijective_laplacian`: it is invertible.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}

/-! ### Forms with values in a subrepresentation -/

theorem curveDeriv_rootSubgroup_mem (hρ : IsRationalRep R₀ ρ) {V : Submodule ℂ W}
    (hV : ∀ h, ∀ w ∈ V, ρ h w ∈ V) (a : Root n ℓ) {w : W} (hw : w ∈ V) :
    (curveDeriv fun t => ρ (rootSubgroup a t) w) ∈ V :=
  curveDeriv_mem (comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup (G := G) a t)
    (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf) (hρ w)) fun t => hV _ w hw

/-- The differential of a constant map with value in a subrepresentation. -/
theorem ceC_constC_mem (hρ : IsRationalRep R₀ ρ) {V : Submodule ℂ W}
    (hV : ∀ h, ∀ w ∈ V, ρ h w ∈ V) {w : W} (hw : w ∈ V) :
    ceC hρ (constC w : S.cochains W) ∈ valuedIn V := by
  rw [ceC_constC]
  refine Submodule.sum_mem _ fun a _ => extC_mem_valuedIn a fun T z => ?_
  rw [coe_constC]
  by_cases hT : T = ∅
  · rw [hT, Forms.single_apply_self]
    exact curveDeriv_rootSubgroup_mem hρ hV a hw
  · rw [Forms.single_apply_ne hT]
    exact V.zero_mem

section Unipotent

variable (hR : IsAlgebraicGroup R₀)

theorem contrC_mem_valuedIn (φ : Root n ℓ → (unipotentSpace (n := n) (ℓ := ℓ) hR).ring)
    {V : Submodule ℂ W} {m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W}
    (hm : m ∈ valuedIn V) : contrC φ m ∈ valuedIn V := by
  rw [contrC, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a _ => mulC_mem_valuedIn _ fun T u => ?_
  rw [coe_intC, Forms.int]
  split_ifs
  · exact V.zero_mem
  · exact V.smul_mem _ (hm _ u)

theorem coindRep_mem_valuedIn {V : Submodule ℂ W} (hV : ∀ h, ∀ w ∈ V, ρ h w ∈ V)
    (g : EquivGroup G n ℓ) {m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W}
    (hm : m ∈ valuedIn V) : coindRep hR ρ g m ∈ valuedIn V := fun T u => by
  rw [coindRep_apply, pullForm_apply]
  exact V.smul_mem _ (hV _ _ (hm T _))

/-- The commutator of the contraction with a field of odd parity involves only its corrections. -/
theorem contrC_actC_add_mem (hσ : ∀ w, σ (σ w) = w)
    (φ : Root n ℓ → (unipotentSpace (n := n) (ℓ := ℓ) hR).ring)
    {f : (unipotentSpace (n := n) (ℓ := ℓ) hR).Field W W}
    (hf : ∀ T w, (fun u => f T u w) ∈ regularMaps (unipotentSpace (n := n) (ℓ := ℓ) hR).ring W)
    (hpar : ∀ T u w, σ (f T u w) = (-1 : ℂ) ^ ((1 : ℤ) + T.card) • f T u (σ w))
    {V V' : Submodule ℂ W} (hV : ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ u, ∀ w ∈ V, f T u w ∈ V')
    {m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W} (hm : m ∈ valuedIn V) :
    contrC φ (actC σ σ f hf m) + actC σ σ f hf (contrC φ m) ∈ valuedIn V' := by
  have hA := isFormLinear_actC hf hpar hσ hσ
  simp only [contrC, LinearMap.sum_apply, Module.End.mul_apply, map_sum, hA.map_mul,
    ← Finset.sum_add_distrib, ← map_add]
  refine Submodule.sum_mem _ fun a _ => mulC_mem_valuedIn _ fun T u => ?_
  have e : (intC a (actC σ σ f hf m) + actC σ σ f hf (intC a m)).1 =
      (unipotentSpace (n := n) (ℓ := ℓ) hR).act σ σ (Forms.int a f) m.1 := by
    have h := Forms.int_mul (LinearMap.id : (W →ₗ[ℂ] W) →ₗ[ℂ] W →ₗ[ℂ] W) (conjParity σ σ) a f m.1
    rw [totalSign_field hpar hσ, Forms.smul_const_mul, zpow_one, neg_one_smul,
      ← sub_eq_add_neg] at h
    exact eq_sub_iff_add_eq.1 h
  rw [e, act, Forms.mul]
  refine Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _ ?_
  have hpow : ∀ (k : ℕ) T', ∃ c : ℂ, (conjParity σ σ ^ k) (f T' u) = c • f T' u := by
    intro k T'
    induction k with
    | zero => exact ⟨1, (one_smul _ _).symm⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * (-1 : ℂ) ^ ((1 : ℤ) + T'.card), LinearMap.ext fun w => ?_⟩
      rw [pow_succ', Module.End.mul_apply, hc, map_smul, mul_smul]
      simp [hpar, hσ]
  obtain ⟨c, hc⟩ := hpow (T \ U).card (insert a U)
  rw [Forms.int]
  split_ifs
  · rw [map_zero]
    exact V'.zero_mem
  · rw [map_smul, hc]
    exact V'.smul_mem _ (V'.smul_mem _ (hV _ (Finset.insert_ne_empty a U) u _ (hm _ u)))

end Unipotent

/-! ### The Laplacian -/

variable {Γ : Subgroup (StrongGroup G n ℓ)} (h : IsParityRep R₀ ρ σ) {d : S.Field W W}
  (hd : IsHomogeneousFor S Γ ρ σ ρ σ 1 d)

variable (S) in
/-- The contraction of the unipotent radical, on the cochains of the strict form. -/
def coneContr (σ : W →ₗ[ℂ] W) :
    Module.End ℂ (S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W)) :=
  actC (signC σ) (signC σ) (Forms.single ∅ fun _ => contrC (coneField S.isAlgebraic))
    (single_regular fun _ => const_mem_regularMaps _)

/-- The orbit maps, on cochains. -/
def orbitOp : S.cochains W →ₗ[ℂ]
    S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :=
  actC σ (signC σ) (Forms.single ∅ fun _ => orbitC S.isAlgebraic h.rational)
    (single_regular fun _ => const_mem_regularMaps _)

/-- The commutator of the total operator with the contraction, plus the projection to the orbit
maps. -/
def laplacian :
    Module.End ℂ (S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W)) :=
  strictTotal h hd ∘ₗ coneContr S σ + coneContr S σ ∘ₗ strictTotal h hd +
    orbitOp h ∘ₗ evalC S σ

include h in
theorem isFormMap_coneContr : IsFormMap Γ (-1) (coindRep S.isAlgebraic ρ) (signC σ)
    (coindRep S.isAlgebraic ρ) (signC σ) (coneContr S σ) :=
  isFormMap_actC (isParityRep_coindRep S.isAlgebraic h) (isParityRep_coindRep S.isAlgebraic h)
    isHomogeneous_contrC

theorem isFormMap_orbitOp :
    IsFormMap Γ 0 ρ σ (coindRep S.isAlgebraic ρ) (signC σ) (orbitOp (S := S) h) :=
  isFormMap_actC h (isParityRep_coindRep S.isAlgebraic h) (isHomogeneous_orbitC h)

theorem isFormMap_laplacian : IsFormMap Γ 0 (coindRep S.isAlgebraic ρ) (signC σ)
    (coindRep S.isAlgebraic ρ) (signC σ) (laplacian h hd) :=
  ((isFormMap_coneContr h).anticommutator (isParityRep_coindRep S.isAlgebraic h)
    (isHomogeneous_strictDiff h hd)).add ((isFormMap_orbitOp h).comp (isFormMap_evalC h))

theorem coe_orbitOp (m : S.cochains W) (T : Finset (Root n ℓ)) (z : S.Point) :
    (orbitOp h m).1 T z = orbitC S.isAlgebraic h.rational (m.1 T z) :=
  (actC_single_apply h.sign_sign (isHomogeneous_orbitC (Γ := ⊤) h) m T z).trans (by simp)

include h in
theorem coe_coneContr
    (m : S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W))
    (T : Finset (Root n ℓ)) (z : S.Point) :
    (coneContr S σ m).1 T z =
      ((-1 : ℂ) ^ (-1 : ℤ)) ^ T.card • contrC (coneField S.isAlgebraic) (m.1 T z) :=
  actC_single_apply (isParityRep_coindRep S.isAlgebraic h).sign_sign
    (isHomogeneous_contrC (Γ := ⊤) (ρ := ρ)) m T z

theorem strictTotal_constC_empty
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) (z : S.Point) :
    (strictTotal h hd (constC m)).1 ∅ z = strictDiff h.rational σ hd.regular z m := by
  rw [strictTotal, totalC_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, ceC_coeff_empty,
    zero_add, coe_actC_constC]
  exact congrFun (congrArg DFunLike.coe (congrFun (Forms.single_apply_self ∅ _) z)) m

theorem strictTotal_constC_of_ne
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) (z : S.Point)
    {T : Finset (Root n ℓ)} (hT : T ≠ ∅) :
    (strictTotal h hd (constC m)).1 T z =
      (ceC (isRationalRep_coindRep S.isAlgebraic h.rational) (constC m : S.cochains _)).1 T z := by
  rw [strictTotal, totalC_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, coe_actC_constC]
  exact add_eq_left.2 (congrFun (congrArg DFunLike.coe (congrFun (Forms.single_apply_ne hT _) z)) m)

theorem coneContr_constC (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    coneContr S σ (constC m) = constC (contrC (coneField S.isAlgebraic) m) := by
  refine Subtype.ext ((coe_actC_constC _ _ m).trans (funext fun T => funext fun z => ?_))
  by_cases hT : T = ∅ <;> simp [Forms.single, hT]

/-- The Laplacian is invertible. -/
theorem bijective_laplacian {Φ : ℕ → Submodule ℂ W} {N : ℕ} (h₀ : Φ 0 = ⊤) (hN : Φ N = ⊥)
    (hΦ : Antitone Φ) (hρΦ : ∀ k g, ∀ w ∈ Φ k, ρ g w ∈ Φ k)
    (hdΦ : ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, d T z w ∈ Φ (k + 1)) :
    Function.Bijective (laplacian h hd) := by
  have h' := isParityRep_coindRep (n := n) (ℓ := ℓ) S.isAlgebraic h
  obtain ⟨f, hf, hact⟩ := (isFormMap_laplacian h hd).exists_field h' h'
  have e : laplacian h hd = actC (signC σ) (signC σ) f hf.regular :=
    LinearMap.ext fun m => Subtype.ext (hact m).symm
  have hfm : ∀ T z m, f T z m =
      (strictTotal h hd (constC (contrC (coneField S.isAlgebraic) m))).1 T z +
        (((-1 : ℂ) ^ (-1 : ℤ)) ^ T.card • contrC (coneField S.isAlgebraic)
          ((strictTotal h hd (constC m)).1 T z) +
            orbitC S.isAlgebraic h.rational (m.1 T (1 : unipotents G n ℓ))) := fun T z m => by
    rw [← coe_coneContr h, ← coneContr_constC]
    have := congrFun (congrFun (coe_actC_constC (σ := signC σ) (σ' := signC σ) f hf.regular m) T) z
    rw [← e] at this
    refine this.symm.trans ((add_assoc _ _ _).trans (congrArg _ (congrArg _ ?_)))
    exact (coe_orbitOp h _ T z).trans (congrArg _ (congrFun (congrFun (coe_evalC_constC m) T) z))
  rw [e]
  refine bijective_actC h'.sign_sign hf (K := fun k => valuedIn (Φ k)) (N := N) ?_ ?_ ?_
    (bijective_coneEnd h.rational) (fun k w hw => exists_coneEnd_eq h.rational (hρΦ k) hw)
    (fun z k m hm => ?_) (fun T hT z k m hm => ?_)
  · exact eq_top_iff.2 fun m _ T u => h₀ ▸ Submodule.mem_top
  · exact eq_bot_iff.2 fun m hm => (Submodule.mem_bot ℂ).2 (Subtype.ext (funext fun T =>
      funext fun u => (Submodule.mem_bot ℂ).1 (hN ▸ hm T u)))
  · exact fun i j hij m hm T u => hΦ hij (hm T u)
  · have h₁ := contrC_actC_add_mem S.isAlgebraic h.sign_sign (coneField S.isAlgebraic)
      (orbitField_regular hd.regular z) (fun T _ w => hd.parity T _ w)
      (fun T hT u => hdΦ T hT (u.1 • z) k) hm
    rw [hfm, strictTotal_constC_empty, strictTotal_constC_empty, Finset.card_empty, pow_zero,
      one_smul, strictDiff, totalC_apply, totalC_apply, map_add, coneEnd_apply, cartanC_apply,
      valueC_apply]
    convert h₁ using 1
    abel
  · have hK : ∀ g, ∀ x ∈ (valuedIn (Φ k) : Submodule ℂ
        ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W)),
        coindRep S.isAlgebraic ρ g x ∈ valuedIn (Φ k) := fun g x hx =>
      coindRep_mem_valuedIn _ (hρΦ k) g hx
    rw [hfm, strictTotal_constC_of_ne h hd _ z hT, strictTotal_constC_of_ne h hd _ z hT]
    refine add_mem (ceC_constC_mem h'.rational hK (contrC_mem_valuedIn _ _ hm) T z) (add_mem
      (Submodule.smul_mem _ _ (contrC_mem_valuedIn _ _ (ceC_constC_mem h'.rational hK hm T z)))
      (orbitC_mem_valuedIn h.rational (hρΦ k) (hm T _)))

end FurtherTheory.EquivariantSplitting
