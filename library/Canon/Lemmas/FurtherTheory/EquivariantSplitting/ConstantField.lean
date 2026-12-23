import Canon.Lemmas.FurtherTheory.EquivariantSplitting.FormMap

/-!
# Fields without corrections

A family of operators that commutes with a group commutes with the Chevalley–Eilenberg
differentials.  If it is odd and has a function as its square, it is the differential of a
factorization that needs no corrections.

## Main results

* `FurtherTheory.EquivariantSplitting.totalC_totalC_single`: the square of the total operator.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'}
  {Γ : Subgroup (StrongGroup G n ℓ)} {p : ℤ}

theorem single_regular {D : S.Point → W →ₗ[ℂ] W'}
    (hreg : ∀ w, (fun z => D z w) ∈ regularMaps S.ring W') (T : Finset (Root n ℓ)) (w : W) :
    (fun z => Forms.single ∅ D T z w) ∈ regularMaps S.ring W' := by
  by_cases h : T = ∅
  · subst h
    simpa [Forms.single_apply_self] using hreg w
  · simp only [Forms.single_apply_ne h]
    exact Submodule.zero_mem _

/-- A family of operators is a homogeneous field without corrections. -/
theorem isHomogeneous_single {D : S.Point → W →ₗ[ℂ] W'}
    (hreg : ∀ w, (fun z => D z w) ∈ regularMaps S.ring W')
    (hpar : ∀ z w, σ' (D z w) = (-1 : ℂ) ^ p • D z (σ w))
    (hw : ∀ s ∈ Γ, ∀ z w,
      D (strongIncl G n ℓ s • z) (ρ (strongIncl G n ℓ s) w) =
        (s.2.2.2 : ℂ) ^ p • ρ' (strongIncl G n ℓ s) (D z w)) :
    IsHomogeneousFor S Γ ρ σ ρ' σ' p (Forms.single ∅ D) where
  regular := single_regular hreg
  parity T z w := by
    by_cases h : T = ∅
    · subst h
      simp [Forms.single_apply_self, hpar]
    · simp [Forms.single_apply_ne h]
  equivariant s hs T z w := by
    by_cases h : T = ∅
    · subst h
      simp [Forms.single_apply_self, hw s hs]
    · simp [Forms.single_apply_ne h]

/-- The action of a field without corrections. -/
theorem actC_single_apply (hσ : ∀ w, σ (σ w) = w) {D : S.Point → W →ₗ[ℂ] W'}
    (hD : IsHomogeneousFor S Γ ρ σ ρ' σ' p (Forms.single ∅ D)) (m : S.cochains W)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    (actC σ σ' _ hD.regular m).1 T z = ((-1 : ℂ) ^ p) ^ T.card • D z (m.1 T z) := by
  have h := conjParity_pow_field hD.parity hσ ∅ z T.card
  rw [Forms.single_apply_self, Finset.card_empty, Nat.cast_zero, add_zero] at h
  rw [coe_actC, act, Forms.single_empty_mul]
  show (conjParity σ σ' ^ T.card) (D z) (m.1 T z) = _
  rw [h, LinearMap.smul_apply]

/-- The infinitesimal action on a constant map. -/
theorem lie_const (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) (w : W) :
    S.lie ρ a (fun _ => w) = fun _ => curveDeriv fun t => ρ (rootSubgroup a t) w :=
  curveDeriv_linearMap (LinearMap.pi fun _ : S.Point => (LinearMap.id : W →ₗ[ℂ] W))
    (comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup (G := G) a t)
      (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf) (hρ w))

/-- The differential of a constant map. -/
theorem ceC_constC (hρ : IsRationalRep R₀ ρ) (w : W) :
    ceC hρ (constC w : S.cochains W) =
      ∑ a, extC a (constC (curveDeriv fun t => ρ (rootSubgroup a t) w)) := by
  refine Subtype.ext ?_
  rw [coe_ceC, coe_constC, ce, ceOn_single_empty, AddSubmonoidClass.coe_finsetSum]
  simp only [lie_const hρ, Finset.mem_univ, Finset.filter_true]
  rfl

/-- A family of operators that commutes with the root subgroups commutes with the differentials. -/
theorem ceC_comp_single (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    {D : S.Point → W →ₗ[ℂ] W'}
    (hreg : ∀ T w, (fun z => Forms.single ∅ D T z w) ∈ regularMaps S.ring W')
    (hA : IsFormLinear p (actC σ σ' (Forms.single ∅ D) hreg))
    (hD : ∀ (a : Root n ℓ) t z w,
      D (rootSubgroup (G := G) a t • z) (ρ (rootSubgroup (G := G) a t) w) =
        ρ' (rootSubgroup (G := G) a t) (D z w)) :
    ceC hρ' ∘ₗ actC σ σ' (Forms.single ∅ D) hreg =
      (-1 : ℂ) ^ p • actC σ σ' (Forms.single ∅ D) hreg ∘ₗ ceC hρ := by
  refine sub_eq_zero.1 ((hA.commutator_ceC hρ hρ').eq_zero fun w => sub_eq_zero.2 ?_)
  have hlie : ∀ a, S.lie ρ' a (fun z => D z w) =
      fun z => D z (curveDeriv fun t => ρ (rootSubgroup a t) w) := by
    intro a
    refine Eq.trans (congrArg curveDeriv (funext fun t => funext fun z => ?_))
      (curveDeriv_linearMap (LinearMap.pi D)
        (comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup (G := G) a t)
          (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf) (hρ w)))
    have := hD a t ((rootSubgroup (G := G) a t)⁻¹ • z) w
    rw [smul_inv_smul] at this
    exact this.symm
  have hc : ∀ w, (actC σ σ' (Forms.single ∅ D) hreg (constC w)).1 =
      Forms.single ∅ fun z => D z w := by
    intro w
    rw [coe_actC_constC]
    funext T z
    by_cases h : T = ∅ <;> simp [Forms.single, h]
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, ceC_constC, map_sum]
  simp only [hA.map_ext, ← Finset.smul_sum, smul_smul, neg_one_zpow_mul_self, one_smul]
  refine Subtype.ext ?_
  rw [coe_ceC, hc, ce, ceOn_single_empty, AddSubmonoidClass.coe_finsetSum]
  simp only [hlie, Finset.mem_univ, Finset.filter_true, coe_extC, hc]

/-- The square of the total operator of a family without corrections. -/
theorem totalC_totalC_single (h : IsParityRep R₀ ρ σ) {D : S.Point → W →ₗ[ℂ] W}
    (hreg : ∀ T w, (fun z => Forms.single ∅ D T z w) ∈ regularMaps S.ring W)
    (hodd : ∀ z w, σ (D z w) = -D z (σ w))
    (hD : ∀ (a : Root n ℓ) t z w,
      D (rootSubgroup (G := G) a t • z) (ρ (rootSubgroup (G := G) a t) w) =
        ρ (rootSubgroup (G := G) a t) (D z w))
    {F : S.Point → ℂ} (hF : ∀ z w, D z (D z w) = F z • w) (m : S.cochains W) :
    (totalC h.rational σ hreg (totalC h.rational σ hreg m)).1 = fun T z => F z • m.1 T z := by
  have hpar : ∀ (T : Finset (Root n ℓ)) z w, σ (Forms.single ∅ D T z w) =
      (-1 : ℂ) ^ ((1 : ℤ) + T.card) • Forms.single ∅ D T z (σ w) := by
    intro T z w
    by_cases h : T = ∅ <;> simp [Forms.single, h, hodd]
  have hA := isFormLinear_actC hreg hpar h.sign_sign h.sign_sign
  have hcomm : ceC h.rational (actC σ σ _ hreg m) = -actC σ σ _ hreg (ceC h.rational m) :=
    (LinearMap.congr_fun (ceC_comp_single h.rational h.rational hreg hA hD) m).trans (by simp)
  have h0 : ceC h.rational (ceC h.rational m) = 0 := Subtype.ext (ceOn_ceOn h.rational m.2)
  rw [totalC_apply, totalC_apply, map_add, map_add, h0, hcomm, zero_add, neg_add_cancel_left]
  funext T z
  have hpow : ∀ (k : ℕ) z, (conjParity σ σ ^ k) (D z) = (-1 : ℂ) ^ k • D z := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      ext w
      simp [hodd, h.sign_sign, pow_succ']
  simp only [coe_actC, act, Forms.single_empty_mul, hpow, LinearMap.id_apply,
    LinearMap.smul_apply, map_smul, smul_smul, hF]
  rw [← mul_assoc, ← mul_pow]
  simp

end FurtherTheory.EquivariantSplitting
