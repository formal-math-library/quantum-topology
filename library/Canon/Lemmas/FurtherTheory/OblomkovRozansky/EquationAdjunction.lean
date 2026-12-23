import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationKoszul

/-!
# Maps to and from the push-forward from the zeros of an equation

A map from a factorization to a push-forward is determined, up to homotopy, by its restriction to
the zeros, followed by the projection to the factorization there.  A map from a push-forward is
determined in the same way by its restriction to the line of the equation.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory.Equation

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
  (E : Equation Z S) {F : S.Point → ℂ} (M : MixedFactorization Z fun z => F (E.toFun z))
  (hF : F ∈ S.ring) (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)

/-! ### The two copies -/

theorem isFormMap_koszulFst : IsFormMap ⊤ 0 (E.koszul M hF hF').rep (E.koszul M hF hF').sign M.rep
    M.sign (valueC (S := S) (E.koszulFst M hF hF')) :=
  isFormMap_valueC (fun _ _ => rfl) fun _ => rfl

theorem isFormMap_koszulSnd : IsFormMap ⊤ 0 (E.koszul M hF hF').rep (E.koszul M hF hF').sign
    (twistRep E.line M.rep) (-M.sign) (valueC (S := S) (E.koszulSnd M hF hF')) :=
  isFormMap_valueC (fun _ _ => rfl) fun _ => rfl

theorem isFormMap_koszulInl : IsFormMap ⊤ 0 M.rep M.sign (E.koszul M hF hF').rep
    (E.koszul M hF hF').sign (valueC (S := S) (E.koszulInl M hF hF')) :=
  isFormMap_valueC (fun _ _ => Prod.ext rfl (map_zero (twistRep E.line M.rep _)).symm)
    fun _ => Prod.ext rfl (map_zero (-M.sign)).symm

theorem isFormMap_koszulInr : IsFormMap ⊤ 0 (twistRep E.line M.rep) (-M.sign)
    (E.koszul M hF hF').rep (E.koszul M hF hF').sign (valueC (S := S) (E.koszulInr M hF hF')) :=
  isFormMap_valueC (fun _ _ => Prod.ext (map_zero (M.rep _)).symm rfl)
    fun _ => Prod.ext (map_zero M.sign).symm rfl

variable {M hF hF'}

theorem koszul_ext {m m' : S.cochains (E.koszul M hF hF').carrier}
    (h₁ : valueC (E.koszulFst M hF hF') m = valueC (E.koszulFst M hF hF') m')
    (h₂ : valueC (E.koszulSnd M hF hF') m = valueC (E.koszulSnd M hF hF') m') : m = m' :=
  pair_ext h₁ h₂

theorem koszulFst_inl (m : S.cochains M.carrier) :
    valueC (E.koszulFst M hF hF') (valueC (E.koszulInl M hF hF') m) = m :=
  rfl

theorem koszulSnd_inl (m : S.cochains M.carrier) :
    valueC (E.koszulSnd M hF hF') (valueC (E.koszulInl M hF hF') m) = 0 :=
  rfl

theorem koszulFst_inr (m : S.cochains M.carrier) :
    valueC (E.koszulFst M hF hF') (valueC (E.koszulInr M hF hF') m) = 0 :=
  rfl

theorem koszulSnd_inr (m : S.cochains M.carrier) :
    valueC (E.koszulSnd M hF hF') (valueC (E.koszulInr M hF hF') m) = m :=
  rfl

theorem koszulFst_total (m : S.cochains (E.koszul M hF hF').carrier) :
    valueC (E.koszulFst M hF hF') (cochainTotal (E.koszul M hF hF') m) =
      E.liftTotal M (valueC (E.koszulFst M hF hF') m) +
        mulC E.fn (signC M.sign (valueC (E.koszulSnd M hF hF') m)) :=
  (congrArg (valueC (LinearMap.fst ℂ _ _)) (E.cochainTotal_koszul M hF hF' m)).trans
    (E.fst_koszulTotal M hF m)

theorem koszulSnd_total (m : S.cochains (E.koszul M hF hF').carrier) :
    valueC (E.koszulSnd M hF hF') (cochainTotal (E.koszul M hF hF') m) =
      E.liftTotal M (valueC (E.koszulSnd M hF hF') m) -
        signC M.sign (E.curvature M hF (valueC (E.koszulFst M hF hF') m)) :=
  (congrArg (valueC (LinearMap.snd ℂ _ _)) (E.cochainTotal_koszul M hF hF' m)).trans
    (E.snd_koszulTotal M hF m)

theorem total_koszulInr (m : S.cochains M.carrier) :
    cochainTotal (E.koszul M hF hF') (valueC (E.koszulInr M hF hF') m) =
      valueC (E.koszulInl M hF hF') (mulC E.fn (signC M.sign m)) +
        valueC (E.koszulInr M hF hF') (E.liftTotal M m) := by
  refine E.koszul_ext ?_ ?_
  · rw [koszulFst_total, koszulFst_inr, koszulSnd_inr, map_zero, zero_add, map_add, koszulFst_inl,
      koszulFst_inr, add_zero]
  · simp only [koszulSnd_total, koszulFst_inr, koszulSnd_inr, map_zero, sub_zero, map_add,
      koszulSnd_inl, zero_add]

theorem koszul_eq_add (m : S.cochains (E.koszul M hF hF').carrier) :
    m = valueC (E.koszulInl M hF hF') (valueC (E.koszulFst M hF hF') m) +
      valueC (E.koszulInr M hF hF') (valueC (E.koszulSnd M hF hF') m) := by
  refine E.koszul_ext ?_ ?_
  · rw [map_add, koszulFst_inl, koszulFst_inr, add_zero]
  · rw [map_add, koszulSnd_inl, koszulSnd_inr, zero_add]

/-! ### Maps to the push-forward -/

section To

variable {N : MixedFactorization S F}

/-- The commutator of an operator with the totals. -/
theorem isFormMap_commutator_to {p : ℤ} {g : S.cochains N.carrier →ₗ[ℂ] S.cochains M.carrier}
    (hg : IsFormMap ⊤ p N.rep N.sign M.rep M.sign g) :
    IsFormMap ⊤ (p + 1) N.rep N.sign M.rep M.sign
      (E.liftTotal M ∘ₗ g - (-1 : ℂ) ^ p • g ∘ₗ cochainTotal N) :=
  hg.commutator (isParityRep_rep N) (isParityRep_rep M) (isHomogeneousFor_top N.homogeneous)
    (E.isHomogeneousFor_liftDiff M)

theorem cochainTotal_sq (hF : F ∈ S.ring) (m : S.cochains N.carrier) :
    cochainTotal N (cochainTotal N m) = mulC ⟨F, hF⟩ m :=
  Subtype.ext (cochainTotal_cochainTotal N m)

/-- An operator that commutes with the totals on the zeros is the first part of a map to the
push-forward. -/
theorem exists_toKoszul {g : S.cochains N.carrier →ₗ[ℂ] S.cochains M.carrier}
    (hg : IsFormMap ⊤ 0 N.rep N.sign M.rep M.sign g)
    (h0 : ∀ m, E.res (E.liftTotal M (g m)) = E.res (g (cochainTotal N m))) :
    ∃ f : N ⟶ E.koszul M hF hF', ∀ m, valueC (E.koszulFst M hF hF') (cochainMap f m) = g m := by
  obtain ⟨k, hk⟩ := E.exists_div (E.liftTotal M ∘ₗ g - g ∘ₗ cochainTotal N) fun m => by
    rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, LinearMap.comp_apply, h0, sub_self]
  have hk' : IsFormMap ⊤ 1 N.rep N.sign M.rep M.sign (mulC E.fn ∘ₗ k) := by
    have h := E.isFormMap_commutator_to hg
    rw [zpow_zero, one_smul] at h
    rwa [show mulC E.fn ∘ₗ k = _ from LinearMap.ext hk]
  let A := valueC (E.koszulInl M hF hF') ∘ₗ g +
    (-1 : ℂ) • valueC (E.koszulInr M hF hF') ∘ₗ (signC M.sign ∘ₗ k)
  have hA : IsFormMap ⊤ 0 N.rep N.sign (E.koszul M hF hF').rep (E.koszul M hF hF').sign A :=
    ((E.isFormMap_koszulInl M hF hF').comp hg).add (((E.isFormMap_koszulInr M hF hF').comp
      (isFormMap_signC_comp hk' (isParityRep_rep M))).smul _)
  have h₁ : ∀ m, valueC (E.koszulFst M hF hF') (A m) = g m := fun m => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, koszulFst_inl, koszulFst_inr, smul_zero, add_zero]
  have h₂ : ∀ m, valueC (E.koszulSnd M hF hF') (A m) = -signC M.sign (k m) := fun m => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, koszulSnd_inl, koszulSnd_inr, zero_add, LinearMap.comp_apply]
    module
  have hH : ∀ m, -k (cochainTotal N m) = E.liftTotal M (k m) - E.curvature M hF (g m) := fun m =>
    E.mulC_fn_injective (by
      rw [map_neg, map_sub, ← E.liftTotal_mulC M E.gradC_fn, hk, hk, mulC_curvature]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, cochainTotal_sq hF, hg.map_mul, map_sub]
      abel)
  refine ⟨homOfCochainMap A hA fun m => E.koszul_ext ?_ ?_, fun m => ?_⟩
  · rw [koszulFst_total, h₁, h₁, h₂, map_neg, signC_signC M.sign_sign, map_neg, hk]
    simp
  · rw [koszulSnd_total, h₁, h₂, h₂, ← map_neg, hH, map_neg, E.liftTotal_signC, neg_neg, map_sub]
  · rw [cochainMap_homOfCochainMap, h₁]

/-- Maps to the push-forward are homotopic once their first parts are so on the zeros. -/
theorem homotopic_of_koszulFst {f f' : N ⟶ E.koszul M hF hF'}
    {h : S.cochains N.carrier →ₗ[ℂ] S.cochains M.carrier}
    (hh : IsFormMap ⊤ (-1) N.rep N.sign M.rep M.sign h)
    (h0 : ∀ m, E.res (valueC (E.koszulFst M hF hF') (cochainMap f m - cochainMap f' m)) =
      E.res (E.liftTotal M (h m) + h (cochainTotal N m))) :
    EquivariantFactorization.homotopic f f' := by
  let d := cochainMap f + (-1 : ℂ) • cochainMap f'
  have hd : IsFormMap ⊤ 0 N.rep N.sign (E.koszul M hF hF').rep (E.koszul M hF hF').sign d :=
    (isFormMap_cochainMap f).add ((isFormMap_cochainMap f').smul _)
  have hd' : ∀ m, d m = cochainMap f m - cochainMap f' m := fun m => by
    rw [LinearMap.add_apply, LinearMap.smul_apply]
    module
  have hdD : ∀ m, d (cochainTotal N m) = cochainTotal (E.koszul M hF hF') (d m) := fun m => by
    rw [hd', hd', cochainMap_cochainTotal, cochainMap_cochainTotal, map_sub]
  let a := valueC (E.koszulFst M hF hF') ∘ₗ d + (-1 : ℂ) • (E.liftTotal M ∘ₗ h -
    (-1 : ℂ) ^ (-1 : ℤ) • h ∘ₗ cochainTotal N)
  have ha : ∀ m, a m = valueC (E.koszulFst M hF hF') (d m) -
      (E.liftTotal M (h m) + h (cochainTotal N m)) := fun m => by
    simp only [a, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]
    module
  obtain ⟨e, he⟩ := E.exists_div a fun m => by
    rw [ha, map_sub, hd', h0, sub_self]
  have he' : IsFormMap ⊤ 0 N.rep N.sign M.rep M.sign (mulC E.fn ∘ₗ e) := by
    rw [show mulC E.fn ∘ₗ e = a from LinearMap.ext he]
    exact ((E.isFormMap_koszulFst M hF hF').comp hd).add ((E.isFormMap_commutator_to hh).smul _)
  let A := valueC (E.koszulInl M hF hF') ∘ₗ h + valueC (E.koszulInr M hF hF') ∘ₗ
    (signC M.sign ∘ₗ e)
  have hA : IsFormMap ⊤ (-1) N.rep N.sign (E.koszul M hF hF').rep (E.koszul M hF hF').sign A :=
    ((E.isFormMap_koszulInl M hF hF').comp hh).add ((E.isFormMap_koszulInr M hF hF').comp
      (isFormMap_signC_comp he' (isParityRep_rep M)))
  have h₁ : ∀ m, valueC (E.koszulFst M hF hF') (A m) = h m := fun m => by
    rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply, koszulFst_inl,
      koszulFst_inr, add_zero]
  have h₂ : ∀ m, valueC (E.koszulSnd M hF hF') (A m) = signC M.sign (e m) := fun m => by
    rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply, koszulSnd_inl,
      koszulSnd_inr, zero_add, LinearMap.comp_apply]
  refine (homotopic_iff f f').2 ⟨A, hA, fun m => ?_⟩
  rw [← hd']
  have key : ∀ m, valueC (E.koszulFst M hF hF') (d m) = valueC (E.koszulFst M hF hF')
      (cochainTotal (E.koszul M hF hF') (A m) + A (cochainTotal N m)) := fun m => by
    rw [map_add, koszulFst_total, h₁, h₁, h₂, signC_signC M.sign_sign, he, ha]
    abel
  let B : S.cochains N.carrier → S.cochains (E.koszul M hF hF').carrier := fun m =>
    d m - (cochainTotal (E.koszul M hF hF') (A m) + A (cochainTotal N m))
  have hB : ∀ m, valueC (E.koszulFst M hF hF') (B m) = 0 := fun m => by
    rw [map_sub, key, sub_self]
  have hBD : cochainTotal (E.koszul M hF hF') (B m) = B (cochainTotal N m) := by
    simp only [B]
    rw [map_sub, map_add, hdD, cochainTotal_sq hF, cochainTotal_sq hF, hA.map_mul]
    abel
  have h₃ := congrArg (valueC (E.koszulFst M hF hF')) hBD
  rw [koszulFst_total, hB, hB, map_zero, zero_add] at h₃
  have h₄ := congrArg (signC M.sign) (E.mulC_fn_injective (h₃.trans (map_zero _).symm))
  rw [signC_signC M.sign_sign, map_zero, map_sub] at h₄
  exact E.koszul_ext (key m) (sub_eq_zero.1 h₄)

end To

/-! ### Maps from the push-forward -/

section From

variable {N : MixedFactorization S F}

theorem ceC_line {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) :
    (ceC (isRationalRep_twistRep (χ := E.line) hρ) : Module.End ℂ (S.cochains W)) = ceC hρ :=
  LinearMap.ext fun m => Subtype.ext (ce_twistRep S m.1)

/-- The commutator of an operator with the totals. -/
theorem isFormMap_commutator_from {p : ℤ} {g : S.cochains M.carrier →ₗ[ℂ] S.cochains N.carrier}
    (hg : IsFormMap ⊤ p (twistRep E.line M.rep) (-M.sign) N.rep N.sign g) :
    IsFormMap ⊤ (p + 1) (twistRep E.line M.rep) (-M.sign) N.rep N.sign
      (cochainTotal N ∘ₗ g - (-1 : ℂ) ^ p • g ∘ₗ E.liftTotal M) := by
  have h := hg.commutator_ceC (E.isParityRep_line (isParityRep_rep M)) (isParityRep_rep N)
  have e : cochainTotal N ∘ₗ g - (-1 : ℂ) ^ p • g ∘ₗ E.liftTotal M =
      (ceC N.rational ∘ₗ g - (-1 : ℂ) ^ p • g ∘ₗ ceC (E.isParityRep_line
        (isParityRep_rep M)).rational) + ((cochainTotal N - ceC N.rational) ∘ₗ g +
          -(-1 : ℂ) ^ p • g ∘ₗ (E.liftTotal M - ceC M.rational)) := by
    rw [E.ceC_line M.rational, LinearMap.sub_comp, LinearMap.comp_sub]
    module
  rw [e]
  exact h.add ((add_comm 1 p ▸ (isFormMap_cochainTotal_sub N).comp hg).add
    ((hg.comp (E.isFormMap_line (E.isFormMap_liftTotal_sub M))).smul _))

theorem cochainTotal_mulC_fn (m : S.cochains N.carrier) :
    cochainTotal N (mulC E.fn m) = mulC E.fn (cochainTotal N m) := by
  rw [cochainTotal, totalC_mulC N.rational N.sign_sign _ N.homogeneous.parity, E.gradC_fn,
    LinearMap.zero_apply, zero_add]

/-- An operator on the line of the equation that commutes with the totals on the zeros is a part of
a map from the push-forward. -/
theorem exists_fromKoszul {g : S.cochains M.carrier →ₗ[ℂ] S.cochains N.carrier}
    (hg : IsFormMap ⊤ 0 (twistRep E.line M.rep) (-M.sign) N.rep N.sign g)
    (h0 : ∀ m, E.res (cochainTotal N (g m)) = E.res (g (E.liftTotal M m))) :
    ∃ f : E.koszul M hF hF' ⟶ N, ∀ m, cochainMap f (valueC (E.koszulInr M hF hF') m) = g m := by
  obtain ⟨k, hk⟩ := E.exists_div (cochainTotal N ∘ₗ g - g ∘ₗ E.liftTotal M) fun m => by
    rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, LinearMap.comp_apply, h0, sub_self]
  have hk' : IsFormMap ⊤ 1 (twistRep E.line M.rep) (-M.sign) N.rep N.sign (mulC E.fn ∘ₗ k) := by
    have h := E.isFormMap_commutator_from hg
    rw [zpow_zero, one_smul] at h
    rwa [show mulC E.fn ∘ₗ k = _ from LinearMap.ext hk]
  let A := g ∘ₗ valueC (E.koszulSnd M hF hF') +
    (k ∘ₗ signC M.sign) ∘ₗ valueC (E.koszulFst M hF hF')
  have hA : IsFormMap ⊤ 0 (E.koszul M hF hF').rep (E.koszul M hF hF').sign N.rep N.sign A :=
    (hg.comp (E.isFormMap_koszulSnd M hF hF')).add
      ((E.isFormMap_comp_signC (isParityRep_rep M) hk').comp (E.isFormMap_koszulFst M hF hF'))
  have hA' : ∀ m, A m = g (valueC (E.koszulSnd M hF hF') m) +
      k (signC M.sign (valueC (E.koszulFst M hF hF') m)) := fun _ => rfl
  have hH : ∀ m, -g (E.curvature M hF m) - k (E.liftTotal M m) = cochainTotal N (k m) := fun m =>
    E.mulC_fn_injective (by
      rw [map_sub, map_neg, ← hg.map_mul, mulC_curvature, ← E.cochainTotal_mulC_fn, hk, hk]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, cochainTotal_sq hF, hg.map_mul, map_sub]
      abel)
  refine ⟨homOfCochainMap A hA fun m => ?_, fun m => ?_⟩
  · rw [hA', hA', koszulFst_total, koszulSnd_total, map_add (cochainTotal N), ← hH,
      map_add (signC M.sign), map_add k, ← mulC_signC, signC_signC M.sign_sign, div_mulC hk', hk,
      E.curvature_signC, E.liftTotal_signC]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, map_neg]
    abel
  · rw [cochainMap_homOfCochainMap, hA', koszulFst_inr, koszulSnd_inr, map_zero, map_zero, add_zero]

/-- Maps from the push-forward are homotopic once they are so on the line of the equation over the
zeros. -/
theorem homotopic_of_koszulInr {f f' : E.koszul M hF hF' ⟶ N}
    {h : S.cochains M.carrier →ₗ[ℂ] S.cochains N.carrier}
    (hh : IsFormMap ⊤ (-1) (twistRep E.line M.rep) (-M.sign) N.rep N.sign h)
    (h0 : ∀ m, E.res (cochainMap f (valueC (E.koszulInr M hF hF') m) -
        cochainMap f' (valueC (E.koszulInr M hF hF') m)) =
      E.res (cochainTotal N (h m) + h (E.liftTotal M m))) :
    EquivariantFactorization.homotopic f f' := by
  let d := cochainMap f + (-1 : ℂ) • cochainMap f'
  have hd : IsFormMap ⊤ 0 (E.koszul M hF hF').rep (E.koszul M hF hF').sign N.rep N.sign d :=
    (isFormMap_cochainMap f).add ((isFormMap_cochainMap f').smul _)
  have hd' : ∀ m, d m = cochainMap f m - cochainMap f' m := fun m => by
    rw [LinearMap.add_apply, LinearMap.smul_apply]
    module
  have hdD : ∀ m, d (cochainTotal (E.koszul M hF hF') m) = cochainTotal N (d m) := fun m => by
    rw [hd', hd', cochainMap_cochainTotal, cochainMap_cochainTotal, map_sub]
  let a := d ∘ₗ valueC (E.koszulInr M hF hF') + (-1 : ℂ) • (cochainTotal N ∘ₗ h -
    (-1 : ℂ) ^ (-1 : ℤ) • h ∘ₗ E.liftTotal M)
  have ha : ∀ m, a m = d (valueC (E.koszulInr M hF hF') m) -
      (cochainTotal N (h m) + h (E.liftTotal M m)) := fun m => by
    simp only [a, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]
    module
  obtain ⟨e, he⟩ := E.exists_div a fun m => by
    rw [ha, map_sub, hd', h0, sub_self]
  have he' : IsFormMap ⊤ 0 (twistRep E.line M.rep) (-M.sign) N.rep N.sign (mulC E.fn ∘ₗ e) := by
    rw [show mulC E.fn ∘ₗ e = a from LinearMap.ext he]
    exact (hd.comp (E.isFormMap_koszulInr M hF hF')).add ((E.isFormMap_commutator_from hh).smul _)
  let A := h ∘ₗ valueC (E.koszulSnd M hF hF') +
    (e ∘ₗ signC M.sign) ∘ₗ valueC (E.koszulFst M hF hF')
  have hA : IsFormMap ⊤ (-1) (E.koszul M hF hF').rep (E.koszul M hF hF').sign N.rep N.sign A :=
    (hh.comp (E.isFormMap_koszulSnd M hF hF')).add
      ((E.isFormMap_comp_signC (isParityRep_rep M) he').comp (E.isFormMap_koszulFst M hF hF'))
  have hA' : ∀ m, A m = h (valueC (E.koszulSnd M hF hF') m) +
      e (signC M.sign (valueC (E.koszulFst M hF hF') m)) := fun _ => rfl
  let B := d + (-1 : ℂ) • (cochainTotal N ∘ₗ A -
    (-1 : ℂ) ^ (-1 : ℤ) • A ∘ₗ cochainTotal (E.koszul M hF hF'))
  have hB : IsFormMap ⊤ 0 (E.koszul M hF hF').rep (E.koszul M hF hF').sign N.rep N.sign B :=
    hd.add ((hA.commutator (isParityRep_rep _) (isParityRep_rep N)
      (isHomogeneousFor_top (E.koszul M hF hF').homogeneous)
      (isHomogeneousFor_top N.homogeneous)).smul _)
  have hB' : ∀ m, B m = d m - (cochainTotal N (A m) + A (cochainTotal (E.koszul M hF hF') m)) :=
    fun m => by
      simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]
      module
  have hBr : ∀ m, B (valueC (E.koszulInr M hF hF') m) = 0 := fun m => by
    rw [hB', total_koszulInr, map_add, hA', hA', hA', koszulFst_inr, koszulSnd_inr, koszulFst_inl,
      koszulSnd_inl, koszulFst_inr, koszulSnd_inr, ← mulC_signC, signC_signC M.sign_sign,
      div_mulC he', he, ha]
    simp only [map_zero, add_zero, zero_add]
    abel
  have hBD : ∀ m, B (cochainTotal (E.koszul M hF hF') m) = cochainTotal N (B m) := fun m => by
    rw [hB', hB', map_sub, map_add, hdD, cochainTotal_sq hF, cochainTotal_sq hF, hA.map_mul]
    abel
  have hBl : ∀ m, B (valueC (E.koszulInl M hF hF') m) = 0 := fun m => E.mulC_fn_injective (by
    have h₁ := hBD (valueC (E.koszulInr M hF hF') (signC M.sign m))
    rwa [total_koszulInr, map_add, hBr, hBr, signC_signC M.sign_sign, valueC_mulC, hB.map_mul,
      map_zero, add_zero, ← map_zero (mulC E.fn)] at h₁)
  refine (homotopic_iff f f').2 ⟨A, hA, fun m => ?_⟩
  rw [← hd', ← sub_eq_zero, ← hB', E.koszul_eq_add m, map_add, hBl, hBr, add_zero]

end From

end FurtherTheory.Equation
