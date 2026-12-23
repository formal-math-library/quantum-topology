/-
The surgeries with coefficients `1` and `-1` on the right-handed trefoil.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.TorusKnotSurgery
import Canon.Lemmas.FurtherTheory.KnotFloer.UnknotSurgery

/-!
# Surgeries on the trefoil

For every complex with the three generators, the gradings and the differential of the right-handed
trefoil the homology of the surgery cone with the coefficient `1` is the tower `T⁺` with its bottom
in degree `-2`, and with the coefficient `-1` the tower with its bottom in degree `0` plus `F` in
degree `-1`.

## Main definitions

* `FurtherTheory.SurgeryCone.IsTrefoil`: the complexes.

## Main results

* `FurtherTheory.SurgeryCone.exists_isTrefoil`: any three generators carry the complex.
* `FurtherTheory.SurgeryCone.exists_equiv_trefoil_one`: coefficient `1`.
* `FurtherTheory.SurgeryCone.exists_equiv_trefoil_neg_one`: coefficient `-1`.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
  KnotFloer.PlusCone
open scoped Polynomial

namespace FurtherTheory.SurgeryCone

variable {G : Type*} {C : KnotComplex G} {g : Fin 3 ≃ G}

/-- The complex `C` is that of the trefoil, its generators numbered by `g`. -/
structure IsTrefoil (C : KnotComplex G) (g : Fin 3 ≃ G) : Prop where
  maslov : ∀ i, C.maslov (g i) = (![0, -1, -2] : Fin 3 → ℤ) i
  alexander : ∀ i, C.alexander (g i) = (![1, 0, -1] : Fin 3 → ℤ) i
  differential : ∀ i, C.differential (single (g i) 1) =
    (![0, single (g 0) (MvPolynomial.X 0) + single (g 2) 1, 0] : Fin 3 → G →₀ Coefficient) i

/-- Any three generators carry the complex of the trefoil. -/
theorem exists_isTrefoil (g : Fin 3 ≃ G) : ∃ C : KnotComplex G, IsTrefoil C g := by
  let e : (Fin 3 →₀ Coefficient) ≃ₗ[Coefficient] (G →₀ Coefficient) := Finsupp.domLCongr g
  have he : ∀ i c, e (single i c) = single (g i) c := Finsupp.domLCongr_single g
  let δ : (G →₀ Coefficient) →ₗ[Coefficient] (G →₀ Coefficient) :=
    e.toLinearMap ∘ₗ trefoilDifferential ∘ₗ e.symm.toLinearMap
  have hδ : ∀ v, δ (e v) = e (trefoilDifferential v) := fun v => by simp [δ]
  have hsupp : ∀ x y, ∀ m ∈ (δ (single x 1) y).support,
      m ∈ (trefoilDifferential (single (g.symm x) 1) (g.symm y)).support := fun x y m hm => by
    obtain ⟨i, rfl⟩ := g.surjective x
    rw [← he, hδ] at hm
    simpa [e] using hm
  refine ⟨{
    differential := δ
    maslov := trefoilComplex.maslov ∘ g.symm
    alexander := trefoilComplex.alexander ∘ g.symm
    finite_generator := Finite.of_equiv _ g
    differential_sq := LinearMap.ext fun v => ?_
    maslov_differential := fun x y m hm => trefoilComplex.maslov_differential _ _ m (hsupp x y m hm)
    alexander_differential := fun x y m hm =>
      trefoilComplex.alexander_differential _ _ m (hsupp x y m hm) },
    fun i => by simp [trefoilComplex], fun i => by simp [trefoilComplex], fun i => ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective v
    have := LinearMap.congr_fun trefoilComplex.differential_sq v
    rw [LinearMap.comp_apply, hδ, hδ]
    exact (congrArg e this).trans (map_zero e)
  · show δ (single (g i) 1) = _
    rw [← he, hδ]
    fin_cases i <;> simp [he, trefoilDifferential]

/-- The differential of the full complex. -/
theorem IsTrefoil.infinityDifferential_eq (h : IsTrefoil C g) (i : Fin 3) (a : ℤ) :
    infinityDifferential C.differential (single (g i, a) 1) =
      (![0, single (g 0, a - 1) 1 + single (g 2, a) 1, 0] : Fin 3 → G × ℤ →₀ ZMod 2) i := by
  have := toInfinity_single_X_pow a 1 (g 0)
  rw [pow_one] at this
  rw [infinityDifferential_single, h.differential]
  fin_cases i <;> simp [toInfinity_single_one, this]

/-- The differential of the bottom elements is that of the trefoil. -/
theorem IsTrefoil.bottomDifferential_apply [Fintype G] (h : IsTrefoil C g) (β : G → ℤ)
    (f : G → ZMod 2) (i : Fin 3) :
    bottomDifferential C β f (g i) = bottomDifferential trefoilComplex (β ∘ g) (f ∘ g) i := by
  classical
  unfold bottomDifferential
  rw [← g.sum_comp]
  refine Finset.sum_congr rfl fun j _ => congrArg (f (g j) * ·) ?_
  rw [h.infinityDifferential_eq, infinityDifferential_trefoil]
  fin_cases j <;> simp [single_apply, g.injective.eq_iff]

/-- What spans the homology of the bottom elements for the trefoil does so for the complex. -/
theorem IsTrefoil.isBottomClass [Fintype G] [DecidableEq G] (h : IsTrefoil C g) {β : G → ℤ}
    {i : Fin 3} (hi : IsBottomClass trefoilComplex (β ∘ g) i) : IsBottomClass C β (g i) := by
  have key : ∀ f, bottomDifferential C β f ∘ g =
      bottomDifferential trefoilComplex (β ∘ g) (f ∘ g) :=
    fun f => funext fun j => h.bottomDifferential_apply β f j
  have hs : (Pi.single (g i) 1 : G → ZMod 2) ∘ g = Pi.single i 1 := funext fun j => by
    simp [Pi.single_apply, g.injective.eq_iff]
  have hinj : ∀ {f f' : G → ZMod 2}, f ∘ g = f' ∘ g → f = f' :=
    fun e => g.surjective.injective_comp_right e
  refine ⟨hinj ?_, fun f hf => hi.2.1 (f ∘ g) ?_, fun f hf => ?_⟩
  · rw [key, hs, hi.1]
    rfl
  · rw [← key, hf, hs]
  · obtain ⟨a, f', hf'⟩ := hi.2.2 (f ∘ g) (by rw [← key, hf]; rfl)
    refine ⟨a, f' ∘ g.symm, hinj (hf'.trans ?_)⟩
    rw [← hs, show f' = (f' ∘ g.symm) ∘ g from funext fun j => by simp, ← key]
    simp [Function.comp_assoc]
    rfl

section Trefoil

variable (h : IsTrefoil C g)
include h

/-- The column of the complex has the homology of the three-sphere. -/
theorem IsTrefoil.hasSphereColumn : HasSphereColumn C := by
  classical
  have := Fintype.ofEquiv _ g
  exact hasSphereColumn_of_isBottomClass (h.isBottomClass (isBottomClass_trefoil_zero rfl))
    (h.maslov 0)

/-- The complex has exactly one flip equivalence up to homotopy. -/
theorem IsTrefoil.hasFlipEquivalence : HasFlipEquivalence C := by
  classical
  have := Fintype.ofEquiv _ g
  refine SurgeryFormula.hasFlipEquivalence h.hasSphereColumn (hasSphereRow_of_isBottomClass
    (h.isBottomClass (i := 2) (isBottomClass_trefoil_two ?_)) ?_)
  · simp [h.alexander]
  · simp [h.alexander, h.maslov]

/-- Every `A⁺ₛ` is a bare tower with its bottom in degree `-2 Vₛ`. -/
theorem IsTrefoil.exists_isSphereClass (s : ℤ) :
    ∃ c, ((aTower C s).shift
      (-(2 * if 1 ≤ s then 0 else if s = 0 then 1 else -s))).IsSphereClass c := by
  classical
  have := Fintype.ofEquiv _ g
  rcases lt_or_ge s 1 with hs | hs
  · refine exists_isSphereClass_of_isBottomClass
      (h.isBottomClass (i := 2) (isBottomClass_trefoil_two ?_)) ?_ <;>
      simp [h.alexander, h.maslov] <;> [skip; split_ifs] <;> omega
  · refine exists_isSphereClass_of_isBottomClass
      (h.isBottomClass (i := 0) (isBottomClass_trefoil_zero ?_)) ?_ <;>
      simp [h.alexander, h.maslov] <;> omega

/-- The numbers `Vₛ`. -/
theorem IsTrefoil.vee_eq (s : ℤ) : vee C s = if 1 ≤ s then 0 else if s = 0 then 1 else -s := by
  obtain ⟨c, hc⟩ := h.exists_isSphereClass s
  have := two_mul_vee_eq h.hasSphereColumn hc
  omega

/-- **The surgery with coefficient `1` on the trefoil.**  The homology of the cone is the tower `T⁺`
with its bottom in degree `-2`. -/
theorem exists_equiv_trefoil_one (hC : HasFlipEquivalence C) :
    ∃ Φ : coneHomology C hC id 1 ≃ₗ[(ZMod 2)[X]] TowerModule,
      ∀ k x, x ∈ coneHomologyDegree C hC id 1 k ↔ (Module.AEval'.of _).symm (Φ x) ∈
        supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (-1 + (n : ℤ)) = k} := by
  obtain ⟨P, hσ⟩ := exists_towerCone_one h.hasSphereColumn h.exists_isSphereClass
  have hlab : ∀ n R, n ∈ P.labels R ↔
      1 ≤ n ∧ P.σ n ≤ R ∨ n = 0 ∧ -1 ≤ R ∨ n ≤ -1 ∧ P.σ (n + 1) ≤ R := fun n R => by
    have h0 := hσ 0
    have hs := P.σ_succ n
    rw [id] at hs
    show -vee C n ≤ R - P.σ n ↔ _
    rw [h.vee_eq]
    rcases (by omega : 1 ≤ n ∨ n = 0 ∨ n ≤ -1) with hn | rfl | hn
    · rw [if_pos hn]; omega
    · norm_num at h0 ⊢; omega
    · rw [if_neg (by omega), if_neg (by omega)]; omega
  have hnonneg : ∀ n, 0 ≤ P.σ n := fun n => by
    have := hσ n
    rcases le_or_gt n 0 with hn | hn <;> nlinarith
  refine P.exists_equiv_tower hC (n₀ := 0) (fun R => ⟨|R| + 3, ?_⟩) (fun R => ?_)
    (fun R n hn => ?_) ((hlab 0 _).2 (by omega)) (fun R n hn hR => ?_) fun R n hn hR => ?_
  · have h1 := le_abs_self R
    have := abs_nonneg R
    have := hσ (|R| + 3)
    nlinarith
  · refine (Set.finite_Icc (-(|R| + 3)) (|R| + 3)).subset fun n hn => ?_
    have h0 := abs_nonneg R
    have h1 := le_abs_self R
    have := hσ n
    have := hσ (n + 1)
    rcases (hlab n R).1 hn with h | h | h
    · constructor <;> nlinarith
    · constructor <;> omega
    · constructor <;> nlinarith
  · have := hnonneg n
    have := hnonneg (n + 1)
    have := (hlab n R).1 hn
    omega
  · have := (hlab _ _).1 hR
    omega
  · have := (hlab _ _).1 hR
    omega

/-- **The surgery with coefficient `-1` on the trefoil.**  The homology of the cone is `T⁺ ⊕ F` with
the bottom of the tower in degree `0` and the other summand in degree `-1`. -/
theorem exists_equiv_trefoil_neg_one (hC : HasFlipEquivalence C) :
    ∃ Φ : coneHomology C hC id (-1) ≃ₗ[(ZMod 2)[X]]
        Module.AEval' (lowering (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl)
          fun _ : Fin 1 => none)),
      ∀ k x, x ∈ coneHomologyDegree C hC id (-1) k ↔
        (Module.AEval'.of _).symm (Φ x) ∈ supported (ZMod 2) (ZMod 2)
          {i | Sum.elim (fun n : ℕ => 2 * (n : ℤ)) ![-1] i = k} := by
  classical
  obtain ⟨P, hσ⟩ := exists_towerCone_neg_one h.hasSphereColumn h.exists_isSphereClass
  have hs : ∀ n, P.σ (n + 1) = P.σ n + -n := P.σ_succ
  have hlab : ∀ n R, n ∈ P.labels R ↔
      1 ≤ n ∧ P.σ (n + 1) ≤ R ∨ n = 0 ∧ -1 ≤ R ∨ n ≤ -1 ∧ P.σ n ≤ R := fun n R => by
    have h0 := hσ 0
    have hs := hs n
    show -vee C (-n) ≤ R - P.σ n ↔ _
    rw [h.vee_eq]
    rcases (by omega : 1 ≤ n ∨ n = 0 ∨ n ≤ -1) with hn | rfl | hn
    · rw [if_neg (by omega), if_neg (by omega)]; omega
    · norm_num at h0 ⊢; omega
    · rw [if_pos (by omega)]; omega
  have h0 : P.σ 0 = 0 := by have := hσ 0; omega
  have h1 : P.σ 1 = 0 := by have := hσ 1; omega
  have hmax : IsGreatest (Set.range P.σ) 0 := ⟨⟨0, h0⟩, by
    rintro _ ⟨n, rfl⟩
    have := hσ n
    rcases le_or_gt n 0 with hn | hn <;> nlinarith⟩
  have hzero : ∀ R, ∀ f ∈ P.balanced R, ∀ n, n = 0 ∧ R = -1 ∨ f n = 0 := fun R f hf n => by
    refine or_iff_not_imp_left.2 fun hn => ?_
    by_contra hne
    have hup : 0 ≤ n → ¬ P.σ (n + 1) ≤ R := fun hn h => hne <| P.eq_zero_of_up hf fun m hm => by
      have := hσ (n + 1)
      have := hσ (m + 1)
      nlinarith
    have hdown : n ≤ 0 → ¬ P.σ n ≤ R := fun hn h => hne <| P.eq_zero_of_down hf fun m hm => by
      have := hσ n
      have := hσ m
      nlinarith
    rcases (hlab n R).1 (by_contra fun h => hne (hf.1 n h)) with h | ⟨rfl, h⟩ | h
    · exact hup (by omega) h.2
    · exact hdown le_rfl (by omega)
    · exact hdown (by omega) h.2
  have hbasis : P.IsLevelBasis (fun _ : Fin 1 => none) ![-1] fun _ => single 0 1 := by
    refine ⟨fun i => ⟨fun n hn => ?_, fun n hn => ?_⟩, fun i => ⟨fun n hn => ?_, fun j hj => by
      simp at hj⟩, fun R a ha ha0 => ?_, fun R f hf => ?_⟩
    · refine single_eq_of_ne fun e => hn ?_
      subst e
      exact (hlab 0 _).2 (by simp)
    · have hn' : P.σ (n + 1) ≤ -1 := by simpa using hn
      rw [single_eq_of_ne, single_eq_of_ne] <;> intro e
      · rw [e, h0] at hn'
        omega
      · rw [e, zero_add, h1] at hn'
        omega
    · refine single_eq_of_ne fun e => ?_
      subst e
      have := (hlab 0 _).1 hn
      simp at this
    · refine Finsupp.ext fun i => ?_
      have := DFunLike.congr_fun ha0 0
      rw [linearCombination_apply_of_subset (Finset.subset_univ _)] at this
      simpa [Subsingleton.elim i 0] using this
    · refine ⟨single 0 (f 0), fun i hi => ?_, Finsupp.ext fun n => ?_⟩
      · have hne : f 0 ≠ 0 := fun h0 => by simp [h0] at hi
        exact ((hzero R f hf 0).resolve_right hne).2.symm ▸ (by simp [Subsingleton.elim i 0])
      · rw [linearCombination_single, Finsupp.smul_apply, single_apply]
        rcases eq_or_ne 0 n with rfl | hn
        · simp
        · simpa [hn] using (hzero R f hf n).resolve_left fun h => hn h.1.symm
  obtain ⟨Φ, hΦ⟩ := P.exists_equiv_of_isGreatest hC hmax hbasis
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_reverse C hC
  refine ⟨Ψ.symm.trans Φ, fun k x => ?_⟩
  have h := hΨ (k - 1) (Ψ.symm x)
  rw [LinearEquiv.apply_symm_apply, sub_add_cancel] at h
  rw [← h, hΦ]
  have hset : {i | Sum.elim (fun n : ℕ => 2 * (0 + (n : ℤ)) - 1)
      (fun i => 2 * (![-1] : Fin 1 → ℤ) i) i = k - 1} =
        {i | Sum.elim (fun n : ℕ => 2 * (n : ℤ)) ![-1] i = k} := by
    ext i
    rcases i with n | i
    · simp
    · fin_cases i
      simp
      omega
  rw [hset]
  rfl

end Trefoil

end FurtherTheory.SurgeryCone
