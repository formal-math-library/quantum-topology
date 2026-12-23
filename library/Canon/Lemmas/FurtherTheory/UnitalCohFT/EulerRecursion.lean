/-
The recursion for the R-matrix of a homogeneous semisimple theory.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.HomogeneityWeights
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Givental.Target
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Smooth

/-!
# The recursion of the Euler field

In genus zero the product's derivative along the Euler field's value `r` reads off the linear
term of the `R`-matrix and gives `μ = δ/2 + [r, R⁻¹_1]`.  The coefficient of `ψ₁^k` on smooth
curves of large genus with two points, where the classes `κ` and `ψ` are free, then gives one
equation for each power, and inverting the series gives `[r, R_{k+1}] + (μ - δ/2 + k) R_k = 0`.
When `r` is a multiple of the unit this leaves the topological theories with `μ = 0` and `δ = 0`.

## Main results

* `apply_eq_commutator`: the first step, in the frame of idempotents.
* `invCoeff_recursion`, `coeff_recursion`: the recursions; `mu_eq_commutator`: the step `k = 0`.
* `isHomogeneous_smul_unit_iff`: the case of a multiple of the unit.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.CohFT

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- The coordinates of a product. -/
theorem coord_mul (f : Frame F) (u w : V) : f.coord (F.mul u w) = f.coord u * f.coord w := by
  funext a
  have h := F.pairing_mul_eq u w (f.basis a)
  rw [f.pairing_eq, f.threePoint_eq, Finset.sum_eq_single a, Finset.sum_eq_single a] at h
  · simp only [Frame.coord_basis, if_true, mul_one] at h
    exact mul_left_cancel₀ (f.theta_ne_zero a) (h.trans (by rw [Pi.mul_apply]; ring))
  all_goals intros; simp_all [Frame.coord_basis]

/-- The pairing with an idempotent. -/
theorem pairing_basis (f : Frame F) (x : V) (a : Fin f.rank) :
    F.pairing x (f.basis a) = f.theta a * f.coord x a := by
  rw [f.pairing_eq, Fintype.sum_eq_single a fun b hb => by simp [Frame.coord_basis, hb]]
  simp [Frame.coord_basis]

variable {R : RMatrix F.pairing} {Θ : M.ClassFamily V}
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
  (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))

include hΘ hΩ

open Classical in
/-- **Four idempotents, the first unlike the others**: in the integral over `M(0, 4)` only
`ψ₁` on the smooth curve can survive, and does when the other three are equal. -/
theorem integral_four_eq (hM : M.IsDeligneMumford) (f : Frame F) (c : Fin 4 → Fin f.rank)
    (hc : ∀ l, l ≠ 0 → c l ≠ c 0) :
    M.integral 0 4 (F.omega 0 4 fun l => f.basis (c l)) =
      if c 2 = c 1 ∧ c 3 = c 1 then
        f.theta (c 1) * f.coord (R.invCoeff 1 (f.basis (c 0))) (c 1) else 0 := by
  have Hx := intersectionFacts_of_isDeligneMumford hM
  have H := Hx.toIntegralFacts
  have hω : ∀ g n, 2 < 2 * g + n → f.HasTQFTValues g n := Hx.hasTQFTValues f
  have hst : 2 < 2 * 0 + (1 + 3) := by norm_num
  let v : Fin (1 + 3) → V := fun l => f.basis (c l)
  let Γ₀ := smoothGraph 0 (1 + 3) hst
  let top : Γ₀.Slot → Fin (3 * 0 + (1 + 3) - 2) := fun s =>
    ⟨if s = Sum.inl 0 then 1 else 0, by split_ifs <;> omega⟩
  let i₀ : Fin Γ₀.numEdges × Bool → Fin f.rank := fun p => Fin.elim0 (show Fin 0 from p.1)
  let eq3 : Prop := c 2 = c 1 ∧ c 3 = c 1
  -- all but one summand vanish, and all of them unless the last three vectors agree
  have hzero : ∀ (Γ : StableGraph 0 (1 + 3)) (k : Γ.Slot → Fin (3 * 0 + (1 + 3) - 2)) j,
      ¬(HEq Γ Γ₀ ∧ HEq k top ∧ eq3) →
      graphSummand (N := 3 * 0 + (1 + 3) - 2) f.basis R Θ v Γ k j = 0 := by
    intro Γ k j hne
    by_cases hover : ∃ w, 3 * Γ.genus w + Γ.valence w - 3 < ∑ a, (k (Γ.slot w a) : ℕ)
    · obtain ⟨w, hw⟩ := hover
      exact graphSummand_eq_zero_of_lt f.basis H hΘ v Γ k j w hw
    push Not at hover
    have hdim := sum_dim_of_genus_zero Γ
    have hsum : ∑ s, (k s : ℕ) + Γ.numEdges ≤ 1 := by
      have := Finset.sum_le_sum fun w (_ : w ∈ univ) => hover w
      rw [sum_slots Γ fun s => (k s : ℕ)] at this
      omega
    have hmixed : ∀ x y : Fin (1 + 3), c x ≠ c y → Γ.legVertex y = Γ.legVertex x →
        (k (.inl x) : ℕ) = 0 → (k (.inl y) : ℕ) = 0 →
        graphSummand (N := 3 * 0 + (1 + 3) - 2) f.basis R Θ v Γ k j = 0 := fun x y hxy hv hx hy =>
      graphSummand_eq_zero_of_mixed f.basis H hΘ v Γ k j f hω hv hx hy fun p => by
        simp only [v, Frame.coord_basis]
        by_cases hp : p = c x
        · exact Or.inr (if_neg fun h => hxy (hp.symm.trans h))
        · exact Or.inl (if_neg hp)
    have htwo : ∀ s t, s ≠ t → (k s : ℕ) ≠ 0 → (k t : ℕ) = 0 := fun s t hst' hs => by
      have h2 := Finset.add_le_sum (f := fun s => (k s : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s) (Finset.mem_univ t) hst'
      omega
    by_cases hE : Γ.numEdges = 0
    · obtain rfl := eq_smoothGraph hst Γ hE
      by_cases h0 : (k (.inl 0) : ℕ) = 0
      · by_cases h1 : (k (.inl 1) : ℕ) = 0
        · exact hmixed 0 1 (hc 1 (by decide)).symm rfl h0 h1
        · exact hmixed 0 2 (hc 2 (by decide)).symm rfl h0
            (htwo _ _ (by simp) h1)
      · have hz : ∀ y, y ≠ 0 → (k (.inl y) : ℕ) = 0 := fun y hy =>
          htwo _ _ (fun h => hy (Sum.inl_injective h).symm) h0
        by_cases heq : eq3
        · refine absurd ⟨HEq.rfl, heq_of_eq (funext fun s => Fin.ext ?_), heq⟩ hne
          rcases s with y | p
          · by_cases hy : y = 0
            · subst hy
              have := (k (.inl 0)).2
              simp [top]
              omega
            · simpa [top, hy] using hz y hy
          · exact Fin.elim0 (show Fin 0 from p.1)
        · rcases not_and_or.1 heq with h2 | h3
          · exact hmixed 1 2 (Ne.symm h2) rfl (hz 1 (by decide)) (hz 2 (by decide))
          · exact hmixed 1 3 (Ne.symm h3) rfl (hz 1 (by decide)) (hz 3 (by decide))
    · obtain ⟨x₀, hx₀, hv₀⟩ := exists_leg_ne Γ (by omega) 0
      have hz : ∀ s, (k s : ℕ) = 0 := fun s => by
        have := Finset.single_le_sum (f := fun s => (k s : ℕ)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ s)
        omega
      exact hmixed 0 x₀ (hc x₀ hx₀).symm hv₀ (hz _) (hz _)
  refine (Frame.integral_omega_eq H R hst hΩ f.basis v).trans ?_
  show ∑ Γ : StableGraph 0 (1 + 3), (Γ.weight : ℂ) *
    ∑ k, ∑ j, graphSummand (N := 3 * 0 + (1 + 3) - 2) f.basis R Θ v Γ k j = _
  rw [Finset.sum_eq_single Γ₀ ?_ (by simp),
    Finset.sum_eq_single top ?_ (by simp),
    Fintype.sum_eq_single i₀ fun j hj =>
      (hj (funext fun p => Fin.elim0 (show Fin 0 from p.1))).elim]
  · have hw : (Γ₀.weight : ℂ) = 1 := by simp [Γ₀, StableGraph.weight, smoothGraph]
    rw [hw, one_mul]
    by_cases heq : eq3
    · have hv : v = fun a => if a = 0 then f.basis (c 0) else f.basis (c 1) := funext fun a => by
        obtain ⟨h2, h3⟩ := heq
        fin_cases a <;> simp [v, h2, h3]
      obtain ⟨pt⟩ := Hx.pathConnectedSpace_zero_three.nonempty
      rw [if_pos heq, hv, graphSummand_smooth_top H f hω R hΘ 1 hst,
        integral_psiClass_zero_pow hM (forgetFacts_of_isDeligneMumford hM) pt, mul_one]
    · rw [if_neg heq, hzero Γ₀ top i₀ fun h => heq h.2.2]
  · exact fun k _ hk => Finset.sum_eq_zero fun j _ =>
      hzero Γ₀ k j fun h => hk (eq_of_heq h.2.1)
  · exact fun Γ _ hΓ => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun j _ => hzero Γ k j fun h => hΓ (eq_of_heq h.1)

variable {μ : Module.End ℂ V} {δ : ℂ} {r : V}

/-- **The first step of the recursion**: `μ` is `δ/2` and the commutator of multiplication by
`r` with the linear term of `R⁻¹`. -/
theorem apply_eq_commutator (hM : M.IsDeligneMumford) (f : Frame F)
    (hF : F.IsHomogeneous μ δ r) (x : V) :
    f.coord (μ x) = (δ / 2) • f.coord x + f.coord r * f.coord (R.invCoeff 1 x) -
      f.coord (R.invCoeff 1 (F.mul r x)) := by
  have Hx := intersectionFacts_of_isDeligneMumford hM
  have : Nonempty (M.space 0 3) := Hx.pathConnectedSpace_zero_three.nonempty
  obtain ⟨pt⟩ := Hx.pathConnectedSpace_zero_three.nonempty
  -- diagonal entries come from the pairing
  have hdiag : ∀ a, f.coord (μ (f.basis a)) a = δ / 2 := fun a => by
    have h := pairing_operator_add hM hF (f.basis a) (f.basis a)
    rw [F.pairing_isSymm.eq (f.basis a) (μ _), pairing_basis, pairing_basis, Frame.coord_basis,
      if_pos rfl] at h
    exact mul_left_cancel₀ (f.theta_ne_zero a) (by linear_combination h / 2)
  -- off the diagonal they are four-point numbers
  have hoff : ∀ a b, a ≠ b → f.coord (μ (f.basis b)) a =
      (f.coord r a - f.coord r b) * f.coord (R.invCoeff 1 (f.basis b)) a := by
    intro a b hab
    set I : V →ₗ[ℂ] ℂ := (M.integral 0 4).comp
      ((F.omega 0 4).toLinearMap ![f.basis b, f.basis a, f.basis a, 0] (Fin.last 3)) with hI
    have hIv : ∀ y, I y = M.integral 0 4 (F.omega 0 4 ![f.basis b, f.basis a, f.basis a, y]) :=
      fun y => by
        rw [hI, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
        congr 2
        funext i; fin_cases i <;> simp [Function.update]
    have hIc : ∀ p, p ≠ b → I (f.basis p) =
        if p = a then f.theta a * f.coord (R.invCoeff 1 (f.basis b)) a else 0 := fun p hp => by
      have e : ![f.basis b, f.basis a, f.basis a, f.basis p] =
          fun l => f.basis (![b, a, a, p] l) := funext fun l => by fin_cases l <;> rfl
      rw [hIv, e, integral_four_eq hΘ hΩ hM f ![b, a, a, p] (fun l hl => by
        fin_cases l <;> simp_all)]
      simp
    have hI1 : I F.unit = 0 := by
      rw [hIv, omega_four_unit hM, Hx.toIntegralFacts.eq_zero (by norm_num)
        (isPureDegree_smul_one _) (by norm_num)]
    have hIb : I (f.basis b) = -(f.theta a * f.coord (R.invCoeff 1 (f.basis b)) a) := by
      rw [f.map_eq_sum_coord I F.unit, Fintype.sum_eq_add b a (Ne.symm hab)] at hI1
      · simp only [f.coord_unit, one_mul, hIc a hab, if_true] at hI1
        linear_combination hI1
      · rintro p ⟨hpb, hpa⟩
        rw [hIc p hpb, if_neg hpa, mul_zero]
    obtain ⟨β, hβ'⟩ := Exists.intro _ (Supplements.isHomogeneous_iff_isPushforward.1 hF 0 3
      (by norm_num) ![f.basis b, f.basis a, f.basis a])
    have e : Fin.snoc (α := fun _ => V) ![f.basis b, f.basis a, f.basis a] r =
        ![f.basis b, f.basis a, f.basis a, r] := funext fun i => by fin_cases i <;> rfl
    rw [e] at hβ'
    have hβv := pairing_mul_defect hM hF _ _ _ hβ'
    have hnum := hβ' 1
    rw [map_one, mul_one, mul_one, hβv, map_smul, Hx.toIntegralFacts.integral_one, smul_eq_mul,
      mul_one, ← hIv, f.map_eq_sum_coord I r, Fintype.sum_eq_add b a (Ne.symm hab)] at hnum
    · rw [hIb, hIc a hab, if_pos rfl, pairing_basis] at hnum
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, coord_mul, Pi.mul_apply,
        Frame.coord_basis, if_neg hab, zero_mul, if_true, mul_one] at hnum
      have hba : f.coord (μ (F.mul (f.basis b) (f.basis a))) a = 0 := by
        have : F.mul (f.basis b) (f.basis a) = 0 := f.coord.injective (funext fun p => by
          simp only [coord_mul, Pi.mul_apply, Frame.coord_basis, map_zero, Pi.zero_apply]
          split_ifs with h1 h2 <;> simp_all)
        rw [this, map_zero, map_zero, Pi.zero_apply]
      rw [hba] at hnum
      exact mul_left_cancel₀ (f.theta_ne_zero a) (by linear_combination hnum)
    · rintro p ⟨hpb, hpa⟩
      rw [hIc p hpb, if_neg hpa, mul_zero]
  suffices key : ∀ a, ∀ y, f.coord (μ y) a = δ / 2 * f.coord y a +
      f.coord r a * f.coord (R.invCoeff 1 y) a - f.coord (R.invCoeff 1 (F.mul r y)) a from
    funext fun a => by simpa using key a x
  intro a y
  have hlin : ∀ φ : V →ₗ[ℂ] V, ∀ y, f.coord (φ y) a =
      ∑ p, f.coord y p * f.coord (φ (f.basis p)) a := fun φ y =>
    f.map_eq_sum_coord ((LinearMap.proj a).comp (f.coord.toLinearMap.comp φ)) y
  rw [hlin μ y, hlin (R.invCoeff 1) y, hlin (R.invCoeff 1) (F.mul r y), Finset.mul_sum]
  have hy : δ / 2 * f.coord y a = ∑ p, if p = a then δ / 2 * f.coord y p else 0 := by simp
  rw [hy, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coord_mul, Pi.mul_apply]
  by_cases hp : p = a
  · subst hp
    rw [if_pos rfl, hdiag]
    ring
  · rw [if_neg hp, hoff a p (Ne.symm hp)]
    ring

/-- **The step `k = 0`**: `μ - δ/2` is the commutator of `R₁` with multiplication by `r`. -/
theorem mu_eq_commutator (hM : M.IsDeligneMumford) (f : Frame F)
    (hF : F.IsHomogeneous μ δ r) (x : V) :
    μ x - (δ / 2) • x = PowerSeries.coeff 1 R.series (F.mul r x) -
      F.mul r (PowerSeries.coeff 1 R.series x) := f.coord.injective <| by
  rw [map_sub, map_sub, map_smul, apply_eq_commutator hΘ hΩ hM f hF x, invCoeff_one]
  simp only [LinearMap.neg_apply, map_neg, coord_mul, mul_neg]
  abel

/-- **The recursion for `S = R⁻¹`**: `k S_k + [r, S_{k+1}] - S_k (μ - δ/2) = 0`. -/
theorem invCoeff_recursion (hM : M.IsDeligneMumford) (hfree : HasFreeClasses M) (f : Frame F)
    (hF : F.IsHomogeneous μ δ r) (k : ℕ) (v : V) :
    (k : ℂ) • R.invCoeff k v + F.mul r (R.invCoeff (k + 1) v) -
        R.invCoeff (k + 1) (F.mul r v) - R.invCoeff k (μ v) + (δ / 2) • R.invCoeff k v = 0 := by
  have Hx := intersectionFacts_of_isDeligneMumford hM
  have hC := gluingCalculus_of_isDeligneMumford hM
  obtain ⟨G, z, φ, hφ⟩ := exists_isStableCoefficient_of_free hM hfree.exists_free (k + 1)
  obtain ⟨pt⟩ := Hx.pathConnectedSpace_zero_three.nonempty
  have := Hx.subsingleton_zero_three
  have := hφ.lt
  have hG2 : 2 < 2 * G + 2 := by omega
  have heq : ∀ j, j + 1 ≤ k + 1 → ∀ x w, _ := fun j hj x w =>
    hφ.homogeneity_eq Hx hM hC.toPsiGluingFacts (forgetFacts_of_isDeligneMumford hM)
      (strataFacts_of_isDeligneMumford hM) pt f hΘ hΩ (pullback_sectionMap_omega_zero f hG2 pt)
      (pullback_sectionMap_omega_one f hG2 pt) hF (k := j) hj x w
  set y := R.invCoeff k v with hy
  refine eq_zero_of_tqftValue_two f G fun w => ?_
  have hk := heq k le_rfl v w
  have h0 := heq 0 (by omega) y w
  have hhv : ∀ x, f.handleVector 0 ![x, r] = F.mul r x := fun x => f.coord.injective <| by
    rw [coord_handleVector_two, coord_mul, mul_comm]
  have hμ := apply_eq_commutator hΘ hΩ hM f hF y
  simp only [homogeneityValue_eq_sum, invCoeff_zero, Module.End.one_apply, Nat.cast_zero,
    zero_mul, zero_add, f.tqftValue_two, Finset.mul_sum, ← Finset.sum_add_distrib, hhv,
    ← hy] at hk h0 ⊢
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hk h0
  refine (Eq.trans ?_ (sub_eq_zero.2 (hk.trans h0.symm)))
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hμa : f.coord (μ y) a = δ / 2 * f.coord y a + f.coord r a * f.coord (R.invCoeff 1 y) a -
      f.coord (R.invCoeff 1 (F.mul r y)) a := by rw [hμ]; simp
  simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    coord_mul, Pi.mul_apply, hμa]
  ring

/-- **The recursion of the Euler field**: `[r, R_{k+1}] + (μ - δ/2 + k) R_k = 0`. -/
theorem coeff_recursion (hM : M.IsDeligneMumford) (hfree : HasFreeClasses M) (f : Frame F)
    (hF : F.IsHomogeneous μ δ r) : ∀ (k : ℕ) (x : V),
    F.mul r (PowerSeries.coeff (k + 1) R.series x) -
        PowerSeries.coeff (k + 1) R.series (F.mul r x) +
      (μ (PowerSeries.coeff k R.series x) +
        ((k : ℂ) - δ / 2) • PowerSeries.coeff k R.series x) = 0 := by
  let L : Module.End ℂ V := mulRight F r
  have hL : ∀ x, L x = F.mul r x := fun x => by rw [mulRight_apply, mul_comm' hM]
  let E : ℕ → Module.End ℂ V := fun k => PowerSeries.coeff k R.series
  let S : ℕ → Module.End ℂ V := R.invCoeff
  let X : ℕ → Module.End ℂ V := fun k =>
    L * E (k + 1) - E (k + 1) * L + (μ + ((k : ℂ) - δ / 2) • 1) * E k
  suffices hX : ∀ k, X k = 0 from fun k x => by
    have := LinearMap.congr_fun (hX k) x
    simpa [X, E, hL, add_smul, sub_smul] using this
  -- `S` times the claim telescopes
  have hstep : ∀ p q, S p * X q = (S p * L * E (q + 1) - S (p + 1) * L * E q) +
      (L * (S (p + 1) * E q) - S p * E (q + 1) * L) + ((p + q : ℕ) : ℂ) • (S p * E q) := by
    intro p q
    have hm : S p * μ = L * S (p + 1) - S (p + 1) * L + ((p : ℂ) + δ / 2) • S p :=
      LinearMap.ext fun x => by
        have h := invCoeff_recursion hΘ hΩ hM hfree f hF p x
        simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, hL, add_smul, S]
        linear_combination (norm := module) -h
    simp only [X, mul_add, add_mul, mul_sub, ← mul_assoc, hm, mul_smul_comm,
      smul_mul_assoc, one_mul, sub_mul, Nat.cast_add, add_smul, sub_smul]
    abel
  have hSE : ∀ k, ∑ p ∈ antidiagonal k, S p.1 * E p.2 = if k = 0 then 1 else 0 :=
    sum_invCoeff_mul_coeff R
  have hsum : ∀ k, ∑ p ∈ antidiagonal k, S p.1 * X p.2 = 0 := by
    intro k
    have hS0 : S 0 = 1 := invCoeff_zero R
    have hE0 : E 0 = 1 := coeff_zero_series R
    have hk1 := hSE (k + 1)
    have hk2 := hSE (k + 1)
    rw [Finset.Nat.sum_antidiagonal_succ, if_neg (Nat.succ_ne_zero k), hS0, one_mul] at hk1
    rw [Finset.Nat.sum_antidiagonal_succ', if_neg (Nat.succ_ne_zero k), hE0, mul_one] at hk2
    have ha : ∑ p ∈ antidiagonal k, S p.1 * L * E (p.2 + 1) -
        ∑ p ∈ antidiagonal k, S (p.1 + 1) * L * E p.2 = S (k + 1) * L * -1 + L * E (k + 1) := by
      have h1 := Finset.Nat.sum_antidiagonal_succ (n := k) (f := fun p => S p.1 * L * E p.2)
      have h2 := Finset.Nat.sum_antidiagonal_succ' (n := k) (f := fun p => S p.1 * L * E p.2)
      simp only [hS0, hE0, one_mul, mul_one] at h1 h2
      rw [mul_neg, mul_one]
      linear_combination (norm := abel) h1 - h2
    have hb : ∑ p ∈ antidiagonal k, L * (S (p.1 + 1) * E p.2) -
        ∑ p ∈ antidiagonal k, S p.1 * E (p.2 + 1) * L = S (k + 1) * L - L * E (k + 1) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, eq_neg_of_add_eq_zero_right hk1,
        eq_neg_of_add_eq_zero_right hk2]
      simp [sub_eq_add_neg, add_comm]
    have hc : ∑ p ∈ antidiagonal k, ((p.1 + p.2 : ℕ) : ℂ) • (S p.1 * E p.2) = 0 := by
      rw [Finset.sum_congr rfl fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hp],
        ← Finset.smul_sum, hSE]
      split_ifs with h <;> simp [h]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha, hb, hc]
    rw [mul_neg, mul_one]
    abel
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := hsum k
    rw [Finset.sum_eq_single (0, k)] at h
    · simpa [S, invCoeff_zero] using h
    · rintro ⟨p, q⟩ hp hne
      have hpq : p + q = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have : p ≠ 0 := fun h => hne (by subst h; simp at hpq; simp [hpq])
      rw [ih q (by omega), mul_zero]
    · exact fun hn => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k)) hn

omit hΘ hΩ

/-- The part of degree zero is the whole of a class killed by half the degree. -/
theorem eq_degreeZero_of_halfDegree_eq_zero {X : Type 1} [TopologicalSpace X]
    {x : ComplexCohomology X} (h : ComplexCohomology.halfDegree X x = 0) :
    ComplexCohomology.degreeZero X x = x := by
  have hc : ∀ (k : ℕ) (x : ComplexCohomology X),
      DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) k (ComplexCohomology.halfDegree X x) =
        ((k : ℂ) / 2) • DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) k x := by
    intro k x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]
    | of l a =>
      rw [← DirectSum.lof_eq_of ℂ, ComplexCohomology.halfDegree, DirectSum.toModule_lof]
      simp only [LinearMap.smul_apply, map_smul, ComplexCohomology.of]
      by_cases hlk : l = k
      · subst hlk; rfl
      · have h0 : DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) k
            (DirectSum.lof ℂ ℕ (singularCohomologyB ℂ X ℂ) l a) = 0 :=
          (DirectSum.component.of ℂ _ _ _).trans (dif_neg hlk)
        simp [h0]
  refine DirectSum.ext_component ℂ fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact DirectSum.component.lof_self ℂ 0 _
  · have h' := hc k x
    rw [h, map_zero] at h'
    have hx : DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) k x = 0 :=
      (smul_eq_zero.1 h'.symm).resolve_left
        (div_ne_zero (Nat.cast_ne_zero.2 hk.ne') two_ne_zero)
    rw [hx]
    exact (DirectSum.component.of ℂ _ _ _).trans (dif_neg hk.ne)

/-- **A multiple of the unit as the Euler field's value**: a semisimple theory is homogeneous
exactly when it is topological, `μ = 0` and `δ = 0`. -/
theorem isHomogeneous_smul_unit_iff (hM : M.IsDeligneMumford) [Nontrivial V]
    (hs : F.IsSemisimple) (c : ℂ) :
    F.IsHomogeneous μ δ (c • F.unit) ↔
      μ = 0 ∧ δ = 0 ∧ ∀ g n, 2 < 2 * g + n → F.omega g n = F.degreeZero.omega g n := by
  have Hx := intersectionFacts_of_isDeligneMumford hM
  refine ⟨fun hF => ?_, ?_⟩
  · obtain ⟨f⟩ := exists_frame Hx.pathConnectedSpace_zero_three hs
    have hμ : μ = 0 := f.basis.ext fun i => f.coord.injective <| funext fun a => by
      have h := congrArg f.coord (apply_mul hM hF (f.basis i) (f.basis i))
      have hP : F.mul (f.basis i) (f.basis i) = f.basis i := f.coord.injective <| funext fun p => by
        rw [coord_mul, Pi.mul_apply, Frame.coord_basis]
        split_ifs <;> simp
      rw [hP, map_add, coord_mul, coord_mul] at h
      have ha := congrFun h a
      simp only [Pi.add_apply, Pi.mul_apply, Frame.coord_basis] at ha
      simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply]
      split_ifs at ha
      · linear_combination -ha
      · simpa using ha
    subst hμ
    have hδ : δ = 0 := by
      by_contra hδ
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      refine hx (F.pairing_nondegenerate.2 x fun u => ?_)
      have h := pairing_operator_add hM hF u x
      simp only [LinearMap.zero_apply, map_zero, add_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hδ
    refine ⟨rfl, hδ, fun g n h => MultilinearMap.ext fun v => ?_⟩
    have he := homogeneity_apply hF h v (β := 0) (isPushforward_zero_smul_unit hM F c h v)
    rw [hδ] at he
    have h0 : ∀ i, F.omega g n (Function.update v i 0) = 0 := fun i =>
      (F.omega g n).map_coord_zero i (Function.update_self i _ v)
    simp only [LinearMap.zero_apply, h0, Finset.sum_const_zero, mul_zero, zero_smul,
      add_zero] at he
    exact (eq_degreeZero_of_halfDegree_eq_zero he).symm
  · rintro ⟨rfl, rfl, htop⟩
    refine Supplements.isHomogeneous_iff_isPushforward.2 fun g n h v => ?_
    obtain ⟨a, ha⟩ : IsPureDegree 0 (F.omega g n v) := by
      rw [htop g n h]
      exact isPureDegree_degreeZero _
    have h0 : ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) = 0 := by
      rw [ha, ComplexCohomology.halfDegree, ComplexCohomology.of, DirectSum.toModule_lof]
      simp
    have hz : ∀ i, F.omega g n (Function.update v i 0) = 0 := fun i =>
      (F.omega g n).map_coord_zero i (Function.update_self i _ v)
    simpa [h0, hz] using isPushforward_zero_smul_unit hM F c h v

end FurtherTheory.CohFT

end
