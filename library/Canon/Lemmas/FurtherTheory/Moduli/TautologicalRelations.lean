/-
The relations of the tautological classes on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaZero

/-!
# Relations of the tautological classes

On Deligne–Mumford data `ψ_i` is minus the self-intersection of the `i`-th section of the
forgetful map `φ`, and push-forward by the integral pairing turns this into the relations among
`ψ_i`, `κ_j`, `φ` and the classes `D_i` of the sections.

## Main results

* `FurtherTheory.Moduli.psiClass_mul_sectionClass`: `ψ_i D_i = 0` and `ψ_{n+1} D_i = 0`.
* `FurtherTheory.Moduli.exists_psiClass_pow_succ`: `ψ_i^k = φ^*ψ_i^k + σ_{i*}ψ_i^{k-1}`.
* `FurtherTheory.Moduli.isPushforward_forget_psiClass_pow_succ`: `κ_j = φ^*κ_j + ψ_{n+1}^j`.
* `FurtherTheory.Moduli.kappa_glueSep`, `FurtherTheory.Moduli.kappa_glueNonsep`: `κ_j` is primitive.
* `FurtherTheory.Moduli.kappa_zero`: `κ₀ = 2g - 2 + n`.
* `FurtherTheory.Moduli.pushforward_forget_apply_eq_zero`: forgetting lowers degrees by two.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.Moduli

variable {M : ModuliIntersectionData.{1}}

/-- The pairing of every stable space has no kernel. -/
theorem integral_pairing (hM : M.IsDeligneMumford) (g n : ℕ) (h : 2 < 2 * g + n)
    (a : ComplexCohomology (M.space g n)) (ha : ∀ c, M.integral g n (a * c) = 0) : a = 0 :=
  eq_zero_of_integral_mul hM h ha

/-- Push-forwards by forgetting exist. -/
theorem exists_pushforward_forget (hM : M.IsDeligneMumford) (g n : ℕ) (h : 2 < 2 * g + n)
    (α : ComplexCohomology (M.space g (n + 1))) :
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β :=
  exists_isPushforward_space hM h _ _ α

/-- The sections are right inverses of the forgetful map. -/
theorem forget_comp_section (hM : M.IsDeligneMumford) {g m : ℕ} (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) :
    (M.forget h).comp (sectionMap M i pt) = ContinuousMap.id _ :=
  (forgetFacts_of_isDeligneMumford hM).forget_sectionMap g m h i pt

/-- `ψ_i D_i = 0` and `ψ_{n+1} D_i = 0` for the class `D_i` of a section. -/
theorem psiClass_mul_sectionClass (hM : M.IsDeligneMumford) {g m : ℕ} (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    M.psiClass i.castSucc * D = 0 ∧ M.psiClass (Fin.last (m + 1)) * D = 0 :=
  have := subsingleton_space_zero_three hM
  psiClass_mul_eq_zero (psiGluingFacts_of_isDeligneMumford hM) h
    (integral_pairing hM g (m + 2) (by omega)) i pt hD

/-- `ψ_i^k = φ^*ψ_i^k + σ_{i*}ψ_i^{k-1}` for positive `k`. -/
theorem exists_psiClass_pow_succ (hM : M.IsDeligneMumford) {g m : ℕ} (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) (j : ℕ) :
    ∃ E, IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2))
        (M.psiClass i ^ j) E ∧
      M.psiClass i.castSucc ^ (j + 1) =
        ComplexCohomology.pullback (M.forget h) (M.psiClass i ^ (j + 1)) + E := by
  obtain ⟨D, hD, hpsi⟩ := exists_sectionClass hM h i pt
  have hz := (psiClass_mul_sectionClass hM h i pt hD).1
  refine ⟨D * (-D) ^ j, ?_, ?_⟩
  · have := IsPushforward.projection hD ((-D) ^ j)
    rwa [one_mul, map_pow, map_neg, ← hpsi] at this
  · have hp := (forgetFacts_of_isDeligneMumford hM).psiClass_castSucc g m h i pt D hD
    rw [map_pow, show ComplexCohomology.pullback (M.forget h) (M.psiClass i) =
      M.psiClass i.castSucc - D from eq_sub_of_add_eq hp.symm,
      sub_pow_succ_of_mul_eq_zero hz ((commute_psiClass M _ D).eq.symm.trans hz) j,
      pow_succ' (-D), neg_mul]
    abel

/-- `κ_j = φ^*κ_j + ψ_{n+1}^j`. -/
theorem isPushforward_forget_psiClass_pow_succ (hM : M.IsDeligneMumford) {g n : ℕ}
    (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1)) (j : ℕ)
    {κ : ComplexCohomology (M.space g n)}
    (hκ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (j + 1)) κ) :
    IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
      (M.psiClass (Fin.last (n + 1)) ^ (j + 1))
      (ComplexCohomology.pullback (M.forget h) κ + M.psiClass (Fin.last n) ^ j) := by
  have := subsingleton_space_zero_three hM
  obtain ⟨e, -⟩ := id hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  have hpush := exists_pushforward_forget hM
  rw [eq_kappaClass M h (integral_pairing hM g n h) hκ,
    pullback_forget_kappaClass hM (psiGluingFacts_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM) ((e 0 3).symm (StableNodalCurve.Moduli.mk B)) h hpush
      (integral_pairing hM) j, sub_add_cancel]
  exact isPushforward_kappaClass M h' (hpush g (n + 1) h' _)

/-- `κ_j` pulls back to the sum of the two classes along separating gluing. -/
theorem kappa_glueSep (hM : M.IsDeligneMumford) {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) (j : ℕ) {κ : ComplexCohomology (M.space g n)}
    {κ₁ : ComplexCohomology (M.space g₁ (n₁ + 1))} {κ₂ : ComplexCohomology (M.space g₂ (n₂ + 1))}
    (hκ : IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (j + 1)) κ)
    (hκ₁ : IsPushforward (M.forget hs₁) (M.integral g₁ (n₁ + 2)) (M.integral g₁ (n₁ + 1))
      (M.psiClass (Fin.last (n₁ + 1)) ^ (j + 1)) κ₁)
    (hκ₂ : IsPushforward (M.forget hs₂) (M.integral g₂ (n₂ + 2)) (M.integral g₂ (n₂ + 1))
      (M.psiClass (Fin.last (n₂ + 1)) ^ (j + 1)) κ₂) :
    ComplexCohomology.pullback (M.glueSep h h').hom κ =
      ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          κ₁ +
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          κ₂ := by
  have := subsingleton_space_zero_three hM
  rw [eq_kappaClass M hs (integral_pairing hM g n hs) hκ,
    eq_kappaClass M hs₁ (integral_pairing hM g₁ (n₁ + 1) hs₁) hκ₁,
    eq_kappaClass M hs₂ (integral_pairing hM g₂ (n₂ + 1) hs₂) hκ₂]
  exact pullback_glueSep_kappaClass (exists_pushforward_forget hM)
    (psiGluingFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) j h h' hs₁
    hs₂

/-- `κ_j` pulls back to itself along non-separating gluing. -/
theorem kappa_glueNonsep (hM : M.IsDeligneMumford) {g g' n : ℕ} (h : g' + 1 = g)
    (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2)) (j : ℕ)
    {κ : ComplexCohomology (M.space g n)} {κ' : ComplexCohomology (M.space g' (n + 2))}
    (hκ : IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (j + 1)) κ)
    (hκ' : IsPushforward (M.forget hs') (M.integral g' (n + 3)) (M.integral g' (n + 2))
      (M.psiClass (Fin.last (n + 2)) ^ (j + 1)) κ') :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom κ = κ' := by
  have := subsingleton_space_zero_three hM
  rw [eq_kappaClass M hs (integral_pairing hM g n hs) hκ,
    eq_kappaClass M hs' (integral_pairing hM g' (n + 2) hs') hκ']
  exact pullback_glueNonsep_kappaClass (exists_pushforward_forget hM) (integral_pairing hM)
    (psiGluingFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) j h hs'

/-- The push-forward of `ψ_{n+1}` along the forgetful map is `2g - 2 + n`. -/
theorem kappa_zero (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n)) ((2 * (g : ℂ) - 2 + n) • 1) := by
  have h0 := isPushforward_kappaClass (j := 0) M h (exists_pushforward_forget hM g n h _)
  rwa [pow_succ, pow_zero, one_mul, kappaClass_zero_eq hM (psiGluingFacts_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) h] at h0

/-- Push-forward by forgetting a point lowers degrees by two. -/
theorem pushforward_forget_apply_eq_zero (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n)
    {k : ℕ} (a : singularCohomologyB ℂ (M.space g (n + 1)) ℂ k)
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (ComplexCohomology.of k a) β) {l : ℕ} (hl : l + 2 ≠ k) : β l = 0 := by
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have := subsingleton_space_zero_three hM
    rcases Nat.eq_zero_or_pos l with rfl | hl'
    · obtain ⟨e, -, -, -, -, -, hint, -, -⟩ := id hM
      obtain ⟨B, -⟩ := exists_threePointedSphere
      obtain ⟨p⟩ : Nonempty (M.space 0 3) := ⟨(e 0 3).symm (StableNodalCurve.Moduli.mk B)⟩
      have h1 := hβ 1
      rw [map_one, mul_one, mul_one, (hint 0 4 (by omega)).1 k a (by omega),
        eq_valueAt_smul_one p β, map_smul,
        (integralFacts_of_isDeligneMumford hM).integral_one, smul_eq_mul, mul_one] at h1
      rw [eq_valueAt_smul_one p β, h1, zero_smul, DirectSum.zero_apply]
    · have := subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ (M.space 0 3) ℂ
        hl'.ne'
      exact Subsingleton.elim _ _
  · obtain ⟨e, -, -, -, -, -, hint, -, -⟩ := id hM
    obtain ⟨hT, hC, weight, chart, hA, hI⟩ := exists_isOrbifoldAtlas_space hM h hd
    rw [hI] at hβ
    exact hA.isPushforward_apply_eq_zero hd
      (n := 2 * (3 * g + (n + 1) - 3))
      (fun j hj b => (hint g (n + 1) (by omega)).1 j b hj) hβ (by omega)

end FurtherTheory.Moduli
