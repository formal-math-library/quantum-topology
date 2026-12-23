/-
Intersection data on the spaces of stable curves are unique up to isomorphism.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.IntersectionData
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Transfer

/-!
# Uniqueness of the intersection data of the Deligne–Mumford spaces

If the spaces and gluing maps of some intersection data are those of stable curves, an identification
takes the forgetful maps, the integrals and the classes `ψ_i` to the ones of the definite data.

## Main results

* `FurtherTheory.DeligneMumford.exists_equiv_data`.
-/

open ModuliIntersectionData AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli)

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ Moduli g n} {g n : ℕ}

/-- The identification with the spaces of stable curves respects relabelling. -/
theorem map_relabel (he : M.GluesStableCurves e) (σ : Equiv.Perm (Fin n)) (x : M.space g n) :
    e g n (M.relabel σ x) = relabel σ (e g n x) := by
  have h := DFunLike.congr_fun ((existsUnique_relabel (g := g) σ).unique
    (y₁ := ⟨fun y => e g n (M.relabel σ ((e g n).symm y)), by fun_prop⟩)
    (he.1 g n σ) (existsUnique_relabel σ).choose_spec.1) (e g n x)
  rw [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] at h
  exact h

/-- The identification with the spaces of stable curves respects separating gluing. -/
theorem map_glueSep (he : M.GluesStableCurves e) {g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)) :
    e g n (M.glueSep h h' (x, y)) = glueSep h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y) := by
  have hu := DFunLike.congr_fun ((existsUnique_glueSep h h').unique
    (y₁ := ⟨fun z => e g n (M.glueSep h h' ((e g₁ (n₁ + 1)).symm z.1, (e g₂ (n₂ + 1)).symm z.2)),
      by fun_prop⟩)
    (fun Cs C hC => he.2.1 (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) g n h h' Cs C hC)
    (existsUnique_glueSep h h').choose_spec.1) (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y)
  rw [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hu
  exact hu

/-- The identification with the spaces of stable curves respects the sections. -/
theorem map_pointSection (he : M.GluesStableCurves e) {m : ℕ} (i : Fin (m + 1))
    (sphere : M.space 0 3) (x : M.space g (m + 1)) :
    e g (m + 2) (M.pointSection i sphere x) = pointSection i (e g (m + 1) x) := by
  rw [pointSection_apply i (e 0 3 sphere), ← map_relabel he, ← map_glueSep he, ← map_relabel he]
  rfl

/-- The integral over the orbifold is unique, whichever identification is used. -/
theorem integral_comp_eq (hI : 2 < 2 * g + n → IsOrbifoldIntegral (e g n) (M.integral g n)) :
    (M.integral g n).comp
      (ComplexCohomology.pullback ⟨e g n, (e g n).continuous⟩).toLinearMap = data.integral g n := by
  by_cases h : 2 < 2 * g + n
  · refine (existsUnique_integral g n).unique ⟨fun k a hk => ?_, fun φ C hφ => ?_⟩
      (existsUnique_integral g n).choose_spec.1
    · exact (congrArg (M.integral g n) (singularCohomologyRingMap_of ℂ _ k a)).trans
        ((hI h).1 k _ hk)
    · exact StableMappingClass.CountsPoint.map_homeomorph (e g n) ((hI h).2 φ C hφ)
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 h)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact Subsingleton.elim (α := ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ) _ _

/-- The integral over a product of the spaces is unique, whichever identification is used. -/
theorem productIntegral_comp_eq {N : ℕ} (gs ns : Fin N → ℕ)
    (hP : ∀ a : ∀ i, ComplexCohomology (M.space (gs i) (ns i)),
      M.productIntegral gs ns (List.ofFn fun i => ComplexCohomology.pullback
        ⟨fun x : ∀ i, M.space (gs i) (ns i) => x i, continuous_apply i⟩ (a i)).prod =
          ∏ i, M.integral (gs i) (ns i) (a i))
    (hI : ∀ g n, (M.integral g n).comp
      (ComplexCohomology.pullback ⟨e g n, (e g n).continuous⟩).toLinearMap = data.integral g n) :
    (M.productIntegral gs ns).comp (ComplexCohomology.pullback
      ⟨fun (y : ∀ i, M.space (gs i) (ns i)) i => e (gs i) (ns i) (y i), by fun_prop⟩).toLinearMap =
        data.productIntegral gs ns := by
  have hu := existsUnique_integratesCrossProducts gs ns fun i =>
    (existsUnique_integral (gs i) (ns i)).choose_spec.1
  refine hu.unique (fun a => ?_) hu.choose_spec.1
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn]
  refine (congrArg (fun F => M.productIntegral gs ns (List.ofFn F).prod) (funext fun i => ?_)).trans
    ((hP fun i => ComplexCohomology.pullback ⟨e (gs i) (ns i), (e (gs i) (ns i)).continuous⟩
      (a i)).trans (Finset.prod_congr rfl fun i _ => DFunLike.congr_fun (hI _ _) (a i)))
  exact (singularCohomologyRingMap_map ℂ _ _ (a i)).trans (singularCohomologyRingMap_map ℂ
    (⟨e (gs i) (ns i), (e (gs i) (ns i)).continuous⟩ : C(M.space (gs i) (ns i), _))
    ⟨fun x : ∀ i, M.space (gs i) (ns i) => x i, continuous_apply i⟩ (a i)).symm

/-- **The data on the spaces of stable curves are unique up to isomorphism.** -/
theorem exists_equiv_data (M : ModuliIntersectionData.{1}) (h : ∃ e, M.GluesStableCurves e) :
    ∃ e : ∀ g n, M.space g n ≃ₜ Moduli g n, M.GluesStableCurves e ∧
      (∀ {g n : ℕ} (Γ : StableGraph g n) x,
        e g n (M.glueGraph Γ x) = data.glueGraph Γ fun v => e _ _ (x v)) ∧
      (∀ {g n : ℕ} (hs : 2 < 2 * g + n) x,
        e g n (M.forget hs x) = data.forget hs (e g (n + 1) x)) ∧
      (∀ (g n : ℕ) x, M.integral g n (ComplexCohomology.pullback ⟨e g n, (e g n).continuous⟩ x) =
        data.integral g n x) ∧
      (∀ {N : ℕ} (gs ns : Fin N → ℕ) x, M.productIntegral gs ns (ComplexCohomology.pullback
        ⟨fun y v => e (gs v) (ns v) (y v), by fun_prop⟩ x) = data.productIntegral gs ns x) ∧
      ∀ {g n : ℕ} (i : Fin n), M.psiClass i =
        ComplexCohomology.pullback ⟨e g n, (e g n).continuous⟩ (data.psiClass i) := by
  obtain ⟨e, he, hΓ, hf, hI, hP, hψ⟩ := M.of_stableCurves h
  have hi (g n : ℕ) := integral_comp_eq (e := e) (hI g n)
  refine ⟨e, he, fun {g n} Γ x => ?_, fun {g n} hs x => ?_, fun g n => DFunLike.congr_fun (hi g n),
    fun {N} gs ns => ?_, fun {g n} i => ?_⟩
  · have h := DFunLike.congr_fun ((existsUnique_glueGraph Γ).unique
      (y₁ := ⟨fun y => e g n (M.glueGraph Γ fun v => (e _ _).symm (y v)), by fun_prop⟩)
      (hΓ g n Γ) (existsUnique_glueGraph Γ).choose_spec.1) fun v => e _ _ (x v)
    simp only [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] at h
    exact h
  · have h := DFunLike.congr_fun ((existsUnique_forget hs).unique
      (y₁ := ⟨fun y => e g n (M.forget hs ((e g (n + 1)).symm y)), by fun_prop⟩)
      (hf g n hs) (existsUnique_forget hs).choose_spec.1) (e g (n + 1) x)
    rw [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] at h
    exact h
  · exact DFunLike.congr_fun (productIntegral_comp_eq gs ns (hP gs ns) hi)
  · by_cases hs : 2 < 2 * g + n
    swap
    · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hs)
      have := (e g n).toEquiv.isEmpty
      exact (subsingleton_cohomology_of_isEmpty (X := M.space g n)).elim _ _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
    obtain ⟨B, -⟩ := exists_threePointedSphere
    obtain ⟨D, hD, hc⟩ := hψ g m i ((e 0 3).symm (.mk B)) hs
    have hD' := StableMappingClass.IsPushforward.map_homeomorph (e g (m + 1)) (e g (m + 2))
      (map_pointSection he i ((e 0 3).symm (.mk B))) hD
    rw [hi, hi] at hD'
    refine hc.trans ?_
    rw [psiClass_data_eq hD', map_neg, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg (fun f => -ComplexCohomology.pullback f D) (ContinuousMap.ext fun x => ?_)
    exact ((e g (m + 2)).symm_apply_eq.2 (map_pointSection he i _ x).symm).symm

end FurtherTheory.DeligneMumford
