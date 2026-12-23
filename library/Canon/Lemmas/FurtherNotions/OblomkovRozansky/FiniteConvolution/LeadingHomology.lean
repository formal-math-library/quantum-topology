import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.GradedContraction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Reduction

/-!
# Finite homology of the leading part

If the leading part of a factorization has finite-dimensional homology and keeps a finite grading
whose levels the other parts raise, then it contracts to a finite sum of characters.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_leadingContraction`: the contraction.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open FurtherTheory FurtherTheory.EquivariantSplitting

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {M : MixedFactorization (configurationSpace n 2) (potential n)}

theorem exists_leadingContraction (hG : ∀ g, M.rep (g, 1, 1) = 1) {base : Module.End ℂ M.carrier}
    (hbase : ∀ v, base (base v) = 0) (hodd : ∀ v, base (M.sign v) = -M.sign (base v))
    (hdeg : ∀ s v, base (M.rep (strongIncl _ n 2 s) v) =
      (s.2.2.2 : ℂ) • M.rep (strongIncl _ n 2 s) (base v))
    {E : Submodule ℂ M.carrier} [FiniteDimensional ℂ E]
    (hE : ∀ v, base v = 0 → ∃ e ∈ E, ∃ u, v = e + base u) {ι : Type*} [Fintype ι]
    {π : ι → Module.End ℂ M.carrier} (hπ : CompleteOrthogonalIdempotents π) (level : ι → ℕ)
    (hrep : ∀ a h v, π a (M.rep h v) = M.rep h (π a v))
    (hsign : ∀ a v, π a (M.sign v) = M.sign (π a v)) (hcomm : ∀ a v, π a (base v) = base (π a v))
    (htotal : ∀ T (z : ConfigPoint n 2), z.X = 0 → ∀ k, ∀ v ∈ levelSpace π level k,
      (cochainTotal M (constC v)).1 T z ∈ levelSpace π level k)
    (hempty : ∀ (z : ConfigPoint n 2) k, ∀ v ∈ levelSpace π level k,
      (cochainTotal M (constC v)).1 ∅ (scale 0 z) - base v ∈ levelSpace π level (k + 1))
    (hsingle : ∀ a (z z' : ConfigPoint n 2) k, ∀ v ∈ levelSpace π level k,
      (cochainTotal M (constC v)).1 {a} (scale 0 z) -
        (cochainTotal M (constC v)).1 {a} (scale 0 z') ∈ levelSpace π level (k + 1)) :
    ∃ (m : ℕ) (ψ : Fin m → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ) (q : Fin m → ℕ),
      Nonempty (LeadingContraction M ψ q) := by
  have hτ : ∀ (s : StrongGroup (GL (Fin n) ℂ) n 2) v,
      M.rep (strongIncl _ n 2 s) v = M.generatorAction (s.2, 1) v := fun s v => by
    rw [EquivariantFactorization.generatorAction, signedAction_one_right]
    have e : strongIncl _ n 2 s = (s.1, 1, 1) * torusIncl (GL (Fin n) ℂ) n 2 s.2 :=
      Prod.ext (mul_one _).symm (one_mul _).symm
    rw [e, map_mul, hG, one_mul]
    rfl
  have hσ : ∀ v, M.sign v = M.generatorAction (1, -1) v := fun v => by
    rw [EquivariantFactorization.generatorAction, signedAction_neg_one, map_one, one_mul]
  have hτ' : ∀ (s : ScaledTorus n 2) v, M.generatorAction (s, -1) v =
      M.rep (strongIncl _ n 2 (1, s)) (M.sign v) := fun s v => by
    rw [EquivariantFactorization.generatorAction, signedAction_neg_one]
    rfl
  let c : ScaledTorus n 2 × ℤˣ →* ℂˣ := (degreeCharacter n 2 1)⁻¹
  have hc₁ : ∀ s, (c (s, 1) : ℂ) = s.2.2 := fun s => by simp [c, degreeCharacter]
  have hc₂ : ∀ s, (c (s, -1) : ℂ) = -s.2.2 := fun s => by simp [c, degreeCharacter]
  have hc : ∀ x v, base (M.generatorAction x v) = (c x : ℂ) • M.generatorAction x (base v) := by
    rintro ⟨s, u⟩ v
    obtain rfl | rfl := Int.units_eq_one_or u
    · rw [hc₁, ← hτ (1, s), ← hτ (1, s), hdeg]
    · rw [hc₂, hτ', hτ', hdeg, hodd, map_neg, smul_neg, neg_smul]
  obtain ⟨m, χ, r, i, p, h, hi, hp, hh, hpi, hhi, hph, hhh, hDi, hDh, hri, hpr, hhπ⟩ :=
    exists_graded_contraction M.iSup_weightVectors_generatorAction hbase c hc hE hπ
      (fun a ⟨s, u⟩ v => by
        obtain rfl | rfl := Int.units_eq_one_or u
        · rw [← hτ (1, s), ← hτ (1, s), hrep]
        · rw [hτ', hτ', hrep, hsign]) hcomm
  let ψ (j : Fin m) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
    (χ j).comp ((MonoidHom.inl _ _).comp (MonoidHom.snd _ _))
  let q (j : Fin m) : ℕ := if χ j (1, -1) = 1 then 0 else 1
  have hq : ∀ j, (χ j (1, -1) : ℂ) = (-1) ^ q j := fun j => by
    have h : χ j (1, -1) * χ j (1, -1) = 1 := by
      rw [← map_mul, Prod.mk_mul_mk, one_mul, neg_mul_neg, one_mul]
      exact map_one _
    by_cases h' : χ j (1, -1) = 1
    · simp [q, h']
    · have := (Units.ext_iff.1 h)
      rw [Units.val_mul, Units.val_one, mul_self_eq_one_iff] at this
      simpa [q, h'] using this.resolve_left fun e => h' (Units.ext e)
  refine ⟨m, ψ, q, ⟨{
    incl := i
    proj := p
    homotopy := h
    base := base
    filtration := levelSpace π level
    length := Finset.univ.sup level + 1
    level := level ∘ r
    isDegreeMap_incl := ⟨fun w => ?_, fun s w => ?_⟩
    isDegreeMap_proj := ⟨fun w => funext fun j => ?_, fun s w => funext fun j => ?_⟩
    isDegreeMap_homotopy := ⟨fun w => ?_, fun s w => ?_⟩
    proj_incl := hpi
    homotopy_incl := hhi
    proj_homotopy := hph
    homotopy_homotopy := hhh
    base_incl := hDi
    base_homotopy := hDh
    filtration_zero := levelSpace_zero level
    filtration_length := levelSpace_length hπ level
    antitone := levelSpace_antitone level
    incl_mem := fun j => ?_
    le_level := fun k v hv j hj => ?_
    homotopy_mem := fun k v hv => ?_
    total_mem := htotal
    total_sub_base_mem := hempty
    total_sub_total_mem := hsingle }⟩⟩
  · rw [zpow_zero, one_smul]
    refine LinearMap.congr_fun ((Pi.basisFun ℂ (Fin m)).ext fun j => ?_ :
      M.sign ∘ₗ i = i ∘ₗ diagSign q) w
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, diagSign_single, map_smul,
      hσ, hi, hq]
  · rw [zpow_zero, one_smul]
    refine LinearMap.congr_fun ((Pi.basisFun ℂ (Fin m)).ext fun j => ?_ :
      i ∘ₗ diagRep ψ (strongIncl _ n 2 s) = M.rep (strongIncl _ n 2 s) ∘ₗ i) w
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, diagRep_single, map_smul,
      hτ, hi, strongProj_strongIncl]
    rfl
  · rw [zpow_zero, one_smul, hσ, hp, hq, diagSign_apply]
  · rw [zpow_zero, one_smul, hτ, hp, diagRep_apply, strongProj_strongIncl]
    rfl
  · rw [hσ w, hh, hc₂, hσ]
    simp
  · rw [hτ, hh, hc₁, hτ, zpow_neg_one]
  · refine mem_levelSpace.2 fun a ha => ?_
    rw [← hri, ← Module.End.mul_apply, hπ.ortho fun e => ha.ne (congrArg level e),
      LinearMap.zero_apply]
  · by_contra! h
    exact hj (by rw [← hpr, mem_levelSpace.1 hv _ h, map_zero, Pi.zero_apply])
  · exact mem_levelSpace.2 fun a ha => by rw [← hhπ, mem_levelSpace.1 hv a ha, map_zero]

end FurtherNotions.OblomkovRozansky
