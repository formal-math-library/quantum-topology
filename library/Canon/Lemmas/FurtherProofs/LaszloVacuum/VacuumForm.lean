/-
Local functions of the values of vacua that are values of one vacuum.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Cocycle
import Canon.Lemmas.FurtherProofs.LaszloLoops.Words
import Canon.Lemmas.FurtherProofs.LaszloVacuum.LocalForm
import Canon.Lemmas.FurtherProofs.LaszloVacuum.PowerModule

/-!
# Functions of the values of vacua

An analytic function of the values of finitely many linear forms of level `K` at the vectors of the
words near a given word, homogeneous of the degree that makes it a function of level `k` and
polynomial of bounded degree along `exp (b E t⁻¹)`, is given by one linear form of level `k`.  If
the given forms are vacua then so is this one.

## Main results

* `LaszloVacuum.exists_dual_of_values`.
-/

noncomputable section

open CFT CFT.Propagation FarTopology.ConformalBlocks FlatConnection LaszloLoops LieAlgebra
  LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module QuantumRep.SUn Topology
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {N : ℕ} (hN : 2 ≤ N) (K : ℕ)

/-- The root loops are locally nilpotent on the vacuum module. -/
theorem exists_vacuumRep_rootLoop_pow_eq_zero (i j : Fin N) (h : i ≠ j) (m : ℤ)
    (u : vacuumModule hN K) :
    ∃ k, ((vacuumRep hN K).toLieHom (rootLoop _ _ i j h m) ^ k) u = 0 :=
  slRep_rootLoop_pow_apply_eq_zero hN _ i j h m u

/-- The product of the exponentials of the root loops of a word. -/
theorem wordFlow_eq_seriesOperator (w : List (RootFactor N)) (u : vacuumModule hN K) :
    wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) w u =
      seriesOperator hN K (w.map monomialFactor) u := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [List.map_cons, seriesOperator, LinearEquiv.trans_apply, ← ih, wordFlow, End.mul_apply]
    refine LinearMap.congr_fun (locExp_congr ?_ _ (exists_vacuumRep_pow_eq_zero hN K
      (monomialFactor f).1.2 (monomialFactor f).2)) _
    have h : (monomialFactor f).2 = f.2.2 • HahnSeries.single f.2.1 (1 : ℂ) := by
      ext n
      rw [monomialFactor, HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
      simp
    rw [h, ← TensorProduct.smul_tmul', map_smul, map_smul]
    rfl

/-- The vector of a word that is composed of two. -/
theorem loopOrbitVector_append (w a : List (RootFactor N)) :
    loopOrbitVector hN K (w ++ a) = seriesOperator hN K (w.map monomialFactor)
      (wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) a
        (slHighestVector hN (vacuumWeight hN K))) := by
  rw [loopOrbitVector_eq, ← wordFlow_eq_seriesOperator, ← wordFlow_eq_seriesOperator,
    wordFlow_append]
  rfl

/-- The place of the highest root matrix `E`, in the first row and the last column. -/
def highestRoot : {p : Fin N × Fin N // p.1 ≠ p.2} :=
  ⟨(⟨0, by omega⟩, ⟨N - 1, by omega⟩), fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega⟩

variable {K}

/-- **Functions of the values of vacua.**  An analytic function of the values of finitely many forms
of level `K` at the vectors of words near `w₀`, homogeneous of the degree that makes it a function
of level `k` and polynomial of bounded degree along `exp (b E t⁻¹)`, is given by a form of level
`k`, which is a vacuum if the given forms are vacua. -/
theorem exists_dual_of_values {k : ℕ} {ι : Type} [Fintype ι]
    (φ : ι → Dual ℂ (vacuumModule hN K)) (w₀ : List (RootFactor N)) {O : Set (ι → ℂ)}
    (hO : IsOpen O) {G : (ι → ℂ) → ℂ} (hG : ∀ z ∈ O, AnalyticAt ℂ G z) {c : ℂ}
    (hc : ∀ z ∈ O, fderiv ℂ G z z = c * G z) (hℓ : (K : ℂ) * c = k)
    (h₀ : (fun r => φ r (loopOrbitVector hN K w₀)) ∈ O) (d : ℕ)
    (hdeg : ∀ a, (fun r => φ r (loopOrbitVector hN K (w₀ ++ a))) ∈ O → ∃ P : Polynomial ℂ,
      P.natDegree ≤ d ∧ ∀ᶠ b in 𝓝 (0 : ℂ), (G fun r =>
        φ r (loopOrbitVector hN K (w₀ ++ (a ++ [(highestRoot hN, -1, b)])))) = P.eval b) :
    ∃ ψ : Dual ℂ (vacuumModule hN k),
      (∀ a : List (RootFactor N), ∀ᶠ τ in 𝓝 (0 : ℂ),
        ψ (loopOrbitVector hN k (w₀ ++ a.map fun f => (f.1, f.2.1, τ * f.2.2))) = G fun r =>
          φ r (loopOrbitVector hN K (w₀ ++ a.map fun f => (f.1, f.2.1, τ * f.2.2)))) ∧
      ∀ {g : ℕ} (h : SurfaceGroupExtension g →* SL(2, ℝ)), (∀ r, φ r ∈ vacuaFibre hN K h) →
        ψ ∈ vacuaFibre hN k h := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  set E := seriesOperator hN K (w₀.map monomialFactor)
  set E' := seriesOperator hN k (w₀.map monomialFactor)
  set v := slHighestVector hN (vacuumWeight hN K)
  let T₀ : Dual ℂ (ι → vacuumModule hN K) := jointForm fun r => φ r ∘ₗ E.toLinearMap
  have hnil := exists_vacuumRep_rootLoop_pow_eq_zero hN K
  have hT₀ : ∀ (a : List (RootFactor (n + 2))) (r : ι), T₀ (wordFlow
      (ρ := powerModule ι (vacuumRep hN K))
      (fun i j h m => exists_powerModule_pow_eq_zero (hnil i j h m)) a (Pi.single r v)) =
        φ r (loopOrbitVector hN K (w₀ ++ a)) := fun a r => by
    rw [jointForm_wordFlow_single, loopOrbitVector_append]
    rfl
  have hker : ∀ (L : ℕ) f, VanishesBelow 0 f → ∀ x,
      op (vacuumRep hN L) f x (slHighestVector hN (vacuumWeight hN L)) = 0 := fun L f hf x =>
    slRep_apply_eq_zero_of_weight_zero hN _ rfl f hf x
  obtain ⟨ψ, hψ, hψl⟩ := exists_dual_of_cylinder (T₀ := T₀) (O := O) (G := G) (k := k)
    (u := fun r => Pi.single r v)
    (fun i j h m => exists_powerModule_pow_eq_zero (hnil i j h m)) (fun _ _ => rfl)
    (isSmoothModule_powerModule (isSmoothModule_slRep hN _))
    (isIntegrableHighestWeight_slRep hN (vacuumWeight hN k)).2.1 (hker k)
    (slRep_eq_top_of_mem hN _) (exists_vacuumRep_rootLoop_pow_eq_zero hN k) hO hG hc hℓ
    (fun r f hf x => funext fun s => by
      change op (vacuumRep hN K) f x (Pi.single (M := fun _ => vacuumModule hN K) r v s) = 0
      rcases eq_or_ne s r with rfl | hs
      · rw [Pi.single_eq_same]
        exact hker K f hf x
      · rw [Pi.single_eq_of_ne hs, map_zero])
    (by
      refine (?_ : (fun r => T₀ (Pi.single r v)) ∈ O)
      have h1 := hT₀ []
      rw [List.append_nil] at h1
      rwa [show (fun r => T₀ (Pi.single r v)) = _ from funext h1]) d
    (by
      rintro _ ⟨hT, a, rfl⟩
      have h1 : (fun r => φ r (loopOrbitVector hN K (w₀ ++ a))) ∈ O := by
        rwa [← show _ = (fun r => φ r (loopOrbitVector hN K (w₀ ++ a))) from funext (hT₀ a)]
      obtain ⟨P, hPd, hP⟩ := hdeg a h1
      refine ⟨P, hPd, hP.mono fun b hb => ?_⟩
      rw [← hb]
      congr 1
      ext r
      rw [← hT₀, wordFlow_append, wordFlow, wordFlow, mul_one]
      rfl)
  refine ⟨ψ ∘ₗ E'.symm.toLinearMap, fun a => ?_, fun h hφ => ?_⟩
  · filter_upwards [hψ a] with τ hτ
    rw [loopOrbitVector_append, LinearMap.comp_apply, LinearEquiv.coe_coe, E'.symm_apply_apply, hτ]
    congr 1
    ext r
    exact hT₀ _ r
  · refine (Submodule.mem_dualAnnihilator _).2 fun w hw => ?_
    refine (Submodule.span_le (p := LinearMap.ker (ψ ∘ₗ E'.symm.toLinearMap))).2 ?_ hw
    rintro _ ⟨x, f, s, u, hf, hs, rfl⟩
    set B := seriesMatrix (w₀.map (monomialFactor (N := n + 2)))
    set X : Matrix (Fin (n + 2)) (Fin (n + 2)) (LaurentSeries ℂ) := x.1.map fun a => a • s
    have hX : X.trace = 0 :=
      (Finset.sum_smul (s := Finset.univ) (f := x.1.diag) (x := s)).symm.trans
        ((congrArg (· • s) (show x.1.trace = 0 from x.2)).trans (zero_smul ℂ s))
    have hact : ∀ L : ℕ, matrixAction (vacuumRep hN L) X =
        (vacuumRep hN L).toLieHom (loop _ _ (s ⊗ₜ x)) := fun L => by
      rw [← matrixLoop_map s x]
      rfl
    set Y := (B⁻¹).1 * X * (B⁻¹⁻¹).1
    set r := conjugationResidue B⁻¹ X
    have hK := fun u =>
      (isLoopOperator_seriesOperator hN K (w₀.map monomialFactor)).symm.apply_eq hX u
    have hk := fun u =>
      (isLoopOperator_seriesOperator hN k (w₀.map monomialFactor)).symm.apply_eq hX u
    have hT : T₀ ∘ₗ (powerModule ι (vacuumRep hN K)).toLieHom (loop _ _ (matrixLoop Y)) =
        (-(K * r)) • T₀ := by
      refine LinearMap.ext fun w => ?_
      rw [LinearMap.comp_apply, LinearMap.smul_apply, jointForm_apply, jointForm_apply,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 := congrArg E (hK (E (w q)))
      rw [E.symm_apply_apply, E.apply_symm_apply, map_add, map_smul] at h1
      have h2 : φ q (matrixAction (vacuumRep hN K) X (E (w q))) = 0 := by
        rw [hact]
        exact (Submodule.mem_dualAnnihilator _).1 (hφ q) _
          (Submodule.subset_span ⟨x, f, s, _, hf, hs, rfl⟩)
      rw [h1, map_add, map_smul] at h2
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h2
    have h1 := LinearMap.congr_fun (hψl (matrixLoop Y) _ hT) (E'.symm u)
    change ψ (E'.symm ((vacuumRep hN k).toLieHom (loop _ _ (s ⊗ₜ x)) u)) = 0
    rw [← hact, hk, map_add, map_smul]
    refine (congrArg (· + _) h1).trans ?_
    rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← hℓ]
    ring

end LaszloVacuum

end
