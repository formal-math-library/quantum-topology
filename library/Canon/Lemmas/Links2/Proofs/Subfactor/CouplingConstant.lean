import Canon.Lemmas.Links2.Proofs.Subfactor.TraceSpace
import Canon.Other.Proofs.Subfactor.ModuleBasis
import Canon.Published2.CouplingConstant

/-!
# Module bases and the coupling constant

The bases of a Hilbert module over a finite von Neumann algebra and its coupling constant are the
same in the proofs and officially, after the isomorphism of the two Hilbert spaces `L²` of the
trace.  The proofs take the infimum over bases indexed by sets of any size, the official coupling
constant over sequences; a basis with uncountably many members other than zero has an infinite sum.

## Main results

* `Published2.Links.Subfactor.isModuleBasis_iff`: bases.
* `Published2.Links.Subfactor.moduleDim_eq_couplingConstant`: the coupling constant.
-/

open ContinuousLinearMap Function Set
open scoped ENNReal
open Canon FiniteVonNeumannAlgebra

universe u v w

namespace Published2.Links.Subfactor

variable {N : Type u} [CStarAlgebra N] [FiniteVonNeumannAlgebra N] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : N →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- An operator from the Hilbert space of the trace in the proofs as one from the official space. -/
noncomputable def overL2 (L : L2 N →L[ℂ] H) : (traceState N).L2 →L[ℂ] H :=
  L ∘L ((l2Equiv N).symm : (traceState N).L2 →L[ℂ] L2 N)

/-- **Module bases.**  Operators from `L²(N)` to a Hilbert space on which the finite von Neumann
algebra `N` acts are a module basis of the proofs exactly when they are an official one. -/
theorem isModuleBasis_iff {ι : Type w} (L : ι → L2 N →L[ℂ] H) :
    IsModuleBasis π L ↔ (traceState N).IsModuleBasis π fun i => overL2 (L i) := by
  have hleft : ∀ i a ξ, overL2 (L i) ((traceState N).leftMul a (l2Equiv N ξ)) =
      L i (leftMul a ξ) := fun i a ξ => by
    rw [← l2Equiv_leftMul]
    exact congrArg (L i) ((l2Equiv N).symm_apply_apply _)
  have hadj : ∀ i η, overL2 (L i) (adjoint (overL2 (L i)) η) = L i (adjoint (L i) η) :=
    fun i η => by
      rw [overL2, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]
      exact congrArg (L i) ((l2Equiv N).symm_apply_apply _)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i a ξ => ?_, fun η => by simpa only [hadj] using h2 η⟩
    obtain ⟨ξ, rfl⟩ := (l2Equiv N).surjective ξ
    rw [hleft]
    exact (DFunLike.congr_fun (h1 i a) ξ).trans (congrArg (fun x => π a (L i x))
      ((l2Equiv N).symm_apply_apply ξ).symm)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i a => ContinuousLinearMap.ext fun ξ => ?_, fun η => by
      simpa only [hadj] using h2 η⟩
    exact (hleft i a ξ).symm.trans ((h1 i a _).trans (congrArg (fun x => π a (L i x))
      ((l2Equiv N).symm_apply_apply ξ)))

/-- The coupling constant is at most the sum of the squared lengths for every module basis, whatever
its index set. -/
theorem couplingConstant_le {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {τ : TracialState A} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ι : Type w} {L : ι → τ.L2 →L[ℂ] H}
    (h : τ.IsModuleBasis π L) : τ.couplingConstant π ≤ ∑' i, ‖L i (τ.toL2 1)‖ₑ ^ 2 := by
  by_cases htop : ∑' i, ‖L i (τ.toL2 1)‖ₑ ^ 2 = ∞
  · exact htop ▸ le_top
  -- only countably many members are not zero
  have hzero : ∀ i, ‖L i (τ.toL2 1)‖ₑ ^ 2 = 0 → L i = 0 := fun i hi => τ.ext_toL2 fun a => by
    have h1 := h.intertwines i a (τ.toL2 1)
    rw [AdmissibleFunctional.leftMul_toL2, mul_one] at h1
    rw [h1, enorm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hi), map_zero]
    rfl
  have hc := Summable.countable_support_ennreal htop
  set S := support fun i => ‖L i (τ.toL2 1)‖ₑ ^ 2 with hS
  have := hc.to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat S
  have hL : ∀ i ∉ S, L i = 0 := fun i hi => hzero i (notMem_support.1 hi)
  let K : ℕ → τ.L2 →L[ℂ] H := extend g (fun i : S => L i) 0
  have hKg : ∀ i : S, K (g i) = L i := hg.extend_apply _ _
  have hK0 : ∀ n ∉ range g, K n = 0 := fun n hn => extend_apply' _ _ _ hn
  have hKb : τ.IsModuleBasis π K := by
    refine ⟨fun n a ξ => ?_, fun ξ => ?_⟩
    · by_cases hn : n ∈ range g
      · obtain ⟨i, rfl⟩ := hn
        simpa only [hKg] using h.intertwines i a ξ
      · simp [hK0 n hn]
    · refine (hg.hasSum_iff fun n hn => by simp [hK0 n hn]).1 ?_
      simp only [comp_def, hKg]
      exact (hasSum_subtype_iff_of_support_subset (f := fun i => L i (adjoint (L i) ξ))
        (support_subset_iff'.2 fun i hi => by simp [hL i hi])).2 (h.hasSum ξ)
  refine (iInf₂_le K hKb).trans_eq ?_
  rw [← hg.tsum_eq (support_subset_iff'.2 fun n hn => by simp [hK0 n hn])]
  simp only [hKg]
  exact tsum_subtype_eq_of_support_subset (f := fun i => ‖L i (τ.toL2 1)‖ₑ ^ 2) subset_rfl

/-- **The coupling constant.**  For every action of a finite von Neumann algebra on a Hilbert space
the dimension of the module in the proofs is the official coupling constant. -/
theorem moduleDim_eq_couplingConstant :
    moduleDim π = (traceState N).couplingConstant π := by
  have hval : ∀ L : L2 N →L[ℂ] H,
      ENNReal.ofReal (‖L (toL2 1)‖ ^ 2) = ‖overL2 L ((traceState N).toL2 1)‖ₑ ^ 2 := fun L => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← l2Equiv_toL2]
    exact congrArg (fun x => ‖L x‖ₑ ^ 2) ((l2Equiv N).symm_apply_apply _).symm
  refine le_antisymm (le_iInf₂ fun L hL => ?_) (le_iInf₂ fun s hs => ?_)
  · let L' : ℕ → L2 N →L[ℂ] H := fun n => L n ∘L (l2Equiv N : L2 N →L[ℂ] (traceState N).L2)
    have hL' : ∀ n, overL2 (L' n) = L n := fun n => ContinuousLinearMap.ext fun ξ =>
      congrArg (L n) ((l2Equiv N).apply_symm_apply ξ)
    let E := Equiv.ofInjective (fun n => (n, L' n)) fun _ _ h => congrArg Prod.fst h
    have hE : ∀ n, overL2 (E n).1.2 = L n := hL'
    have hb : IsModuleBasis π fun p : range (fun n => (n, L' n)) => p.1.2 := by
      refine (isModuleBasis_iff π _).2 ⟨fun p a ξ => ?_, fun ξ => E.hasSum_iff.1 ?_⟩
      · obtain ⟨n, rfl⟩ := E.surjective p
        simpa only [hE] using hL.intertwines n a ξ
      · simpa only [comp_def, hE] using hL.hasSum ξ
    refine (iInf₂_le (κ := fun s : Set (ℕ × (L2 N →L[ℂ] H)) => IsModuleBasis π fun p : s => p.1.2)
      (range fun n => (n, L' n)) hb).trans_eq ?_
    rw [← E.tsum_eq]
    simp only [hval, hE]
  · simp only [hval]
    exact couplingConstant_le ((isModuleBasis_iff π _).1 hs)

end Published2.Links.Subfactor
