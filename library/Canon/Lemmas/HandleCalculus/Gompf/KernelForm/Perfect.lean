/-
Duality of twisted homology over a principal ideal domain.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Kronecker
import Mathlib.Algebra.Module.PID

/-!
# Duality of twisted homology over a principal ideal domain

Let `R` be a principal ideal domain.  Every linear functional on the twisted homology of a space
is the evaluation of a cocycle, and a cocycle that vanishes on all cycles has a nonzero multiple
that is a coboundary, when the homology one degree lower is finitely generated.  For an open subset
`W` of a compact Hausdorff space outside which the germs of cochains are acyclic, the same holds
for the cocycles that are locally zero outside `W`.

## Main results

* `Canon.EdgeTwist.exists_supportedEval_eq`
* `Canon.EdgeTwist.exists_smul_eq_zero_of_supportedEval_eq_zero`
-/

open Finsupp Set

noncomputable section

/-- A functional on a submodule with finitely generated quotient has a nonzero multiple that
extends to the whole module. -/
theorem LinearMap.exists_smul_extension {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] (B : Submodule R M)
    [Module.Finite R (M ⧸ B)] (b : B →ₗ[R] R) :
    ∃ r : R, r ≠ 0 ∧ ∃ e : M →ₗ[R] R, ∀ x : B, e x = r * b x := by
  let g : M →ₗ[R] (M ⧸ B) ⧸ Submodule.torsion R (M ⧸ B) :=
    (Submodule.torsion R (M ⧸ B)).mkQ ∘ₗ B.mkQ
  have hg : ∀ t, t ∈ LinearMap.ker g ↔ B.mkQ t ∈ Submodule.torsion R (M ⧸ B) := fun t =>
    Submodule.Quotient.mk_eq_zero _
  obtain ⟨r, hr, hr0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := R) (M := M ⧸ B))
  have hrT : ∀ t ∈ LinearMap.ker g, r • t ∈ B := fun t ht =>
    (Submodule.Quotient.mk_eq_zero B).1 <| congrArg Subtype.val
      (Submodule.mem_annihilator.1 hr ⟨B.mkQ t, (hg t).1 ht⟩ trivial)
  obtain ⟨e, he⟩ := LinearMap.exists_comp_subtype_eq_of_free g
    (b ∘ₗ (r • (LinearMap.ker g).subtype).codRestrict B fun t => hrT t t.2)
  refine ⟨r, nonZeroDivisors.ne_zero hr0, e, fun x => ?_⟩
  have hx : (x : M) ∈ LinearMap.ker g := (hg x).2 <| by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B).2 x.2]
    exact zero_mem _
  rw [← smul_eq_mul, ← map_smul]
  exact (LinearMap.congr_fun he ⟨x, hx⟩).trans (congrArg b (Subtype.ext rfl))

/-- A functional that vanishes on the kernel of `d` has a nonzero multiple that factors through `d`
and a functional on a submodule `Z` containing the range `B` of `d`, when `Z` modulo `B` is finitely
generated. -/
theorem LinearMap.exists_smul_factor {R M N : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (d : M →ₗ[R] N) {Z B : Submodule R N} (hB : B = LinearMap.range d) (hZ : B ≤ Z)
    [Module.Finite R (Z ⧸ B.submoduleOf Z)] {φ : M →ₗ[R] R}
    (hφ : LinearMap.ker d ≤ LinearMap.ker φ) :
    ∃ r : R, r ≠ 0 ∧ ∃ e : Z →ₗ[R] R, ∀ c (hc : d c ∈ Z), e ⟨d c, hc⟩ = r * φ c := by
  subst hB
  let b : LinearMap.range d →ₗ[R] R :=
    (LinearMap.ker d).liftQ φ hφ ∘ₗ d.quotKerEquivRange.symm.toLinearMap
  have hb : ∀ c (hc : d c ∈ LinearMap.range d), b ⟨d c, hc⟩ = φ c := fun c hc => by
    show (LinearMap.ker d).liftQ _ hφ (d.quotKerEquivRange.symm ⟨d c, hc⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  obtain ⟨r, hr, e, he⟩ := LinearMap.exists_smul_extension ((LinearMap.range d).submoduleOf Z)
    (b ∘ₗ (Z.subtype ∘ₗ Submodule.subtype _).codRestrict _ fun x => x.2)
  refine ⟨r, hr, e, fun c hc => (he ⟨⟨d c, hc⟩, c, rfl⟩).trans ?_⟩
  exact congrArg (r * ·) (hb c _)

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] [IsDomain R]
  [IsPrincipalIdealRing R] {k : ℕ}

section Evaluation

variable (θ : EdgeTwist X R)

/-- The cycles of a space are the kernel of a map into a free module. -/
private theorem exists_ker_eq_relCycles {R : Type} [CommRing R] (θ : EdgeTwist X R) :
    ∃ d : TwistedChains X R k →ₗ[R] TwistedChains X R (k - 1),
      LinearMap.ker d = relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k := by
  obtain _ | k := k
  · exact ⟨0, by rw [LinearMap.ker_zero]; exact twistedWithin_univ.symm⟩
  · refine ⟨θ.boundary k, Submodule.ext fun z => ?_⟩
    exact ⟨fun hz => ⟨twistedWithin_univ (R := R).ge trivial, hz⟩, fun hz => hz.2⟩

/-- The cochain of a functional on chains. -/
private theorem linearCombination_single_eq {R : Type} [CommRing R]
    (e : TwistedChains X R k →ₗ[R] R) (c : TwistedChains X R k) :
    linearCombination R (fun σ => e (single σ 1)) c = e c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single σ a => rw [linearCombination_single, ← map_smul, smul_single_one]

/-- Every functional on twisted homology is the evaluation of a cocycle. -/
theorem exists_cocycleEval_eq_of_isPrincipalIdealRing (g : θ.Homology univ k →ₗ[R] R) :
    ∃ φ, θ.cocycleEval k φ = g := by
  obtain ⟨d, hd⟩ := θ.exists_ker_eq_relCycles (k := k)
  obtain ⟨e, he⟩ := d.exists_comp_subtype_eq_of_free
    (g ∘ₗ relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) k ∘ₗ
      (LinearEquiv.ofEq _ _ hd).toLinearMap)
  have hZ : ∀ z : relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k,
      e z = g (relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) k z) := fun z =>
    LinearMap.congr_fun he ⟨z, hd.ge z.2⟩
  have hφ : θ.coboundary k (fun σ => e (single σ 1)) = 0 := by
    funext σ
    have hc : θ.boundary k (single σ 1) ∈
        relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k := by
      obtain _ | k := k
      · exact twistedWithin_univ (R := R).ge trivial
      · exact ⟨twistedWithin_univ (R := R).ge trivial, θ.boundary_boundary _⟩
    have h := θ.linearCombination_boundary (fun σ => e (single σ 1)) (single σ 1)
    rw [linearCombination_single_eq, linearCombination_single, one_smul, hZ ⟨_, hc⟩,
      relClass_eq_zero.2 ⟨single σ 1, twistedWithin_univ (R := R).ge trivial, by simp⟩,
      map_zero] at h
    exact h.symm
  refine ⟨⟨_, hφ⟩, LinearMap.ext fun a => ?_⟩
  obtain ⟨z, rfl⟩ := relClass_surjective a
  rw [← hZ]
  exact linearCombination_single_eq e z

/-- A cocycle that vanishes on all cycles has a nonzero multiple that is a coboundary, when the
homology one degree lower is finitely generated. -/
theorem exists_smul_eq_coboundary_of_cocycleEval_eq_zero
    [Module.Finite R (θ.Homology univ k)] {φ : LinearMap.ker (θ.coboundary (k + 1))}
    (h : θ.cocycleEval (k + 1) φ = 0) :
    ∃ r : R, r ≠ 0 ∧ ∃ ψ, θ.coboundary k ψ = r • φ.1 := by
  have hker : LinearMap.ker (θ.boundary k) ≤ LinearMap.ker (linearCombination R φ.1) :=
    fun z hz => LinearMap.congr_fun h (relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥)
      (k + 1) ⟨z, twistedWithin_univ (R := R).ge trivial, hz⟩)
  have hc : ∀ c, θ.boundary k c ∈ relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k := by
    obtain _ | k := k
    · exact fun _ => twistedWithin_univ (R := R).ge trivial
    · exact fun c => ⟨twistedWithin_univ (R := R).ge trivial, θ.boundary_boundary c⟩
  have hB : relBoundaries θ.boundary (twistedWithin R univ) (fun _ => ⊥) k =
      LinearMap.range (θ.boundary k) := by
    rw [relBoundaries, sup_bot_eq, twistedWithin_univ, Submodule.map_top]
  have hZ : relBoundaries θ.boundary (twistedWithin R univ) (fun _ => ⊥) k ≤
      relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) k := by
    rw [hB]; rintro _ ⟨c, rfl⟩; exact hc c
  obtain ⟨r, hr, e, he⟩ := LinearMap.exists_smul_factor (θ.boundary k) hB hZ hker
  obtain ⟨d, hd⟩ := θ.exists_ker_eq_relCycles (k := k)
  obtain ⟨E, hE⟩ := d.exists_comp_subtype_eq_of_free (e ∘ₗ (LinearEquiv.ofEq _ _ hd).toLinearMap)
  refine ⟨r, hr, fun σ => E (single σ 1), funext fun σ => ?_⟩
  have h₁ := θ.linearCombination_boundary (fun σ => E (single σ 1)) (single σ 1)
  have h₂ : E (θ.boundary k (single σ 1)) = e ⟨_, hc (single σ 1)⟩ :=
    LinearMap.congr_fun hE ⟨_, hd.ge (hc (single σ 1))⟩
  rw [linearCombination_single_eq, linearCombination_single, one_smul, h₂, he,
    linearCombination_single, one_smul] at h₁
  exact h₁.symm

end Evaluation

section Supported

variable [CompactSpace X] [T2Space X] {W : Set X} (θ : EdgeTwist W R) (hW : IsOpen W)
  (hgerm : ∀ x ∈ Wᶜ, ∀ k, IsGermAcyclic ⟨Subtype.val, continuous_subtype_val⟩ θ.inv
    (zeroWithin R ∅) {x} k)
include hW hgerm

/-- When the germs outside `W` are acyclic, every functional on twisted homology is the evaluation
of a supported class. -/
theorem exists_supportedEval_eq (g : θ.inv.Homology univ k →ₗ[R] R) :
    ∃ x, θ.supportedEval k x = g := by
  obtain ⟨⟨φ, hφ⟩, hg⟩ := θ.inv.exists_cocycleEval_eq_of_isPrincipalIdealRing g
  rw [LinearMap.mem_ker] at hφ
  have hnull := θ.isGermAcyclic_compl hW hgerm k φ (zeroWithin_empty (R := R).ge trivial)
    (hφ ▸ zero_mem _)
  obtain _ | k := k
  · exact ⟨Submodule.Quotient.mk ⟨φ, hnull, hφ⟩, hg⟩
  · obtain ⟨ω, -, hω⟩ := hnull
    refine ⟨Submodule.Quotient.mk ⟨φ - θ.inv.coboundary k ω, hω,
      LinearMap.mem_ker.2 (by rw [map_sub, coboundary_coboundary, hφ, sub_zero])⟩,
      LinearMap.ext fun a => ?_⟩
    obtain ⟨z, rfl⟩ := relClass_surjective a
    rw [← hg]
    show bilinearCombination R R (φ - θ.inv.coboundary k ω) z.1 = linearCombination R φ z.1
    rw [map_sub, LinearMap.sub_apply, bilinearCombination_apply, bilinearCombination_apply,
      θ.inv.linearCombination_coboundary_eq_zero ω z.2, sub_zero]

/-- When the germs outside `W` are acyclic and the homology one degree lower is finitely generated,
a supported class that evaluates to zero on homology is torsion. -/
theorem exists_smul_eq_zero_of_supportedEval_eq_zero [Module.Finite R (θ.inv.Homology univ k)]
    {x : θ.SupportedCohomology (k + 1)} (hx : θ.supportedEval (k + 1) x = 0) :
    ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨r, hr, ψ, hψ⟩ := θ.inv.exists_smul_eq_coboundary_of_cocycleEval_eq_zero
    (φ := ⟨φ, hφ.2⟩) hx
  refine ⟨r, hr, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show r • φ ∈ θ.supportedCoboundaries (k + 1)
  have hnull := θ.isGermAcyclic_compl hW hgerm k ψ (zeroWithin_empty (R := R).ge trivial)
    (hψ ▸ Submodule.smul_mem _ r hφ.1)
  obtain _ | k := k
  · exact ⟨ψ, hnull, hψ⟩
  · obtain ⟨ω, -, hω⟩ := hnull
    exact ⟨_, hω, by rw [map_sub, coboundary_coboundary, sub_zero, hψ]⟩

end Supported

end Canon.EdgeTwist

end
