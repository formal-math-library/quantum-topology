/-
Families of equations on twisted spaces with insertions in regions with loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.EndSum
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustment
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Count.NearTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Tubes

/-!
# Families on twisted spaces

Insertions in regions with loops and small perturbations on a twisted space are families to which
terms on the ends may be added.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsNearTo.isBoundedBy`: the norms of the perturbations.
* `FurtherProofs.PropertyP.Insertions.HasTubes.isLoopFamily`: the families.
* `FurtherProofs.PropertyP.Insertions.HasTubes.exists_adjustment`: further paths.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace}

/-- The norm in `L²` of a perturbation which is near to zero. -/
theorem Perturbation.IsNearTo.isBoundedBy {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {B : ℝ}
    (h : P.IsNearTo 0 B) : P.IsBoundedBy (3 * B.toNNReal) := fun A hA => by
  have h1 : ∀ i, eLpNorm (fun x => ‖P.toFun A i x‖) 2 (frameVolume X.frame) ≤ B.toNNReal :=
    fun i => by
      have h2 := (h A hA i).2 2 (by simp)
      simp only [zero_toFun, Pi.zero_apply, sub_zero] at h2
      rwa [eLpNorm_norm]
  refine (eLpNorm_mono_real (g := ∑ i, fun x => ‖P.toFun A i x‖) fun x => ?_).trans
    ((eLpNorm_sum_le (fun i _ => (P.contMDiff i hA).continuous.norm.aestronglyMeasurable)
      one_le_two).trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq (by simp)))
  rw [Finset.sum_apply]
  refine (norm_le_sum_norm _).trans ?_
  rw [Fin.sum_univ_succ]
  simp [selfDualForm]

namespace Insertions.HasTubes

variable {ι κ : Type} {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {O L : ι → Set X} {E₀ T T' : ℝ}
  (h : C.HasTubes O L E₀ T T')
include h

/-- **Further paths** for insertions in regions with loops. -/
theorem exists_adjustment [Finite ι] (hC : ∀ i, IsOpen (C.domain i)) :
    ∃ (n : ℕ) (Λ : Adjustment C (Fin n)), (∀ i k, HasCompactSupport (Λ.weight i k)) ∧
      (∀ i (g : Fin 2 → ℤˣ) x, Λ.cutoff i (g • x) = Λ.cutoff i x) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (L i), Λ.cutoff i x = 1) ∧
      ∀ A ∈ quietConnections X E₀ T T', ∀ i, ∀ x ∈ tsupport (Λ.cutoff i),
        Surjective fun v : Fin n → ℝ =>
          transportSum pairTwist (Λ.path i) (fun k => v k • Λ.weight i k) A x :=
  Insertions.exists_adjustment X.isLocalFrameOn X.isTwist h.isOpen
    (fun i => (h.isConnected i).isPreconnected) (fun i g _ => h.smul_mem i g) h.subset h.base_mem hC
    (fun i g _ => h.smul_mem_domain i g) h.isCompact
    (fun i => (h.subset_inter i).trans inter_subset_right)
    (fun i => (h.subset_inter i).trans inter_subset_left) (fun _ hA => hA.1) h.hasLoops

/-- **Families of equations** with insertions in regions with loops. -/
theorem isLoopFamily {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Λ → Perturbation (I := 𝓡 4) X.frame pairTwist} {F : ι → κ → Set X}
    {W : Λ → ι → κ → X → ℝ} {φ : Λ → ι → X → ℂ} {K : Set Λ} {b : ℝ≥0} {m : ℕ}
    {Q : Fin m → Perturbation (I := 𝓡 4) X.frame pairTwist} {c : Fin m → Λ → ℝ}
    (hP : IsPerturbationPath P Q c) (hc : ∀ m, ContDiff ℝ 2 (c m)) {r : ℝ}
    {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r} (hQ : ∀ m, (Q m).IsSlicedBy S)
    (hS : ∀ t, (P t).IsSlicedBy S) (hdom : ∀ t, (P t).HasCompactDomain)
    (hb : ∃ a < b, ∀ t ∈ K, (P t).IsBoundedBy a)
    (hT : ∀ t, ∀ x ∈ (P t).support, X.time x ∉ Icc T T') (hC : C.IsFamily 2 F W φ)
    (hCd : ∀ i, IsOpen (C.domain i)) (hCr : ∀ i, C.domain i ⊆ C.region i)
    (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hL : ∀ t ∈ K, ∀ i, ∀ x ∈ C.domain i, φ t i x = 0 → x ∈ L i) :
    IsLoopFamily X.isLocalFrameOn X.time C F W φ K P b E₀ T T' O where
  exists_isPerturbationPath := ⟨m, Q, c, hP, hc, r, fun i => (hQ i).le_of_mem⟩
  exists_isSlicedBy := ⟨_, S.later (le_max_left r 0), le_max_right r 0, fun t => (hS t).later _⟩
  hasCompactDomain := hdom
  exists_isBoundedBy := hb
  notMem_support t x hx hx' := hT t x hx' hx
  isFamily := hC
  isOpen_domain := hCd
  smul_mem_domain := h.smul_mem_domain
  domain_subset := hCr
  disjoint_support := hCP
  lt_of_mem_region := h.lt
  ncard_lt x := by
    have h1 : {i | ∃ g : Fin 2 → ℤˣ, g • x ∈ C.region i} = {i | x ∈ C.region i} := by
      ext i
      refine ⟨fun ⟨g, hg⟩ => ?_, fun hx => ⟨1, by rwa [one_smul]⟩⟩
      simpa using h.smul_mem_region i g⁻¹ hg
    rw [h1]
    exact (h.ncard_le x).trans_lt (by simp)
  exists_isCompact i := ⟨L i, h.isCompact i, fun x hx => (h.subset_inter i hx).symm,
    fun t ht => hL t ht i⟩
  isOpen := h.isOpen
  isPreconnected i := (h.isConnected i).isPreconnected
  smul_mem := h.smul_mem
  subset_region := h.subset
  base_mem := h.base_mem
  hasLoops := h.hasLoops

end Insertions.HasTubes

end FurtherProofs.PropertyP
