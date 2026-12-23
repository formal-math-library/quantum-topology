/-
Bounds for triangles with torsion corners.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionSettings
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.GuardedBounds

/-!
# Bounds for torsion generators

When every relation among the classes of the circles of three families is rationally a sum of
relations between two of them, the domains of triangles between given torsion generators differ by
multi-periodic domains and half the difference of the indices.  On an admissible triple the domains
of low index are then bounded.

## Main results

* `FurtherProofs.FloerNaturality.hasDomainGuard_multiPeriodicDomains`: the guard against all
  multi-periodic domains.
* `FurtherProofs.FloerNaturality.hasCornerLoops_of_pairRelations`: domains of triangles.
* `FurtherProofs.FloerNaturality.exists_lowBounds_of_pairRelations`: the bounds.
-/

open Set FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerTheory (mem_offCurves_of_notMem)
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} (hk : D.k = 1) (m : Fin D.k)
include hk

/-- **The guard against all multi-periodic domains** for torsion generators of an admissible
multi-diagram. -/
theorem hasDomainGuard_multiPeriodicDomains (hij : i ≠ j) (hadm : D.IsAdmissible)
    {S : Set (D.Generator i j)} (hS : S ⊆ torsionGenerators D m i j) :
    HasDomainGuard D D.multiPeriodicDomains ∅ S := by
  intro x hx φ n g P hP hμ hg _ hle p hp
  have hn : 2 * n = 2 * g (D.w m) := hS hx φ _ _ hμ ((hg _ (mem_offCurves_of_notMem
    (fun k => D.w_notMem_circle' m i k) fun k => D.w_notMem_circle' m j k) _).2 rfl)
  have h := hadm.eq_zero_of_nonneg (φ := (fun p => g p - g (D.w m)) + P)
    (D.multiPeriodicDomains.add_mem (isMultiPeriodicDomain_of_blockDomains
      (sub_const_mem_blockDomains hk m hij (mem_univ i) (mem_univ j) hg)) hP) (fun q hq => by
        have := hle q hq
        simp only [Pi.add_apply]
        omega) hp
  simp only [Pi.add_apply] at h
  omega

/-- **Domains of triangles** between torsion generators differ by multi-periodic domains and half
the difference of the indices. -/
theorem hasCornerLoops_of_pairRelations (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hrel : HaveFamilyRelations hk m i j l) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hx : x ∈ torsionGenerators D m i j) (hy : y ∈ torsionGenerators D m j l)
    (hv : v ∈ torsionGenerators D m i l) : HasCornerLoops D.multiPeriodicDomains x y v := by
  intro ψ₀ ψ μ₀ μ f₀ f hμ₀ hμ hf₀ hf
  obtain ⟨Ms, h⟩ := exists_isGradingFamily
  have hw : D.w m ∉ ⋃ a, familySet D.curve a := D.w_notMem_familySet m
  have hoff : ∀ {q}, q ∉ ⋃ a, familySet D.curve a → ∀ a k, q ∉ range (D.curve a k) :=
    fun hq a k h => hq (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
  have e₀ := modelDegree_of_triClass hk m hij hjl hil hrel h hx hy hv hμ₀
    (hf₀ _ (hoff hw i) (hoff hw j) (hoff hw l))
  have e := modelDegree_of_triClass hk m hij hjl hil hrel h hx hy hv hμ
    (hf _ (hoff hw i) (hoff hw j) (hoff hw l))
  have he : μ - μ₀ = 2 * (f (D.w m) - f₀ (D.w m)) := by
    have : ((μ - μ₀ : ℤ) : ℚ) = (2 * (f (D.w m) - f₀ (D.w m)) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨F₀, hF₀, ha₀, hm₀⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ₀
  obtain ⟨F, hF, ha, hm⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  have h₀ : ∀ q ∉ ⋃ a, familySet D.curve a, f₀ q = F₀ q := fun q hq =>
    (hm₀ q hq _).1 (hf₀ q (hoff hq i) (hoff hq j) (hoff hq l))
  have h₁ : ∀ q ∉ ⋃ a, familySet D.curve a, f q = F q := fun q hq =>
    (hm q hq _).1 (hf q (hoff hq i) (hoff hq j) (hoff hq l))
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  refine ⟨_, -(f (D.w m) - f₀ (D.w m)), 0, fun q => F q - F₀ q - (f (D.w m) - f₀ (D.w m)), ?_,
    ?_, FarFloer.Signs.isDomain_refl v.2, fun q hq => ?_⟩
  · refine D.isMultiPeriodicDomain_of_alternating ((hF.sub hF₀).sub continuousOn_const)
      (fun m' => ?_) fun a b p κ δ Ψ hab hd => ?_
    · obtain rfl := Subsingleton.elim m m'
      rw [h₀ _ hw, h₁ _ hw, sub_self]
    · have := ha a b p κ δ Ψ hab hd
      have := ha₀ a b p κ δ Ψ hab hd
      linarith
  · rw [he, mul_neg, add_neg_cancel]
    exact MaslovSplice.maslovIndex_refl (D.isCurveFamily_curve i) (D.isCurveFamily_curve l)
      (D.pair i l hil).crosses v.2
  · rw [h₀ q hq, h₁ q hq]
    simp only [Pi.zero_apply]
    ring

omit hk in
/-- **The bounds** for torsion generators of an admissible triple. -/
theorem exists_lowBounds_of_pairRelations {D : MultiDiagram 3} (hk : D.k = 1) (m : Fin D.k)
    (hadm : D.IsAdmissible) (hrel : HaveFamilyRelations hk m 0 1 2)
    {V : ∀ i j, Set (D.Generator i j)} (hV : ∀ i j, i < j → V i j ⊆ torsionGenerators D m i j) :
    ∃ n, HasLowTriangleBound D V n ∧
      ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n :=
  have hS := fun i j (hij : i < j) =>
    hasDomainGuard_multiPeriodicDomains hk m hij.ne hadm (hV i j hij)
  exists_lowBounds_of_guards hk (exists_hasLowTriangleBound_of_hasCornerLoops hk
    (fun _ hx _ hy _ hv => hasCornerLoops_of_pairRelations hk m (by decide) (by decide) (by decide)
      hrel (hV _ _ (by decide) hx) (hV _ _ (by decide) hy) (hV _ _ (by decide) hv))
    (hS 0 2 (by decide))) hS

end FurtherProofs.FloerNaturality
