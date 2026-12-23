/-
The kernels of the quantum SU(n) representations, from the maps that fix the flat sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.ClassMaps
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Proofs.Laws
import Canon.QuantumRep.SUn.Representation.Proofs.Kernel.Teichmuller

/-!
# The kernels of the quantum representations

Suppose that a map of the moduli space is trivial as soon as it comes, at infinitely many levels,
from automorphisms that fix the flat sections of the projectivised Verlinde bundle.  Then a mapping
class is in the kernels of all the quantum representations exactly when it acts trivially on the
moduli space.

## Main results

* `FurtherTheory.Faithful.DetectsMaps`: the hypothesis.
* `FurtherTheory.Faithful.mem_iInf_ker_iff`: the classes in the kernels of all levels.
* `FurtherTheory.Faithful.exists_mem_iInf_ker_iff`, `FurtherTheory.Faithful.iInter_ker_eq`: the same
  for the classes of the closed surface.
-/

open FlatConnection FurtherNotions.ClosedSurface FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **The flat sections of infinitely many levels detect the maps of the moduli space**: if
automorphisms of the extended surface group, one for each level in an infinite set, act by one map
on the moduli space and by one on Teichmüller space, and fix the flat sections of the projectivised
Verlinde bundles of their levels, then the map is the identity. -/
def DetectsMaps : Prop :=
  ∀ u : ℕ+ → _, (∀ k, HasHeatLaws Q k (u k)) → ∀ K : Set ℕ+, K.Infinite →
    ∀ (α : ℕ+ → SurfaceGroupExtension.centreAut g)
      (Ψ : ∀ k, Q.BundleLift fun m m' => m' = α k • m),
      (∀ k ∈ K, ∀ T, Q.IsFlatSection k (u k) T →
        ∀ h, IsTeichmullerPoint h →
          ∃ a : ℂ, T (h.comp (α k).1.toMonoidHom) = a • (T h ∘ (Ψ k).restrict)) →
      (∀ k ∈ K, ∀ k' ∈ K, (∀ x : SpecialUnitaryModuli g n d, α k • x = α k' • x) ∧
        ∀ h, IsTeichmullerPoint h →
          SameMarkedStructure (h.comp (α k).1.toMonoidHom) (h.comp (α k').1.toMonoidHom)) →
      ∀ k ∈ K, ∀ x : SpecialUnitaryModuli g n d, α k • x = x

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}

/-- Two automorphisms that come from one mapping class act alike on the moduli space. -/
theorem smul_eq_of_induces {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    {α β : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hβ : Surface.Mod.InducesExtensionAut Sg μ φ β) (x : SpecialUnitaryModuli g n d) :
    α • x = β • x := by
  obtain ⟨b, rfl⟩ := Marking.exists_conj hα hβ
  rw [mul_smul, Marking.innerCentreAut_smul]

/-- A flat section that a mapping class in the kernel of the representation fixes: at `h ∘ α` it is
a multiple of the pullback of its value at `h` along a lift of `α`. -/
theorem exists_eq_smul_comp_of_mem_ker {Q : QuantumModuli g n d} {hg : 2 ≤ g} {hn : 1 ≤ n}
    {hμ : MarkingPreservesOrientation Sg.orientation μ} {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    {hu : Q.IsProjectiveHitchinConnection k u}
    {ρ : Surface.Mod Sg.orientation ({p} : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hu)}
    (hρ : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : φ ∈ ρ.ker)
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsCovariantConstant k u hu.toIsHitchinOperator T)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ a : ℂ, T (h.comp α.1.toMonoidHom) = a • (T h ∘ Ψ.restrict) := by
  obtain ⟨h', e⟩ := (isQuantumRepresentation_singleton_iff.1 hρ).2.2.1 φ α hα Ψ ⟨T, hT⟩
  rw [MonoidHom.mem_ker.1 hφ] at e
  obtain ⟨a, ha⟩ := Quotient.exact e h hh
  refine ⟨a, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun ha (Ψ.restrict p))
  exact congrArg (T (h.comp α.1.toMonoidHom)) (Ψ.restrict.symm_apply_apply p).symm

variable {Q} {hg : 2 ≤ g} {hn : 1 ≤ n} {hμ : MarkingPreservesOrientation Sg.orientation μ}
  {u : ℕ+ → (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
  {hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k)}
  {ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
    Equiv.Perm (Q.FlatProjectiveSection k (u k) (hu k))}

/-- **The classes in all kernels.**  A mapping class that fixes the puncture is in the kernel of the
quantum representation of every level if and only if it acts as the identity of the moduli
space. -/
theorem mem_iInf_ker_iff (hQ : DetectsMaps Q) (hn2 : 2 ≤ n)
    (hρ : ∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg hn hμ (hu k) (ρ k))
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut g}
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    φ ∈ ⨅ k, (ρ k).ker ↔ ∀ x : SpecialUnitaryModuli g n d, α • x = x := by
  refine ⟨fun hφ x => ?_, fun h => Subgroup.mem_iInf.2 fun k =>
    LowDimensionalTopology.SUn.mem_ker_of_fixes Q (hρ k) hα h fun h' hh' =>
      LowDimensionalTopology.SUn.sameMarkedStructure_comp_of_fixes hg hn2 α h hh'⟩
  obtain ⟨β, hβ, ⟨Ψ⟩⟩ := (hρ 1).2.1 φ
  rw [smul_eq_of_induces hα hβ]
  exact hQ u (fun k => (hu k).hasHeatLaws) Set.univ Set.infinite_univ (fun _ => β) (fun _ => Ψ)
    (fun k _ T hT h hh => exists_eq_smul_comp_of_mem_ker (hρ k) (Subgroup.mem_iInf.1 hφ k) hβ Ψ hT
      hh)
    (fun k _ k' _ => ⟨fun _ => rfl, fun h hh =>
      have hh' := Marking.isTeichmullerPoint_comp hh β
      ⟨hh', hh', 1, fun _ => by rw [one_mul, inv_one, mul_one]⟩⟩) 1 trivial x

/-- **The classes of the closed surface in all kernels**, one class over each of them being in the
kernels of all levels. -/
theorem exists_mem_iInf_ker_iff (hQ : DetectsMaps Q) (hn2 : 2 ≤ n)
    (hρ : ∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg hn hμ (hu k) (ρ k))
    (φ₀ : Surface.Mod Sg.orientation (∅ : Set S)) :
    (∃ φ ∈ ⨅ k, (ρ k).ker, ForgetsTo φ φ₀) ↔ φ₀ ∈ moduliKernel Sg μ n d := by
  constructor
  · rintro ⟨φ, hφ, hf⟩
    obtain ⟨α, hα, -⟩ := (hρ 1).2.1 φ
    exact ⟨φ, hf, α, hα, (mem_iInf_ker_iff hQ hn2 hρ hα).1 hφ⟩
  · rintro ⟨φ, hf, α, hα, h⟩
    exact ⟨φ, (mem_iInf_ker_iff hQ hn2 hρ hα).2 h, hf⟩

/-- **The intersection of the kernels in the mapping class group of the closed surface**, where the
class over a given one may depend on the level. -/
theorem iInter_ker_eq (hQ : DetectsMaps Q) (hn2 : 2 ≤ n)
    (hρ : ∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg hn hμ (hu k) (ρ k)) :
    ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) | ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} =
      moduliKernel Sg μ n d := by
  refine Set.Subset.antisymm (fun φ₀ h => ?_)
    (LowDimensionalTopology.SUn.moduliKernel_subset_iInter_of_two_le hn2 Q u hu ρ hρ)
  have : NeZero n := ⟨by omega⟩
  choose φ hφ hf using Set.mem_iInter.1 h
  choose α hα Ψ using fun k => (hρ k).2.1 (φ k)
  obtain ⟨K, hK, hαα⟩ := exists_infinite_smul_eq (d := d) Sg hg hf hα
  obtain ⟨k, hk⟩ := hK.nonempty
  exact ⟨φ k, hf k, α k, hα k, hQ u (fun k => (hu k).hasHeatLaws) K hK α (fun k => (Ψ k).some)
    (fun k _ T hT h hh => exists_eq_smul_comp_of_mem_ker (hρ k) (hφ k) (hα k) _ hT hh) hαα k hk⟩

end FurtherTheory.Faithful

end
