/-
Limits of combinations of boundary terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral

/-!
# Numbers which are boundaries

Matrices on the critical classes of the ends act on numbers which depend on the limits.  There are
finitely many critical classes, so the sums of these actions form a closed space.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_act_eq_of_tendsto`: limits of such
  sums.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε)

/-- **Limits of sums of actions at the ends** are such sums. -/
theorem exists_act_eq_of_tendsto (hN : ∀ k, Finite (N k).CriticalClass) (r : κ → ℕ)
    (d : ∀ k, (N k).CriticalClass → ZMod 2) (n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℂ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → (∀ k, (N k).CriticalClass) → ℂ}
    {u : (∀ k, (N k).CriticalClass) → ℂ}
    (hv : ∀ᶠ t in l, ∃ φ, ∀ x, v t x = ∑ k, W.act r d k (n k) φ x)
    (h : ∀ x, Tendsto (fun t => v t x) l (𝓝 (u x))) :
    ∃ φ, ∀ x, u x = ∑ k, W.act r d k (n k) φ x := by
  have (k : κ) : Fintype (N k).CriticalClass := Fintype.ofFinite _
  let L : ((∀ k, (N k).CriticalClass) → ℂ) →ₗ[ℂ] (∀ k, (N k).CriticalClass) → ℂ :=
    { toFun := fun φ x => ∑ k, W.act r d k (n k) φ x
      map_add' := fun φ ψ => funext fun x => by
        simp only [act, finsum_eq_sum_of_fintype, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ => funext fun x => by
        simp only [act, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          mul_left_comm, RingHom.id_apply] }
  obtain ⟨φ, hφ⟩ : u ∈ L.range :=
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (tendsto_pi_nhds.2 h)
      (hv.mono fun t ⟨φ, hφ⟩ => ⟨φ, funext fun x => (hφ x).symm⟩)
  exact ⟨φ, fun x => (congrFun hφ x).symm⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
