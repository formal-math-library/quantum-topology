import Canon.Lemmas.Gauge.Holonomy.Representation
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Published2.GaugeTheory.ParallelTransport

/-!
# The transport of a flat connection

The transport of a flat `SU(2)` connection, `Gauge.IsTransport`, is described by the local maps `u`
with `A = u⁻¹ du`: along the paths in an open set on which there is such a map it is the quotient of
the values of `u` at the two ends.  This is the parallel transport of the connection in the sense of
`Published2.GaugeTheory.IsParallelTransport`, which is described by the path ordered exponentials
along smooth paths.
-/

open Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Published2.Links.Gauge

open _root_.Gauge GaugeTheory
open Matrix (specialUnitaryGroup)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- The parallel transport of a connection is its transport. -/
theorem isTransport_of_isParallelTransport
    (h : IsParallelTransport A (specialUnitaryGroup (Fin 2) ℂ).subtype τ) : IsTransport A τ := by
  intro U hU u hu a b γ hγ
  -- the path is homotopic to a smooth path in the open set
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  have ha : a ∈ U := by simpa using hγ 0
  have hb : b ∈ U := by simpa using hγ 1
  let γ' : Path (⟨a, ha⟩ : V) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  obtain ⟨f, δ, hf, -, hδ, hh⟩ := Manifold.exists_contMDiff_path_homotopic (I := I) γ'
  let σ : Path a b := δ.map continuous_subtype_val
  have hσγ : σ.Homotopic γ := hh.map ⟨_, continuous_subtype_val⟩
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ σ.extend (Icc 0 1) :=
    (contMDiff_subtype_val.comp hf).contMDiffOn.congr fun t ht => by
      rw [σ.extend_apply ht]
      exact congrArg Subtype.val (hδ _)
  have hmem : ∀ t, σ.extend t ∈ U := fun t => (δ _).2
  rw [← τ.map_homotopic hσγ]
  -- along this path the map `u` gives the path ordered exponential
  obtain ⟨-, k, -, -, huniq, hk⟩ := h σ hσ
  have hinv : (star (u a : Matrix (Fin 2) (Fin 2) ℂ)) * u a = 1 :=
    Unitary.star_mul_self_of_mem (u a).2.1
  have h1 := huniq (fun t => star (u a : Matrix (Fin 2) (Fin 2) ℂ) * u (σ.extend t))
    (by simp [hinv]) (fun t ht => by
      have h2 := hasDerivWithinAt_comp_path (u := fun y => (u y : Matrix (Fin 2) (Fin 2) ℂ))
        ((hu.contMDiffAt _ (hmem t)).mdifferentiableAt (by simp))
        ((hσ t ht).mdifferentiableWithinAt (by simp))
      rw [hu.deriv_eq _ (hmem t)] at h2
      exact (h2.const_mul _).congr_deriv (mul_assoc _ _ _).symm) (right_mem_Icc.2 zero_le_one)
  refine Subtype.ext (hk.trans (h1.symm.trans ?_))
  simp [coe_inv_specialUnitaryGroup]

/-- **The transport of a flat connection** is its parallel transport. -/
theorem isTransport_iff_isParallelTransport [FiniteDimensional ℝ E] [I.Boundaryless]
    (hA : A.IsFlat) :
    IsTransport A τ ↔ IsParallelTransport A (specialUnitaryGroup (Fin 2) ℂ).subtype τ :=
  ⟨fun h _ _ γ hγ => h.hasHolonomyAlong hA γ hγ, isTransport_of_isParallelTransport⟩

end Published2.Links.Gauge
