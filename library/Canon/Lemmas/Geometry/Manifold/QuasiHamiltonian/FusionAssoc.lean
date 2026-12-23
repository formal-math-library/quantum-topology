/-
The fusion product does not depend on the brackets; the fused double is quasi-Hamiltonian.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliSpace

/-!
# Associativity of the fusion product

## Main results

* `LieGroup.fusionForm_assoc`: fusing three spaces does not depend on the brackets.
* `LieGroup.fusionProductForm_append`: the fusion product of two lists of spaces, one after the
  other, is the fusion of their two fusion products.
* `LieGroup.isQuasiHamiltonian_fusedDoubleForm`: the fused double is a quasi-Hamiltonian space for
  simultaneous conjugation, and its moment map is the commutator.
-/

open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)

section

variable {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- Fusing the first of three spaces with the fusion of the other two gives the same form as fusing
the fusion of the first two with the third. -/
theorem fusionForm_assoc (σ τ ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) {Φ Ψ Χ : M → G}
    (hΦ : MDifferentiable J I Φ) (hΨ : MDifferentiable J I Ψ) (hΧ : MDifferentiable J I Χ) :
    m.fusionForm J (σ + m.fusionForm J (τ + ν) Ψ Χ) Φ (Ψ * Χ) =
      m.fusionForm J (m.fusionForm J (σ + τ) Φ Ψ + ν) (Φ * Ψ) Χ := by
  have hA (a b : G) (z : E) : adjointEquiv I (a * b) z = adjointEquiv I a (adjointEquiv I b z) :=
    adjointRep_mul a b z
  have hB (x : M) (y z : E) : m.bilin ((adjointEquiv I (Ψ x)).symm y) z =
      m.bilin y (adjointEquiv I (Ψ x) z) := by
    rw [← m.bilin_adjointEquiv (Ψ x), LinearEquiv.apply_symm_apply]
  have hadd (α β : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) (v w : TangentSpace J x) :
      ((α + β) x).toBilin v w = (α x).toBilin v w + (β x).toBilin v w := by
    simp [ContinuousAlternatingMap.toBilin_apply]
  have hm₁ (x : M) (v : TangentSpace J x) := momentDeriv_mul (hΨ x) (hΧ x) v
  have hm₂ (x : M) (v : TangentSpace J x) := momentDeriv_mul (hΦ x) (hΨ x) v
  refine eq_of_toBilin_eq fun x v w => ?_
  simp only [fusionForm_toBilin, hadd]
  change _ + 2⁻¹ *
      (m.bilin _ (adjointEquiv I (Ψ x * Χ x) (momentDeriv I J (fun y => Ψ y * Χ y) x w)) -
        m.bilin _ (adjointEquiv I (Ψ x * Χ x) (momentDeriv I J (fun y => Ψ y * Χ y) x v))) =
    _ + 2⁻¹ * (m.bilin (momentDeriv I J (fun y => Φ y * Ψ y) x v) _ -
      m.bilin (momentDeriv I J (fun y => Φ y * Ψ y) x w) _)
  simp only [hm₁, hm₂, hA, map_add, LinearMap.add_apply, LinearEquiv.apply_symm_apply, hB]
  ring

/-- **Fusion is associative**: the fusion product of two lists of spaces, one after the other, is
the fusion of the fusion product of the first list with that of the second. -/
theorem fusionProductForm_append
    (S T : List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × (M → G)))
    (hS : ∀ q ∈ S, MDifferentiable J I q.2) (hT : ∀ q ∈ T, MDifferentiable J I q.2) :
    m.fusionProductForm J (S ++ T) = m.fusionForm J (m.fusionProductForm J S +
      m.fusionProductForm J T) (S.map Prod.snd).prod (T.map Prod.snd).prod := by
  have hp (L : List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × (M → G)))
      (hL : ∀ q ∈ L, MDifferentiable J I q.2) : MDifferentiable J I (L.map Prod.snd).prod :=
    mdifferentiable_list_prod (List.forall_mem_map.2 hL)
  induction S with
  | nil =>
    refine eq_of_toBilin_eq fun x v w => ?_
    have h (u : TangentSpace J x) : momentDeriv I J (1 : M → G) x u = 0 := momentDeriv_const 1 x u
    have h₀ (z : E) : m.bilin 0 z = 0 := LinearMap.congr_fun (map_zero m.bilin) z
    rw [OrthogonalStructure.fusionProductForm, List.nil_append, zero_add, List.map_nil,
      List.prod_nil, fusionForm_toBilin, h, h, h₀, h₀, sub_zero, mul_zero, add_zero]
  | cons q S ih =>
    have h := ih fun q hq => hS q (List.mem_cons_of_mem _ hq)
    rw [List.cons_append, OrthogonalStructure.fusionProductForm, h, List.map_append,
      List.prod_append, fusionForm_assoc m J _ _ _ (hS q (by simp))
        (hp S fun q hq => hS q (List.mem_cons_of_mem _ hq)) (hp T hT)]
    rfl

end

/-- **The fused double**: for simultaneous conjugation, with its two-form and the commutator as
moment map, `G × G` is a quasi-Hamiltonian space. -/
theorem isQuasiHamiltonian_fusedDoubleForm [I.Boundaryless] (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    [A : MulAction G (G × G)]
    (hA : ∀ (g : G) (p : G × G), A.smul g p = (g * p.1 * g⁻¹, g * p.2 * g⁻¹)) :
    IsQuasiHamiltonian (I.prod I) m m.fusedDoubleForm fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ := by
  obtain rfl : A = MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom :=
    MulAction.ext (funext fun g => funext fun p => hA g p)
  rw [← doubleTwoForm_eq_fusedDoubleForm]
  exact isQuasiHamiltonian_double m hm

end LieGroup
