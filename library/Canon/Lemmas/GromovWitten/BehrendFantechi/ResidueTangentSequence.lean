/-
The chart of the residues carries the obstruction theory of the stable maps.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.DomainPairing
import Canon.Lemmas.GromovWitten.BehrendFantechi.ObstructionVectors
import Canon.Lemmas.GromovWitten.BehrendFantechi.ResidueSequence
import Canon.Lemmas.GromovWitten.BehrendFantechi.ResidueVectors

/-!
# The obstruction theory of the chart of the residues

Let `N` and `O` be the deformations and the obstructions in the chart of the residues at a fixed
stable map `f` from a curve `C` to the sphere.  There is an exact sequence

`0 → Aut C → H⁰(C, f^*T) → N → O ⊕ Def C → H¹(C, f^*T) → 0`

in which the map from `N` to `O` is the derivative of the residues.

## Main results

* `GromovWitten.FixedMaps.exists_exact_residueVectors`: the sequence for vectors at the vertices.
* `GromovWitten.FixedMaps.nonempty_tangentSequence_residueObstructionChart`: the chart carries the
  obstruction theory of the maps.
-/

open Function StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten

/-- Let `S → N → M → 0` be exact, and let `q` embed `O` in `H`.  If maps `D` from `N` to `O` and `c`
from `M` to `H` cancel each other in `H`, then `S → N → O ⊕ M → H` is exact. -/
theorem exact_prod_coprod {R S N O M H : Type*} [Ring R] [AddCommGroup S] [AddCommGroup N]
    [AddCommGroup O] [AddCommGroup M] [AddCommGroup H] [Module R S] [Module R N] [Module R O]
    [Module R M] [Module R H] {s : S →ₗ[R] N} {p : N →ₗ[R] M} {D : N →ₗ[R] O} {q : O →ₗ[R] H}
    {c : M →ₗ[R] H} (hs : Exact s p) (hp : Surjective p) (hq : Injective q)
    (h : ∀ y, q (D y) + c (p y) = 0) :
    Exact s (D.prod p) ∧ Exact (D.prod p) (q.coprod c) := by
  refine ⟨fun y => ⟨fun hy => (hs y).1 (congrArg Prod.snd hy), ?_⟩,
    fun ⟨o, m⟩ => ⟨fun hy => ?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    have h0 := hs.apply_apply_eq_zero x
    refine Prod.ext (hq ?_) h0
    simpa [h0] using h (s x)
  · obtain ⟨y, rfl⟩ := hp m
    exact ⟨y, Prod.ext (hq (add_right_cancel ((h y).trans hy.symm))) rfl⟩
  · rintro ⟨y, hy⟩
    rw [← hy]
    exact h y

namespace FixedMaps

variable {g d a b e : ℕ} (hd : 0 < d) (Γ : FixedGraph g d 0 a b e)

/-- **The exact sequence of the chart of the residues**, for the vectors at the vertices. -/
theorem exists_exact_residueVectors : ∃ (ρ : ∀ v, (graphVertex hd Γ v).FibreResidue)
    (δ : ∀ v C, (graphVertex hd Γ v).bundle.fibre C →ₗ[ℂ]
      ((hodgeBundle (Γ.genus v) (numPoints Γ ![] v)).dual.power (d !)).fibre C)
    (hδ : ∀ v, (ρ v).IsDerivative (δ v))
    (S : (NaturalRepresentation.sections Γ ![] (d ! : ℕ) (d ! : ℕ) 2).Hom
      (vertexVectors (vertexAction hd Γ)))
    (P : (vertexVectors (vertexAction hd Γ)).Hom (.movingDeformations Γ ![] (d ! : ℕ))),
    ∀ D : AssembledMap Γ ![],
      Exact (mapDifferential D.map.mdifferentiable (branches_subset_specialSet D.map.curve)) (S D) ∧
        Exact (S D) ((residueVectors hδ D).prod (P D)) ∧
          Exact ((residueVectors hδ D).prod (P D))
            ((vertexObstruction D).coprod (domainObstruction (d ! : ℕ) D)) := by
  choose A U H ρ δ hδ hU using fun v => exists_isJetSequence Γ v hd
  let c (v : Fin a ⊕ Fin b) : ℂ := if v.isRight then 1 else -1
  have H' v := (H v).smul (c := c v) (by simp only [c]; split_ifs <;> norm_num)
  refine ⟨ρ, δ, hδ, sectionVectors H', domainVectors H', fun D => ⟨exact_sectionVectors H' hd D,
    exact_prod_coprod (exact_domainVectors H' D) (surjective_domainVectors H' D)
      (bijective_vertexObstruction hd D).1 fun y => LinearMap.ext fun θ => ?_⟩⟩
  let u (v : CurveVertex Γ ![]) (i : Fin (numPoints Γ ![] v.1)) : ℂ :=
    U v.1 (D.part v.1) (y v.1) (.inl ⟨i, v.2⟩)
  have hu v i : smoothingEquiv D (domainVectors H' D y) v.1 (.inl ⟨i, v.2⟩) = c v.1 * u v i :=
    congrFun (congrFun ((smoothingEquiv D).apply_symm_apply _) v.1) _
  refine (congrArg₂ (· + ·) (vertexObstruction_apply D _ θ) (domainObstruction_eq_sum hu θ)).trans
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v _ => ?_))
  refine (congrArg (· + _) (hU v.1 v.2 (u := u v) (fun _ => rfl) _)).trans ?_
  have h1 : (if v.1.isRight then -1 else 1) * c v.1 = -1 := by
    simp only [c]
    split_ifs <;> norm_num
  simp only [mul_assoc, ← Finset.mul_sum, ← mul_assoc (if v.1.isRight then -1 else 1 : ℂ), h1]
  simp

/-- **The chart of the residues carries the obstruction theory of the stable maps.** -/
theorem nonempty_tangentSequence_residueObstructionChart :
    Nonempty (residueObstructionChart hd Γ).TangentSequence := by
  obtain ⟨ρ, δ, hδ, S, P, h⟩ := exists_exact_residueVectors hd Γ
  let Q : (vertexVectors (vertexFormAction Γ)).Hom (.obstructions Γ ![] (d ! : ℕ) (d ! : ℕ) 2) :=
    ⟨vertexObstruction, isHom_vertexObstruction Γ⟩
  have h1 D := exact_ofSides (Q := Q) (h D).2
  have h2 D := surjective_ofSides (E' := .movingDeformations Γ ![] (d ! : ℕ)) (Q := Q)
    (c := domainObstruction (d ! : ℕ) D) (bijective_vertexObstruction hd D).2
  exact ⟨{
    deformations := deformationFibres hd Γ
    obstructions := obstructionFibres hd Γ
    derivative := (residueVectors hδ).ofSides.toSides
    tendsto_derivative := tendsto_residueVectors hδ
    ofSections := S.toSides
    toDomain := P.ofSides
    toObstructions := Q.ofSides
    exact_differential := fun D => S.exact_toSides (h D).1
    exact_ofSections := fun D => (h1 D).1
    exact_derivative := fun D => (h1 D).2
    surjective := h2 }⟩

end FixedMaps

end GromovWitten
