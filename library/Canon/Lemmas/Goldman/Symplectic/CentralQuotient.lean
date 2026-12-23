/-
The quotient of the representations with central centraliser in a compact Lie group.
-/
import Canon.Lemmas.Goldman.Symplectic.CentraliserOpen
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Canon.Lemmas.Goldman.Symplectic.QuotientSection
import Canon.Lemmas.Manifold.LieGroupModel

/-!
# The central locus modulo conjugation

For a compact Lie group over any model, connected or not, the representations of a surface group
with centraliser equal to the centre form, modulo conjugation, a Hausdorff manifold with a
countable basis.  The classes of smooth families are smooth, there is a section over a coordinate
through every representation and the tangent space at a class is the first cohomology in the
adjoint representation.

## Main results

* `Goldman.exists_centralQuotient`
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type} [Group π] {g : ℕ}

/-- **The quotient of the central locus.** -/
theorem exists_centralQuotient (e : π ≃* SurfaceGroup g) :
    ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M)
      (p : centralLocus π G → M),
      (∀ φ φ', p φ = p φ' ↔ ∃ k : G, (MulAut.conj k).toMonoidHom.comp φ.1 = φ'.1) ∧
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (ρ : V → centralLocus π G), (∀ γ, ContMDiff 𝓘(ℝ, V) I ∞ fun v => (ρ v).1 γ) →
          ContMDiff 𝓘(ℝ, V) (𝓡 d) ∞ fun v => p (ρ v)) ∧
      (∀ φ, ∃ (W : Set M) (κ : M → EuclideanSpace ℝ (Fin d))
        (s : EuclideanSpace ℝ (Fin d) → centralLocus π G), IsOpen W ∧ p φ ∈ W ∧
          ContMDiffOn (𝓡 d) (𝓡 d) ∞ κ W ∧ (∀ γ, ContMDiff (𝓡 d) I ∞ fun z => (s z).1 γ) ∧
          s (κ (p φ)) = φ ∧ ∀ x ∈ W, p (s (κ x)) = x) ∧
      letI := LieGroup.modelChartedSpace I G
      haveI := LieGroup.lieGroup_model I G
      ∀ φ : centralLocus π G,
        ∃ Θ : H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
            TangentSpace (𝓡 d) (p φ),
          ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ : V → centralLocus π G) (y : V),
            (∀ γ, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun v => (ρ v).1 γ) y) → ρ y = φ → ∀ v : V,
            ∃ u : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)),
              (∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun v => (ρ v).1 γ) y v) ∧
              @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, V) (𝓡 d) (fun v => p (ρ v)) y v) =
                @id (EuclideanSpace ℝ (Fin d)) (Θ (H1π _ u)) := by
  let := LieGroup.modelChartedSpace I G
  have := LieGroup.lieGroup_model I G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨B, hB, hsym, hpos⟩ := LieGroup.exists_invariant_posDef (E := E) (G := G)
  have hnd : ∀ a, (∀ b, B a b = 0) → a = 0 := fun a ha => hpos a (ha a)
  have hconj : ∀ k : G, ∀ φ ∈ centralLocus π G,
      (MulAut.conj k).toMonoidHom.comp φ ∈ centralLocus π G :=
    fun k φ hφ => conjHom_mem_centralLocus k hφ
  have hUZ : centralLocus π G ⊆
      centralizerLocus G π (Representation.invariants (chartAdRep (G := G) 𝓘(ℝ, E))) :=
    fun φ hφ X => forall_chartAd_apply_eq_iff_of_mem_centralLocus hφ X
  have hZ := invariants_chartAdRep_le_center (I := 𝓘(ℝ, E)) (G := G)
  obtain ⟨M, _, _, _, _, p, hp⟩ := exists_isSmoothQuotient_of_dim (centralLocus π G)
    (isOpen_centralLocus_of_compact (E := E) π) hconj
    (actsFreelyProperlyModCenter_of_subset_centralLocus subset_rfl hconj) e B hB hsym hnd hZ hUZ
    rfl
  refine ⟨_, M, _, inferInstance, hp.secondCountableTopology e, inferInstance, inferInstance, p,
    fun φ φ' => hp.eq_iff φ φ', fun V _ _ _ ρ hρ =>
      hp.contMDiff_proj e fun γ => (LieGroup.contMDiff_model_iff I G).2 (hρ γ), fun φ => ?_,
    fun φ => hp.exists_linearEquiv_H1_of_fixed e B hB hsym hnd hZ hUZ φ⟩
  obtain ⟨W, κ, s, hW, hφW, hκ, hs, h₀, hps⟩ := hp.exists_coordinate_section φ
    (hp.exists_localSection_of_fixed e B hB hsym hnd hZ hUZ (p φ))
  exact ⟨W, κ, s, hW, hφW, hκ, fun γ => (LieGroup.contMDiff_model_iff I G).1 (hs γ), h₀, hps⟩

end Goldman

end
