import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Comap
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Double
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusionProductSpace
import Canon.Lemmas.Manifold.EuclideanTransfer

/-!
# The double and the fusion product as quasi-Hamiltonian spaces

The double `G × G` and the fusion product of two spaces, given Euclidean charts, are objects.

## Main results

* `LieGroup.exists_quasiHamiltonianSpace_double`: the double.
* `LieGroup.exists_quasiHamiltonianSpace_fusion`: the fusion product.
-/

open Set Function
open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The double as an object**: `G × G` with simultaneous conjugation and the commutator as
moment map. -/
theorem exists_quasiHamiltonianSpace_double [T2Space G] (m : OrthogonalStructure 𝓘(ℝ, E) G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d) (e : M.carrier ≃ₜ G × G),
      ContMDiff (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ e ∧
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓡 d) ∞ e.symm ∧
      (∀ (g : G) (p : M.carrier), e (g • p) = (g * (e p).1 * g⁻¹, g * (e p).2 * g⁻¹)) ∧
      (∀ p, M.momentMap p = (e p).1 * (e p).2 * (e p).1⁻¹ * (e p).2⁻¹) ∧
      M.form = Manifold.pullback (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) e m.doubleTwoForm := by
  let act : MulAction G (G × G) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  have hD := isQuasiHamiltonian_double (I := 𝓘(ℝ, E)) m hm
  obtain ⟨d, ch, mf, hf, hg⟩ :=
    (Homeomorph.refl (G × G)).exists_euclidean_chartedSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E))
  have hq := hD.comap hf hg (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  exact ⟨d,
    { carrier := G × G
      chartedSpace := ch
      isManifold := mf
      mulAction := act
      form := _
      momentMap := _
      isQuasiHamiltonian := hq },
    Homeomorph.refl (G × G), hf, hg, fun _ _ => rfl, fun _ => rfl, rfl⟩

/-- **The fusion product as an object**: the product with the diagonal action and the product of
the moment maps. -/
theorem exists_quasiHamiltonianSpace_fusion {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d₁ d₂ : ℕ} (M₁ : QuasiHamiltonianSpace.{v} m d₁)
    (M₂ : QuasiHamiltonianSpace.{v} m d₂) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{v} m d) (e : M.carrier ≃ₜ M₁.carrier × M₂.carrier),
      ContMDiff (𝓡 d) ((𝓡 d₁).prod (𝓡 d₂)) ∞ e ∧
      ContMDiff ((𝓡 d₁).prod (𝓡 d₂)) (𝓡 d) ∞ e.symm ∧
      (∀ (g : G) (p : M.carrier), e (g • p) = (g • (e p).1, g • (e p).2)) ∧
      (∀ p, M.momentMap p = M₁.momentMap (e p).1 * M₂.momentMap (e p).2) ∧
      M.form = Manifold.pullback (𝓡 d) ((𝓡 d₁).prod (𝓡 d₂)) e
        (m.fusionForm ((𝓡 d₁).prod (𝓡 d₂))
          (Manifold.pullback ((𝓡 d₁).prod (𝓡 d₂)) (𝓡 d₁) Prod.fst M₁.form +
            Manifold.pullback ((𝓡 d₁).prod (𝓡 d₂)) (𝓡 d₂) Prod.snd M₂.form)
          (fun p => M₁.momentMap p.1) fun p => M₂.momentMap p.2) := by
  have hF := isQuasiHamiltonian_fusionProduct m hm (𝓡 d₁) (𝓡 d₂) M₁.form M₁.momentMap M₂.form
    M₂.momentMap M₁.isQuasiHamiltonian M₂.isQuasiHamiltonian
  obtain ⟨d, ch, mf, hf, hg⟩ :=
    (Homeomorph.refl (M₁.carrier × M₂.carrier)).exists_euclidean_chartedSpace
      ((𝓡 d₁).prod (𝓡 d₂))
  have hq := hF.comap hf hg (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  exact ⟨d,
    { carrier := M₁.carrier × M₂.carrier
      chartedSpace := ch
      isManifold := mf
      form := _
      momentMap := _
      isQuasiHamiltonian := hq },
    Homeomorph.refl (M₁.carrier × M₂.carrier), hf, hg, fun _ _ => rfl, fun _ => rfl, rfl⟩

end LieGroup

end
