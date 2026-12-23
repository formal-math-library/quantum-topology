import Canon.Lemmas.FurtherTheory.QuasiHamiltonian.InternalBraid
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Comap
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.IsomorphismExamples
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SpaceConstructions

/-!
# Isomorphism classes of quasi-Hamiltonian spaces and fusion

Isomorphism is transitive and keeps the dimension of a nonempty space. Fusion is commutative on
isomorphism classes: the two orders in which a space can be fused give isomorphic spaces, by both
braid isomorphisms.

## Main results

* `FurtherTheory.QuasiHamiltonian.isIsomorphic_trans`, `FurtherTheory.QuasiHamiltonian.dim_eq`.
* `FurtherTheory.QuasiHamiltonian.exists_braid_internalFusion`: internal fusion.
* `FurtherTheory.QuasiHamiltonian.exists_braid_fusion`: the fusion product of two spaces.
* `FurtherTheory.QuasiHamiltonian.isIsomorphic_fusion_congr`: fusion of isomorphic spaces.
-/

open Function LieGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.QuasiHamiltonian

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {m : OrthogonalStructure 𝓘(ℝ, E) G} {d d' d'' : ℕ}

/-- Isomorphism of quasi-Hamiltonian spaces is transitive. -/
theorem isIsomorphic_trans {M : QuasiHamiltonianSpace.{0} m d} {M' : QuasiHamiltonianSpace.{0} m d'}
    {M'' : QuasiHamiltonianSpace.{0} m d''} (h : M.IsIsomorphic M') (h' : M'.IsIsomorphic M'') :
    M.IsIsomorphic M'' := by
  obtain ⟨f, hf, hform, hmom⟩ := h
  obtain ⟨f', hf', hform', hmom'⟩ := h'
  refine ⟨f.trans f', fun g p => (congrArg f' (hf g p)).trans (hf' g (f p)), ?_,
    fun p => (hmom' (f p)).trans (hmom p)⟩
  rw [← hform, ← hform', ← Manifold.pullback_comp_form (f'.contMDiff.mdifferentiable (by simp))
    (f.contMDiff.mdifferentiable (by simp))]
  rfl

/-- Isomorphic nonempty spaces have the same dimension. -/
theorem dim_eq {M : QuasiHamiltonianSpace.{0} m d} {M' : QuasiHamiltonianSpace.{0} m d'}
    (h : M.IsIsomorphic M') (p : M.carrier) : d = d' := by
  obtain ⟨f, -⟩ := h
  have e := (f.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv.finrank_eq
  rwa [show Module.finrank ℝ (TangentSpace (𝓡 d) p) = d from finrank_euclideanSpace_fin,
    show Module.finrank ℝ (TangentSpace (𝓡 d') (f p)) = d' from finrank_euclideanSpace_fin] at e

/-- Two spaces carried to one manifold, where a diffeomorphism carries the action, the form and the
moment map of one to those of the other, are isomorphic. -/
theorem exists_isomorphism {F H X X' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace X] [ChartedSpace H X]
    {F' H' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H']
    {J' : ModelWithCorners ℝ F' H'} [TopologicalSpace X'] [ChartedSpace H' X']
    {M : QuasiHamiltonianSpace.{0} m d} {M' : QuasiHamiltonianSpace.{0} m d'}
    (e : M.carrier ≃ₘ⟮𝓡 d, J⟯ X) (e' : M'.carrier ≃ₘ⟮𝓡 d', J'⟯ X') {a : G → X → X}
    {a' : G → X' → X'} (ha : ∀ (g : G) (p : M.carrier), e (g • p) = a g (e p))
    (ha' : ∀ (g : G) (p : M'.carrier), e' (g • p) = a' g (e' p))
    {σ : (x : X) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    {σ' : (x : X') → TangentSpace J' x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : M.form = Manifold.pullback (𝓡 d) J e σ)
    (hσ' : M'.form = Manifold.pullback (𝓡 d') J' e' σ') {Φ : X → G} {Φ' : X' → G}
    (hΦ : ∀ p, M.momentMap p = Φ (e p)) (hΦ' : ∀ p, M'.momentMap p = Φ' (e' p))
    (S : X ≃ₘ⟮J, J'⟯ X') (hS : ∀ g x, S (a g x) = a' g (S x))
    (hSσ : Manifold.pullback J J' S σ' = σ) (hSΦ : ∀ x, Φ' (S x) = Φ x) :
    ∃ R : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M'.carrier, (∀ p, e' (R p) = S (e p)) ∧
      (∀ (g : G) (p : M.carrier), R (g • p) = g • R p) ∧
      Manifold.pullback (𝓡 d) (𝓡 d') R M'.form = M.form ∧
      ∀ p, M'.momentMap (R p) = M.momentMap p := by
  have hR : ∀ p, e' ((e.trans (S.trans e'.symm)) p) = S (e p) := fun p => e'.apply_symm_apply _
  refine ⟨e.trans (S.trans e'.symm), hR, fun g p => e'.injective ?_, ?_, fun p => ?_⟩
  · exact (hR _).trans ((congrArg S (ha g p)).trans ((hS g _).trans
      ((congrArg (a' g) (hR p)).symm.trans (ha' g _).symm)))
  · rw [hσ, hσ', ← hSσ, ← Manifold.pullback_comp_form (e'.contMDiff.mdifferentiable (by simp))
      ((e.trans (S.trans e'.symm)).contMDiff.mdifferentiable (by simp)),
      ← Manifold.pullback_comp_form (S.contMDiff.mdifferentiable (by simp))
      (e.contMDiff.mdifferentiable (by simp))]
    exact congrArg (fun f => Manifold.pullback (𝓡 d) J' f σ') (funext hR)
  · rw [hΦ', hR, hSΦ, hΦ]

section Internal

variable {E' G' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
  {n : OrthogonalStructure 𝓘(ℝ, E') G'}
  {E₀ G₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [Group G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
  {m₀ : OrthogonalStructure 𝓘(ℝ, E₀) G₀}
  {F H X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold J ∞ X]
  [MulAction (G × G × G') X] {σ : (x : X) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
  {Φ₁ Φ₂ : X → G} {Φ₃ : X → G'}

/-- **Commutativity of internal fusion**: for a space `X` of `G × G × G'`, fused to spaces `M` and
`M'` of a copy `G₀` of `G × G'` in the two orders, both braid isomorphisms are isomorphisms of `M`
with `M'`. -/
theorem exists_braid_internalFusion (φ : G₀ ≃* G × G')
    (h : IsQuasiHamiltonian J (m.prod (m.prod n)) σ fun x => (Φ₁ x, Φ₂ x, Φ₃ x))
    {M : QuasiHamiltonianSpace.{0} m₀ d} {M' : QuasiHamiltonianSpace.{0} m₀ d'}
    (e : M.carrier ≃ₘ⟮𝓡 d, J⟯ X) (e' : M'.carrier ≃ₘ⟮𝓡 d', J⟯ X)
    (he : ∀ (g : G₀) (p : M.carrier), e (g • p) = ((φ g).1, (φ g).1, (φ g).2) • e p)
    (he' : ∀ (g : G₀) (p : M'.carrier), e' (g • p) = ((φ g).1, (φ g).1, (φ g).2) • e' p)
    (hσ : M.form = Manifold.pullback (𝓡 d) J e (m.fusionForm J σ Φ₁ Φ₂))
    (hσ' : M'.form = Manifold.pullback (𝓡 d') J e' (m.fusionForm J σ Φ₂ Φ₁))
    (hΦ : ∀ p, φ (M.momentMap p) = (Φ₁ (e p) * Φ₂ (e p), Φ₃ (e p)))
    (hΦ' : ∀ p, φ (M'.momentMap p) = (Φ₂ (e' p) * Φ₁ (e' p), Φ₃ (e' p))) :
    ∃ R R' : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M'.carrier,
      (∀ p, e' (R p) = ((1 : G), Φ₁ (e p), (1 : G')) • e p) ∧
      (∀ p, e' (R' p) = ((Φ₂ (e p))⁻¹, (1 : G), (1 : G')) • e p) ∧
      ∀ T, T = R ∨ T = R' → (∀ (g : G₀) (p : M.carrier), T (g • p) = g • T p) ∧
        Manifold.pullback (𝓡 d) (𝓡 d') T M'.form = M.form ∧
        ∀ p, M'.momentMap (T p) = M.momentMap p := by
  have key : ∀ S : X ≃ₘ⟮J, J⟯ X,
      (∀ (g : G) (k : G') (x : X), S ((g, g, k) • x) = (g, g, k) • S x) →
      Manifold.pullback J J S (m.fusionForm J σ Φ₂ Φ₁) = m.fusionForm J σ Φ₁ Φ₂ →
      (∀ x, Φ₂ (S x) * Φ₁ (S x) = Φ₁ x * Φ₂ x) → (∀ x, Φ₃ (S x) = Φ₃ x) →
      ∃ R : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M'.carrier, (∀ p, e' (R p) = S (e p)) ∧
        (∀ (g : G₀) (p : M.carrier), R (g • p) = g • R p) ∧
        Manifold.pullback (𝓡 d) (𝓡 d') R M'.form = M.form ∧
        ∀ p, M'.momentMap (R p) = M.momentMap p := fun S h₁ h₂ h₃ h₄ =>
    exists_isomorphism e e' he he' hσ hσ'
      (Φ := fun x => φ.symm (Φ₁ x * Φ₂ x, Φ₃ x)) (Φ' := fun x => φ.symm (Φ₂ x * Φ₁ x, Φ₃ x))
      (fun p => by rw [← hΦ, φ.symm_apply_apply]) (fun p => by rw [← hΦ', φ.symm_apply_apply])
      S (fun g x => h₁ _ _ x) h₂ fun x => by simp only [h₃, h₄]
  obtain ⟨S, hS, h₁, h₂, h₃, h₄⟩ := exists_internalBraid h
  obtain ⟨S', hS', h₁', h₂', h₃', h₄'⟩ := exists_internalBraid' h
  obtain ⟨R, hR, hR'⟩ := key S h₁ h₂ h₃ h₄
  obtain ⟨T, hT, hT'⟩ := key S' h₁' h₂' h₃' h₄'
  refine ⟨R, T, fun p => (hR p).trans (hS _), fun p => (hT p).trans (hS' _), fun U hU => ?_⟩
  rcases hU with rfl | rfl
  exacts [hR', hT']

end Internal

/-- **Commutativity of the fusion product**: a fusion product of `M₁` and `M₂` is isomorphic to one
of `M₂` and `M₁`, by the braid isomorphism `(x, y) ↦ (Φ₁ x • y, x)`. -/
theorem exists_braid_fusion {d₁ d₂ : ℕ} {M₁ : QuasiHamiltonianSpace.{0} m d₁}
    {M₂ : QuasiHamiltonianSpace.{0} m d₂} {M : QuasiHamiltonianSpace.{0} m d}
    {M' : QuasiHamiltonianSpace.{0} m d'}
    (e : M.carrier ≃ₘ⟮𝓡 d, (𝓡 d₁).prod (𝓡 d₂)⟯ M₁.carrier × M₂.carrier)
    (e' : M'.carrier ≃ₘ⟮𝓡 d', (𝓡 d₂).prod (𝓡 d₁)⟯ M₂.carrier × M₁.carrier)
    (he : ∀ (g : G) (p : M.carrier), e (g • p) = (g • (e p).1, g • (e p).2))
    (he' : ∀ (g : G) (p : M'.carrier), e' (g • p) = (g • (e' p).1, g • (e' p).2))
    (hσ : M.form = Manifold.pullback (𝓡 d) ((𝓡 d₁).prod (𝓡 d₂)) e
      (m.pairFusionForm (𝓡 d₁) (𝓡 d₂) M₁.form M₁.momentMap M₂.form M₂.momentMap))
    (hσ' : M'.form = Manifold.pullback (𝓡 d') ((𝓡 d₂).prod (𝓡 d₁)) e'
      (m.pairFusionForm (𝓡 d₂) (𝓡 d₁) M₂.form M₂.momentMap M₁.form M₁.momentMap))
    (hΦ : ∀ p, M.momentMap p = M₁.momentMap (e p).1 * M₂.momentMap (e p).2)
    (hΦ' : ∀ p, M'.momentMap p = M₂.momentMap (e' p).1 * M₁.momentMap (e' p).2) :
    ∃ R : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M'.carrier,
      (∀ p, e' (R p) = (M₁.momentMap (e p).1 • (e p).2, (e p).1)) ∧
      (∀ (g : G) (p : M.carrier), R (g • p) = g • R p) ∧
      Manifold.pullback (𝓡 d) (𝓡 d') R M'.form = M.form ∧
      ∀ p, M'.momentMap (R p) = M.momentMap p := by
  obtain ⟨S, hS, h₁, h₂, h₃⟩ := M₁.isQuasiHamiltonian.exists_braiding M₂.isQuasiHamiltonian
  obtain ⟨R, hR, h⟩ := exists_isomorphism e e' (a := fun g x => g • x) (a' := fun g x => g • x)
    he he' hσ hσ' (Φ := fun x => M₁.momentMap x.1 * M₂.momentMap x.2)
    (Φ' := fun x => M₂.momentMap x.1 * M₁.momentMap x.2) hΦ hΦ' S h₁ h₂ h₃
  exact ⟨R, fun p => (hR p).trans (hS _), h⟩

/-- **Fusion on isomorphism classes**: fusion products of isomorphic spaces are isomorphic. -/
theorem isIsomorphic_fusion_congr {d₁ d₂ d₁' d₂' : ℕ} {M₁ : QuasiHamiltonianSpace.{0} m d₁}
    {M₂ : QuasiHamiltonianSpace.{0} m d₂} {M₁' : QuasiHamiltonianSpace.{0} m d₁'}
    {M₂' : QuasiHamiltonianSpace.{0} m d₂'} {M : QuasiHamiltonianSpace.{0} m d}
    {M' : QuasiHamiltonianSpace.{0} m d'}
    (h₁ : M₁.IsIsomorphic M₁') (h₂ : M₂.IsIsomorphic M₂')
    (e : M.carrier ≃ₘ⟮𝓡 d, (𝓡 d₁).prod (𝓡 d₂)⟯ M₁.carrier × M₂.carrier)
    (e' : M'.carrier ≃ₘ⟮𝓡 d', (𝓡 d₁').prod (𝓡 d₂')⟯ M₁'.carrier × M₂'.carrier)
    (he : ∀ (g : G) (p : M.carrier), e (g • p) = (g • (e p).1, g • (e p).2))
    (he' : ∀ (g : G) (p : M'.carrier), e' (g • p) = (g • (e' p).1, g • (e' p).2))
    (hσ : M.form = Manifold.pullback (𝓡 d) ((𝓡 d₁).prod (𝓡 d₂)) e
      (m.pairFusionForm (𝓡 d₁) (𝓡 d₂) M₁.form M₁.momentMap M₂.form M₂.momentMap))
    (hσ' : M'.form = Manifold.pullback (𝓡 d') ((𝓡 d₁').prod (𝓡 d₂')) e'
      (m.pairFusionForm (𝓡 d₁') (𝓡 d₂') M₁'.form M₁'.momentMap M₂'.form M₂'.momentMap))
    (hΦ : ∀ p, M.momentMap p = M₁.momentMap (e p).1 * M₂.momentMap (e p).2)
    (hΦ' : ∀ p, M'.momentMap p = M₁'.momentMap (e' p).1 * M₂'.momentMap (e' p).2) :
    M.IsIsomorphic M' := by
  obtain ⟨f₁, hf₁, hform₁, hmom₁⟩ := h₁
  obtain ⟨f₂, hf₂, hform₂, hmom₂⟩ := h₂
  have c₁ := M₁'.isQuasiHamiltonian.contMDiff_momentMap.mdifferentiable (n := ∞) (by simp)
  have c₂ := M₂'.isQuasiHamiltonian.contMDiff_momentMap.mdifferentiable (n := ∞) (by simp)
  have s₁ := f₁.contMDiff.mdifferentiable (n := ∞) (by simp)
  have s₂ := f₂.contMDiff.mdifferentiable (n := ∞) (by simp)
  let S : (M₁.carrier × M₂.carrier) ≃ₘ⟮(𝓡 d₁).prod (𝓡 d₂), (𝓡 d₁').prod (𝓡 d₂')⟯
      M₁'.carrier × M₂'.carrier :=
    ⟨f₁.toEquiv.prodCongr f₂.toEquiv,
      (f₁.contMDiff.comp contMDiff_fst).prodMk (f₂.contMDiff.comp contMDiff_snd),
      (f₁.symm.contMDiff.comp contMDiff_fst).prodMk (f₂.symm.contMDiff.comp contMDiff_snd)⟩
  have hS := S.contMDiff.mdifferentiable (n := ∞) (by simp)
  have hform : Manifold.pullback ((𝓡 d₁).prod (𝓡 d₂)) ((𝓡 d₁').prod (𝓡 d₂')) S
      (m.pairFusionForm (𝓡 d₁') (𝓡 d₂') M₁'.form M₁'.momentMap M₂'.form M₂'.momentMap) =
        m.pairFusionForm (𝓡 d₁) (𝓡 d₂) M₁.form M₁.momentMap M₂.form M₂.momentMap := by
    refine (pullback_fusionForm m hS _ (c₁.comp mdifferentiable_fst)
      (c₂.comp mdifferentiable_snd)).trans ?_
    rw [Manifold.pullback_add, ← Manifold.pullback_comp_form mdifferentiable_fst hS,
      ← Manifold.pullback_comp_form mdifferentiable_snd hS, OrthogonalStructure.pairFusionForm,
      ← hform₁, ← hform₂, ← Manifold.pullback_comp_form s₁ mdifferentiable_fst,
      ← Manifold.pullback_comp_form s₂ mdifferentiable_snd]
    exact congrArg₂ (m.fusionForm _ _) (funext fun x => hmom₁ x.1) (funext fun x => hmom₂ x.2)
  obtain ⟨R, -, hR⟩ := exists_isomorphism e e' (a := fun g x => g • x) (a' := fun g x => g • x)
    he he' hσ hσ' (Φ := fun x => M₁.momentMap x.1 * M₂.momentMap x.2)
    (Φ' := fun x => M₁'.momentMap x.1 * M₂'.momentMap x.2) hΦ hΦ' S
    (fun g x => Prod.ext (hf₁ g x.1) (hf₂ g x.2)) hform fun x => by
      show M₁'.momentMap (f₁ x.1) * M₂'.momentMap (f₂ x.2) = _
      rw [hmom₁, hmom₂]
  exact ⟨R, hR⟩

end FurtherTheory.QuasiHamiltonian
