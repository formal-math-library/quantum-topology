/-
Independence of the value of a characteristic cocycle from the classifying map.
-/
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.FurtherTheory.ChernSimons.Transgression

/-!
# The value of the universal cochain for two connections

Over a manifold of dimension at most three, let `F₀`, `F₁` be classifying maps of connections
`A₀`, `A₁` on one bundle. The values of the universal cochain on the images of a three-cycle
differ, modulo the integers, by the integral of the transgression form from `A₀` to `A₁`.

## Main results

* `FurtherTheory.Transgression.cochain_add_transgression`: the comparison.
* `FurtherTheory.Transgression.exists_constantMap`: the case of a constant map of bases.
-/

open Bundle MulOpposite Manifold Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.Transgression

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : ChernSimons.UniversalData I G ξ lam)
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A₀ A₁ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  (h₀ : P.IsConnection I IP hP A₀) (h₁ : P.IsConnection I IP hP A₁)

include h₀ h₁ in
/-- The value at the classifying map of `A₀`, with the transgression added, is the value at the
classifying map of `A₁`. -/
theorem cochain_add_transgression (hdim : Module.finrank ℝ EX ≤ 3)
    (F₀ : PrincipalBundle.connectionMaps D.connection A₀)
    (F₁ : PrincipalBundle.connectionMaps D.connection A₁) {f₀ f₁ : X → D.B}
    (hf₀ : ContMDiff IX D.IB ∞ f₀) (hf₁ : ContMDiff IX D.IB ∞ f₁)
    (hF₀ : ∀ p, f₀ (P.proj p) = D.bundle.proj (F₀.1 p))
    (hF₁ : ∀ p, f₁ (P.proj p) = D.bundle.proj (F₁.1 p))
    {η : (x : X) → TangentSpace IX x [⋀^Fin 3]→L[ℝ] ℝ}
    (hη : pullback IP IX P.proj η = LieGroup.chernSimonsForm (k := 1) (𝒜 := ⊤) D.form
      ⟨A₀, AffineSubspace.mem_top _ _ _⟩ ⟨A₁, AffineSubspace.mem_top _ _ _⟩)
    {x : SmoothSimplex IX X 3 →₀ ℤ} (hx : chainBoundary 2 x = 0) :
    ((D.cochain (pushChain hf₀ 3 x) + chainIntegral IX η x : ℝ) : AddCircle (1 : ℝ)) =
      (D.cochain (pushChain hf₁ 3 x) : AddCircle (1 : ℝ)) := by
  have hex : ∃ K : ℝ × P.E → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K ∧
      (∀ (g : G) t p, K (t, op g • p) = op g • K (t, p)) ∧
      ∀ q, D.connection (K q) ∘L mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q = segment A₀ A₁ q := by
    let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    obtain ⟨K, hK⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod IX)
      (show Module.finrank ℝ (ℝ × EX) ≤ 4 by rw [Module.finrank_prod, Module.finrank_self]; omega)
      (𝓘(ℝ, ℝ).prod IP) (P.prod ℝ (Homeomorph.refl (ℝ × X))) (hP.prod 𝓘(ℝ, ℝ) ℝ) _
      (PrincipalBundle.isConnection_universalConnectionSegment h₀ h₁)
    exact ⟨K, hK.1, fun g t p => hK.2.1 g (t, p), hK.2.2⟩
  obtain ⟨K, hK, hKg, hKA⟩ := hex
  obtain ⟨k, hk, hkK⟩ := hP.exists_baseMap_prod D.isSmooth hK hKg
  obtain ⟨W, hW, -, hpull⟩ := exists_segmentBase h₀ h₁ D.form
  have hend : ∀ t : ℝ, ∀ {B : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G},
      (∀ p v, (1 - t) • A₀ p v + t • A₁ p v = B p v) →
      (fun p => K (t, p)) ∈ PrincipalBundle.connectionMaps D.connection B := fun t B hB =>
    D.slice_mem_connectionMaps hK hKg (fun q v => DFunLike.congr_fun (hKA q) v) t hB
  have hk0 := D.cochain_pushChain_eq h₀ hdim ⟨_, hend 0 (B := A₀) fun p v => by simp⟩ F₀
    (f₀ := fun m => k (0, m)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) hf₀
    (fun p => hkK 0 p) hF₀ hx
  have hk1 := D.cochain_pushChain_eq h₁ hdim ⟨_, hend 1 (B := A₁) fun p v => by simp⟩ F₁
    (f₀ := fun m => k (1, m)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) hf₁
    (fun p => hkK 1 p) hF₁ hx
  have hkW : pullback (𝓘(ℝ, ℝ).prod IX) D.IB k D.chernWeilForm = W := by
    have e : pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj)
        (pullback (𝓘(ℝ, ℝ).prod IX) D.IB k D.chernWeilForm) =
          pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W := by
      rw [hpull, ← pullback_comp (hk.mdifferentiable (by simp))
         ((contMDiff_id.prodMap hP.contMDiff_proj).mdifferentiable (by simp)),
       show k ∘ Prod.map id P.proj = D.bundle.proj ∘ K from funext fun q => hkK q.1 q.2,
       pullback_comp (D.isSmooth.contMDiff_proj.mdifferentiable (by simp))
         (hK.mdifferentiable (by simp)), D.pullback_chernWeilForm,
       ← LieGroup.chernWeilForm_comp_mfderiv hK D.form
         (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections D.isConnection)]
      exact congrArg _ (funext hKA)
    exact sub_eq_zero.1 (hP.eq_zero_of_pullback_prod (funext fun q =>
      ContinuousAlternatingMap.ext fun v =>
        sub_eq_zero.2 (congrFun (congrArg DFunLike.coe (congrFun e q)) v)))
  have h := D.cochain_ends_sub hk hx
  rw [← hk1, ← hk0, hkW, chainIntegral_crossOne_unitPath hW (form_apply h₀ h₁ D.form hpull hη) x]
    at h
  rw [AddCircle.coe_add, add_comm]
  exact (sub_eq_iff_eq_add.1 h).symm

include h₁ in
/-- On a bundle with a section a classifying map over a constant has, against a connection, a
transgression form whose integral over a three-cycle is the value of the universal cochain at a
classifying map of the connection, while its own value is zero, modulo the integers. -/
theorem exists_constantMap (hdim : Module.finrank ℝ EX ≤ 3) (e₀ : D.bundle.E) {s : X → P.E}
    (hs : ContMDiff IX IP ∞ s) (hsec : ∀ m, P.proj (s m) = m) :
    ∃ (F : P.E → D.bundle.E) (b : D.B) (η : (x : X) → TangentSpace IX x [⋀^Fin 3]→L[ℝ] ℝ)
      (Ω : (x : X) → TangentSpace IX x [⋀^Fin 4]→L[ℝ] ℝ),
      ContMDiff IP D.IP ∞ F ∧ (∀ (g : G) p, F (op g • p) = op g • F p) ∧
      (∀ p, b = D.bundle.proj (F p)) ∧
      pullback IP IX P.proj η = LieGroup.chernSimonsForm (k := 1) (𝒜 := ⊤) D.form
        ⟨fun p => D.connection (F p) ∘L mfderiv IP D.IP F p, AffineSubspace.mem_top _ _ _⟩
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩ ∧
      pullback IP IX P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP D.form A₁ ∧
      ∀ (F₁ : PrincipalBundle.connectionMaps D.connection A₁) (f₁ : X → D.B)
        (hf₁ : ContMDiff IX D.IB ∞ f₁), (∀ p, f₁ (P.proj p) = D.bundle.proj (F₁.1 p)) →
        ∀ x : SmoothSimplex IX X 3 →₀ ℤ, chainBoundary 2 x = 0 →
          (D.cochain (pushChain (f := fun _ : X => b) contMDiff_const 3 x) :
            AddCircle (1 : ℝ)) = 0 ∧
          (chainIntegral IX η x : AddCircle (1 : ℝ)) =
            (D.cochain (pushChain hf₁ 3 x) : AddCircle (1 : ℝ)) := by
  obtain ⟨A₀, hA₀, -, ⟨F, hF⟩, hF₀⟩ := D.exists_trivial_connectionMap hP e₀ hs hsec
  obtain rfl : (fun p => D.connection (F p) ∘L mfderiv IP D.IP F p) = A₀ := funext hF.2.2
  obtain ⟨η, hη⟩ := exists_form hA₀ h₁ D.form
  obtain ⟨Ω, -, hΩ⟩ := h₁.exists_baseForm D.form
  refine ⟨F, D.bundle.proj e₀, η, Ω, hF.1, hF.2.1, fun p => (hF₀ p).symm, hη, hΩ,
    fun F₁ f₁ hf₁ hfF₁ x hx => ⟨D.cochain_pushChain_const _ _, ?_⟩⟩
  have h := cochain_add_transgression D hA₀ h₁ hdim ⟨F, hF⟩ F₁
    (f₀ := fun _ => D.bundle.proj e₀) contMDiff_const hf₁ (fun p => (hF₀ p).symm) hfF₁ hη hx
  rwa [AddCircle.coe_add, D.cochain_pushChain_const, zero_add] at h

end FurtherTheory.Transgression

end
