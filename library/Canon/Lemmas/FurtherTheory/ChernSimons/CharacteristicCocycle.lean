/-
The equation and the naturality of characteristic differential cocycles.
-/
import Canon.FurtherTheory.CharacteristicCocycle
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The equation of a characteristic cocycle

The cochain `f^*h + η` of a characteristic cocycle has coboundary `w(Ω) - f^*c`, the form `w(Ω)` of
a connection is smooth, and the cocycle is natural in maps of bundles, in every degree.

## Main results

* `FurtherTheory.WeylPolynomial.bijective_even`: in even degree the elements are invariant forms.
* `FurtherTheory.WeylPolynomial.exists_baseForm`: the form of a connection descends to the base.
* `FurtherTheory.WeylPolynomial.exists_transgression`: so does the transgression of two connections.
* `FurtherTheory.WeylPolynomial.chainIntegral_chainBoundary`: the transgression formula on chains.
* `FurtherTheory.CharacteristicCocycle.exists_of_map`: the cocycle of a classifying map.
* `FurtherTheory.CharacteristicCocycle.cochain_boundary`: the equation `δh = w(Ω) - c`.
* `FurtherTheory.CharacteristicCocycle.isSmoothForm_curvature`: the form `w(Ω)` is smooth.
* `FurtherTheory.CharacteristicCocycle.eq_pushChain`: naturality in maps of bundles.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A A₀ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth IY I IQ}
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

namespace WeylPolynomial

omit [FiniteDimensional ℝ E] in
/-- In even degree the elements are the invariant forms. -/
theorem bijective_even (k : ℕ) : Function.Bijective (even (I := I) (G := G) (k := k)) := by
  refine ⟨fun a b h => by cases h; rfl, fun p => ?_⟩
  have h : ∀ n (p : WeylPolynomial I G n), ∀ h : n = 2 * k + 1, ∃ w, even w = h ▸ p := by
    rintro _ (@⟨k', w⟩ | k') h
    · obtain rfl : k' = k := by omega
      exact ⟨w, rfl⟩
    · omega
  exact h _ p rfl

variable {n : ℕ} (w : WeylPolynomial I G n)

/-- The form of a connection is the pullback of a smooth form on the base. -/
theorem exists_baseForm (hA : P.IsConnection I IP hP A) :
    ∃ Ω : (x : X) → TangentSpace IX x [⋀^Fin (n + 1)]→L[ℝ] ℝ, IsSmoothForm IX Ω ∧
      pullback IP IX P.proj Ω = w.curvatureForm A := by
  cases w with
  | even w => exact ChernWeil.exists_baseForm hA w
  | odd k => exact ⟨0, isSmoothForm_zero, pullback_zero _⟩

/-- The form of a connection is closed. -/
theorem extDeriv_curvatureForm (hA : P.IsConnection I IP hP A) :
    extDeriv IP (w.curvatureForm A) = 0 := by
  cases w with
  | even w => exact LieGroup.extDeriv_chernWeilForm w (LieGroup.isSmoothForm_oneForm hA.contMDiff)
  | odd k =>
    have h := extDeriv_smul (I := IP) (0 : ℝ) ((odd k).curvatureForm A)
    rwa [zero_smul, zero_smul] at h

/-- The transgression of two connections is the pullback of a form on the base. -/
theorem exists_transgression (hA₀ : P.IsConnection I IP hP A₀) (hA : P.IsConnection I IP hP A) :
    ∃ η : (x : X) → TangentSpace IX x [⋀^Fin n]→L[ℝ] ℝ,
      pullback IP IX P.proj η = w.transgressionForm A₀ A := by
  cases w with
  | even w => exact Transgression.exists_form hA₀ hA w
  | odd k => exact ⟨0, pullback_zero _⟩

/-- Over a manifold without boundary that form is smooth. -/
theorem isSmoothForm_transgression [FiniteDimensional ℝ EX] [IX.Boundaryless]
    (hA₀ : P.IsConnection I IP hP A₀) (hA : P.IsConnection I IP hP A)
    {η : (x : X) → TangentSpace IX x [⋀^Fin n]→L[ℝ] ℝ}
    (hη : pullback IP IX P.proj η = w.transgressionForm A₀ A) : IsSmoothForm IX η := by
  cases w with
  | even w => exact Transgression.isSmoothForm_form hA₀ hA w hη
  | odd k =>
    rw [ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP (hη.trans (pullback_zero _).symm)]
    exact isSmoothForm_zero

/-- The transgression of a connection and itself is zero. -/
theorem transgressionForm_self (hA : P.IsConnection I IP hP A) : w.transgressionForm A A = 0 := by
  cases w with
  | even w => exact Transgression.chernSimonsForm_self hA w
  | odd k => rfl

/-- **Transgression on chains.** A form on the base that pulls back to the transgression of two
connections integrates over `∂B` to the difference over `B` of their forms. -/
theorem chainIntegral_chainBoundary (hA₀ : P.IsConnection I IP hP A₀)
    (hA : P.IsConnection I IP hP A) {η : (x : X) → TangentSpace IX x [⋀^Fin n]→L[ℝ] ℝ}
    (hη : pullback IP IX P.proj η = w.transgressionForm A₀ A)
    {Ω₀ Ω : (x : X) → TangentSpace IX x [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hΩ₀ : pullback IP IX P.proj Ω₀ = w.curvatureForm A₀)
    (hΩ : pullback IP IX P.proj Ω = w.curvatureForm A) (B : SmoothSimplex IX X (n + 1) →₀ ℤ) :
    chainIntegral IX η (chainBoundary n B) = chainIntegral IX Ω B - chainIntegral IX Ω₀ B := by
  cases w with
  | even w => exact Transgression.chainIntegral_chainBoundary hA₀ hA w hη hΩ₀ hΩ B
  | odd k =>
    have h {m : ℕ} {Ω : (x : X) → TangentSpace IX x [⋀^Fin m]→L[ℝ] ℝ}
        (hΩ : pullback IP IX P.proj Ω = 0) : Ω = 0 :=
      ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP (hΩ.trans (pullback_zero _).symm)
    rw [h hη, h hΩ₀, h hΩ, chainIntegral_zero, chainIntegral_zero, sub_zero]

/-- The form of the pullback of a connection along a bundle map is the pullback of its form. -/
theorem pullback_proj_pullback_base {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B]
    [ChartedSpace HB B] [IsManifold IB ∞ B] {ET HT : Type} [NormedAddCommGroup ET]
    [NormedSpace ℝ ET] [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
    {T : PrincipalBundle.{0} G B} [ChartedSpace HT T.E] [IsManifold IT ∞ T.E]
    {hT : T.IsSmooth IB I IT} {Θ : ∀ q : T.E, TangentSpace IT q →L[ℝ] GroupLieAlgebra I G}
    (hΘ : T.IsConnection I IT hT Θ) {Ω : (b : B) → TangentSpace IB b [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hΩ : pullback IT IB T.proj Ω = w.curvatureForm Θ) (hP : P.IsSmooth IX I IP) {F : P.E → T.E}
    (hF : ContMDiff IP IT ∞ F) {f : X → B} (hf : ContMDiff IX IB ∞ f)
    (hfF : ∀ p, f (P.proj p) = T.proj (F p)) :
    pullback IP IX P.proj (pullback IX IB f Ω) =
      w.curvatureForm fun p => Θ (F p) ∘L mfderiv IP IT F p := by
  cases w with
  | even w => exact Transgression.pullback_proj_pullback_base w hΘ hΩ hP hF hf hfF
  | odd k =>
    obtain rfl : Ω = 0 :=
      ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hT (hΩ.trans (pullback_zero _).symm)
    rw [pullback_zero]
    exact pullback_zero _

/-- The form of a connection is natural in smooth maps. -/
theorem curvatureForm_comp_mfderiv (hA : P.IsConnection I IP hP A) {φ : Q.E → P.E}
    (hφ : ContMDiff IQ IP ∞ φ) :
    w.curvatureForm (fun s => A (φ s) ∘L mfderiv IQ IP φ s) =
      pullback IQ IP φ (w.curvatureForm A) := by
  cases w with
  | even w =>
    exact LieGroup.chernWeilForm_comp_mfderiv hφ w
      (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections (hP := hP) hA)
  | odd k => exact (pullback_zero _).symm

/-- The transgression of two connections is natural in smooth maps. -/
theorem transgressionForm_comp_mfderiv (hA₀ : P.IsConnection I IP hP A₀)
    (hA : P.IsConnection I IP hP A) {φ : Q.E → P.E} (hφ : ContMDiff IQ IP ∞ φ) :
    w.transgressionForm (fun s => A₀ (φ s) ∘L mfderiv IQ IP φ s)
        (fun s => A (φ s) ∘L mfderiv IQ IP φ s) =
      pullback IQ IP φ (w.transgressionForm A₀ A) := by
  cases w with
  | even w =>
    refine Transgression.chernSimonsForm_comp_mfderiv w ?_ hφ
    let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    exact (PrincipalBundle.isConnection_universalConnectionSegment hA₀ hA).contMDiff
  | odd k => exact (pullback_zero _).symm

end WeylPolynomial

variable [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : ChernSimons.UniversalData I G ξ lam}
  {hA : P.IsConnection I IP hP A} {hA' : Q.IsConnection I IQ hQ A'} {n : ℕ}
  {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)} {u : UniversalCocycle D γ}

namespace CharacteristicCocycle

/-- Every smooth equivariant map to the universal bundle has a cocycle. -/
theorem exists_of_map (hA : P.IsConnection I IP hP A) (u : UniversalCocycle D γ)
    {F : P.E → D.bundle.E} (hF : ContMDiff IP D.IP ∞ F)
    (hFg : ∀ (g : G) p, F (op g • p) = op g • F p) :
    ∃ x : CharacteristicCocycle D hA u, x.map = F := by
  obtain ⟨f, hf, hfF⟩ := hP.exists_baseMap D.isSmooth hF hFg
  obtain ⟨η, hη⟩ := u.polynomial.exists_transgression
    (PrincipalBundle.isConnection_comp_mfderiv hP hF hFg D.isConnection) hA
  obtain ⟨Ω, -, hΩ⟩ := u.polynomial.exists_baseForm hA
  exact ⟨{
    map := F
    contMDiff_map := hF
    map_smul := hFg
    base := f
    contMDiff_base := hf
    base_proj := hfF
    transgression := η
    pullback_transgression := hη
    curvature := Ω
    pullback_curvature := hΩ
    cocycle := ⟨u.cocycle.1 ∘ₗ pushChain hf (n + 1), LinearMap.ext fun C => by
      show u.cocycle.1 (pushChain hf (n + 1) (chainBoundary (n + 1) C)) = 0
      rw [← chainBoundary_pushChain hf (n + 1) C]
      exact LinearMap.congr_fun u.cocycle.2 _⟩
    cocycle_eq := fun _ => rfl
    cochain := u.cochain.comp (pushChain hf n).toAddMonoidHom +
      (chainIntegral IX η).toAddMonoidHom
    cochain_eq := fun _ => rfl }, rfl⟩

variable (x : CharacteristicCocycle D hA u)

/-- The form `w(Ω)` is smooth. -/
theorem isSmoothForm_curvature : IsSmoothForm IX x.curvature := by
  obtain ⟨Ω, hΩ, hpull⟩ := u.polynomial.exists_baseForm hA
  rwa [ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP
    (x.pullback_curvature.trans hpull.symm)]

/-- The cocycle equation `δh = w(Ω) - c` of the components. -/
theorem cochain_boundary (C : SmoothSimplex IX X (n + 1) →₀ ℤ) :
    x.cochain (chainBoundary n C) = chainIntegral IX x.curvature C - (x.cocycle.1 C : ℝ) := by
  have h₀ : P.IsConnection I IP hP fun p => D.connection (x.map p) ∘L mfderiv IP D.IP x.map p :=
    PrincipalBundle.isConnection_comp_mfderiv hP x.contMDiff_map x.map_smul D.isConnection
  rw [x.cochain_eq, ← chainBoundary_pushChain x.contMDiff_base n C, u.cochain_boundary,
    ← x.cocycle_eq, u.polynomial.chainIntegral_chainBoundary h₀ hA x.pullback_transgression
      (u.polynomial.pullback_proj_pullback_base D.isConnection u.pullback_curvature hP
        x.contMDiff_map x.contMDiff_base x.base_proj) x.pullback_curvature,
    chainIntegral_pushChain]
  ring

/-- **Naturality.** Along a map of bundles with connections the cocycle of the composite map is the
pullback of the cocycle. -/
theorem eq_pushChain (y : CharacteristicCocycle D hA' u)
    {φ : Q.E → P.E} (hφ : φ ∈ PrincipalBundle.connectionMaps A A') {f : Y → X}
    (hf : ContMDiff IY IX ∞ f) (hfφ : ∀ q, f (Q.proj q) = P.proj (φ q))
    (h : ∀ q, y.map q = x.map (φ q)) :
    y.curvature = pullback IY IX f x.curvature ∧
      (∀ C, y.cocycle.1 C = x.cocycle.1 (pushChain hf (n + 1) C)) ∧
      ∀ C, y.cochain C = x.cochain (pushChain hf n C) := by
  have hb : ∀ m, y.base m = x.base (f m) := fun m => by
    obtain ⟨q, rfl⟩ := Q.surjective_proj m
    rw [y.base_proj, hfφ, x.base_proj, h]
  have hmap : y.map = x.map ∘ φ := funext h
  have hφd : MDifferentiable IQ IP φ := hφ.1.mdifferentiable (by simp)
  have hpull {k : ℕ} (Ω : (x : X) → TangentSpace IX x [⋀^Fin k]→L[ℝ] ℝ) :
      pullback IQ IY Q.proj (pullback IY IX f Ω) = pullback IQ IP φ (pullback IP IX P.proj Ω) := by
    rw [← pullback_comp (hf.mdifferentiable (by simp))
        (hQ.contMDiff_proj.mdifferentiable (by simp)),
      ← pullback_comp (hP.contMDiff_proj.mdifferentiable (by simp)) hφd,
      show f ∘ Q.proj = P.proj ∘ φ from funext hfφ]
  have hη : y.transgression = pullback IY IX f x.transgression := by
    refine ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hQ ?_
    rw [hpull, x.pullback_transgression, y.pullback_transgression,
      ← u.polynomial.transgressionForm_comp_mfderiv
        (PrincipalBundle.isConnection_comp_mfderiv hP x.contMDiff_map x.map_smul D.isConnection) hA
        hφ.1, funext hφ.2.2]
    congr 1
    funext q
    rw [hmap]
    exact congrArg (D.connection (x.map (φ q)) ∘L ·)
      (mfderiv_comp q (x.contMDiff_map.mdifferentiableAt (by simp)) (hφd q))
  refine ⟨ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hQ ?_, fun C => ?_, fun C => ?_⟩
  · rw [hpull, x.pullback_curvature, y.pullback_curvature,
      ← u.polynomial.curvatureForm_comp_mfderiv hA hφ.1, funext hφ.2.2]
  · rw [y.cocycle_eq, x.cocycle_eq, pushChain_pushChain,
      pushChain_congr y.contMDiff_base (x.contMDiff_base.comp hf) hb]
  · rw [y.cochain_eq, x.cochain_eq, pushChain_pushChain, chainIntegral_pushChain, hη,
      pushChain_congr y.contMDiff_base (x.contMDiff_base.comp hf) hb]

end CharacteristicCocycle

end FurtherTheory

end
