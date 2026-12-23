/-
Potentials on the universal total space and the vanishing of the Chern–Simons form on boundaries.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.FurtherTheory.ChernSimons.CurveVanishing
import Canon.Lemmas.Gauge.CylinderValue
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Potentials on the universal total space

The projected cochain less the integral of the Chern–Simons form of the universal connection is
the coboundary modulo the integers of a homomorphism on two-chains of the total space as soon as
it vanishes on three-cycles, since `ℝ/ℤ` is divisible. The form pulls back to zero along curves
and along families of classifying maps restricted to a lift of a curve or of a surface.

## Main results

* `ChernSimons.UniversalData.exists_potential`
* `ChernSimons.UniversalData.pullback_chernSimonsForm_family_eq_zero`
* `ChernSimons.UniversalData.pullback_chernSimonsForm_curve_eq_zero`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- A homomorphism into a divisible group that kills the kernel of another one factors through
it. -/
theorem AddMonoidHom.exists_comp_eq_of_divisible {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [DivisibleBy C ℤ] (d : A →+ B) (g : A →+ C)
    (h : ∀ a, d a = 0 → g a = 0) : ∃ β : B →+ C, ∀ a, β (d a) = g a := by
  obtain ⟨β, hβ⟩ := (Module.Baer.of_divisible C).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift d) (QuotientAddGroup.kerLift_injective d)
    (QuotientAddGroup.lift d.ker g fun a ha => h a ha)
  exact ⟨β, fun a => DFunLike.congr_fun hβ (a : A ⧸ d.ker)⟩

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- A potential of the projected cochain less the integral of a form, when that vanishes on
cycles. -/
theorem exists_potential {η : (p : D.bundle.E) → TangentSpace D.IP p [⋀^Fin 3]→L[ℝ] ℝ}
    (h : ∀ c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ, chainBoundary 2 c = 0 →
      (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) : AddCircle (1 : ℝ)) =
        (chainIntegral D.IP η c : AddCircle (1 : ℝ))) :
    ∃ β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ),
      ∀ c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ, β (chainBoundary 2 c) =
        (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) : AddCircle (1 : ℝ)) -
          (chainIntegral D.IP η c : AddCircle (1 : ℝ)) := by
  let g : (SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ) →+ AddCircle (1 : ℝ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (D.cochain.comp (pushChain D.isSmooth.contMDiff_proj 3).toAddMonoidHom -
        (chainIntegral D.IP η).toAddMonoidHom)
  obtain ⟨β, hβ⟩ := AddMonoidHom.exists_comp_eq_of_divisible
    (chainBoundary (I := D.IP) (M := D.bundle.E) 2).toAddMonoidHom g fun c hc => by
      show ((D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) -
        chainIntegral D.IP η c : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_sub, h c hc, sub_self]
  exact ⟨β, fun c => (hβ c).trans (AddCircle.coe_sub _ _ _)⟩

variable {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

/-- The Chern–Simons form of the universal connection vanishes along curves. -/
theorem pullback_chernSimonsForm_curve_eq_zero {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S] {g : S → D.bundle.E}
    (hg : ContMDiff (𝓡 1) D.IP ∞ g) :
    Manifold.pullback (𝓡 1) D.IP g (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
      ⟨D.connection, D.isConnection⟩) = 0 :=
  PrincipalBundle.pullback_chernSimonsForm_eq_zero (by simp) D.form ⟨D.connection, D.isConnection⟩
    hg hg contMDiff_id fun _ => rfl

omit [IsManifold IQ ∞ Q.E] in
/-- The Chern–Simons form of the universal connection vanishes along a family of classifying maps
restricted to a lift of a curve or of a surface. -/
theorem pullback_chernSimonsForm_family_eq_zero {ES HS : Type} [NormedAddCommGroup ES]
    [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
    [IsManifold IS ∞ S] (hdim : Module.finrank ℝ ES ≤ 2) {sec : S → Q.E}
    (hsec : ContMDiff IS IQ ∞ sec) {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] [IsManifold IX ∞ X] (K : X × Q.E → D.bundle.E)
    (hK : PrincipalBundle.PullsBackToProd IX D.connection A K) :
    Manifold.pullback (IX.prod IS) D.IP (fun w : X × S => K (w.1, sec w.2))
      (D.bundle.chernSimonsForm I D.IP (k := 1) D.form ⟨D.connection, D.isConnection⟩) = 0 := by
  cases isEmpty_or_nonempty X with
  | inl => exact funext fun w => isEmptyElim w.1
  | inr =>
    obtain ⟨hF, -, hFA⟩ := hK.slice (Classical.arbitrary X)
    have hL : ContMDiff (IX.prod IS) (IX.prod IQ) ∞ (Prod.map (id : X → X) sec) :=
      contMDiff_id.prodMap hsec
    refine PrincipalBundle.pullback_chernSimonsForm_eq_zero hdim D.form
      ⟨D.connection, D.isConnection⟩ (hK.1.comp hL) (hF.comp hsec)
      (pr := Prod.snd) contMDiff_snd fun w => ?_
    have hs : MDifferentiable (IX.prod IS) IQ (sec ∘ (Prod.snd : X × S → S)) :=
      (hsec.comp contMDiff_snd).mdifferentiable (by simp)
    refine Eq.trans (comp_mfderiv_comp (hK.1.mdifferentiable (by simp))
      (hL.mdifferentiable (by simp)) D.connection w) ?_
    refine Eq.trans ?_ (comp_mfderiv_comp (hF.mdifferentiable (by simp)) hs D.connection w).symm
    rw [hK.2.2 (Prod.map id sec w), hFA]
    show _ = A (sec w.2) ∘L mfderiv (IX.prod IS) IQ (sec ∘ Prod.snd) w
    rw [ContinuousLinearMap.comp_assoc, show (sec ∘ (Prod.snd : X × S → S)) =
        (Prod.snd : X × Q.E → Q.E) ∘ Prod.map id sec from rfl,
      mfderiv_comp w (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp))
        (hL.mdifferentiableAt (by simp))]
    rfl

end ChernSimons.UniversalData
