/-
Curves and families of flat bundles through a point of the universal family.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockChart
import Canon.Lemmas.FurtherProofs.BundleQuotient.TangentSpace
import Canon.Lemmas.FurtherProofs.BundleQuotient.TranslateDerivative
import Canon.Lemmas.FurtherProofs.CompactFactors.LieDimension
import Canon.Lemmas.FurtherProofs.UnitaryBundles.CentralSlice
import Canon.Lemmas.FurtherProofs.UnitaryBundles.FlatOrbits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Genus
import Canon.Lemmas.FurtherProofs.UnitaryBundles.OpenFamily
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PeriodMap
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SmoothLift
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SmoothPoints
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Stabilizer
import Canon.Lemmas.WittenVolume.WittenZetaSum

/-!
# Curves of flat bundles

Let `G` be a compact simply connected Lie group with a complexification `A` and let `ρ` be a
representation whose centraliser is the centre.  The bundles over the universal family of torsors
with frames that come from representations near `ρ`, moved along the orbits, have as many real
parameters as the family has real dimensions, and their tangent vectors are independent.  So every
tangent vector at the bundle of `ρ` comes from a curve of representations and an infinitesimal
change of frame, and all bundles near that of `ρ` are flat.

## Main results

* `UnitaryBundles.Cover.IsFlatNear.exists_slice`: a slice of representations.
* `UnitaryBundles.Cover.IsFlatNear.exists_family`: the slice, moved along the orbits.
* `UnitaryBundles.Cover.IsFlatNear.exists_curve`: the tangent vectors.
* `UnitaryBundles.Cover.IsFlatAt.eventually_isFlatAt`: the bundles near a flat bundle are flat.
-/

noncomputable section

open BundleQuotient Filter FlatConnection LowDimensionalTopology.TwistedHodge Goldman QuantumRep.SUn
open FurtherProofs.LaszloSection RightComodule Topology
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (IsComplexification PointDerivation)
open scoped ContDiff Manifold MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [ConnectedSpace (PrimeSpectrum A)] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ConnectedSpace G] [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : RelatorGroup g →* G} {D : Setting C A}
  {l : Fin (D.r * D.e) → Fin D.r → ℂ} {B L : Type} [CommRing B] [Algebra ℂ B] [CommRing L]
  [HopfAlgebra ℂ L] {T : TwoChartTorsor A C B} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
  {γ : Fin D.a → Fin D.a → L} {P : RightComodule ℂ L B} {hP : P.IsAlgebraCoaction}
  {x : B →ₐ[ℂ] ℂ} {χ : (RelatorGroup g →* G) → B →ₐ[ℂ] ℂ}
  {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ} {d : ℕ}

/-- **A slice of representations** through one whose centraliser is the centre: the tangent vectors
of its flat bundles and the infinitesimal changes of frame are independent, and together they are as
many as the dimension of the universal family. -/
theorem Cover.IsFlatNear.exists_slice [Algebra B ℂ] [IsScalarTower ℂ B ℂ] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hU : U.IsPointed d) (hA : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hχ : U.IsFlatNear ι ρ T χ)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) :
    ∃ (n : ℕ) (s : EuclideanSpace ℝ (Fin n) → centralLocus (RelatorGroup g) G),
      (∀ w, ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ fun q => (s q).1 w) ∧ (s 0).1 = ρ ∧
        (∀ q (ξ : PointDerivation ℂ L), (∀ f, fderiv ℝ (fun q => χ (s q).1 f) 0 q +
          χ ρ (P.lieAction ξ f) = 0) → q = 0 ∧ ξ = 0) ∧
        n + 2 * Module.finrank ℂ (PointDerivation ℂ L) =
          2 * Module.finrank ℂ (Derivation ℂ B ℂ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hc : Finite (Subgroup.center G) := WittenVolume.finite_center (E := E)
  have hi : Function.Injective ι := fun k k' hk => hV' <| Subtype.ext <| Matrix.ext fun i j => by
    rw [hV, hV, hk]
  have : Algebra.FiniteType ℂ A := ⟨⟨(Set.finite_range _).toFinset, by
    rw [Set.Finite.coe_toFinset]
    exact D.adjoin_eq_top⟩⟩
  obtain ⟨e, -⟩ := ThetaMetric.exists_pairGenerator_equiv g
  obtain ⟨s, hs, h₀, hinj⟩ := exists_centralSlice (E := E) e rfl ⟨ρ, hρ⟩
  have h₀' : (s 0).1 = ρ := congrArg Subtype.val h₀
  refine ⟨_, s, hs, h₀', fun q ξ hξ => ?_, ?_⟩
  · have hd (f : B) : DifferentiableAt ℝ (fun q => χ (s q).1 f) 0 :=
      (Cover.IsFlatNear.contDiffAt hι (fun w => (hs w).contMDiffAt) (h₀' ▸ hχ) f).differentiableAt
        (by simp)
    have hq : q = 0 := by
      let a (t : ℝ) : RelatorGroup g →* G := (s (t • q)).1
      have ha : IsSmoothCurve 𝓘(ℝ, E) a := ⟨_, univ_mem, fun w =>
        ((hs w).comp (contDiff_id.smul contDiff_const).contMDiff).contMDiffOn⟩
      have ha₀ : a 0 = ρ := (congrArg (fun q => (s q).1) (zero_smul ℝ q)).trans h₀'
      obtain ⟨X, hX⟩ := hχ.exists_velocity_eq hg hh hι hV hV' hv ha ha₀ (ξ := -ξ) fun f => by
        have h1 := (hd f).lineDeriv_eq_fderiv (v := q)
        simp only [lineDeriv, zero_add] at h1
        rw [h1, map_neg, LinearMap.neg_apply, map_neg]
        exact eq_neg_of_add_eq_zero_left (hξ f)
      exact hinj q X hX
    obtain ⟨t, ht, h'⟩ := hχ.exists_isFlatAt
    refine ⟨hq, (Submodule.mem_bot ℂ).1 <|
      (h' ρ ht).lieStabilizer_eq_bot hg hh hι hi hc hT hγ hv hρ ▸ mem_lieStabilizer.2 fun f => ?_⟩
    simpa [hq] using hξ f
  · have h1 := hT.finrank_derivation_eq hA hγ
    have h2 := Cover.finrank_quotient_eq hg hh hU
    have h3 := hι.finrank_pointDerivation E
    rw [h2, h3] at h1
    zify [show 2 ≤ 2 * g by omega]
    rw [h1]
    ring

/-- **The slice, moved along the orbits**: a family of translates of flat bundles whose tangent
vectors at the origin are independent, with as many real parameters as the universal family has real
dimensions. -/
theorem Cover.IsFlatNear.exists_family [Algebra B ℂ] [IsScalarTower ℂ B ℂ] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hU : U.IsPointed d) (hA : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hχ : U.IsFlatNear ι ρ T χ)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : NormedSpace ℝ Q) (_ : FiniteDimensional ℝ Q)
      (s : Q → centralLocus (RelatorGroup g) G) (τ : Q → L →ₐ[ℂ] ℂ),
      (∀ w, ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, E) ∞ fun q => (s q).1 w) ∧ (s 0).1 = ρ ∧
        (∀ f, τ 0 f = Coalgebra.counit f) ∧ (∀ f, ContDiffAt ℝ ∞ (fun q => τ q f) 0) ∧
        (∀ q, ∃ ξ, ∀ f, fderiv ℝ (fun q => τ q f) 0 q = PointDerivation.toForm ℂ L ξ f) ∧
        (∀ q, (∀ f, fderiv ℝ (fun q => hP.translate (χ (s q).1) (τ q) f) 0 q = 0) → q = 0) ∧
        Module.finrank ℝ Q = 2 * Module.finrank ℂ (Derivation ℂ B ℂ) := by
  obtain ⟨n, s, hs, h₀, hinj, hdim⟩ := hχ.exists_slice (E := E) hg hh hU hA hι hV hV' hT hγ hv hρ
  obtain ⟨W, τ, e, hτ₀, hτ⟩ := hγ.exists_chart
  let Q := EuclideanSpace ℝ (Fin n) × W
  have hc (f : B) : DifferentiableAt ℝ (fun q => χ (s q).1 f) 0 :=
    (Cover.IsFlatNear.contDiffAt hι (fun w => (hs w).contMDiffAt) (h₀ ▸ hχ) f).differentiableAt
      (by simp)
  have hc' (f : B) : HasFDerivAt (fun q : Q => χ (s q.1).1 f)
      ((fderiv ℝ (fun q => χ (s q).1 f) 0).comp (.fst ℝ _ _)) 0 :=
    HasFDerivAt.comp (f := Prod.fst) (0 : Q) (hc f).hasFDerivAt hasFDerivAt_fst
  have hd (f : L) : HasFDerivAt (fun q : Q => τ q.2 f)
      ((fderiv ℝ (fun N => τ N f) 0).comp (.snd ℝ _ _)) 0 :=
    HasFDerivAt.comp (f := Prod.snd) (0 : Q) ((hτ f).1.differentiableAt (by simp)).hasFDerivAt
      hasFDerivAt_snd
  have he (q : Q) (f : L) : fderiv ℝ (fun q : Q => τ q.2 f) 0 q =
      PointDerivation.toForm ℂ L (e q.2) f := by
    rw [(hd f).fderiv]
    exact (hτ f).2 q.2
  refine ⟨Q, inferInstance, inferInstance, inferInstance, fun q => s q.1, fun q => τ q.2,
    fun w => (hs w).comp contDiff_fst.contMDiff, h₀, hτ₀,
    fun f => (hτ f).1.comp (0 : Q) contDiffAt_snd, fun q => ⟨_, he q⟩, fun q hq => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hinj q.1 (e q.2) fun f => by
      have h3 := hP.fderiv_translate (fun f => (hc' f).differentiableAt)
        (fun f => (hd f).differentiableAt) hτ₀ (he q) f
      rw [hq, (hc' f).fderiv] at h3
      exact h₀ ▸ h3.symm
    exact Prod.ext h1 (e.map_eq_zero_iff.1 h2)
  · rw [Module.finrank_prod, finrank_euclideanSpace_fin, e.finrank_eq, ← hdim,
      finrank_real_of_complex]

/-- **Every tangent vector** at a flat bundle whose representation has the centre as centraliser is
the sum of that of a curve of flat bundles and an infinitesimal change of frame. -/
theorem Cover.IsFlatNear.exists_curve [Algebra.FiniteType ℂ B] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hU : U.IsPointed d) (hA : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hχ : U.IsFlatNear ι ρ T χ)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) {δ : B →ₗ[ℂ] ℂ}
    (hδ : ∀ a b, δ (a * b) = χ ρ a * δ b + χ ρ b * δ a) :
    ∃ (a : ℝ → centralLocus (RelatorGroup g) G) (ξ : PointDerivation ℂ L),
      IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) ∧ (a 0).1 = ρ ∧
        ∀ f, δ f = deriv (fun t => χ (a t).1 f) 0 + χ ρ (P.lieAction ξ f) := by
  let := (χ ρ).toRingHom.toAlgebra
  have : IsScalarTower ℂ B ℂ := .of_algebraMap_eq fun a => ((χ ρ).commutes a).symm
  obtain ⟨Q, _, _, _, s, τ, hs, h₀, hτ₀, hτ, hξ, hinj, hdim⟩ :=
    hχ.exists_family (E := E) hg hh hU hA hι hV hV' hT hγ hv hρ
  have hc (f : B) : ContDiffAt ℝ ∞ (fun q => χ (s q).1 f) 0 :=
    Cover.IsFlatNear.contDiffAt hι (fun w => (hs w).contMDiffAt) (h₀ ▸ hχ) f
  obtain ⟨q, hq⟩ := Algebra.FiniteType.exists_fderiv_eq (q₀ := (0 : Q))
    (χ := fun q => hP.translate (χ (s q).1) (τ q))
    (fun f => (hP.contDiffAt_translate hc hτ f).of_le (by simp))
    ((hP.translate_of_eq_counit hτ₀).trans (congrArg χ h₀)) hinj hdim (.mk' δ fun a b => hδ a b)
  obtain ⟨ξ, hξ⟩ := hξ q
  refine ⟨fun t => s (t • q), ξ, ⟨_, univ_mem, fun w =>
    ((hs w).comp (contDiff_id.smul contDiff_const).contMDiff).contMDiffOn⟩,
    (congrArg (fun q => (s q).1) (zero_smul ℝ q)).trans h₀, fun f => ?_⟩
  have h1 := ((hc f).differentiableAt (by simp)).lineDeriv_eq_fderiv (v := q)
  simp only [lineDeriv, zero_add] at h1
  rw [h1, ← h₀, ← hP.fderiv_translate (fun f => (hc f).differentiableAt (by simp))
    (fun f => (hτ f).differentiableAt (by simp)) hτ₀ hξ]
  exact (hq f).symm

include E in
/-- **Near a flat bundle all bundles are flat**, if the centraliser of its representation is the
centre, and so are those of the representations. -/
theorem Cover.IsFlatAt.eventually_isFlatAt [Algebra.FiniteType ℂ B] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hU : U.IsPointed d) (hA : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) {X : Type*} [TopologicalSpace X]
    {f : X → B →ₐ[ℂ] ℂ} {t₀ : X} (hf₀ : f t₀ = x) (hf : ∀ b, ContinuousAt (fun t => f t b) t₀) :
    ∀ᶠ t in 𝓝 t₀, ∃ ρ' ∈ centralLocus (RelatorGroup g) G, U.IsFlatAt ι ρ' T (f t) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨χ, rfl, hχ⟩ := exists_isFlatNear hg hh hι hT hx
  let := (χ ρ).toRingHom.toAlgebra
  have : IsScalarTower ℂ B ℂ := .of_algebraMap_eq fun a => ((χ ρ).commutes a).symm
  obtain ⟨Q, _, _, _, s, τ, hs, h₀, hτ₀, hτ, hξ, hinj, hdim⟩ :=
    hχ.exists_family (E := E) hg hh hU hA hι hV hV' hT hγ hv hρ
  have hc (f : B) : ContDiffAt ℝ ∞ (fun q => χ (s q).1 f) 0 :=
    Cover.IsFlatNear.contDiffAt hι (fun w => (hs w).contMDiffAt) (h₀ ▸ hχ) f
  have h1 : ∀ᶠ q in 𝓝 (0 : Q), U.IsFlatAt ι (s q).1 T (χ (s q).1) :=
    Cover.IsFlatNear.eventually_isFlatAt hι (fun w => (hs w).contMDiffAt) (h₀ ▸ hχ)
  have h2 : hP.translate (χ (s 0).1) (τ 0) = χ ρ := by
    rw [hP.translate_of_eq_counit hτ₀, h₀]
  filter_upwards [Algebra.FiniteType.eventually_exists_eq (q₀ := (0 : Q))
    (χ := fun q => hP.translate (χ (s q).1) (τ q))
    (fun f => (hP.contDiffAt_translate hc hτ f).of_le (by simp)) h2 hinj hdim (hf₀.trans h2.symm) hf
    h1] with t ⟨q, hq, ht⟩
  exact ⟨_, (s q).2, (hq.isFlatAt_iff hT hγ hv).2 ⟨_, ht⟩⟩

end UnitaryBundles
