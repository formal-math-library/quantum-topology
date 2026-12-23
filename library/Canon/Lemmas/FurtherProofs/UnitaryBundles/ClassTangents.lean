/-
Curves of flat bundles and the invariants of a universal family.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.CentralClasses
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ClosedOrbit
import Canon.Lemmas.FurtherProofs.UnitaryBundles.FlatCurves
import Canon.Lemmas.FurtherProofs.UnitaryBundles.OrbitTangent
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Complexification

/-!
# Tangent vectors of classes of flat bundles

Near a representation whose centraliser is the centre the invariants of a universal family are
coordinates of the manifold of classes: tangent vectors that they do not see are zero, and
multiplication by `i` of their derivatives is that of a tangent vector.  It rotates the periods.

## Main results

* `UnitaryBundles.Cover.IsFlatNear.isRotation_of_invariants`: rotated periods.
* `UnitaryBundles.Cover.IsFlatNear.existsUnique_eq_I_mul`: multiplication by `i`.
-/

noncomputable section

open BundleQuotient ClassicalLanglands Filter FlatConnection CharacterVariety Goldman LaszloTheta
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn StatementNotions
open FurtherProofs.LaszloSection RightComodule ThetaMetric Topology UpperHalfPlane
open ClassicalLanglands.BunG (TwoChartTorsor)
open TensorProduct (tmul_zero)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (IsComplexification PointDerivation)
open scoped ContDiff Manifold MatrixGroups

namespace UnitaryBundles

/-- The tangent vector of a curve of points. -/
theorem exists_tangent {B : Type*} [CommRing B] [Algebra ℂ B] {s : ℝ → B →ₐ[ℂ] ℂ} {t₀ : ℝ}
    (hs : ∀ b, DifferentiableAt ℝ (fun t => s t b) t₀) :
    ∃ δ : B →ₗ[ℂ] ℂ, (∀ b, δ b = deriv (fun t => s t b) t₀) ∧
      ∀ a b, δ (a * b) = s t₀ a * δ b + s t₀ b * δ a := by
  refine ⟨⟨⟨fun b => deriv (fun t => s t b) t₀, fun a b => ?_⟩, fun c b => ?_⟩, fun b => rfl,
    fun a b => ?_⟩
  · simp only [map_add]
    exact deriv_fun_add (hs a) (hs b)
  · simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact deriv_const_mul _ (hs b)
  · change deriv (fun t => s t (a * b)) t₀ =
      s t₀ a * deriv (fun t => s t b) t₀ + s t₀ b * deriv (fun t => s t a) t₀
    simp only [map_mul]
    rw [deriv_fun_mul (hs a) (hs b)]
    ring

section Curves

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type}
  [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] [ChartedSpace E G]
  [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {ρ : RelatorGroup g →* G} {D : Setting C A} {l : Fin (D.r * D.e) → Fin D.r → ℂ} {B L : Type}
  [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [CommRing L] [HopfAlgebra ℂ L] [IsDomain L]
  [Algebra.FiniteType ℂ L] {T : TwoChartTorsor A C B}
  {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {γ : Fin D.a → Fin D.a → L}
  {P : RightComodule ℂ L B} {hP : P.IsAlgebraCoaction} {x : B →ₐ[ℂ] ℂ}
  {χ : (RelatorGroup g →* G) → B →ₐ[ℂ] ℂ} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ}
  {e : RelatorGroup g ≃* SurfaceGroup g} {μ : L →ₗ[ℂ] ℂ} {d : ℕ}

omit [FiniteDimensional ℝ E] in
include E in
/-- Tangent vectors at a flat bundle that kill the invariants are tangent to the orbit. -/
theorem Cover.IsFlatAt.exists_pointDerivation (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hirr : D.toBlockRepresentation.IsIrreducible)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ) (hT : D.IsUniversal l T v)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) {δ : B →ₗ[ℂ] ℂ}
    (hδ : ∀ a b, δ (a * b) = x a * δ b + x b * δ a) (h₀ : ∀ b ∈ P.invariants, δ b = 0) :
    ∃ ξ : PointDerivation ℂ L, ∀ b, δ b = x (P.lieAction ξ b) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hi : Function.Injective ι := fun k k' hk => hV' (Subtype.ext (Matrix.ext fun i j => by
    rw [hV, hV, hk]))
  exact hP.exists_pointDerivation_of_isClosedOrbit hμ
    (hx.isClosedOrbit hg hh hU hn hι hV hT hγ hv)
    (hx.hasTrivialStabilizer hg hh hι hi (WittenVolume.finite_center (E := E)) hirr hT hv hρ)
    hδ h₀

omit [Algebra.FiniteType ℂ A] [SimplyConnectedSpace G] [Algebra.FiniteType ℂ B] in
/-- The points of flat bundles along a curve are differentiable. -/
theorem Cover.IsFlatNear.differentiableAt (hι : IsComplexification ι) (hχ : U.IsFlatNear ι ρ T χ)
    {a : ℝ → RelatorGroup g →* G} (ha : IsSmoothCurve 𝓘(ℝ, E) a) (ha₀ : a 0 = ρ) (f : B) :
    DifferentiableAt ℝ (fun t => χ (a t) f) 0 := by
  subst ha₀
  exact (Cover.IsFlatNear.contDiffAt hι ha.contMDiffAt hχ f).differentiableAt (by simp)

/-- Curves of flat bundles with constant invariants are tangent to the conjugates of a
representation. -/
theorem Cover.IsFlatNear.exists_velocity_eq_of_invariants (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hirr : D.toBlockRepresentation.IsIrreducible)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ) (hT : D.IsUniversal l T v)
    (hv : D.IsFrameAction T v γ hP) (hχ : U.IsFlatNear ι ρ T χ)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) {a : ℝ → RelatorGroup g →* G}
    (ha : IsSmoothCurve 𝓘(ℝ, E) a) (ha₀ : a 0 = ρ)
    (h₀ : ∀ f ∈ P.invariants, deriv (fun t => χ (a t) f) 0 = 0) :
    ∃ X : GroupLieAlgebra 𝓘(ℝ, E) G, ∀ w, Goldman.velocity 𝓘(ℝ, E) a w =
      X - LieGroup.adRepresentation 𝓘(ℝ, E) G (ρ w) X := by
  obtain ⟨s, hs, h1⟩ := hχ.exists_isFlatAt
  obtain ⟨δ, hδ, h2⟩ := exists_tangent (hχ.differentiableAt hι ha ha₀)
  rw [ha₀] at h2
  obtain ⟨ξ, hξ⟩ := (h1 ρ hs).exists_pointDerivation (E := E) hg hh hU hn hι hV hV' hirr hγ hμ hT hv
    hρ h2 fun f hf => (hδ f).trans (h₀ f hf)
  exact hχ.exists_velocity_eq hg hh hι hV hV' hv ha ha₀ (ξ := ξ) fun f => (hδ f).symm.trans (hξ f)

/-- **Multiplication by `i` on the invariants rotates periods.** -/
theorem Cover.IsFlatNear.isRotation_of_invariants (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x)
    (hirr : D.toBlockRepresentation.IsIrreducible)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ) (hT : D.IsUniversal l T v)
    (hv : D.IsFrameAction T v γ hP) (hχ : U.IsFlatNear ι ρ T χ)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) {a b : ℝ → RelatorGroup g →* G}
    (ha : IsSmoothCurve 𝓘(ℝ, E) a) (ha₀ : a 0 = ρ) (hb : IsSmoothCurve 𝓘(ℝ, E) b) (hb₀ : b 0 = ρ)
    (h₀ : ∀ f ∈ P.invariants, deriv (fun t => χ (b t) f) 0 =
      Complex.I * deriv (fun t => χ (a t) f) 0) :
    IsRotation h (rep V e ρ) (ThetaMetric.velocity (fun t => rep V e (a t)) 0 1)
      (ThetaMetric.velocity (fun t => rep V e (b t)) 0 1) := by
  obtain ⟨s, hs, h1⟩ := hχ.exists_isFlatAt
  obtain ⟨δ, hδ, h2⟩ := exists_tangent (hχ.differentiableAt hι ha ha₀)
  obtain ⟨δ', hδ', h2'⟩ := exists_tangent (hχ.differentiableAt hι hb hb₀)
  rw [ha₀] at h2
  rw [hb₀] at h2'
  obtain ⟨ξ, hξ⟩ := (h1 ρ hs).exists_pointDerivation (E := E) (δ := δ' - Complex.I • δ) hg hh hU hn
    hι hV hV' hirr hγ hμ hT hv hρ (fun f f' => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h2, h2']
      ring) fun f hf => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hδ, hδ', h₀ f hf, sub_self]
  exact hχ.isRotation hg hh hι hV he hv ha hb ha₀ hb₀ (ξ := ξ) fun f => by
    rw [← hξ, ← hδ, ← hδ']
    rfl

variable [ConnectedSpace G]

omit [Algebra.FiniteType ℂ A] [IsDomain L] [Algebra.FiniteType ℂ L] in
/-- Every curve has a curve that belongs to `i` times its tangent vector, on the invariants. -/
theorem Cover.IsFlatNear.exists_curve_eq_I_mul (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) (hA : HopfAlgebra.IsReductive ℂ A) (hι : IsComplexification ι)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) (hV' : Function.Injective V)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hT : D.IsUniversal l T v)
    (hv : D.IsFrameAction T v γ hP) (hχ : U.IsFlatNear ι ρ T χ)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) {a : ℝ → RelatorGroup g →* G}
    (ha : IsSmoothCurve 𝓘(ℝ, E) a) (ha₀ : a 0 = ρ) :
    ∃ b : ℝ → centralLocus (RelatorGroup g) G, IsSmoothCurve 𝓘(ℝ, E) (fun t => (b t).1) ∧
      (b 0).1 = ρ ∧ ∀ f ∈ P.invariants, deriv (fun t => χ (b t).1 f) 0 =
        Complex.I * deriv (fun t => χ (a t) f) 0 := by
  have := FurtherProofs.VerlindeRow.connectedSpace_of_isComplexification hι
  obtain ⟨δ, hδ, h2⟩ := exists_tangent (hχ.differentiableAt hι ha ha₀)
  rw [ha₀] at h2
  obtain ⟨b, ξ, hb, hb₀, h3⟩ := hχ.exists_curve (E := E) (δ := Complex.I • δ) hg hh hU hA hι hV hV'
    hT hγ hv hρ fun f f' => by
      simp only [LinearMap.smul_apply, smul_eq_mul, h2]
      ring
  refine ⟨b, hb, hb₀, fun f hf => ?_⟩
  have h4 : P.lieAction ξ f = 0 := by
    rw [lieAction_apply, convAction_apply, mem_invariants.1 hf, LinearMap.lTensor_tmul,
      WithConv.ofConv_toConv, PointDerivation.toForm_one, tmul_zero, map_zero]
  rw [← hδ, ← add_zero (deriv _ _), ← map_zero (χ ρ), ← h4, ← h3]
  rfl

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {p : centralLocus (RelatorGroup g) G → M}

/-- **Multiplication by `i` on the tangent spaces of the manifold of classes**, by the invariants of
a universal family. -/
theorem Cover.IsFlatNear.existsUnique_eq_I_mul (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat)
    (hA : HopfAlgebra.IsReductive ℂ A) (hι : IsComplexification ι)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) (hV' : Function.Injective V)
    (hirr : D.toBlockRepresentation.IsIrreducible) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hμ : IsNormalizedIntegral μ) (hT : D.IsUniversal l T v) (hv : D.IsFrameAction T v γ hP)
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 n) (centralLocus (RelatorGroup g) G) p)
    (e : RelatorGroup g ≃* SurfaceGroup g) {φ : centralLocus (RelatorGroup g) G}
    (hχ : U.IsFlatNear ι φ.1 T χ) {F : B → M → ℂ}
    (hF : ∀ f ∈ P.invariants, ∀ a : ℝ → centralLocus (RelatorGroup g) G,
      IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) → a 0 = φ →
        mvfderiv (𝓡 n) (F f) (p φ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ a) 0 (1 : ℝ)) =
          deriv (fun t => χ (a t).1 f) 0) (u : TangentSpace (𝓡 n) (p φ)) :
    ∃! v : TangentSpace (𝓡 n) (p φ), ∀ f ∈ P.invariants,
      mvfderiv (𝓡 n) (F f) (p φ) v = Complex.I * mvfderiv (𝓡 n) (F f) (p φ) u := by
  have hfin : Finite (Subgroup.center G) := WittenVolume.finite_center (E := E)
  obtain ⟨a, ha, ha₀, rfl⟩ := hp.exists_isSmoothCurve e φ u
  obtain ⟨b, hb, hb₀, hab⟩ := hχ.exists_curve_eq_I_mul hg hh hU hA hι hV hV' hγ hT hv φ.2 ha
    (congrArg Subtype.val ha₀)
  let v₀ : TangentSpace (𝓡 n) (p φ) := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ b) 0 (1 : ℝ)
  have h1 (f) (hf : f ∈ P.invariants) : mvfderiv (𝓡 n) (F f) (p φ) v₀ =
      Complex.I * mvfderiv (𝓡 n) (F f) (p φ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ a) 0 (1 : ℝ)) := by
    rw [hF f hf b hb (Subtype.ext hb₀), hF f hf a ha ha₀, hab f hf]
  refine ⟨v₀, h1, fun w hw => ?_⟩
  obtain ⟨c, hc, rfl, h2⟩ := hp.exists_isSmoothCurve e φ (w - v₀)
  obtain ⟨X, hX⟩ := hχ.exists_velocity_eq_of_invariants hg hh hU hn hι hV hV' hirr hγ hμ hT hv
    (c 0).2 hc rfl fun f hf => by
      rw [← hF f hf c hc rfl, h2]
      exact (map_sub (mvfderiv (𝓡 n) (F f) (p (c 0))) w v₀).trans
        (sub_eq_zero.2 ((hw f hf).trans (h1 f hf).symm))
  exact sub_eq_zero.1 (h2.symm.trans (hp.mfderiv_eq_zero e hc hX))

end Curves

end UnitaryBundles
