/-
The infinitesimal Poisson structure at a representation in the units of a matrix algebra.
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The infinitesimal Poisson structure in the units of an algebra

For the units of a finite-dimensional algebra over `ℝ` or `ℂ` the centraliser of a representation
in the algebra is its infinitesimal centraliser and the velocity of a curve is the derivative
translated from the right; over `ℝ` an invariant trace makes the first cohomology of a surface
group symplectic.

## Main results

* `Goldman.mem_minimal_of_finrank_centralizer`: the smallest centraliser.
* `Goldman.hasDerivAt_units_curve`: derivatives along curves of representations.
* `Goldman.exists_differential`: differentials of trace functions.
* `Goldman.exists_isFundamentalForm`: the symplectic pairing on first cohomology.
-/

open Set Filter Function LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {𝕜 : Type} [RCLike 𝕜] {R : Type} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  {π : Type} [Group π]

/-- The adjoint representation of the units is conjugation in the algebra. -/
theorem adRepresentation_units_apply (k : Rˣ) (X : R) :
    @id R (LieGroup.adRepresentation 𝓘(𝕜, R) Rˣ k X) = (k : R) * X * (↑k⁻¹ : R) :=
  Units.mfderiv_conj_apply k X

/-- A representation whose centraliser in the algebra has the dimension of the centre has the
centre as infinitesimal centraliser. -/
theorem mem_minimal_of_finrank_centralizer [FiniteDimensional 𝕜 R] (φ : π →* Rˣ)
    (h : Module.finrank 𝕜 (Subalgebra.centralizer 𝕜 (range fun γ => (φ γ : R))) =
      Module.finrank 𝕜 (Subalgebra.center 𝕜 R)) :
    φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, R) Rˣ π := by
  have hle : Subalgebra.center 𝕜 R ≤ Subalgebra.centralizer 𝕜 (range fun γ => (φ γ : R)) :=
    Subalgebra.center_le_centralizer 𝕜 _
  have heq : Subalgebra.toSubmodule (Subalgebra.center 𝕜 R) =
      Subalgebra.toSubmodule (Subalgebra.centralizer 𝕜 (range fun γ => (φ γ : R))) :=
    Submodule.eq_of_le_of_finrank_eq hle h.symm
  intro X
  have h1 : (∀ γ, LieGroup.adRepresentation 𝓘(𝕜, R) Rˣ (φ γ) X = X) ↔
      ∀ γ, (φ γ : R) * @id R X = @id R X * (φ γ : R) := by
    refine forall_congr' fun γ => ?_
    have hγ := adRepresentation_units_apply (𝕜 := 𝕜) (φ γ) (@id R X)
    constructor <;> intro hfix
    · have h2 : (φ γ : R) * @id R X * (↑(φ γ)⁻¹ : R) = @id R X := hγ.symm.trans hfix
      conv_rhs => rw [← h2]
      rw [Units.inv_mul_cancel_right]
    · refine hγ.trans ?_
      rw [hfix, Units.mul_inv_cancel_right]
      rfl
  refine ⟨fun hX k => ?_, fun hX γ => hX (φ γ)⟩
  rw [h1] at hX
  have hmem : @id R X ∈ Subalgebra.toSubmodule (Subalgebra.center 𝕜 R) := by
    rw [heq]
    exact Subalgebra.mem_centralizer_iff 𝕜 |>.2 fun a ha => by
      obtain ⟨γ, rfl⟩ := ha
      exact hX γ
  refine (adRepresentation_units_apply k (@id R X)).trans ?_
  rw [((Subalgebra.mem_center_iff (R := 𝕜)).1 hmem (k : R)), Units.mul_inv_cancel_right]
  rfl

/-- Along a smooth curve of representations the value at `γ` has derivative the velocity times
the value. -/
theorem hasDerivAt_units_curve {c : 𝕜 → (π →* Rˣ)} (γ : π)
    (hc : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, R) ∞ (fun t => c t γ) 0) :
    HasDerivAt (fun t => (c t γ : R)) (@id R (velocity 𝓘(𝕜, R) c γ) * (c 0 γ : R)) 0 := by
  have hd : DifferentiableAt 𝕜 (fun t => (c t γ : R)) 0 :=
    (((Units.contMDiff_val (𝕜 := 𝕜) (n := ∞)).contMDiffAt.comp 0 hc).contDiffAt).differentiableAt
      (by simp)
  have hu : HasDerivAt (fun t => ((c t γ * (c 0 γ)⁻¹ : Rˣ) : R))
      (deriv (fun t => (c t γ : R)) 0 * (↑(c 0 γ)⁻¹ : R)) 0 := by
    simpa only [Units.val_mul] using hd.hasDerivAt.mul_const (↑(c 0 γ)⁻¹ : R)
  have hv : @id R (velocity 𝓘(𝕜, R) c γ) = deriv (fun t => (c t γ : R)) 0 * (↑(c 0 γ)⁻¹ : R) :=
    Units.mfderiv_curve_apply_one hu
  rw [hv, Units.inv_mul_cancel_right]
  exact hd.hasDerivAt

variable [FiniteDimensional 𝕜 R] (τ : R →ₗ[𝕜] 𝕜) (hτ : ∀ a b, τ (a * b) = τ (b * a))
  {φ : π →* Rˣ}

include hτ in
/-- A trace function has a differential on first cohomology. -/
theorem exists_differential (γ : π) :
    ∃ L : H1 (adRep 𝕜 R φ) →ₗ[𝕜] 𝕜, ∀ c : 𝕜 → (π →* Rˣ), IsSmoothCurve 𝓘(𝕜, R) c → c 0 = φ →
      ∀ u : cocycles₁ (adRep 𝕜 R φ), (∀ δ, u δ = velocity 𝓘(𝕜, R) c δ) →
        deriv (fun t => τ (c t γ : R)) 0 = L (H1π (adRep 𝕜 R φ) u) := by
  let L₀ : cocycles₁ (adRep 𝕜 R φ) →ₗ[𝕜] 𝕜 :=
    (τ.comp ((LinearMap.mulRight 𝕜 (φ γ : R)).comp (LinearMap.proj γ))).comp (cocycleValues φ)
  have hker : LinearMap.ker (H1π (adRep 𝕜 R φ)).hom ≤ LinearMap.ker L₀ := fun u hu => by
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_cocycleValues u).1 (LinearMap.mem_ker.1 hu)
    have hAd : chartAd 𝓘(𝕜, R) (φ γ) X = (φ γ : R) * X * (↑(φ γ)⁻¹ : R) :=
      (adRepresentation_apply (φ γ) X).symm.trans (adRepresentation_units_apply (𝕜 := 𝕜) (φ γ) X)
    rw [LinearMap.mem_ker]
    show τ (cocycleValues φ u γ * (φ γ : R)) = 0
    rw [hX γ, hAd, sub_mul, Units.inv_mul_cancel_right, map_sub, hτ, sub_self]
  have hs : Surjective (H1π (adRep 𝕜 R φ)).hom := (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨Rinv, hRinv⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.2 hs)
  refine ⟨L₀.comp Rinv, fun c hc hc0 u hu => ?_⟩
  have hdiff : L₀ (Rinv (H1π (adRep 𝕜 R φ) u)) = L₀ u := by
    rw [← sub_eq_zero, ← map_sub]
    refine LinearMap.mem_ker.1 (hker ?_)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hRinv _
  have hd := (τ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : 𝕜)
    (hasDerivAt_units_curve γ (hc.contMDiffAt γ))).deriv
  refine hd.trans (Eq.trans ?_ hdiff.symm)
  show τ (@id R (velocity 𝓘(𝕜, R) c γ) * (c 0 γ : R)) = τ (cocycleValues φ u γ * (φ γ : R))
  rw [hc0]
  exact congrArg (fun z : R => τ (z * (φ γ : R))) (hu γ).symm

/-- A cocycle of a surface group is determined by its values on the generators, so first
cohomology has finite dimension. -/
theorem finiteDimensional_H1_of_mulEquiv {g : ℕ} (e : π ≃* SurfaceGroup g) (φ : π →* Rˣ) :
    FiniteDimensional 𝕜 (H1 (adRep 𝕜 R φ)) := by
  let ρ : Representation 𝕜 (SurfaceGroup g) R :=
    { toFun := fun w => (chartAd 𝓘(𝕜, R) (φ (e.symm w))).toLinearMap
      map_one' := by ext z; simp [chartAd_one]
      map_mul' := fun a b => by ext z; simp [chartAd_mul] }
  let T : cocycles₁ (adRep 𝕜 R φ) →ₗ[𝕜] Fin g ⊕ Fin g → R :=
    (LinearMap.funLeft 𝕜 R fun i => e.symm (PresentedGroup.of i)).comp (cocycleValues φ)
  have hT : Injective T := fun u v huv => Subtype.ext <| funext fun γ => by
    have h := surfaceCocycle_ext (ρ := ρ) (u := fun w => cocycleValues φ u (e.symm w))
      (v := fun w => cocycleValues φ v (e.symm w))
      (fun a b => by rw [map_mul, cocycleValues_mul]; rfl)
      (fun a b => by rw [map_mul, cocycleValues_mul]; rfl)
      fun i => ⟨congrFun huv (Sum.inl i), congrFun huv (Sum.inr i)⟩
    have h' := congrFun h (e γ)
    rw [e.symm_apply_apply] at h'
    exact h'
  have : FiniteDimensional 𝕜 (cocycles₁ (adRep 𝕜 R φ)) := Module.Finite.of_injective T hT
  exact Module.Finite.of_surjective (H1π (adRep 𝕜 R φ)).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

end Goldman

/-! ### The symplectic pairing over `ℝ` -/

namespace Goldman

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [FiniteDimensional ℝ R]
  (τ : R →ₗ[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hnd : ∀ a, (∀ b, τ (a * b) = 0) → a = 0)

include hτ hnd in
/-- **The symplectic pairing**: at a representation with minimal infinitesimal centraliser of a
closed surface group, velocities are the cocycles, and the cup product evaluated on the
fundamental class is a non-degenerate alternating form on first cohomology, by which every
functional is the pairing with a class. -/
theorem exists_isFundamentalForm {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [T2Space S] [ConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (x : S)
    (φ : (FundamentalGroup S x)ᵐᵒᵖ →* Rˣ)
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, R) Rˣ (FundamentalGroup S x)ᵐᵒᵖ)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) (hB : ∀ a b : R, B a b = τ (a * b)) :
    (∀ u : cocycles₁ (adRep ℝ R φ), ∃ c, IsSmoothCurve 𝓘(ℝ, R) c ∧ c 0 = φ ∧
      ∀ δ, u δ = velocity 𝓘(ℝ, R) c δ) ∧
    (∀ c, IsSmoothCurve 𝓘(ℝ, R) c → c 0 = φ →
      ∃ u : cocycles₁ (adRep ℝ R φ), ∀ δ, u δ = velocity 𝓘(ℝ, R) c δ) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∃ Ω : LinearMap.BilinForm ℝ (H1 (adRep ℝ R φ)), Ω.IsAlt ∧ Ω.Nondegenerate ∧
      (∀ c, IsFundamentalGroupCycle oS x c → ∀ u v : cocycles₁ (adRep ℝ R φ),
        Ω (H1π _ u) (H1π _ v) = cupPairing 𝓘(ℝ, R) B φ c u v) ∧
      ∀ L : H1 (adRep ℝ R φ) →ₗ[ℝ] ℝ, ∃ X, ∀ Y, Ω X Y = L Y := by
  obtain ⟨g, hg'⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent oS x
  have huniv : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  have hS : Surface.IsOfType S g 0 0 :=
    hg'.of_homeomorph ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ S))
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Bc : R →L[ℝ] R →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ R R ℝ) τ.toContinuousLinearMap).comp
      (ContinuousLinearMap.mul ℝ R)
  have hBc : ∀ a b, Bc a b = τ (a * b) := fun a b => rfl
  have hAd : ∀ (k : Rˣ) (a : R), chartAd 𝓘(ℝ, R) k a = (k : R) * a * (↑k⁻¹ : R) := fun k a =>
    (adRepresentation_apply k a).symm.trans (adRepresentation_units_apply k a)
  have hinv : ∀ (k : Rˣ) (a b : R),
      Bc (chartAd 𝓘(ℝ, R) k a) (chartAd 𝓘(ℝ, R) k b) = Bc a b := fun k a b => by
    rw [hBc, hBc, hAd, hAd, show (k : R) * a * (↑k⁻¹ : R) * ((k : R) * b * (↑k⁻¹ : R)) =
      (k : R) * (a * b * (↑k⁻¹ : R)) by simp [mul_assoc], hτ]
    simp [mul_assoc]
  have hsym : ∀ a b, Bc a b = Bc b a := fun a b => hτ a b
  have hnd' : ∀ a, (∀ b, Bc a b = 0) → a = 0 := hnd
  have hlc : ∀ (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ)
      (f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ),
      Finsupp.linearCombination ℤ f c = ∑ ab ∈ c.support, (c ab : ℝ) * f ab := fun c f => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  obtain ⟨r, hr, hval⟩ : ∃ r : ℝ, r ≠ 0 ∧ ∀ c, IsFundamentalGroupCycle oS x c →
      ∀ f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ,
        (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
          r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · refine ⟨1, one_ne_zero, fun c _ f _ h1 => ?_⟩
      have h : ∀ a : (FundamentalGroup S x)ᵐᵒᵖ, a = 1 := fun a => e.injective <| by
        obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e a)
        rw [← hw, Subsingleton.elim w 1, map_one, map_one]
      have hf : (fun ab : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ =>
          f ab.1 ab.2) = 0 := funext fun ab => by rw [h ab.1, h ab.2, h1]; rfl
      simp [hf, handleSum]
    · exact exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  obtain ⟨c₀, hc₀⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  refine ⟨fun u => ?_, fun c hc hc0 => ?_, ⟨c₀, hc₀⟩, ?_⟩
  · obtain ⟨c, hc, hc0, hcu⟩ := exists_smoothCurve_velocity_eq e Bc hinv hsym hnd'
      (U := univ) (@isOpen_univ _ (homTopology _ _)) ⟨φ, mem_univ φ⟩ hφ
      (u := cocycleValues φ u) (cocycleValues_mul u)
    exact ⟨fun t => (c t).1, hc, congrArg Subtype.val hc0, fun δ =>
      ((velocity_eq_rightLogDeriv (c := fun t => (c t).1) δ (hc.contMDiffAt δ)).trans (hcu δ)).symm⟩
  · subst hc0
    obtain ⟨u, hu⟩ := exists_cocycleValues_eq (φ := c 0)
      (v := fun δ => rightLogDeriv 𝓘(ℝ, R) (fun t => c t δ) 0 1) fun a b => by
        show rightLogDeriv 𝓘(ℝ, R) (fun t => c t (a * b)) 0 1 = _
        rw [rightLogDeriv_map_mul 𝓘(ℝ, R) (ρ := c) fun δ => hc.contMDiffAt δ]
        rfl
    exact ⟨u, fun δ => (congrFun hu δ).trans (velocity_eq_rightLogDeriv δ (hc.contMDiffAt δ)).symm⟩
  · have hcyc : ∀ h : (FundamentalGroup S x)ᵐᵒᵖ → ℝ, ∑ ab ∈ c₀.support,
        (c₀ ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0 := fun h =>
      (hlc _ _).symm.trans (hc₀.linearCombination_coboundary oS hS h)
    have hs : Surjective (H1π (adRep ℝ R φ)).hom :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    obtain ⟨Rinv, hRinv⟩ := LinearMap.exists_rightInverse_of_surjective _
      (LinearMap.range_eq_top.2 hs)
    let V : H1 (adRep ℝ R φ) →ₗ[ℝ] (FundamentalGroup S x)ᵐᵒᵖ → R := (cocycleValues φ).comp Rinv
    have hclass : ∀ u : cocycles₁ (adRep ℝ R φ), ∃ X : R, ∀ γ, cocycleValues φ u γ =
        V (H1π _ u) γ + (chartAd 𝓘(ℝ, R) (φ γ) X - X) := fun u => by
      have h0 : H1π (adRep ℝ R φ) (u - Rinv (H1π _ u)) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact (LinearMap.congr_fun hRinv _).symm
      obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_cocycleValues _).1 h0
      refine ⟨X, fun γ => ?_⟩
      rw [← hX γ, map_sub, Pi.sub_apply]
      exact (add_sub_cancel _ _).symm
    let Ω : LinearMap.BilinForm ℝ (H1 (adRep ℝ R φ)) :=
      LinearMap.mk₂ ℝ (fun a b => cupSum Bc φ c₀ (V a) (V b))
        (fun a a' b => by rw [map_add, cupSum_add_left])
        (fun t a b => by rw [map_smul, cupSum_smul_left, smul_eq_mul])
        (fun a b b' => by rw [map_add, cupSum_add_right])
        (fun t a b => by rw [map_smul, cupSum_smul_right, smul_eq_mul])
    have hmulV : ∀ a x y, V a (x * y) = V a x + chartAd 𝓘(ℝ, R) (φ x) (V a y) := fun a =>
      cocycleValues_mul (Rinv a)
    have hskew : ∀ a b, Ω a b = -Ω b a := fun a b =>
      cupSum_swap hinv hsym (hmulV a) (hmulV b) hcyc
    have halt : Ω.IsAlt := fun a => by linarith [hskew a a]
    have hΩ : ∀ u v : cocycles₁ (adRep ℝ R φ),
        Ω (H1π _ u) (H1π _ v) = cupSum Bc φ c₀ (cocycleValues φ u) (cocycleValues φ v) :=
      fun u v => by
        obtain ⟨X, hX⟩ := hclass u
        obtain ⟨Y, hY⟩ := hclass v
        exact (cupSum_congr_coboundary hinv hsym hcyc (hmulV _) (hmulV _) hX hY).symm
    have hleft : ∀ a, (∀ b, Ω a b = 0) → a = 0 := fun a ha => by
      obtain ⟨X, hX⟩ := exists_coboundary_of_forall_cupSum_eq_zero hinv hsym
        (cocycleValues_mul (Rinv a)) e hr
        (fun f hf h1 => (hlc _ fun ab => f ab.1 ab.2).symm.trans (hval c₀ hc₀ f hf h1)) hnd'
        fun w hw => by
          obtain ⟨v, rfl⟩ := exists_cocycleValues_eq hw
          rw [← hΩ, show H1π _ (Rinv a) = a from LinearMap.congr_fun hRinv a]
          exact ha _
      rw [← show H1π _ (Rinv a) = a from LinearMap.congr_fun hRinv a]
      exact (H1π_eq_zero_iff_cocycleValues _).2 ⟨X, hX⟩
    have : FiniteDimensional ℝ (H1 (adRep ℝ R φ)) := finiteDimensional_H1_of_mulEquiv e φ
    have hnΩ : Ω.Nondegenerate := ⟨hleft, fun b hb => hleft b fun a => by rw [hskew, hb, neg_zero]⟩
    refine ⟨Ω, halt, hnΩ, fun c hc u v => ?_,
      fun L => ⟨(Ω.toDual hnΩ).symm L, fun Y => LinearMap.BilinForm.apply_toDual_symm_apply L Y⟩⟩
    rw [hΩ, cupPairing_eq_cupSum B Bc (fun a b => (hB a b).symm)]
    have hf : ∀ a b k, _ + _ = _ := cup_cocycle hinv (cocycleValues_mul u) (cocycleValues_mul v)
    have hf1 : Bc (cocycleValues φ u 1)
        (chartAd 𝓘(ℝ, R) (φ 1) (cocycleValues φ v 1)) = 0 := by
      rw [adCocycle_one (cocycleValues_mul u), map_zero]
      rfl
    let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b =>
      Bc (cocycleValues φ u a) (chartAd 𝓘(ℝ, R) (φ a) (cocycleValues φ v b))
    exact ((hlc c₀ _).symm.trans ((hval c₀ hc₀ f hf hf1).trans
      (hval c hc f hf hf1).symm)).trans (hlc c _)

end Goldman
