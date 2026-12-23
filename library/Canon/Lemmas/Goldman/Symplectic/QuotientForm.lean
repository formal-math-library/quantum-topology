/-
Goldman's form on a quotient manifold of representations of a surface group.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.Symplectic.OverField
import Canon.Goldman.CupPairing
import Canon.Lemmas.Goldman.Symplectic.CupSum
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Mathlib.Analysis.RCLike.Basic

/-!
# The symplectic form of a quotient of representations

The pairing of cocycles on a fixed two-cycle descends to the tangent spaces of a smooth quotient.
In a chart it is the pullback along a local section, where it is the two-form of the cycle on a
smooth family, so it is smooth and closed.  The infinitesimal centraliser at the points of the
quotient may be any subspace of the centre of the Lie algebra.

## Main results

* `Goldman.cupPairing_eq_cupSum`: the pairing as a cup sum.
* `Goldman.IsSmoothQuotient.exists_localSection_of_fixed`: local sections of the projection.
* `Goldman.IsSmoothQuotient.exists_symplecticOver_of_fixed`: the symplectic form.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

section TwoForm

variable {𝕜 : Type} [RCLike 𝕜] {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [FiniteDimensional 𝕜 P]

/-- A skew bilinear form on a finite-dimensional space as an alternating map. -/
theorem exists_twoForm (b : P →ₗ[𝕜] P →ₗ[𝕜] 𝕜) (hb : ∀ v w, b v w = -b w v) :
    ∃ Ω : P [⋀^Fin 2]→L[𝕜] 𝕜, ∀ v w, Ω ![v, w] = b v w := by
  let A : P →ₗ[𝕜] P [⋀^Fin 1]→L[𝕜] 𝕜 :=
    { toFun := fun v =>
        ContinuousAlternatingMap.ofSubsingleton 𝕜 P 𝕜 (0 : Fin 1) (b v).toContinuousLinearMap
      map_add' := fun v w => by ext z; simp
      map_smul' := fun t v => by ext z; simp }
  refine ⟨(2⁻¹ : 𝕜) • ContinuousAlternatingMap.alternatizeUncurryFin A.toContinuousLinearMap,
    fun v w => ?_⟩
  have h1 : ∀ (z : P) (f : Fin 1 → P), A z f = b z (f 0) := fun z f => rfl
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, h1,
    Fin.removeNth_apply, hb w v]
  ring

/-- A field of two-forms with smooth values on every pair of vectors is smooth. -/
theorem contDiffAt_twoForm {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    {Ω : Q → P [⋀^Fin 2]→L[𝕜] 𝕜} {q : Q}
    (h : ∀ v w, ContDiffAt 𝕜 ∞ (fun z => Ω z ![v, w]) q) : ContDiffAt 𝕜 ∞ Ω q := by
  let bP := Module.finBasis 𝕜 P
  let ι := Fin (Module.finrank 𝕜 P)
  let Φ : (P [⋀^Fin 2]→L[𝕜] 𝕜) →ₗ[𝕜] (ι → ι → 𝕜) :=
    { toFun := fun α i j => α ![bP i, bP j]
      map_add' := fun α β => rfl
      map_smul' := fun t α => rfl }
  have hinj : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot'.2 fun α hα => by
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      (Module.Basis.ext_alternating bP fun v _ => ?_)
    have h2 : (fun i => bP (v i)) = ![bP (v 0), bP (v 1)] := funext fun i => by
      fin_cases i <;> rfl
    show α (fun i => bP (v i)) = 0
    rw [h2]
    exact congrFun (congrFun hα (v 0)) (v 1)
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective Φ hinj
  have he : Ω = fun z => Ψ.toContinuousLinearMap (Φ (Ω z)) := funext fun z =>
    (LinearMap.congr_fun hΨ (Ω z)).symm
  rw [he]
  exact Ψ.toContinuousLinearMap.contDiff.contDiffAt.comp q
    (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => h (bP i) (bP j))

end TwoForm

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type} [Group π]

variable (𝕜 E) in
/-- The coefficient module of the adjoint action of a representation. -/
abbrev adRep (φ : π →* G) : Rep 𝕜 π :=
  Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp φ)

/-- The values of a cocycle, as elements of the model space. -/
def cocycleValues (φ : π →* G) : cocycles₁ (adRep 𝕜 E φ) →ₗ[𝕜] π → E where
  toFun u γ := @id E (u γ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of a cocycle satisfy the cocycle rule in the chart. -/
theorem cocycleValues_mul {φ : π →* G} (u : cocycles₁ (adRep 𝕜 E φ)) (a b : π) :
    cocycleValues φ u (a * b) =
      cocycleValues φ u a + chartAd 𝓘(𝕜, E) (φ a) (cocycleValues φ u b) := by
  have h := (mem_cocycles₁_iff (A := adRep 𝕜 E φ) u).1 u.2 a b
  exact (h.trans (add_comm _ _)).trans
    (congrArg (fun z : E => cocycleValues φ u a + z) (adRepresentation_apply (φ a) (@id E (u b))))

/-- A map with the cocycle rule in the chart is a cocycle. -/
theorem exists_cocycleValues_eq {φ : π →* G} {v : π → E}
    (hv : ∀ a b, v (a * b) = v a + chartAd 𝓘(𝕜, E) (φ a) (v b)) :
    ∃ u : cocycles₁ (adRep 𝕜 E φ), cocycleValues φ u = v := by
  refine ⟨⟨fun γ => (show GroupLieAlgebra 𝓘(𝕜, E) G from v γ),
    (mem_cocycles₁_iff (A := adRep 𝕜 E φ) _).2 fun a b => ?_⟩, rfl⟩
  refine (hv a b).trans ((add_comm _ _).trans ?_)
  exact congrArg (fun z : E => z + v a) (adRepresentation_apply (φ a) (v b)).symm

/-- The class of a cocycle is zero exactly when it is a coboundary. -/
theorem H1π_eq_zero_iff_cocycleValues {φ : π →* G} (u : cocycles₁ (adRep 𝕜 E φ)) :
    H1π (adRep 𝕜 E φ) u = 0 ↔ ∃ X : E, ∀ γ, cocycleValues φ u γ = chartAd 𝓘(𝕜, E) (φ γ) X - X := by
  refine (H1π_eq_zero_iff u).trans ⟨?_, ?_⟩
  · rintro ⟨Y, hY⟩
    refine ⟨@id E Y, fun γ => ?_⟩
    have h1 := congrFun hY γ
    rw [d₀₁_hom_apply] at h1
    exact (((congrArg (fun z : E => z - @id E Y)
        (adRepresentation_apply (φ γ) (@id E Y))).symm).trans
      h1).symm
  · rintro ⟨X, hX⟩
    refine ⟨show GroupLieAlgebra 𝓘(𝕜, E) G from X, funext fun γ => ?_⟩
    rw [d₀₁_hom_apply]
    exact (congrArg (fun z : E => z - X) (adRepresentation_apply (φ γ) X)).trans (hX γ).symm

/-- The pairing of cochains is the cup sum of their values. -/
theorem cupPairing_eq_cupSum (B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra 𝓘(𝕜, E) G))
    (Bc : E →L[𝕜] E →L[𝕜] 𝕜) (hBc : ∀ X Y, Bc X Y = B X Y) (φ : π →* G) (c : π × π →₀ ℤ)
    (u v : cocycles₁ (adRep 𝕜 E φ)) :
    cupPairing 𝓘(𝕜, E) B φ c u v = cupSum Bc φ c (cocycleValues φ u) (cocycleValues φ v) := by
  refine Finset.sum_congr rfl fun ab _ => ?_
  dsimp only
  rw [zsmul_eq_mul, hBc]
  refine congrArg (fun z : E => (c ab : 𝕜) * B _ z) ?_
  exact adRepresentation_apply (φ ab.1) (@id E (v ab.2))

variable [FiniteDimensional 𝕜 E] {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M]
      [T2Space M]
  {U : Set (π →* G)} {p : U → M}
  (Θ : ∀ φ : U, H1 (adRep 𝕜 E φ.1) ≃ₗ[𝕜] TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p φ))

/-- The tangent vector of the class of a cocycle. -/
def classTangent (φ : U) : cocycles₁ (adRep 𝕜 E φ.1) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) where
  toFun u := @id (EuclideanSpace 𝕜 (Fin d)) (Θ φ (H1π _ u))
  map_add' u v := by rw [map_add, map_add]; rfl
  map_smul' t u := by rw [map_smul, map_smul]; rfl

omit [FiniteDimensional 𝕜 E] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M] [T2Space M] in
/-- Every tangent vector is the vector of a cocycle. -/
theorem classTangent_surjective (φ : U) : Surjective (classTangent Θ φ) := fun w => by
  obtain ⟨u, hu⟩ :=
    (ModuleCat.epi_iff_surjective (H1π (adRep 𝕜 E φ.1))).1 inferInstance ((Θ φ).symm w)
  exact ⟨u, (congrArg (Θ φ) hu).trans ((Θ φ).apply_symm_apply w)⟩

omit [FiniteDimensional 𝕜 E] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M] [T2Space M] in
/-- Cocycles with the same tangent vector differ by a coboundary. -/
theorem exists_coboundary_of_classTangent_eq {φ : U} {u v : cocycles₁ (adRep 𝕜 E φ.1)}
    (h : classTangent Θ φ u = classTangent Θ φ v) : ∃ X : E, ∀ γ,
      cocycleValues φ.1 u γ = cocycleValues φ.1 v γ + (chartAd 𝓘(𝕜, E) (φ.1 γ) X - X) := by
  have h0 : H1π (adRep 𝕜 E φ.1) (u - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (Θ φ).injective h
  obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_cocycleValues _).1 h0
  refine ⟨X, fun γ => ?_⟩
  rw [← hX γ, map_sub, Pi.sub_apply]
  abel

variable (hΘ : ∀ (φ : U) {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P] (ρ : P → U) (y : P),
    (∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => (ρ q).1 γ) y) → ρ y = φ → ∀ v : P,
    ∃ u : cocycles₁ (adRep 𝕜 E φ.1),
      (∀ γ, u γ = rightLogDeriv 𝓘(𝕜, E) (fun q => (ρ q).1 γ) y v) ∧
      @id (EuclideanSpace 𝕜 (Fin d)) (mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
          (fun q => p (ρ q)) y v) =
        @id (EuclideanSpace 𝕜 (Fin d)) (Θ φ (H1π _ u)))

omit [FiniteDimensional 𝕜 E] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M] [T2Space M] in
include hΘ in
/-- The differential of the projection on a smooth family is the vector of its variation. -/
theorem exists_classTangent_eq_mfderiv {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (ρ : P → U) (y : P) (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => (ρ q).1 γ) y) (v : P) :
    ∃ u : cocycles₁ (adRep 𝕜 E (ρ y).1),
      cocycleValues (ρ y).1 u = (fun γ => rightLogDeriv 𝓘(𝕜, E) (fun q => (ρ q).1 γ) y v) ∧
      @id (EuclideanSpace 𝕜 (Fin d)) (mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
          (fun q => p (ρ q)) y v) =
        classTangent Θ (ρ y) u := by
  obtain ⟨u, hu, h⟩ := hΘ (ρ y) ρ y hρ rfl v
  exact ⟨u, funext hu, h⟩

variable {g : ℕ} (e : π ≃* SurfaceGroup g) (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  {Z : Submodule 𝕜 E} (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) (hUZ : U ⊆ centralizerLocus G π Z)
  (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p)

include hΘ e B hB hsym hnd hZ hUZ hp in
/-- Over conjugate points the cocycles with a given tangent vector correspond by `Ad` up to
coboundaries. -/
theorem exists_transfer (φ φ' : U) (k : G) (hk : conjHom k φ.1 = φ'.1)
    (u : cocycles₁ (adRep 𝕜 E φ.1)) (u' : cocycles₁ (adRep 𝕜 E φ'.1))
    (h : classTangent Θ φ u = classTangent Θ φ' u') :
    ∃ (w : cocycles₁ (adRep 𝕜 E φ'.1)) (X : E),
      (cocycleValues φ'.1 w = fun γ => chartAd 𝓘(𝕜, E) k (cocycleValues φ.1 u γ)) ∧
      ∀ γ, cocycleValues φ'.1 u' γ = cocycleValues φ'.1 w γ + (chartAd 𝓘(𝕜, E) (φ'.1 γ) X - X) := by
  obtain ⟨c, hc, hc0, hcu⟩ := exists_curveAt_velocity_eq_of_fixed e B hB hsym hnd hZ hp.isOpen φ
    (hUZ φ.2) (u := cocycleValues φ.1 u) (cocycleValues_mul u)
  subst hc0
  let c' : 𝕜 → U := fun t => ⟨conjHom k (c t).1, hp.conj_mem k _ (c t).2⟩
  have hc' : ∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => (c' t).1 γ) 0 := fun γ =>
    (contMDiffAt_const.mul (hc γ)).mul contMDiffAt_const
  have hφ' : c' 0 = φ' := Subtype.ext hk
  subst hφ'
  obtain ⟨u₁, hu₁, h₁⟩ := exists_classTangent_eq_mfderiv Θ hΘ c 0 (fun γ => hc γ) 1
  obtain ⟨u₂, hu₂, h₂⟩ := exists_classTangent_eq_mfderiv Θ hΘ c' 0 hc' 1
  have hu₁' : u₁ = u := Subtype.ext (funext fun γ => (congrFun hu₁ γ).trans (hcu γ))
  have hval : cocycleValues (c' 0).1 u₂ =
      fun γ => chartAd 𝓘(𝕜, E) k (cocycleValues (c 0).1 u γ) := by
    rw [hu₂]
    funext γ
    refine (rightLogDeriv_conjHom (E := E) (f := fun _ : 𝕜 => k) (ρ := fun t => (c t).1)
      contMDiffAt_const (fun γ => hc γ) γ (1 : 𝕜)).trans ?_
    simp [hcu γ]
  have heq : (fun t => p (c t)) = fun t => p (c' t) := funext fun t =>
    (hp.eq_iff (c t) (c' t)).2 ⟨k, rfl⟩
  rw [heq] at h₁
  obtain ⟨X, hX⟩ := exists_coboundary_of_classTangent_eq Θ
    (h.symm.trans ((hu₁' ▸ h₁.symm).trans h₂))
  exact ⟨u₂, X, hval, hX⟩

variable {c : π × π →₀ ℤ}
  (hcyc : ∀ h : π → 𝕜, ∑ ab ∈ c.support, (c ab : 𝕜) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)

include hΘ e hB hsym hnd hZ hUZ hp hcyc in
/-- The cup sum depends only on the point of the quotient and the two tangent vectors. -/
theorem cupSum_eq_of_classTangent_eq (φ φ' : U) (hφ : p φ = p φ')
    (u v : cocycles₁ (adRep 𝕜 E φ.1)) (u' v' : cocycles₁ (adRep 𝕜 E φ'.1))
    (hu : classTangent Θ φ u = classTangent Θ φ' u')
    (hv : classTangent Θ φ v = classTangent Θ φ' v') :
    cupSum B φ'.1 c (cocycleValues φ'.1 u') (cocycleValues φ'.1 v') =
      cupSum B φ.1 c (cocycleValues φ.1 u) (cocycleValues φ.1 v) := by
  obtain ⟨k, hk⟩ := (hp.eq_iff φ φ').1 hφ
  obtain ⟨a, X, ha, hX⟩ := exists_transfer Θ hΘ e B hB hsym hnd hZ hUZ hp φ φ' k hk u u' hu
  obtain ⟨b, Y, hb, hY⟩ := exists_transfer Θ hΘ e B hB hsym hnd hZ hUZ hp φ φ' k hk v v' hv
  rw [cupSum_congr_coboundary hB hsym hcyc (cocycleValues_mul a) (cocycleValues_mul b) hX hY,
    ha, hb, ← hk]
  exact cupSum_conj hB k c _ _

include hΘ e hB hsym hnd hZ hUZ hp hcyc in
/-- The alternating form at a point of the quotient. -/
theorem exists_pointForm (m : M) : ∃ Ω : EuclideanSpace 𝕜 (Fin d) [⋀^Fin 2]→L[𝕜] 𝕜,
    ∀ (φ : U), p φ = m → ∀ u v : cocycles₁ (adRep 𝕜 E φ.1),
      Ω ![classTangent Θ φ u, classTangent Θ φ v] =
        cupSum B φ.1 c (cocycleValues φ.1 u) (cocycleValues φ.1 v) := by
  obtain ⟨φ₀, rfl⟩ := hp.surjective m
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (classTangent Θ φ₀)
    (LinearMap.range_eq_top.2 (classTangent_surjective Θ φ₀))
  let L := (cocycleValues φ₀.1).comp R
  obtain ⟨Ω, hΩ⟩ := exists_twoForm
    (LinearMap.mk₂ 𝕜 (fun v w => cupSum B φ₀.1 c (L v) (L w))
      (fun v v' w => by rw [map_add, cupSum_add_left])
      (fun t v w => by rw [map_smul, cupSum_smul_left, smul_eq_mul])
      (fun v w w' => by rw [map_add, cupSum_add_right])
      (fun t v w => by rw [map_smul, cupSum_smul_right, smul_eq_mul]))
    (fun v w => cupSum_swap hB hsym (cocycleValues_mul (R v)) (cocycleValues_mul (R w)) hcyc)
  refine ⟨Ω, fun φ hφ u v => (hΩ _ _).trans ?_⟩
  exact (cupSum_eq_of_classTangent_eq Θ hΘ e B hB hsym hnd hZ hUZ hp hcyc φ₀ φ hφ.symm
    (R (classTangent Θ φ u)) (R (classTangent Θ φ v)) u v
    (LinearMap.congr_fun hR _) (LinearMap.congr_fun hR _)).symm

include e B hB hsym hnd hZ hUZ hp in
/-- The projection has smooth local sections. -/
theorem IsSmoothQuotient.exists_localSection_of_fixed (m : M)
    :
    ∃ s : EuclideanSpace 𝕜 (Fin d) → U, ∀ᶠ y in 𝓝 (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m),
      (∀ γ, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, E) ∞ (fun z => (s z).1 γ) y) ∧
        p (s y) = (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).symm y := by
  obtain ⟨φ, hφ⟩ := hp.surjective m
  obtain ⟨n, V, ψ, x, hψ, hx⟩ := hp.exists_parametrization_of_fixed e B hB hsym hnd hZ hUZ φ
  obtain ⟨R, hR, hRsm, hRp, hRd⟩ := hp.exists_total hψ x
  have hpx : p (R x) = m := by rw [hR x, hx, hφ]
  let f : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin d) := fun w =>
    extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m (p (R w))
  have hloc : ∀ᶠ w in 𝓝 (x : EuclideanSpace 𝕜 (Fin n)),
      w ∈ V ∧ p (R w) ∈ (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).source ∧ ContDiffAt 𝕜 ∞ f w :=
          by
    filter_upwards [V.isOpen.eventually_mem x.2,
      hRp.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)))
          m).eventually_mem
        (show p (R x) ∈ (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).source from hpx.symm ▸
            mem_extChartAt_source m))]
      with w hw hws
    refine ⟨hw, hws, ?_⟩
    have hcm : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞
        (fun w => p (R w)) w :=
      (hp.mfderiv_proj_eq e hψ (ρ := R) (fun γ => hRsm γ ⟨w, hw⟩) ⟨w, hw⟩ (hR ⟨w, hw⟩)).1
    exact ((contMDiffAt_extChartAt' (by
        rw [← extChartAt_source 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))]
        exact hws)).comp w
      hcm).contDiffAt
  have hfd : fderiv 𝕜 f x = projDeriv p ψ x := by
    rw [← hRd, mfderiv_eq_fderiv_chart (I := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))) (y := m)
        (hRp.mdifferentiableAt (by simp)) hpx]
  obtain ⟨A₀, hA₀⟩ := LinearMap.exists_rightInverse_of_surjective (fderiv 𝕜 f x).toLinearMap
    (LinearMap.range_eq_top.2 (by rw [hfd]; exact (hp.submersion n V ψ hψ).2 x))
  let A := A₀.toContinuousLinearMap
  -- the projection restricted to a complement of its kernel
  let q : EuclideanSpace 𝕜 (Fin d) → EuclideanSpace 𝕜 (Fin d) := fun z => f (x + A z)
  have ht : Tendsto (fun z => (x : EuclideanSpace 𝕜 (Fin n)) + A z) (𝓝 0) (𝓝 x) :=
    (continuous_const.add A.continuous).tendsto' _ _ (by simp)
  have hq : ∀ᶠ z in 𝓝 (0 : EuclideanSpace 𝕜 (Fin d)), ContDiffAt 𝕜 ∞ q z :=
    (ht.eventually hloc).mono fun z hz =>
      ContDiffAt.comp (g := f) z hz.2.2 (contDiffAt_const.add A.contDiff.contDiffAt)
  have hqd : HasFDerivAt q ((ContinuousLinearEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin d))) :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) 0 := by
    have h1 : HasFDerivAt f (fderiv 𝕜 f x) ((x : EuclideanSpace 𝕜 (Fin n)) + A 0) := by
      rw [map_zero, add_zero]
      exact (hloc.self_of_nhds.2.2.differentiableAt (by simp)).hasFDerivAt
    refine (h1.comp (0 : EuclideanSpace 𝕜 (Fin d)) (A.hasFDerivAt.const_add _)).congr_fderiv ?_
    ext1 v
    exact LinearMap.congr_fun hA₀ v
  let ch := hq.self_of_nhds.toOpenPartialHomeomorph q hqd (by simp)
  have h0 : (0 : EuclideanSpace 𝕜 (Fin d)) ∈ ch.source :=
    hq.self_of_nhds.mem_toOpenPartialHomeomorph_source hqd (by simp)
  have hq0 : ch 0 = extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m := by
    show f (x + A 0) = _
    rw [map_zero, add_zero]
    exact congrArg _ hpx
  have hy₀ : extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m ∈ ch.target := hq0 ▸ ch.map_source h0
  have hsymm0 : ch.symm (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m) = 0 := by rw
      [← hq0, ch.left_inv h0]
  have hinv : ∀ᶠ z in 𝓝 (0 : EuclideanSpace 𝕜 (Fin d)), fderiv 𝕜 q z ∈ range
      ((↑) : (EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] EuclideanSpace 𝕜 (Fin d)) → _) :=
    ((hq.self_of_nhds.fderiv_right (m := ∞) le_rfl).continuousAt).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, hqd.fderiv.symm⟩)
  have hts : Tendsto ch.symm (𝓝 (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m)) (𝓝 0) := by
    have h := (ch.continuousAt_symm hy₀).tendsto
    rwa [hsymm0] at h
  refine ⟨fun y => R (x + A (ch.symm y)), ?_⟩
  filter_upwards [ch.open_target.eventually_mem hy₀, hts.eventually hq, hts.eventually hinv,
    hts.eventually (ht.eventually hloc)] with y hy hys ⟨l, hl⟩ ⟨hV, hsrc, _⟩
  have hτ : ContDiffAt 𝕜 ∞ ch.symm y := ch.contDiffAt_symm hy
    (hl.symm ▸ (hys.differentiableAt (by simp)).hasFDerivAt) hys
  refine ⟨fun γ => (hRsm γ ⟨_, hV⟩).comp y
    (f := fun y => (x : EuclideanSpace 𝕜 (Fin n)) + A (ch.symm y))
    (contDiffAt_const.add (A.contDiff.contDiffAt.comp y hτ)).contMDiffAt, ?_⟩
  have hfy : f (x + A (ch.symm y)) = y := ch.right_inv hy
  exact ((extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).left_inv hsrc).symm.trans
    (congrArg (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).symm hfy)

variable {r : 𝕜} (hr : r ≠ 0)
  (hval : ∀ f : π → π → 𝕜, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : 𝕜) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hΘ e hB hsym hnd hZ hUZ hp hcyc hr hval in
/-- **The symplectic form of the quotient**: on the classes of two cocycles it is their cup product
evaluated on the cycle. -/
theorem IsSmoothQuotient.exists_symplecticOver_of_fixed :
    ∃ σ : ∀ m : M, TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m [⋀^Fin 2]→L[𝕜] 𝕜,
      Manifold.IsSymplecticOver 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) σ ∧ ∀ (φ : U)
          (u v : cocycles₁ (adRep 𝕜 E φ.1)),
      σ (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] =
        cupSum B φ.1 c (cocycleValues φ.1 u) (cocycleValues φ.1 v) := by
  choose Ω hΩ using exists_pointForm Θ hΘ e B hB hsym hnd hZ hUZ hp hcyc
  let F : (x : M) → TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) x [⋀^Fin 2]→L[𝕜] 𝕜 := fun x => Ω x
  have hloc : ∀ m : M, ∃ ρ : EuclideanSpace 𝕜 (Fin d) → (π →* G),
      ∀ᶠ y in 𝓝 (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m),
        (∀ γ, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, E) ∞ (fun z => ρ z γ) y) ∧
        ∀ v w, Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y ![v, w] =
          ∑ ab ∈ c.support, (c ab : 𝕜) * cupForm 𝓘(𝕜, E) B ρ ab.1 ab.2 y v w := by
    intro m
    obtain ⟨s, hs⟩ := hp.exists_localSection_of_fixed e B hB hsym hnd hZ hUZ m
    refine ⟨fun z => (s z).1, hs.eventually_nhds.mono fun y hy => ?_⟩
    obtain ⟨hsm, hps⟩ := hy.self_of_nhds
    refine ⟨hsm, fun v w => ?_⟩
    obtain ⟨a, ha, haT⟩ := exists_classTangent_eq_mfderiv Θ hΘ s y hsm v
    obtain ⟨b, hb, hbT⟩ := exists_classTangent_eq_mfderiv Θ hΘ s y hsm w
    have hev : (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).symm =ᶠ[𝓝 y] fun z => p (s z) :=
      hy.mono fun z hz => hz.2.symm
    have hd : mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
        (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).symm y =
        mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun z => p (s z)) y
            :=
      hev.mfderiv_eq
    have h1 : Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y ![v, w] =
        Ω (p (s y)) ![classTangent Θ (s y) a, classTangent Θ (s y) b] := by
      rw [hps, ← haT, ← hbT, ← hd]
      simp only [Manifold.chartTwoForm, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
      refine congrArg (Ω _) (funext fun i => ?_)
      fin_cases i <;> rfl
    rw [h1, hΩ _ (s y) rfl, ha, hb]
    rfl
  have hsmooth : ∀ m : M,
      ContDiffAt 𝕜 ∞ (Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m)
          (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m) := by
    intro m
    obtain ⟨ρ, hρ⟩ := hloc m
    have hρ0 := fun γ => hρ.self_of_nhds.1 γ
    refine contDiffAt_twoForm fun v w => ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hρ.mono fun y hy => hy.2 v w)
    refine ContDiffAt.sum fun ab _ => contDiffAt_const.mul ?_
    refine (B.contDiff.contDiffAt.comp _ ((contDiffAt_rightLogDeriv 𝓘(𝕜, E) (hρ0 ab.1)).clm_apply
      contDiffAt_const)).clm_apply ((contDiffAt_chartAd 𝓘(𝕜, E) (hρ0 ab.1)).clm_apply
        ((contDiffAt_rightLogDeriv 𝓘(𝕜, E) (hρ0 ab.2)).clm_apply contDiffAt_const))
  refine ⟨F, ⟨fun m => (hsmooth m).contDiffWithinAt, fun m => ?_, fun m v hv => ?_⟩,
    fun φ u v => hΩ _ φ rfl u v⟩
  · obtain ⟨ρ, hρ⟩ := hloc m
    set y₀ := extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
    refine ContinuousAlternatingMap.ext fun z => ?_
    rw [extDeriv_apply ((hsmooth m).differentiableAt (by simp))]
    have hf : ∀ v w, fderiv 𝕜 (fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y
        ![v, w]) y₀ =
        fderiv 𝕜 (fun y => ∑ ab ∈ c.support, (c ab : 𝕜) * cupForm 𝓘(𝕜, E) B ρ ab.1 ab.2 y v w) y₀ :=
      fun v w => EventuallyEq.fderiv_eq (hρ.mono fun y hy => hy.2 v w)
    have h := cyclic_fderiv_sum_cupForm_eq_zero 𝓘(𝕜, E) B hB hsym c.support (fun ab => (c ab : 𝕜))
      Prod.fst Prod.snd hcyc (ρ := ρ) (p := y₀) (hρ.mono fun y hy => hy.1) (z 0) (z 1) (z 2)
    have hswap : fderiv 𝕜 (fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y
        ![z 0, z 2]) y₀ =
        -fderiv 𝕜 (fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y ![z 2, z 0])
            y₀ := by
      rw [← fderiv_neg]
      refine congrArg (fun f => fderiv 𝕜 f y₀) (funext fun y => ?_)
      refine Eq.trans (congrArg _ (funext fun i => ?_))
        ((Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y).toAlternatingMap.map_swap
            ![z 2, z 0]
          (show (0 : Fin 2) ≠ 1 by decide))
      fin_cases i <;> simp
    have e0 : (fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y
        ((0 : Fin 3).removeNth z)) =
        fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y ![z 1, z 2] :=
      funext fun y => congrArg _ (funext fun i => by fin_cases i <;> rfl)
    have e1 : (fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y
        ((1 : Fin 3).removeNth z)) =
        fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y ![z 0, z 2] :=
      funext fun y => congrArg _ (funext fun i => by fin_cases i <;> rfl)
    have e2 : (fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y
        ((2 : Fin 3).removeNth z)) =
        fun y => Manifold.chartTwoForm 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) F m y ![z 0, z 1] :=
      funext fun y => congrArg _ (funext fun i => by fin_cases i <;> rfl)
    rw [Fin.sum_univ_three, e0, e1, e2, hswap, hf, hf, hf, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, ← h]
    simp
  · obtain ⟨φ, rfl⟩ := hp.surjective m
    obtain ⟨a, ha⟩ := classTangent_surjective Θ φ v
    obtain ⟨X, hX⟩ := exists_coboundary_of_forall_cupSum_eq_zero hB hsym (cocycleValues_mul a) e
      hr hval hnd fun w hw => by
        obtain ⟨b, rfl⟩ := exists_cocycleValues_eq hw
        rw [← hΩ _ φ rfl a b, ha]
        exact hv _
    rw [← ha]
    show Θ φ (H1π _ a) = 0
    rw [(H1π_eq_zero_iff_cocycleValues a).2 ⟨X, hX⟩, map_zero]

include e B hB hsym hnd in
/-- The projection has smooth local sections, at points with minimal infinitesimal centraliser. -/
theorem IsSmoothQuotient.exists_localSection
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)
    (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p) (m : M) :
    ∃ s : EuclideanSpace 𝕜 (Fin d) → U, ∀ᶠ y in 𝓝 (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m m),
      (∀ γ, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, E) ∞ (fun z => (s z).1 γ) y) ∧
        p (s y) = (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).symm y := by
  rw [minimalInfinitesimalCentralizer_eq] at hUW
  exact hp.exists_localSection_of_fixed e B hB hsym hnd (invariants_chartAdRep_le_center _) hUW m

include hΘ e hB hsym hnd in
/-- The symplectic form of a quotient of points with minimal infinitesimal centraliser. -/
theorem IsSmoothQuotient.exists_symplecticOver
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)
    (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p) {c : π × π →₀ ℤ}
    (hcyc : ∀ h : π → 𝕜,
      ∑ ab ∈ c.support, (c ab : 𝕜) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
    {r : 𝕜} (hr : r ≠ 0)
    (hval : ∀ f : π → π → 𝕜, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ c.support, (c ab : 𝕜) * f ab.1 ab.2 =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b)) :
    ∃ σ : ∀ m : M, TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m [⋀^Fin 2]→L[𝕜] 𝕜,
      Manifold.IsSymplecticOver 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) σ ∧ ∀ (φ : U)
          (u v : cocycles₁ (adRep 𝕜 E φ.1)),
      σ (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] =
        cupSum B φ.1 c (cocycleValues φ.1 u) (cocycleValues φ.1 v) := by
  rw [minimalInfinitesimalCentralizer_eq] at hUW
  exact hp.exists_symplecticOver_of_fixed Θ hΘ e B hB hsym hnd (invariants_chartAdRep_le_center _)
      hUW hcyc hr hval

end Goldman
