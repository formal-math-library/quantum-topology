/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Gauge.FlatHolonomy.ExistsSection
import Canon.Lemmas.Gauge.FlatHolonomy.FamilyPeriods
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Goldman.Parabolic.PeriodIntegral
import Canon.Lemmas.Supplements.GoldmanBracket.ParabolicPairing

/-!
# The form of Atiyah, Bott and Goldman as an integral over the surface

On a family of flat connections that is constant near the boundary the form of the holonomies is the
integral of the product of the variations of the connections.

## Main results

* `Goldman.relativeCup_eq_of_conj`: the parabolic pairing is invariant under conjugation.
* `Goldman.IsAtiyahBottGoldmanForm.apply_mfderiv_eq_integral`: the form as an integral.
-/

open PrincipalBundle LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff

universe u

noncomputable section

namespace LieGroup.ChartCalculus

/-- The right logarithmic derivative of a conjugate. -/
theorem rightLogDeriv_conj {𝕜 E H G V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {k y : V → G} {v : V} (hk : ContMDiffAt 𝓘(𝕜, V) I ∞ k v) (hy : ContMDiffAt 𝓘(𝕜, V) I ∞ y v)
    (u : V) :
    rightLogDeriv I (fun v => k v * y v * (k v)⁻¹) v u = chartAd I (k v) (rightLogDeriv I y v u) +
      (rightLogDeriv I k v u - chartAd I (k v * y v * (k v)⁻¹) (rightLogDeriv I k v u)) := by
  have h : ∀ z, chartAd I (k v)⁻¹ (chartAd I (k v) z) = z := fun z => by
    simpa using chartAd_apply_inv I (k v)⁻¹ z
  rw [rightLogDeriv_mul I (x := fun v => k v * y v) (hk.mul hy) hk.inv, rightLogDeriv_mul I hk hy,
    rightLogDeriv_eq_neg I hk.inv]
  simp only [inv_inv, add_apply, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
    rightLogDeriv, chartAd_mul _ (k v * y v) (k v)⁻¹, h]
  abel

end LieGroup.ChartCalculus

namespace Goldman

section Algebra

open Supplements

variable {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [Group G] {π : Type} [Group π]
  {A : Representation k G V} {B : LinearMap.BilinForm k V} {φ φ' : π →* G} {c : π × π →₀ ℤ} {r : ℕ}
  {ℓ : Fin r → π} {ξ ξ' : Fin r → V} {u v u' v' : π → V}

/-- The pairing of parabolic cocycles is invariant under a conjugation of the homomorphism, up to
coboundaries. -/
theorem relativeCup_eq_of_conj
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ g X Y, B (A g X) (A g Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X) {a : G}
    (ha : ∀ γ, φ' γ = a * φ γ * a⁻¹) (hu : ∀ x y, u (x * y) = u x + A (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + A (φ x) (v y)) {X Y : V}
    (hX : ∀ γ, u' γ = A a (u γ) + (X - A (φ' γ) X)) (hY : ∀ γ, v' γ = A a (v γ) + (Y - A (φ' γ) Y))
    (hξ : ∀ j, u (ℓ j) = ξ j - A (φ (ℓ j)) (ξ j)) (hξ' : ∀ j, u' (ℓ j) = ξ' j - A (φ' (ℓ j)) (ξ' j))
    (hη : ∀ j, ∃ η, v' (ℓ j) = η - A (φ' (ℓ j)) η) :
    relativeCup (A.comp φ') B c ℓ ξ' u' v' = relativeCup (A.comp φ) B c ℓ ξ u v := by
  choose η hη using hη
  have hA : ∀ γ X, A (φ' γ) (A a X) = A a (A (φ γ) X) := fun γ X => by
    rw [ha, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      inv_mul_cancel_right]
  have hco : ∀ {w : π → V}, (∀ x y, w (x * y) = w x + A (φ x) (w y)) →
      ∀ x y, A a (w (x * y)) = A a (w x) + A.comp φ' x (A a (w y)) := fun hw x y => by
    rw [hw, map_add, ← hA]
    rfl
  have hbd : ∀ j, A a (u (ℓ j)) = A a (ξ j) - A.comp φ' (ℓ j) (A a (ξ j)) := fun j => by
    rw [hξ, map_sub, ← hA]
    rfl
  have hv' : ∀ x y, v' (x * y) = v' x + A.comp φ' x (v' y) := fun x y => by
    show _ = _ + A (φ' x) (v' y)
    rw [hY, hY, hY, hco hv, map_mul, map_mul, Module.End.mul_apply, map_add, map_sub]
    show _ + A (φ' x) _ + _ = _
    abel
  have hbd' : ∀ j, A a (v (ℓ j)) = η j - Y - A.comp φ' (ℓ j) (η j - Y) := fun j => by
    rw [map_sub, eq_sub_of_add_eq (hY _).symm, hη]
    show η j - A.comp φ' (ℓ j) (η j) - (Y - A.comp φ' (ℓ j) Y) = _
    abel
  have hBφ : ∀ γ X Y, B (A.comp φ' γ X) (A.comp φ' γ Y) = B X Y := fun γ => hB (φ' γ)
  rw [relativeCup_congr_left hc hBφ hv' hbd hξ' hη hX,
    eq_neg_of_add_eq_zero_left (relativeCup_add_swap hc hBφ hs (hco hu) hv' hbd hη),
    relativeCup_congr_left hc hBφ (hco hu) hbd' hη hbd hY,
    ← eq_neg_of_add_eq_zero_left (relativeCup_add_swap hc hBφ hs (hco hu) (hco hv) hbd hbd'),
    relativeCup, relativeCup]
  refine congrArg₂ (· + ·) (congrArg (Finsupp.linearCombination ℤ · c) (funext fun ab => ?_))
    (Finset.sum_congr rfl fun j _ => hB _ _ _)
  show B _ (A (φ' ab.1) _) = B _ (A (φ ab.1) _)
  rw [hA, hB]

end Algebra

variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]
  {π : Type} [Group π] {hol : W → π →* G}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The velocities of a family of holonomies along a map, as a logarithmic derivative. -/
theorem holonomyVelocity_mfderiv (hhol : ∀ γ, ContMDiff J I ∞ fun w => hol w γ) {ψ : V → W}
    (hψ : ContMDiff 𝓘(ℝ, V) J ∞ ψ) (v u : V) (γ : π) :
    @id E (holonomyVelocity I J hol (ψ v) (mfderiv 𝓘(ℝ, V) J ψ v u) γ) =
      rightLogDeriv I (fun v => hol (ψ v) γ) v u := by
  have hd : MDifferentiableAt J I (fun w => hol w γ) (ψ v) := (hhol γ).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, V) J ψ v := hψ.mdifferentiableAt (by simp)
  have hR : MDifferentiableAt I I (fun h : G => h * (hol (ψ v) γ)⁻¹) (hol (ψ v) γ) :=
    (contMDiff_id.mul contMDiff_const).mdifferentiableAt (n := ∞) (by simp)
  refine Eq.trans ?_ (DFunLike.congr_fun (mfderiv_mul_inv_eq_rightLogDeriv I
    (x := fun v => hol (ψ v) γ) (((hhol γ).comp hψ) v)) u)
  refine Eq.trans ?_ (mfderiv_comp_apply v hR (hd.comp v hψd) u).symm
  exact congrArg (mfderiv I I (fun h : G => h * (hol (ψ v) γ)⁻¹) (hol (ψ v) γ))
    (mfderiv_comp_apply v hd hψd u).symm

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ V]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{u} G S} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡∂ 2) I I'} {g r : ℕ} {x : S}
  {a b : Fin g → FundamentalGroup.Concat S x} {ℓ : Fin r → FundamentalGroup.Concat S x}
  {z : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
  {m : OrthogonalStructure I G} {hol : W → FundamentalGroup.Concat S x →* G}
  {β : (w : W) → TangentSpace J w [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The form as an integral.**  On a smooth family of flat connections that is constant near the
boundary the form of the holonomies is the integral over the surface of the product of the
variations of the connections. -/
theorem IsAtiyahBottGoldmanForm.apply_mfderiv_eq_integral
    (h : IsAtiyahBottGoldmanForm I J m a b ℓ z hol β) (hz : IsRelativeFundamentalGroupCycle o x ℓ z)
    {Θ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ v, Θ v ∈ P.flatConnections I I' hP)
    (hsm : ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
      fun z : V × TangentBundle I' P.E => @id E (Θ z.1 z.2.1 z.2.2))
    {O : Set S} (hO : IsOpen O) (hbd : (𝓡∂ 2).boundary S ⊆ O)
    (hcon : ∀ v v' p, P.proj p ∈ O → Θ v p = Θ v' p)
    {σ : S → P.E} (hσ : ContMDiff (𝓡∂ 2) I' ∞ σ) (hσp : ∀ y, P.proj (σ y) = y)
    {τ : V → PathTransport S G} (hτ : ∀ v, IsFlatTransport (𝓡∂ 2) I' (Θ v) σ (τ v))
    {ψ : V → W} (hψ : ContMDiff 𝓘(ℝ, V) J ∞ ψ) {k : V → G} (hk : ContMDiff 𝓘(ℝ, V) I ∞ k)
    (hhol : ∀ v γ, hol (ψ v) γ = k v * (τ v).loopHom x γ * (k v)⁻¹)
    (v : V) (u : Fin 2 → V) {A : Fin 2 → (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 1]→L[ℝ] E}
    (hA : ∀ i s w, A i s ![w] =
      fderiv ℝ (fun v => @id E (Θ v (σ s) (mfderiv (𝓡∂ 2) I' σ s w))) v (u i)) :
    β (ψ v) (fun i => mfderiv 𝓘(ℝ, V) J ψ v (u i)) =
      Manifold.integral (𝓡∂ 2) o (Manifold.wedgeOne (𝓡∂ 2) m.formCLM (A 0) (A 1)) := by
  have hloc : ∀ v s, ∃ U q, s ∈ U ∧ IsHorizontalSection (𝓡∂ 2) I' (Θ v) U q := fun v s => by
    obtain ⟨U, q, hq, hs, -⟩ := PrincipalBundle.exists_isHorizontalSection (hΘ v) (σ s)
    exact ⟨U, q, by rwa [hσp] at hs, hq⟩
  have hfr : ∀ s, ∃ U g, s ∈ U ∧ IsVelocityFrame I I' (𝓡∂ 2) Θ σ τ v U g := fun s => by
    by_cases hs : (𝓡∂ 2).IsInteriorPoint s
    · exact exists_isVelocityFrame_of_isInteriorPoint hΘ hsm hσ hσp hτ v hs
    · exact ⟨O, 1, hbd (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint s).2 hs),
        isVelocityFrame_of_eq hσp hτ hO (fun v' p hp => hcon v' v p hp) fun x _ => hloc v x⟩
  let ρ : G →* E →L[ℝ] E := ⟨⟨chartAd I, chartAd_one I⟩, chartAd_mul I⟩
  have hpp := isPeriodPairing_rightLogDeriv hfr (ρ := ρ) (fun _ => rfl) (formCLM_chartAd m) u
    (β := Manifold.wedgeOne (𝓡∂ 2) m.formCLM (A 0) (A 1)) (fun _ _ _ => rfl) fun s w => by
      rw [← hA, ← hA, ← hA, ← hA, ← Manifold.wedgeOne_apply_one]
      congr 1
      funext i
      fin_cases i <;> rfl
  -- the velocities of the transports along loops
  let Z : V → FundamentalGroup.Concat S x → E := fun u γ =>
    rightLogDeriv I (fun v => (τ v).loopHom x γ) v u
  obtain ⟨ξ, hξ, he⟩ := hpp.exists_integral_eq hz (φ := (τ v).loopHom x) (u := Z (u 0))
    (v := Z (u 1)) (fun p hp => by
      rw [show (fun v' => (τ v').toFun p) = fun _ => (τ v).toFun p from funext fun v' =>
        (hτ v).toFun_eq (hτ v') hσp hO (hcon v' v) (fun x _ => hloc v x) p fun t => hbd (hp t),
        rightLogDeriv_const]
      rfl) (fun p => rfl) (fun p => rfl) fun p => rfl
  have hTs : ∀ γ, ContMDiffAt 𝓘(ℝ, V) I ∞ (fun v => (τ v).loopHom x γ) v := fun γ => by
    obtain ⟨p, rfl⟩ := exists_classElem_mk_eq γ
    exact contMDiff_toFun_of_isVelocityFrame hfr p v
  have hAd : ∀ (g : G) (X : E), chartAd I g X = adRepresentation I G g X := fun g X =>
    (DFunLike.congr_fun (mfderiv_conj_eq_chartAd I g) X).symm
  let Z' : V → FundamentalGroup.Concat S x → GroupLieAlgebra I G := Z
  have hZ : ∀ u γ δ, Z' u (γ * δ) = Z' u γ + adRepresentation I G ((τ v).loopHom x γ) (Z' u δ) :=
    fun u γ δ => by
      have e : Z u (γ * δ) = Z u γ + chartAd I ((τ v).loopHom x γ) (Z u δ) := by
        simp only [Z, map_mul]
        rw [rightLogDeriv_mul I (hTs γ) (hTs δ)]
        rfl
      exact e.trans (congrArg (fun t : E => Z u γ + t) (hAd _ _))
  -- those of the holonomies differ from them by a conjugation and a coboundary
  let κ : V → GroupLieAlgebra I G := rightLogDeriv I k v
  have hU : ∀ u γ, holonomyVelocity I J hol (ψ v) (mfderiv 𝓘(ℝ, V) J ψ v u) γ =
      adRepresentation I G (k v) (Z' u γ) + (κ u - adRepresentation I G (hol (ψ v) γ) (κ u)) :=
    fun u γ => by
      refine (holonomyVelocity_mfderiv h.isFamily.1 hψ v u γ).trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun s t : E => s + (rightLogDeriv I k v u - t))
        (hAd _ _) (hAd _ _))
      simp only [hhol]
      exact rightLogDeriv_conj I (hk v) (hTs γ) u
  choose ξ' hξ' using (h.isFamily.2 (ψ v) (mfderiv 𝓘(ℝ, V) J ψ v (u 0))).2
  have key := relativeCup_eq_of_conj (A := adRepresentation I G) (B := m.form)
    (φ := (τ v).loopHom x) (φ' := hol (ψ v)) (ξ := ξ) hz.d₂₁_eq m.adjoint_invariant
    m.isSymm.eq (hhol v) (hZ (u 0)) (hZ (u 1)) (hU (u 0)) (hU (u 1))
    (fun j => (hξ j).trans (congrArg (fun t : E => ξ j - t) (hAd _ _))) hξ'
    (h.isFamily.2 (ψ v) (mfderiv 𝓘(ℝ, V) J ψ v (u 1))).2
  have hu : (fun i => mfderiv 𝓘(ℝ, V) J ψ v (u i)) =
      ![mfderiv 𝓘(ℝ, V) J ψ v (u 0), mfderiv 𝓘(ℝ, V) J ψ v (u 1)] := by
    funext i
    fin_cases i <;> rfl
  refine (congrArg (β (ψ v)) hu).trans ((h.apply_eq (ψ v) _ _ ξ' hξ').trans (key.trans ?_))
  refine Eq.trans (congrArg₂ (fun s t : ℝ => s + t) ?_ rfl) he.symm
  exact congrArg (Finsupp.linearCombination ℤ · z) (funext fun ab =>
    congrArg (m.formCLM (Z (u 0) ab.1)) (hAd _ _).symm)

end Goldman
