/-
The Poisson bracket of trace functions is Goldman's bracket.
-/
import Canon.Lemmas.Goldman.Product.Duality
import Canon.Lemmas.Goldman.Product.TraceFunction

/-!
# Poisson brackets of trace functions

On a smooth quotient of representations of a closed surface group in the units of an algebra with
an invariant trace, the crossing cocycle of a free class is the Hamiltonian vector of its trace
function, so the trace functions carry Goldman's bracket to the Poisson bracket.

## Main results

* `Goldman.IsSmoothQuotient.exists_hamiltonianVector`: the Hamiltonian vector of one class.
* `Goldman.IsSmoothQuotient.exists_poissonBracket_eq`: the bracket formula on combinations.
-/

open Set Filter Function LieGroup.ChartCalculus MulOpposite groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {𝕜 : Type} [RCLike 𝕜] {R : Type} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  [FiniteDimensional 𝕜 R] {S : Type} [TopologicalSpace S] {x : S}

/-- The functional of `u γ * φ γ` that is the differential of a trace function. -/
theorem IsSmoothQuotient.mfderiv_classTangent {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M]
    [T2Space M] {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* Rˣ)} {p : U → M} (τ : R →ₗ[𝕜] 𝕜)
    {g : ℕ} (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) (B : R →L[𝕜] R →L[𝕜] 𝕜)
    (hB : ∀ (k : Rˣ) (a b : R), B (chartAd 𝓘(𝕜, R) k a) (chartAd 𝓘(𝕜, R) k b) = B a b)
    (hsym : ∀ a b : R, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, R) Rˣ (FundamentalGroup S x)ᵐᵒᵖ)
    (hp : IsSmoothQuotient 𝓘(𝕜, R) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p)
    (Θ : ∀ φ : U, H1 (adRep 𝕜 R φ.1) ≃ₗ[𝕜] TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p φ))
    (hΘ : ∀ (φ : U) {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P] (ρ : P → U) (y : P),
      (∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, R) ∞ (fun q => (ρ q).1 γ) y) → ρ y = φ → ∀ v : P,
      ∃ u : cocycles₁ (adRep 𝕜 R φ.1),
        (∀ γ, u γ = rightLogDeriv 𝓘(𝕜, R) (fun q => (ρ q).1 γ) y v) ∧
        @id (EuclideanSpace 𝕜 (Fin d))
            (mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun q => p (ρ q)) y v) =
          @id (EuclideanSpace 𝕜 (Fin d)) (Θ φ (H1π _ u)))
    {f : M → 𝕜} (hf : ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) ∞ f)
    (γ : (FundamentalGroup S x)ᵐᵒᵖ) (hval : ∀ φ : U, f (p φ) = τ (φ.1 γ : R))
    (φ : U) (u : cocycles₁ (adRep 𝕜 R φ.1)) :
    mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) f (p φ) (classTangent Θ φ u) =
      τ (cocycleValues φ.1 u γ * (φ.1 γ : R)) := by
  obtain ⟨c, hc, hc0, hcu⟩ := exists_curveAt_velocity_eq e B hB hsym hnd hp.isOpen φ (hUW φ.2)
    (u := cocycleValues φ.1 u) (cocycleValues_mul u)
  subst hc0
  obtain ⟨u', hu', h'⟩ := exists_classTangent_eq_mfderiv Θ hΘ c 0 hc 1
  obtain rfl : u' = u := Subtype.ext (funext fun δ => (congrFun hu' δ).trans (hcu δ))
  refine (congrArg (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) f (p (c 0))) h'.symm).trans
    ((hp.mfderiv_traceFunction τ e B hB hsym hnd hUW hf γ hval c hc).trans ?_)
  exact congrArg (fun z : R => τ (z * ((c 0).1 γ : R)))
    ((velocity_eq_rightLogDeriv (c := fun t => (c t).1) γ (hc γ)).trans (congrFun hu' γ).symm)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [PathConnectedSpace S] (o : Manifold.Orientation (𝓡 2) S)
  (τ : R →ₗ[𝕜] 𝕜) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M]
  [T2Space M] {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* Rˣ)} {p : U → M}
  {g : ℕ} (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) (B : R →L[𝕜] R →L[𝕜] 𝕜)
  (hBτ : ∀ a b, B a b = τ (a * b)) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, R) Rˣ (FundamentalGroup S x)ᵐᵒᵖ)
  (hp : IsSmoothQuotient 𝓘(𝕜, R) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p)
  (Θ : ∀ φ : U, H1 (adRep 𝕜 R φ.1) ≃ₗ[𝕜] TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p φ))
  (hΘ : ∀ (φ : U) {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P] (ρ : P → U) (y : P),
    (∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, R) ∞ (fun q => (ρ q).1 γ) y) → ρ y = φ → ∀ v : P,
    ∃ u : cocycles₁ (adRep 𝕜 R φ.1),
      (∀ γ, u γ = rightLogDeriv 𝓘(𝕜, R) (fun q => (ρ q).1 γ) y v) ∧
      @id (EuclideanSpace 𝕜 (Fin d))
          (mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun q => p (ρ q)) y v) =
        @id (EuclideanSpace 𝕜 (Fin d)) (Θ φ (H1π _ u)))
  (σ : ∀ m : M, TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m [⋀^Fin 2]→L[𝕜] 𝕜)
  {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
  (hc : IsFundamentalGroupCycle o x c)
  (hσ : ∀ (φ : U) (u v : cocycles₁ (adRep 𝕜 R φ.1)),
    σ (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] =
      cupSum B φ.1 c (cocycleValues φ.1 u) (cocycleValues φ.1 v))
  {f : FreeLoopClass S → M → 𝕜}
  (hf : ∀ a, ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) ∞ (f a))
  (hval : ∀ (φ : U) γ, f (freeClassOf (loopClassOf γ)) (p φ) = τ (φ.1 γ : R))

include hτ e hBτ hnd hUW hp hΘ hc hσ hf hval in
/-- **The Hamiltonian vector of a trace function** is the class of the crossing cocycle, and its
pairing with another trace function is the value of Goldman's bracket. -/
theorem IsSmoothQuotient.exists_hamiltonianVector (b : FreeLoopClass S) (m : M) :
    ∃ X : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m,
      (∀ Y, σ m ![X, Y] = mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (f b) m Y) ∧
      ∀ a, mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (f a) m X =
        Finsupp.linearCombination ℤ (fun y => f y m)
          (classPairing o (Finsupp.single a 1) (Finsupp.single b 1)) := by
  obtain ⟨φ, rfl⟩ := hp.surjective m
  obtain ⟨γ, rfl⟩ := exists_freeClassOf_loopClassOf_eq x b
  have hAd : ∀ (k : Rˣ) (a : R), chartAd 𝓘(𝕜, R) k a = (k : R) * a * (↑k⁻¹ : R) := fun k a =>
    (adRepresentation_apply k a).symm.trans (adRepresentation_units_apply k a)
  have hB : ∀ (k : Rˣ) (a b : R),
      B (chartAd 𝓘(𝕜, R) k a) (chartAd 𝓘(𝕜, R) k b) = B a b := fun k a b => by
    rw [hBτ, hBτ, hAd, hAd, show (k : R) * a * (↑k⁻¹ : R) * ((k : R) * b * (↑k⁻¹ : R)) =
      (k : R) * (a * b * (↑k⁻¹ : R)) by simp [mul_assoc], hτ]
    simp [mul_assoc]
  have hsym : ∀ a b : R, B a b = B b a := fun a b => by rw [hBτ, hBτ, hτ]
  set ρ : Representation 𝕜 (FundamentalGroup S x)ᵐᵒᵖ R := (chartAdRep 𝓘(𝕜, R)).comp φ.1
  let Bl : LinearMap.BilinForm 𝕜 R := LinearMap.mk₂ 𝕜 (fun a b => B a b)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  obtain ⟨w, hw, hdual, hbr⟩ := exists_crossingCocycle (ρ := ρ) (B := Bl) o
    (fun δ a b => hB (φ.1 δ) a b) (E := fun δ => (φ.1 δ : R))
    (fun δ δ' => ((map_mul φ.1 _ _).trans (by rw [map_mul, map_inv]) |> congrArg Units.val).trans
      (hAd (φ.1 δ) (φ.1 δ' : R)).symm) γ
  obtain ⟨u, hu⟩ := exists_cocycleValues_eq (φ := φ.1) hw
  have hd := fun a (δ : (FundamentalGroup S x)ᵐᵒᵖ) hv =>
    hp.mfderiv_classTangent τ e B hB hsym hnd hUW Θ hΘ (hf a) δ hv φ
  refine ⟨classTangent Θ φ u, fun Y => ?_, fun a => ?_⟩
  · obtain ⟨v, rfl⟩ := classTangent_surjective Θ φ Y
    refine (hσ φ u v).trans ?_
    rw [hd _ γ (fun ψ => hval ψ γ) v, hu, hτ, ← hBτ]
    refine Eq.trans ?_ (hdual c hc _ (cocycleValues_mul v))
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, cupSum, zsmul_eq_mul]
    rfl
  · obtain ⟨γ', rfl⟩ := exists_freeClassOf_loopClassOf_eq x a
    rw [hd _ γ' (fun ψ => hval ψ γ') u, hu, ← hBτ]
    refine (hbr γ' (φ.1 γ' : R) ?_
      (Finsupp.linearCombination ℤ (fun y => f y (p φ))).toAddMonoidHom fun δ _ => ?_).symm
    · show chartAd 𝓘(𝕜, R) (φ.1 γ') _ = _
      rw [hAd, Units.mul_inv_cancel_right]
    · show Finsupp.linearCombination ℤ (fun y => f y (p φ)) (Finsupp.single _ 1) = B _ _
      rw [Finsupp.linearCombination_single, one_smul, hval, map_mul, Units.val_mul, hτ, hBτ]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [PathConnectedSpace S] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M]
  [T2Space M] in
include hf in
/-- The differential of a combination of trace functions. -/
theorem mfderiv_combination (u : FreeLoopClass S →₀ ℤ) (m : M)
    (Y : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m) :
    mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜)
        (fun m => u.sum fun a k => k • f a m) m Y =
      u.sum fun a k => k • @id 𝕜 (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (f a) m Y) := by
  let D := fun a => @id (EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜)
    (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (f a) m)
  have hsum : ∀ s : Finset (FreeLoopClass S),
      HasMFDerivAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜)
        (fun m => ∑ a ∈ s, (u a : 𝕜) • f a m) m (∑ a ∈ s, (u a : 𝕜) • D a) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [show (fun m => ∑ a ∈ (∅ : Finset (FreeLoopClass S)), (u a : 𝕜) • f a m) =
        fun _ => (0 : 𝕜) from funext fun m => Finset.sum_empty, Finset.sum_empty]
      exact hasMFDerivAt_const (0 : 𝕜) m
    | insert a s has ih =>
      rw [show (fun m => ∑ a' ∈ insert a s, (u a' : 𝕜) • f a' m) =
        fun m => (u a : 𝕜) • f a m + ∑ a' ∈ s, (u a' : 𝕜) • f a' m from
          funext fun m => Finset.sum_insert has]
      exact (((((hf a) m).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (u a : 𝕜)).add
        ih).congr_mfderiv (Finset.sum_insert (f := fun a' => (u a' : 𝕜) • D a') has).symm
  have hfun : (fun m => u.sum fun a k => k • f a m) =
      fun m => ∑ a ∈ u.support, (u a : 𝕜) • f a m := by
    funext m
    simp [Finsupp.sum, zsmul_eq_mul]
  rw [hfun, (hsum u.support).mfderiv]
  show (∑ a ∈ u.support, (u a : 𝕜) • D a) (@id (EuclideanSpace 𝕜 (Fin d)) Y) = _
  simp [Finsupp.sum, zsmul_eq_mul, D]
  rfl

include hτ e hBτ hnd hUW hp hΘ hc hσ hf hval in
/-- **Goldman's bracket is the Poisson bracket of trace functions.** -/
theorem IsSmoothQuotient.exists_poissonBracket_eq (u v : FreeLoopClass S →₀ ℤ) (m : M) :
    let F := fun (u : FreeLoopClass S →₀ ℤ) (m : M) => u.sum fun a k => k • f a m
    ∃ X : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m,
      (∀ Y, σ m ![X, Y] = mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (F v) m Y) ∧
      mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (F u) m X = F (classPairing o u v) m := by
  intro F
  choose X hX hXa using fun b =>
    hp.exists_hamiltonianVector o τ hτ e B hBτ hnd hUW Θ hΘ σ hc hσ hf hval b m
  refine ⟨v.sum fun b k => (k : 𝕜) • X b, fun Y => ?_, ?_⟩
  · rw [mfderiv_combination hf v m Y]
    let L : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m →ₗ[𝕜] 𝕜 :=
      { toFun := fun Z => σ m ![Z, Y]
        map_add' := fun Z Z' => (σ m).toAlternatingMap.toMultilinearMap.cons_add ![Y] Z Z'
        map_smul' := fun t Z => (σ m).toAlternatingMap.toMultilinearMap.cons_smul ![Y] t Z }
    show L _ = _
    simp only [map_finsuppSum, map_smul, smul_eq_mul]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [zsmul_eq_mul]
    exact congrArg ((v b : 𝕜) * ·) (hX b Y)
  · rw [mfderiv_combination hf u m]
    have hF : F (classPairing o u v) m =
        Finsupp.linearCombination ℤ (fun y => f y m) (classPairing o u v) := rfl
    rw [hF]
    conv_rhs =>
      rw [← Finsupp.sum_single u, map_finsuppSum, LinearMap.finsupp_sum_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun a _ => ?_
    conv_rhs =>
      rw [← Finsupp.sum_single v, map_finsuppSum, map_finsuppSum]
    rw [map_finsuppSum]
    show u a • (v.sum fun b k => @id 𝕜
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (f a) m ((k : 𝕜) • X b))) = _
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    refine Eq.trans (congrArg (fun z : 𝕜 => u a • z)
      ((mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) (f a) m).map_smul _ _)) ?_
    rw [← Finsupp.smul_single_one a (u a), ← Finsupp.smul_single_one b (v b)]
    simp only [map_smul, LinearMap.smul_apply]
    rw [← hXa b a]
    show u a • ((v b : 𝕜) * _) = v b • (u a • _)
    rw [zsmul_eq_mul, zsmul_eq_mul]
    exact (mul_left_comm _ _ _).trans
      (congrArg ((v b : 𝕜) * ·) (zsmul_eq_mul _ _).symm)

end Goldman
