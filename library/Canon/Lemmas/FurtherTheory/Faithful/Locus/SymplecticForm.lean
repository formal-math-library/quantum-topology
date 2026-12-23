import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent

/-!
# The symplectic form of the irreducible locus

The pairing of Atiyah and Bott of the velocities of curves of representations descends to the
tangent spaces of the irreducible locus.  Along a smooth local family of representations it is the
two-form of the relator, so it is smooth and closed.

## Main results

* `FurtherTheory.Faithful.atiyahBottPairing_eq_of_tangentMap_eq`: the pairing depends only on the
  tangent vectors.
* `FurtherTheory.Faithful.IsModuliAtlas.exists_symplecticForm`: the symplectic form.
* `FurtherTheory.Faithful.IsModuliAtlas.exists_atiyahBottForm`: the same as a bilinear form.
-/

open FlatConnection QuantumRep.SUn Filter Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

section Trace

variable (n) in
/-- The real part of the trace as a continuous linear map. -/
def traceRe : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (Complex.reLm.comp ((Matrix.traceLinearMap (Fin n) ℂ ℂ).restrictScalars ℝ))

/-- The real part of the trace is a trace. -/
theorem traceRe_mul_comm (a b : Matrix (Fin n) (Fin n) ℂ) :
    traceRe n (a * b) = traceRe n (b * a) :=
  congrArg Complex.re (trace_mul_comm a b)

end Trace

section TwoForm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A skew bilinear form on a finite-dimensional space is a two-form. -/
theorem exists_twoForm (b : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (hb : ∀ v w, b v w = -b w v) :
    ∃ Ω : P [⋀^Fin 2]→L[ℝ] ℝ, ∀ v w, Ω ![v, w] = b v w := by
  have hc : Continuous fun v : Fin 2 → P => b (v 0) (v 1) :=
    ((LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ b).toContinuousLinearMap.continuous.comp
      (continuous_apply 0)).clm_apply (continuous_apply 1)
  refine ⟨{ toFun := fun v => b (v 0) (v 1)
            map_update_add' := fun v i x y => ?_
            map_update_smul' := fun v i c x => ?_
            cont := hc
            map_eq_zero_of_eq' := fun v i j h hij => ?_ }, fun v w => rfl⟩
  · fin_cases i <;> simp [Function.update]
  · fin_cases i <;> simp [Function.update]
  · have h1 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm
    have h2 := hb (v 1) (v 1)
    rw [h1]
    linarith

/-- A field of two-forms with smooth values on all pairs of vectors is smooth. -/
theorem contDiffAt_twoForm {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Ω : Q → P [⋀^Fin 2]→L[ℝ] ℝ} {q : Q} (h : ∀ v w, ContDiffAt ℝ ∞ (fun z => Ω z ![v, w]) q) :
    ContDiffAt ℝ ∞ Ω q := by
  have b := Module.finBasis ℝ P
  let Φ : (P [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (Fin 2 → Fin (Module.finrank ℝ P)) → ℝ :=
    { toFun := fun α i => α (b ∘ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun α hα =>
    ContinuousAlternatingMap.toAlternatingMap_injective
      (b.ext_alternating fun i _ => congrFun hα i))
  rw [show Ω = fun z => Ψ.toContinuousLinearMap (Φ (Ω z)) from
    funext fun z => (LinearMap.congr_fun hΨ (Ω z)).symm]
  refine Ψ.toContinuousLinearMap.contDiff.contDiffAt.comp q (contDiffAt_pi.2 fun i =>
    (h (b (i 0)) (b (i 1))).congr_of_eventuallyEq (.of_forall fun z => congrArg (Ω z) ?_))
  exact funext fun j => by fin_cases j <;> rfl

/-- The value of an alternating two-form as a bilinear form. -/
theorem exists_bilinear (A : P [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ B : P →L[ℝ] P →L[ℝ] ℝ, ∀ v w, B v w = A ![v, w] :=
  ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun v w => A ![v, w])
      (fun v v' w => A.toAlternatingMap.map_vecCons_add ![w] v v')
      (fun c v w => A.toAlternatingMap.map_vecCons_smul ![w] c v)
      (fun v w w' => (A.toAlternatingMap.curryLeft v).map_vecCons_add ![] w w')
      (fun c v w => (A.toAlternatingMap.curryLeft v).map_vecCons_smul ![] c w)), fun _ _ => rfl⟩

end TwoForm

/-- The exterior derivative of a two-form is the cyclic sum of its derivatives. -/
theorem extDeriv_twoForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E} (hη : DifferentiableAt ℝ η x) (z : Fin 3 → E) :
    extDeriv η x z = fderiv ℝ (fun y => η y ![z 1, z 2]) x (z 0) +
      fderiv ℝ (fun y => η y ![z 2, z 0]) x (z 1) +
      fderiv ℝ (fun y => η y ![z 0, z 1]) x (z 2) := by
  have h : ∀ y, η y ![z 0, z 2] = -η y ![z 2, z 0] := fun y => by
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      ((η y).toAlternatingMap.map_swap ![z 2, z 0] (show (0 : Fin 2) ≠ 1 by decide))
    fin_cases i <;> simp
  have e0 : (0 : Fin 3).removeNth z = ![z 1, z 2] := funext fun i => by fin_cases i <;> rfl
  have e1 : (1 : Fin 3).removeNth z = ![z 0, z 2] := funext fun i => by fin_cases i <;> rfl
  have e2 : (2 : Fin 3).removeNth z = ![z 0, z 1] := funext fun i => by fin_cases i <;> rfl
  rw [extDeriv_apply hη, Fin.sum_univ_three, e0, e1, e2]
  simp [h]

/-- The two-form of a word is smooth along a smooth family. -/
theorem contDiffAt_wordForm {S 𝔸 P : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {τ : 𝔸 →L[ℝ] ℝ} {ρ : P → FreeGroup S →* 𝔸} {p : P}
    (hρ : ∀ x, ContDiffAt ℝ ∞ (fun q => ρ q x) p) (L : List (S × Bool)) (v w : P) :
    ContDiffAt ℝ ∞ (fun q => wordForm τ ρ L q v w) p := by
  have hv : ∀ v x, ContDiffAt ℝ ∞ (fun q => variation ρ q v x) p := fun v x =>
    (((hρ x).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).mul (hρ _)
  exact ContDiffAt.sum fun l _ => (τ.contDiff.contDiffAt.comp p ((hv _ _).mul (hv _ _))).sub
    (τ.contDiff.contDiffAt.comp p ((hv _ _).mul (hv _ _)))

/-- A coboundary pairs to zero with every cocycle. -/
theorem IsCoboundary.atiyahBottPairing_eq_zero {ρ : IrreducibleRep g n d}
    {c : ρ.tangentCocycles} (h : IsCoboundary c) (c' : ρ.tangentCocycles) :
    atiyahBottPairing c c' = 0 := by
  obtain ⟨X, hX, hX0, hc⟩ := h
  rw [show c = coboundary ρ ⟨X, hX, hX0⟩ from Subtype.ext (funext hc)]
  exact atiyahBottPairing_coboundary _ c'

/-- The pairing of the variations of a smooth family is the two-form of the relator. -/
theorem atiyahBottPairing_variation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → IrreducibleRep g n d} {p : P} (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, P) F q)
    (v w : P) :
    atiyahBottPairing (⟨_, variation_mem_tangentCocycles hF v⟩ : (F p).tangentCocycles)
      ⟨_, variation_mem_tangentCocycles hF w⟩ = 1 / (16 * π ^ 2) *
        wordForm (traceRe n) (fun q => holonomyHom (F q)) (surfaceWord g) p v w := by
  rw [atiyahBottPairing, Complex.re_sum]
  exact congrArg _ (Finset.sum_congr rfl fun l _ =>
    (congrArg Complex.re (trace_sub _ _)).trans (Complex.sub_re _ _))

section Descent

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- Conjugate cocycles have the same tangent vector. -/
theorem IsTangentMap.apply_conjugateCocycle {ρ : IrreducibleRep g n d}
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    {k : specialUnitaryGroup (Fin n) ℂ}
    {L' : (conjugate k ρ).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL' : IsTangentMap (conjugate k ρ) L') (c : ρ.tangentCocycles) :
    L' (conjugateCocycle k c) = L c := by
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  have h := congrArg (fun F : ℝ → irreducibleModuli g n d =>
    (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n))))
    (funext fun t => toModuli_conjugate k (γ t))
  have hk : conjugateCocycle k (hγ.velocityCocycle rfl) =
      (isSmoothRepCurve_conjugate hγ k).velocityCocycle rfl :=
    Subtype.ext (funext fun w => (velocity_conjugate hγ k w).symm)
  rw [show c = hγ.velocityCocycle rfl from Subtype.ext hv.symm, hk]
  exact (hL'.mfderiv_eq _ (isSmoothRepCurve_conjugate hγ k) rfl).symm.trans
    (h.trans (hL.mfderiv_eq γ hγ rfl))

/-- The pairing of two cocycles depends only on their tangent vectors. -/
theorem atiyahBottPairing_eq_of_tangentMap_eq {ρ ρ' : IrreducibleRep g n d}
    (hρ : ρ.toModuli = ρ'.toModuli)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    {L' : ρ'.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL' : IsTangentMap ρ' L') {c₁ c₂ : ρ.tangentCocycles} {c₁' c₂' : ρ'.tangentCocycles}
    (h₁ : L c₁ = L' c₁') (h₂ : L c₂ = L' c₂') :
    atiyahBottPairing c₁ c₂ = atiyahBottPairing c₁' c₂' := by
  obtain ⟨k, rfl⟩ := toModuli_eq_iff.1 hρ
  have hc := hL.apply_conjugateCocycle hL'
  have hz : ∀ c c', L c = L' c' → ∀ x, atiyahBottPairing (conjugateCocycle k c) x =
      atiyahBottPairing c' x := fun c c' h x => by
    have h0 := ((hL'.eq_zero_iff (conjugateCocycle k c - c')).1 (by
      rw [map_sub, hc, h, sub_self])).atiyahBottPairing_eq_zero x
    have h1 : pairingForm (conjugate k ρ) (conjugateCocycle k c - c') x = 0 := h0
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [← atiyahBottPairing_conjugate k, hz c₁ c₁' h₁, atiyahBottPairing_swap, hz c₂ c₂' h₂,
    ← atiyahBottPairing_swap]

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- The alternating form at a point of the irreducible locus: a multiple of the pairing. -/
theorem IsModuliAtlas.exists_pointForm (hA : IsModuliAtlas g n d) (hg : 0 < g) (K : ℝ)
    (m : irreducibleModuli g n d) :
    ∃ Ω : EuclideanSpace ℝ (Fin (moduliDim g n)) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ (ρ : IrreducibleRep g n d) (L), IsTangentMap ρ L → ρ.toModuli = m →
        ∀ c c', Ω ![L c, L c'] = K * atiyahBottPairing c c' := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective L
    (LinearMap.range_eq_top.2 hL.surjective)
  obtain ⟨Ω, hΩ⟩ := exists_twoForm ((K • pairingForm ρ).compl₁₂ R R) fun v w => by
    show K * atiyahBottPairing (R v) (R w) = -(K * atiyahBottPairing (R w) (R v))
    rw [atiyahBottPairing_swap]
    ring
  refine ⟨Ω, fun ρ' L' hL' hρ' c c' => (hΩ _ _).trans ?_⟩
  show K * atiyahBottPairing (R (L' c)) (R (L' c')) = _
  rw [atiyahBottPairing_eq_of_tangentMap_eq hρ'.symm hL hL'
    (LinearMap.congr_fun hR (L' c)) (LinearMap.congr_fun hR (L' c'))]

/-- Over every chart of a moduli atlas there is a smooth family of representations near the
centre. -/
theorem IsModuliAtlas.exists_chartFamily (hA : IsModuliAtlas g n d) (hg : 0 < g)
    (m : irreducibleModuli g n d) :
    ∃ s : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrreducibleRep g n d,
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 (moduliDim g n)) m m),
        IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) s y ∧
          (s y).toModuli = (extChartAt (𝓡 (moduliDim g n)) m).symm y := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨U, σ, hU, hρ, -, hσ⟩ := hA.exists_section hg ρ
  have hc := (continuousAt_extChartAt_symm (I := 𝓡 (moduliDim g n)) ρ.toModuli).eventually
    (p := (· ∈ U)) (by
      rw [extChartAt_to_inv]
      exact hU.mem_nhds hρ)
  refine ⟨fun y => σ ((extChartAt (𝓡 (moduliDim g n)) ρ.toModuli).symm y), ?_⟩
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 (moduliDim g n)) ρ.toModuli, hc] with y hy hs
  exact ⟨(hσ _ hs).2.comp ((contMDiffOn_extChartAt_symm _).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 (moduliDim g n)) _).mem_nhds hy)), (hσ _ hs).1⟩

/-- **The symplectic form of the irreducible locus**: for every moduli atlas there is a symplectic
form whose value on the tangent vectors of two cocycles, such as the velocities of two curves of
representations, is the given multiple of the pairing of Atiyah and Bott. -/
theorem IsModuliAtlas.exists_symplecticForm (hA : IsModuliAtlas g n d) (hg : 0 < g) {K : ℝ}
    (hK : K ≠ 0) :
    ∃ Ω : SymplecticForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d),
      (∀ (ρ : IrreducibleRep g n d) (L), IsTangentMap ρ L → ∀ c c',
        Ω.toFun ρ.toModuli ![L c, L c'] = K * atiyahBottPairing c c') ∧
      ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
        (h : γ 0 = γ' 0), Ω.toFun (γ 0).toModuli
          ![mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ),
            (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
              EuclideanSpace ℝ (Fin (moduliDim g n)))] =
          K * atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) := by
  choose Ω hΩ using hA.exists_pointForm hg K
  choose s hs using hA.exists_chartFamily hg
  let E := EuclideanSpace ℝ (Fin (moduliDim g n))
  -- in a chart the form is the two-form of the relator
  have hloc : ∀ m : irreducibleModuli g n d,
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 (moduliDim g n)) m m), IsSmoothFamilyAt 𝓘(ℝ, E) (s m) y ∧
        ∀ v w, Manifold.localTwoForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d) Ω m y ![v, w] =
          K * (1 / (16 * π ^ 2) *
            wordForm (traceRe n) (fun q => holonomyHom (s m q)) (surfaceWord g) y v w) := by
    intro m
    refine (hs m).eventually_nhds.mono fun y hy => ⟨hy.self_of_nhds.1, fun v w => ?_⟩
    have hF : ∀ᶠ q in 𝓝 y, IsSmoothFamilyAt 𝓘(ℝ, E) (s m) q := hy.mono fun q hq => hq.1
    have he : (fun q => (s m q).toModuli) =ᶠ[𝓝 y] (extChartAt (𝓡 (moduliDim g n)) m).symm :=
      hy.mono fun q hq => hq.2
    obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg (s m y)
    have hd := hL.mfderiv_family hF
      ((hA.contMDiffAt_toModuli hg hF.self_of_nhds).mdifferentiableAt (by simp))
    rw [he.mfderiv_eq] at hd
    rw [← atiyahBottPairing_variation hF, ← hΩ _ (s m y) L hL hy.self_of_nhds.2, ← hd, ← hd]
    simp only [Manifold.localTwoForm, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    refine congrArg (Ω _) (funext fun i => ?_)
    fin_cases i <;> rfl
  have hsmooth : ∀ m : irreducibleModuli g n d, ContDiffAt ℝ ∞
      (Manifold.localTwoForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d) Ω m)
      (extChartAt (𝓡 (moduliDim g n)) m m) := fun m =>
    contDiffAt_twoForm fun v w => by
      refine ContDiffAt.congr_of_eventuallyEq ?_ ((hloc m).mono fun y hy => hy.2 v w)
      exact contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_wordForm
        (fun x => (hloc m).self_of_nhds.1.contDiffAt_holonomyHom x) _ v w))
  refine ⟨⟨Ω, fun m => (hsmooth m).contDiffWithinAt, fun m => ?_, fun m v hv => ?_⟩,
    fun ρ L hL c c' => hΩ _ ρ L hL rfl c c', fun γ γ' hγ hγ' h => ?_⟩
  · rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
    refine ContinuousAlternatingMap.ext fun z => ?_
    rw [extDeriv_twoForm_apply ((hsmooth m).differentiableAt (by simp))]
    set y₀ := extChartAt (𝓡 (moduliDim g n)) m m
    have hρ : ∀ x, ContDiffAt ℝ 2 (fun q => holonomyHom (s m q) x) y₀ := fun x =>
      ((hloc m).self_of_nhds.1.contDiffAt_holonomyHom x).of_le (WithTop.coe_le_coe.2 le_top)
    have hf : ∀ v w u, fderiv ℝ (fun y =>
        Manifold.localTwoForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d) Ω m y ![v, w]) y₀ u =
        K * (1 / (16 * π ^ 2) * fderiv ℝ (fun y =>
          wordForm (traceRe n) (fun q => holonomyHom (s m q)) (surfaceWord g) y v w) y₀ u) :=
      fun v w u => by
        have hd := differentiableAt_wordForm (τ := traceRe n) hρ (surfaceWord g) v w
        rw [EventuallyEq.fderiv_eq ((hloc m).mono fun y hy => hy.2 v w),
          fderiv_const_mul (hd.const_mul _), fderiv_const_mul hd]
        rfl
    have hc := cyclic_fderiv_wordForm_surfaceWord (τ := traceRe n) traceRe_mul_comm hρ
      (z 0) (z 1) (z 2)
    have hR : ∀ v, variation (fun q => holonomyHom (s m q)) y₀ v
        (FreeGroup.mk (surfaceWord g)) = 0 := fun v => by
      have h : (fun q => holonomyHom (s m q) (FreeGroup.mk (surfaceWord g))) =
          fun _ => (specialUnitaryCentre n d).1.1 := funext fun q => (s m q).holonomy_relator
      rw [variation, h]
      simp
    simp only [variationCubic, hR, cubicForm, mul_zero, sub_self, neg_zero] at hc
    rw [hf, hf, hf, ← mul_add, ← mul_add, ← mul_add, ← mul_add, hc, mul_zero, mul_zero]
    rfl
  · obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
    obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
    obtain ⟨c, rfl⟩ := hL.surjective v
    obtain ⟨X, rfl⟩ := exists_coboundary_of_atiyahBottPairing_eq_zero (c := c) fun c' =>
      (mul_eq_zero.1 ((hΩ _ ρ L hL rfl c c').symm.trans (hv (L c')))).resolve_left hK
    exact (hL.eq_zero_iff _).2 ⟨X.1, X.2.1, X.2.2, fun w => rfl⟩
  · obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg (γ 0)
    rw [← hΩ _ _ L hL rfl, ← hL.mfderiv_eq γ hγ rfl, ← hL.mfderiv_eq γ' hγ' h.symm]
    rfl

/-- **The symplectic form of Atiyah and Bott** exists for every moduli atlas: its value on the
velocities of two curves of representations is the pairing of Atiyah and Bott. -/
theorem IsModuliAtlas.exists_atiyahBottForm (hA : IsModuliAtlas g n d) (hg : 0 < g) :
    ∃ B : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
        TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ,
      (∃ σ : SymplecticForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d),
        ∀ m v w, σ.toFun m ![v, w] = B m v w) ∧
      ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
        (h : γ 0 = γ' 0), B (γ 0).toModuli
          (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
            EuclideanSpace ℝ (Fin (moduliDim g n))) =
          atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) := by
  obtain ⟨Ω, -, hΩ⟩ := hA.exists_symplecticForm hg one_ne_zero
  choose B hB using fun m => exists_bilinear (P := EuclideanSpace ℝ (Fin (moduliDim g n)))
    (Ω.toFun m)
  exact ⟨B, ⟨Ω, fun m v w => (hB m v w).symm⟩, fun γ γ' hγ hγ' h =>
    (hB _ _ _).trans ((hΩ γ γ' hγ hγ' h).trans (one_mul _))⟩

end Descent

end FurtherTheory.Faithful
