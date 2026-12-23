/-
The fibres of maps to the circle of the product of a surface and a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.CoveringType
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootCovering
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.CoveringPairing
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.PairingPower
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.Surface.EulerType
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fibres in the product of a surface and a circle

Let `p` and `z` be the projections of the product of a closed surface and a circle, and `g` a map of
the surface to the circle.  The map with the values `g (p x) * z x ^ k` is a fibration, and its
fibre is a covering of the surface with `k` sheets.  It is connected if `g` winds once along a
closed curve.  Then its complexity is `k` times that of the surface.  The product of any two labels
on the fibre is known.

## Main results

* `FurtherProofs.PropertyP.RootSpace.connectedSpace_of_hasDegree`
* `FurtherProofs.PropertyP.IsCircleProduct.mfderiv_ne_zero`
* `FurtherProofs.PropertyP.IsCircleProduct.isConnected`
* `FurtherProofs.PropertyP.IsCircleProduct.complexity_eq`
* `FurtherProofs.PropertyP.IsCircleProduct.exists_circlePairing_eq`
-/

open scoped Manifold ContDiff
open Set Manifold Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The covering by the roots of a map to the circle is connected** if the map winds once along a
closed curve. -/
theorem RootSpace.connectedSpace_of_hasDegree {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    {F : C(W, ℂ)} {k : ℕ} [NeZero k] (hF : ∀ w, F w ≠ 0) {c : ℝ → W} (hc : IsClosedCurve univ c)
    (h : HasDegree F c 1) : ConnectedSpace (RootSpace k F) := by
  obtain ⟨θ, hθ, hθ1, hcθ⟩ := h
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hcov := isQuotientCoveringMap_proj (k := k) hF
  have hω := isPrimitiveRoot_exp k (NeZero.ne k)
  have hc1 : c 1 = c 0 := by simpa using hc.periodic 0
  have hstep {U : Set (RootSpace k F)} (hU : IsClopen U) {p p' : RootSpace k F} (hp : p.proj = c 0)
      (hp' : p'.proj = c 0) (hpp : p'.root = exp (2 * Real.pi * I / k) * p.root) (h : p ∈ U) :
      p' ∈ U := by
    let r (t : ℝ) : ℂ := p.root * exp (2 * Real.pi * (θ t - θ 0) * I / k)
    have h1 (t : ℝ) : F (c t) = r t ^ k := by
      rw [mul_pow, p.root_pow, hp, hcθ, hcθ, ← exp_nat_mul, ← exp_add]
      congr 1
      field_simp
      ring
    let a (t : ℝ) : RootSpace k F := .mk (c t) (r t) (mul_ne_zero p.root_ne_zero (exp_ne_zero _))
      (h1 t)
    have ha : Continuous a := continuous_iff.2 ⟨hc.continuous, by
      show Continuous r
      fun_prop⟩
    have h2 := (isPreconnected_range ha).subset_isClopen hU ⟨a 0, ⟨0, rfl⟩, by
      rwa [show a 0 = p from ext hp.symm (by simp [a, r])]⟩
    rw [show p' = a 1 from ext (hp'.trans hc1.symm) ?_]
    · exact h2 ⟨1, rfl⟩
    · have h3 := hθ1 0
      rw [zero_add] at h3
      simp [a, r, hpp, h3, mul_comm]
  have hfibre {U : Set (RootSpace k F)} (hU : IsClopen U) {p p' : RootSpace k F}
      (hp : p.proj = c 0) (hp' : p'.proj = c 0) (h : p ∈ U) : p' ∈ U := by
    have h1 : (p'.root / p.root) ^ k = 1 := by
      rw [div_pow, root_pow, root_pow, hp, hp', div_self (hF _)]
    obtain ⟨m, -, hm⟩ := hω.eq_pow_of_pow_eq_one h1
    rw [eq_comm, div_eq_iff p.root_ne_zero] at hm
    clear h1
    induction m generalizing p' with
    | zero => rwa [show p' = p from ext (hp'.trans hp.symm) (by rw [hm, pow_zero, one_mul])]
    | succ m ih =>
      let q : RootSpace k F := .mk (c 0) (exp (2 * Real.pi * I / k) ^ m * p.root)
        (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) p.root_ne_zero) (by
          rw [mul_pow, p.root_pow, hp, ← pow_mul, mul_comm m, pow_mul, hω.pow_eq_one, one_pow,
            one_mul])
      exact hstep hU (p := q) rfl hp' (hm.trans (by rw [pow_succ', mul_assoc]; rfl))
        (ih rfl rfl)
  obtain ⟨p₀, hp₀⟩ := hcov.surjective (c 0)
  have huniv {U : Set (RootSpace k F)} (hU : IsClopen U) (h : p₀ ∈ U) : U = univ := by
    let B : Set W := {w | ∀ p : RootSpace k F, p.proj = w → p ∈ U}
    have h1 : proj ⁻¹' B = ⋂ ζ : rootsOfUnity k ℂ, (ζ • ·) ⁻¹' U := by
      ext p
      rw [mem_iInter]
      refine ⟨fun h ζ => h _ (proj_smul ζ p), fun h p' hp' => ?_⟩
      obtain ⟨ζ, rfl⟩ := exists_smul_eq hp'
      exact h ζ
    have h2 : IsClopen (proj ⁻¹' B : Set (RootSpace k F)) := h1 ▸ isClopen_iInter_of_finite fun ζ =>
      hU.preimage (continuous_smul ζ)
    have h3 : IsClopen B := ⟨hcov.toIsQuotientMap.isClosed_preimage.1 h2.1,
      hcov.toIsQuotientMap.isOpen_preimage.1 h2.2⟩
    have h4 := h3.eq_univ ⟨c 0, fun p hp => hfibre hU hp₀ hp h⟩
    exact eq_univ_of_forall fun p => (h4.symm ▸ mem_univ p.proj : p.proj ∈ B) p rfl
  have : PreconnectedSpace (RootSpace k F) := preconnectedSpace_iff_clopen.2 fun U hU => by
    by_cases h : p₀ ∈ U
    · exact .inr (huniv hU h)
    · exact .inl (compl_univ_iff.1 (huniv hU.compl h))
  exact ⟨⟨p₀⟩⟩

namespace IsCircleProduct

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}
  (hJ : IsCircleProduct J) {p : N → S} {z : N → ℂ} (hp : ∀ q, p (J q) = q.1)
  (hz : ∀ q, z (J q) = exp (q.2 * I)) {g : S → ℂ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
  (hg1 : ∀ s, ‖g s‖ = 1) {k : ℕ}

include hJ

include hp in
/-- The projection is smooth. -/
theorem contMDiff_proj : ContMDiff (𝓡 3) (𝓡 2) ∞ p :=
  (hJ.isLocalDiffeomorph.contMDiff_comp_iff hJ.surjective).1 (contMDiff_fst.congr hp)

include hz in
/-- The map to the circle. -/
theorem isCircleMap : IsCircleMap z where
  contMDiff := by
    refine (hJ.isLocalDiffeomorph.contMDiff_comp_iff hJ.surjective).1 (ContMDiff.congr ?_ hz)
    exact ((ofRealCLM.contDiff.mul contDiff_const).cexp : ContDiff ℝ ∞ fun t : ℝ => exp (t * I))
      |>.comp_contMDiff contMDiff_snd
  norm_eq_one x := by
    obtain ⟨q, rfl⟩ := hJ.surjective x
    rw [hz, norm_exp_ofReal_mul_I]

include hp hz

/-- Points of the product with the same coordinates are equal. -/
theorem ext {x y : N} (h : p x = p y) (h' : z x = z y) : x = y := by
  obtain ⟨q, rfl⟩ := hJ.surjective x
  obtain ⟨q', rfl⟩ := hJ.surjective y
  rw [hp, hp] at h
  rw [hz, hz, exp_eq_exp_iff_exists_int] at h'
  obtain ⟨n, hn⟩ := h'
  refine hJ.eq_iff.2 ⟨h, -n, ?_⟩
  have h1 := congrArg im hn
  simp at h1
  push_cast
  linarith

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] hJ in
/-- There is a point of the product with given coordinates. -/
theorem exists_eq (s : S) {w : ℂ} (hw : ‖w‖ = 1) : ∃ x, p x = s ∧ z x = w := by
  refine ⟨J (s, w.arg), hp _, (hz _).trans ?_⟩
  simpa [hw] using norm_mul_exp_arg_mul_I w

include hg hg1

/-- A power of the angle times a map of the surface. -/
theorem isCircleMap_mul : IsCircleMap fun x => g (p x) * z x ^ k :=
  .mul ⟨hg.comp (hJ.contMDiff_proj hp), fun _ => hg1 _⟩ ((hJ.isCircleMap hz).pow k)

/-- The derivative of the map along the circles. -/
theorem mfderiv_apply (q : S × ℝ) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => g (p x) * z x ^ k) (J q)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) : ℂ) =
        (k : ℂ) * I * (g (p (J q)) * z (J q) ^ k) := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => g (p x) * z x ^ k) (J q)
  let B : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => g q.1 * exp (k * (t * I))) q.2
      (D ∘L B ∘L ContinuousLinearMap.prod 0 (.id ℝ ℝ)) := by
    have h1 := (hJ.isLocalDiffeomorph.contMDiff.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
    have h2 := ((hJ.isCircleMap_mul hp hz hg hg1 (k := k)).contMDiff.mdifferentiableAt
      (x := J q) (by simp)).hasMFDerivAt
    refine HasMFDerivAt.congr_of_eventuallyEq (h2.comp q.2 (h1.comp q.2
      ((hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2)))) (.of_forall fun t => ?_)
    simp only [Function.comp_apply, hp, hz, exp_nat_mul, id]
  have h2 : HasDerivAt (fun t : ℝ => g q.1 * exp (k * (t * I)))
      (g q.1 * (exp (k * (q.2 * I)) * (k * (1 * I)))) q.2 :=
    (((hasDerivAt_id q.2).ofReal_comp.mul_const I).const_mul (k : ℂ)).cexp.const_mul _
  have h3 : HasFDerivAt (fun t : ℝ => g q.1 * exp (k * (t * I)))
      (D ∘L B ∘L ContinuousLinearMap.prod 0 (.id ℝ ℝ)) q.2 := h1.hasFDerivAt
  refine (h2.unique h3.hasDerivAt).symm.trans ?_
  rw [hp, hz, exp_nat_mul]
  ring

/-- The map turns along the circles. -/
theorem mfderiv_apply_ne_zero (hk : 0 < k) (q : S × ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => g (p x) * z x ^ k) (J q)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) ≠ 0 :=
  fun h0 => mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') I_ne_zero) (norm_ne_zero_iff.1
    (((hJ.isCircleMap_mul hp hz hg hg1).norm_eq_one (J q)).symm ▸ one_ne_zero))
      ((hJ.mfderiv_apply hp hz hg hg1 q).symm.trans h0)

/-- **The map is a fibration.** -/
theorem mfderiv_ne_zero (hk : 0 < k) (x : N) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => g (p x) * z x ^ k) x ≠ 0 := fun h0 => by
  obtain ⟨q, rfl⟩ := hJ.surjective x
  exact hJ.mfderiv_apply_ne_zero hp hz hg hg1 hk q (by rw [h0]; rfl)

/-- The map and the projection have independent differentials. -/
theorem eq_zero_of_mfderiv (hk : 0 < k) {x : N} {v : TangentSpace (𝓡 3) x}
    (h : mfderiv (𝓡 3) (𝓡 2) p x v = 0)
    (h' : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => g (p x) * z x ^ k) x v = 0) : v = 0 := by
  obtain ⟨q, rfl⟩ := hJ.surjective x
  let B : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ w, B w = v :=
    ((hJ.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).surjective v
  have h1 := ((hJ.contMDiff_proj hp).mdifferentiableAt (x := J q) (by simp)).hasMFDerivAt.comp q
    (hJ.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    L (a, b)) (hasMFDerivAt_unique (h1.congr_of_eventuallyEq (.of_forall fun q => (hp q).symm))
      (hasMFDerivAt_fst q))
  obtain rfl : a = 0 := h2.symm.trans h
  have h3 : B ((0 : EuclideanSpace ℝ (Fin 2)), b) = b • B (0, 1) := by
    rw [← map_smul]
    simp
  rw [h3] at h' ⊢
  obtain rfl : b = 0 := ((smul_eq_zero.1 ((map_smul _ b _).symm.trans h')).resolve_right
    (hJ.mfderiv_apply_ne_zero hp hz hg hg1 hk q))
  exact zero_smul _ _

section Fibre

variable [T2Space S] [CompactSpace N] [NeZero k]

/-- **The fibre is the surface of roots.** -/
theorem nonempty_homeomorph_rootSpace :
    Nonempty ({x | g (p x) * z x ^ k = 1} ≃ₜ RootSpace k ⟨g, hg.continuous⟩) := by
  have hz1 := (hJ.isCircleMap hz).norm_eq_one
  have h1 (x : {x | g (p x) * z x ^ k = 1}) : g (p x) = starRingEnd ℂ (z x) ^ k := by
    rw [← map_pow, ← inv_eq_conj (by rw [norm_pow, hz1, one_pow]), eq_inv_of_mul_eq_one_left x.2]
  let φ (x : {x | g (p x) * z x ^ k = 1}) : RootSpace k ⟨g, hg.continuous⟩ :=
    .mk (p x) (starRingEnd ℂ (z x)) ((map_ne_zero _).2 (norm_ne_zero_iff.1 (hz1 x ▸ one_ne_zero)))
      (h1 x)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => Subtype.ext (hJ.ext hp hz (congrArg RootSpace.proj h)
      (star_injective (congrArg RootSpace.root h))), fun r => ?_⟩
    have h2 : ‖r.root‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne k), ← norm_pow, r.root_pow]
      exact hg1 _
    obtain ⟨x, hx, hx'⟩ := exists_eq hp hz r.proj (w := starRingEnd ℂ r.root) (by rwa [norm_conj])
    refine ⟨⟨x, ?_⟩, RootSpace.ext hx ((congrArg (starRingEnd ℂ) hx').trans (conj_conj _))⟩
    rw [mem_ofPred_eq, hx, hx', ← map_pow, r.root_pow]
    exact (mul_conj _).trans (by simp [normSq_eq_norm_sq, hg1])
  have : CompactSpace {x | g (p x) * z x ^ k = 1} := isCompact_iff_compactSpace.1
    (isClosed_eq (hJ.isCircleMap_mul hp hz hg hg1).contMDiff.continuous continuous_const).isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)
    (RootSpace.continuous_iff.2 ⟨(hJ.contMDiff_proj hp).continuous.comp continuous_subtype_val,
      continuous_conj.comp
        ((hJ.isCircleMap hz).contMDiff.continuous.comp continuous_subtype_val)⟩)⟩

/-- **The fibre is connected** if the map of the surface winds once along a closed curve. -/
theorem isConnected [ConnectedSpace S] {c : ℝ → S} (hc : IsClosedCurve univ c)
    (h : HasDegree g c 1) : IsConnected {x | g (p x) * z x ^ k = 1} := by
  have := RootSpace.connectedSpace_of_hasDegree (k := k) (F := ⟨g, hg.continuous⟩)
    (fun s => norm_ne_zero_iff.1 (hg1 s ▸ one_ne_zero)) hc h
  obtain ⟨Ψ⟩ := hJ.nonempty_homeomorph_rootSpace hp hz hg hg1 (k := k)
  exact isConnected_iff_connectedSpace.2 (Ψ.symm.surjective.connectedSpace Ψ.symm.continuous)

/-- **The complexity of the fibre.** -/
theorem complexity_eq [ConnectedSpace S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {c : ℝ → S} (hc : IsClosedCurve univ c)
    (h : HasDegree g c 1) : complexity (fun x => g (p x) * z x ^ k) =
      k * -AlgebraicTopology.eulerCharacteristic S := by
  have h0 (s : S) : g s ≠ 0 := norm_ne_zero_iff.1 (hg1 s ▸ one_ne_zero)
  have := RootSpace.connectedSpace_of_hasDegree (k := k) (F := ⟨g, hg.continuous⟩) h0 hc h
  obtain ⟨Ψ⟩ := hJ.nonempty_homeomorph_rootSpace hp hz hg hg1 (k := k)
  obtain ⟨n, hS⟩ := exists_isOfType o
  obtain ⟨j, hj, hE⟩ := exists_isOfType_of_isQuotientCoveringMap hS
    (RootSpace.isQuotientCoveringMap_proj (k := k) (F := ⟨g, hg.continuous⟩) h0)
  rw [complexity, AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph Ψ,
    hE.eulerCharacteristic_eq_of_punctured, hS.eulerCharacteristic_eq_of_punctured]
  rw [Complex.card_rootsOfUnity] at hj
  have h1 : (j : ℤ) + k = k * n + 1 := by exact_mod_cast hj
  push_cast
  linear_combination 2 * h1

end Fibre

section Collar

variable {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R]
  {J' : R × ℝ → N} {ρ : ℝ} (hJ' : IsCollar (fun x => g (p x) * z x ^ k) J' ρ)

include hJ'

/-- The projection of the fibre to the surface is a local diffeomorphism. -/
theorem isLocalDiffeomorph_fibre [IsManifold (𝓡 2) ∞ R] [IsManifold (𝓡 2) ∞ S] (hk : 0 < k) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun r => p (J' (r, 0)) := fun r => by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ'.pos, hJ'.pos⟩
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun r => J' (r, 0) :=
    hJ'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hq : ContMDiff (𝓡 2) (𝓡 2) ∞ fun r => p (J' (r, 0)) := (hJ.contMDiff_proj hp).comp hj
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (fun r => p (J' (r, 0))) r
  have hD : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have h1 := (hj.mdifferentiableAt (x := r) (by simp)).hasMFDerivAt
    have h2 := ((hJ.contMDiff_proj hp).mdifferentiableAt (x := J' (r, 0)) (by simp)).hasMFDerivAt
    have h3 := ((hJ.isCircleMap_mul hp hz hg hg1 (k := k)).contMDiff.mdifferentiableAt
      (x := J' (r, 0)) (by simp)).hasMFDerivAt
    have h4 := (h3.comp r h1).congr_of_eventuallyEq (f₁ := fun _ => (1 : ℂ))
      (.of_forall fun r => by simpa using (hJ'.apply_eq r 0 h0).symm)
    have h5 := hJ.eq_zero_of_mfderiv hp hz hg hg1 hk (x := J' (r, 0))
      (v := mfderiv (𝓡 2) (𝓡 3) (fun r => J' (r, 0)) r v)
      ((congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
        (h2.comp r h1).mfderiv).symm.trans hv)
      (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L v)
        (hasMFDerivAt_unique h4 (hasMFDerivAt_const 1 r)))
    have h6 := (hJ'.contMDiff.mdifferentiableAt (x := (r, 0)) (by simp)).hasMFDerivAt.comp r
      ((hasMFDerivAt_id r).prodMk (hasMFDerivAt_const (0 : ℝ) r))
    exact congrArg Prod.fst (((hJ'.isLocalDiffeomorphAt r 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).map_eq_zero_iff.1 ((congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) => L v) (hasMFDerivAt_unique h6 h1)).trans h5))
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun r => hq r) ⟨hD, D.toLinearMap.surjective_of_injective hD⟩

omit hg in
/-- The projection of the fibre has `k` sheets. -/
theorem ncard_fibre [NeZero k] (s : S) : ((fun r => p (J' (r, 0))) ⁻¹' {s}).ncard = k := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ'.pos, hJ'.pos⟩
  have h1 : BijOn (fun r => z (J' (r, 0))) ((fun r => p (J' (r, 0))) ⁻¹' {s})
      {w | w ^ k = (g s)⁻¹} := by
    refine ⟨fun r hr => ?_, fun r hr r' hr' h => ?_, fun w hw => ?_⟩
    · have h1 := hJ'.apply_eq r 0 h0
      rw [show p (J' (r, 0)) = s from hr, ofReal_zero, zero_mul, exp_zero] at h1
      exact eq_inv_of_mul_eq_one_right h1
    · exact (Prod.mk.inj (hJ'.injOn ⟨mem_univ r, h0⟩ ⟨mem_univ r', h0⟩
        (hJ.ext hp hz (hr.trans hr'.symm) h))).1
    · have hw1 : ‖w‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne k), ← norm_pow, hw, norm_inv, hg1,
          inv_one]
      obtain ⟨x, rfl, rfl⟩ := exists_eq hp hz s hw1
      have h2 : g (p x) * z x ^ k = 1 := by
        rw [hw, mul_inv_cancel₀ (norm_ne_zero_iff.1 (hg1 (p x) ▸ one_ne_zero))]
      obtain ⟨r, hr⟩ := hJ'.exists_eq x (by simpa [h2] using hJ'.pos)
      rw [h2, arg_one] at hr
      exact ⟨r, congrArg p hr, congrArg z hr⟩
  have hω := isPrimitiveRoot_exp k (NeZero.ne k)
  have h2 : {w | w ^ k = (g s)⁻¹} = (Polynomial.nthRoots k (g s)⁻¹).toFinset := by
    ext w
    simp [Polynomial.mem_nthRoots (NeZero.pos k)]
  rw [h1.ncard_eq, h2, ncard_coe_finset, Multiset.toFinset_card_of_nodup (hω.nthRoots_nodup
    (inv_ne_zero (norm_ne_zero_iff.1 (hg1 s ▸ one_ne_zero)))), hω.card_nthRoots, if_pos]
  exact ⟨_, cpow_nat_inv_pow _ (NeZero.ne k)⟩

variable [IsManifold (𝓡 2) ∞ R] [T2Space R] [CompactSpace R] [PreconnectedSpace R] [T2Space S]
  [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [NeZero k]

/-- **The product of two labels on the fibre**, up to a sign that does not depend on the labels. -/
theorem exists_circlePairing_eq (o : Manifold.Orientation (𝓡 2) S)
    (o' : Manifold.Orientation (𝓡 2) R) : ∃ ε : ℤˣ, ∀ {a b : S → ℂ},
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a → (∀ s, ‖a s‖ = 1) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b → (∀ s, ‖b s‖ = 1) → ∀ i j : ℕ,
      circlePairing o' (fun r => a (p (J' (r, 0))) * z (J' (r, 0)) ^ i)
        (fun r => b (p (J' (r, 0))) * z (J' (r, 0)) ^ j) =
      (ε : ℤ) * (k * circlePairing o a b - j * circlePairing o a g + i * circlePairing o b g) := by
  obtain ⟨ε, hε⟩ := exists_sign_circlePairing_comp o' o
    (hJ.isLocalDiffeomorph_fibre hp hz hg hg1 hJ' (NeZero.pos k)) (hJ.ncard_fibre hp hz hg1 hJ')
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun r => J' (r, 0) :=
    hJ'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun r => z (J' (r, 0)) :=
    (hJ.isCircleMap hz).contMDiff.comp hj
  have hw1 (r : R) := (hJ.isCircleMap hz).norm_eq_one (J' (r, 0))
  have hpow (i : ℕ) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun r => z (J' (r, 0)) ^ i :=
    ((hJ.isCircleMap hz).pow i).contMDiff.comp hj
  have hpow1 (i : ℕ) (r : R) := ((hJ.isCircleMap hz).pow i).norm_eq_one (J' (r, 0))
  have hq {f : S → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) :
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun r => f (p (J' (r, 0))) :=
    hf.comp ((hJ.contMDiff_proj hp).comp hj)
  have h1 {f : S → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1) :
      circlePairing o' (fun r => z (J' (r, 0))) (fun r => f (p (J' (r, 0)))) =
        (ε : ℤ) * circlePairing o f g := by
    have h2 := circlePairing_mul_left o' (hq hg) (fun r => hg1 _) (hpow k) (hpow1 k) (hq hf)
      fun r => hf1 _
    have h3 : (fun r => g (p (J' (r, 0))) * z (J' (r, 0)) ^ k) = fun _ => 1 := funext fun r => by
      simpa using hJ'.apply_eq r 0 ⟨neg_lt_zero.2 hJ'.pos, hJ'.pos⟩
    rw [h3, circlePairing_one o' (hq hf) fun r => hf1 _, hε hg hg1 hf hf1,
      circlePairing_pow o' hw hw1 (hq hf) fun r => hf1 _, circlePairing_swap o hf hf1 hg hg1] at h2
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne k) : (k : ℝ) ≠ 0) ?_
    linear_combination -h2
  refine ⟨ε, fun {a b} ha ha1 hb hb1 i j => ?_⟩
  have h2 : circlePairing o' (fun r => z (J' (r, 0))) (fun r => z (J' (r, 0))) = 0 := by
    linarith [circlePairing_swap o' hw hw1 hw hw1]
  have h3 {f : R → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ r, ‖f r‖ = 1) :
      circlePairing o' f (fun r => b (p (J' (r, 0))) * z (J' (r, 0)) ^ j) =
        circlePairing o' f (fun r => b (p (J' (r, 0)))) -
          j * circlePairing o' (fun r => z (J' (r, 0))) f := by
    rw [circlePairing_mul_right o' (hq hb) (fun r => hb1 _) (hpow j) (hpow1 j) hf hf1,
      circlePairing_swap o' (hpow j) (hpow1 j) hf hf1, circlePairing_pow o' hw hw1 hf hf1]
    ring
  have h4 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun r => b (p (J' (r, 0))) * z (J' (r, 0)) ^ j :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff ((hq hb).prodMk_space (hpow j))
  rw [circlePairing_mul_left o' (hq ha) (fun r => ha1 _) (hpow i) (hpow1 i) h4
      fun r => by simp [hb1, hw1], h3 (hq ha) fun r => ha1 _, h3 (hpow i) (hpow1 i),
    circlePairing_pow o' hw hw1 (hq hb) fun r => hb1 _,
    circlePairing_swap o' (hpow i) (hpow1 i) hw hw1, circlePairing_pow o' hw hw1 hw hw1, h2,
    h1 ha ha1, h1 hb hb1, hε ha ha1 hb hb1]
  ring

end Collar

end IsCircleProduct

end FurtherProofs.PropertyP
