/-
Closed surfaces with two maps to the circle as cyclic coverings of a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.RootSurface
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.OddPairs

/-!
# Surfaces of roots with two maps to the circle

Let `b` be a map of a closed surface of genus two to the circle that winds once along the core of a
band.  On the surface of the `k`-th roots of the map across the band the root and `b` are two maps
to the circle whose pairing is one, and every closed surface of genus `k + 1` with two maps whose
pairing is odd is of this kind, up to squares.

## Main results

* `FurtherProofs.PropertyP.abs_circlePairing_root_eq`: the pairing of the root with a map to the
  circle.
* `FurtherProofs.PropertyP.exists_diffeomorph_rootSpace_of_odd`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

/-- The roots of a number of modulus one have modulus one. -/
theorem RootSpace.norm_root {W : Type*} [TopologicalSpace W] {k : ℕ} [NeZero k] {F : C(W, ℂ)}
    (p : RootSpace k F) (h : ‖F p.proj‖ = 1) : ‖p.root‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne k), ← norm_pow, root_pow, h]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [T2Space S] {e : ℝ × ℝ → S} {k : ℕ} [NeZero k]

/-- The core of the band lifts to the surface of roots. -/
theorem exists_core_lift (he : IsAnnularBand (𝓡 2) e) :
    ∃ c : ℝ → RootSpace k (bandFun he), Continuous c ∧ ∀ t, (c t).proj = e (t, 0) := by
  have h1 (t : ℝ) : bandFun he (e (t, 0)) = Complex.exp (Real.pi / k * Complex.I) ^ k := by
    have h2 := (isClosedCurve_core he (k := 1) (one_mul 1)).1.mem t
    rw [Int.cast_one, one_mul] at h2
    refine h2.trans ?_
    rw [← Complex.exp_nat_mul, ← mul_assoc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k)), Complex.exp_pi_mul_I]
  exact ⟨fun t => RootSpace.mk (e (t, 0)) _ (Complex.exp_ne_zero _) (h1 t),
    RootSpace.continuous_iff.2 ⟨he.contMDiff.continuous.comp (by fun_prop), continuous_const⟩,
    fun t => rfl⟩

/-- The root is constant along a lift of the core. -/
theorem root_eq_of_core_lift (he : IsAnnularBand (𝓡 2) e) {c : ℝ → RootSpace k (bandFun he)}
    (hc : Continuous c) (hce : ∀ t, (c t).proj = e (t, 0)) (t : ℝ) : (c t).root = (c 0).root := by
  have h1 : {z : ℂ | z ^ k = -1}.Finite :=
    (Polynomial.nthRoots k (-1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
      simpa [Polynomial.mem_nthRoots (NeZero.pos k)] using hz
  refine isPreconnected_univ.constant_of_mapsTo h1.isDiscrete (f := fun t => (c t).root)
    (RootSpace.continuous_root.comp hc).continuousOn (fun t _ => ?_) (mem_univ t) (mem_univ 0)
  have h2 := (isClosedCurve_core he (k := 1) (one_mul 1)).1.mem t
  rw [Int.cast_one, one_mul] at h2
  exact (RootSpace.root_pow (c t)).trans ((congrArg _ (hce t)).trans h2)

variable [IsManifold (𝓡 2) ∞ S]

/-- **The pairing of the root with a map is the degree of the map along any lift of the core**, up
to sign. -/
theorem abs_circlePairing_root_eq (he : IsAnnularBand (𝓡 2) e)
    [CompactSpace (RootSpace k (bandFun he))]
    (o : Manifold.Orientation (𝓡 2) (RootSpace k (bandFun he))) {b : RootSpace k (bandFun he) → ℂ}
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ p, ‖b p‖ = 1) {c : ℝ → RootSpace k (bandFun he)}
    (hc : Continuous c) (hce : ∀ t, (c t).proj = e (t, 0)) {n : ℤ} (hn : HasDegree b c n) :
    |circlePairing o RootSpace.root b| = |(n : ℝ)| := by
  have hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (RootSpace.root : RootSpace k (bandFun he) → ℂ) :=
    RootSpace.contMDiff_root he.contMDiff_dualMap
  have hr1 (p : RootSpace k (bandFun he)) := p.norm_root (Circle.norm_coe _)
  have hce' := root_eq_of_core_lift he hc hce
  obtain ⟨η, hη⟩ : ∃ η : ℝ, (c 0).root * Complex.exp (η * Complex.I) = -1 := by
    refine ⟨Real.pi - (c 0).root.arg, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (c 0).root
    rw [hr1, Complex.ofReal_one, one_mul] at h1
    generalize (c 0).root.arg = a at h1 ⊢
    rw [← h1, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  let z : ℂ := Complex.exp (η * Complex.I)
  have hf (p : RootSpace k (bandFun he)) : p.root * z = -1 ↔ p.root = (c 0).root := by
    rw [← hη, mul_left_inj' (Complex.exp_ne_zero _)]
  obtain ⟨hl, hli, hlr⟩ := isClosedCurve_core he (one_mul 1)
  simp only [Int.cast_one, one_mul] at hl hli hlr
  have hlevel (p : RootSpace k (bandFun he)) (hp : p.root * z = -1) :
      (dualMap e p.proj : ℂ) = -1 := by
    refine p.root_pow.symm.trans ?_
    rw [(hf p).1 hp, RootSpace.root_pow, hce]
    exact hl.mem 0
  have hrz : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun p : RootSpace k (bandFun he) => p.root * z :=
    (contDiff_id.mul contDiff_const : ContDiff ℝ ∞ fun w : ℂ => w * z).contMDiff.comp hr
  have h1 := abs_circlePairing_eq o (f := fun p => p.root * z) hrz
    (fun p => by rw [norm_mul, hr1, Complex.norm_exp_ofReal_mul_I, one_mul]) hb hb1
    (fun p hp h0 => ?_) ⟨hc, fun t => ?_, fun t => (hf _).2 (hce' t)⟩
    (fun t ht t' ht' h => hli ht ht' ?_) ?_ hn
  · rwa [circlePairing_mul_exp_left o (η := fun _ => η) contMDiff_const hr hr1 hb hb1] at h1
  · refine mfderiv_dualMap_ne_zero he (x := p.proj) (fun h => ?_)
      (ContinuousLinearMap.ext fun v => ?_)
    · have h2 := hlevel p hp
      rw [h, Circle.coe_one] at h2
      norm_num at h2
    obtain ⟨w, rfl⟩ := ((RootSpace.isLocalDiffeomorph_proj (𝓡 2) ∞
      p).mfderivToContinuousLinearEquiv (by simp)).surjective v
    have h3 := (hrz.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    rw [h0] at h3
    have hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => (w * z⁻¹) ^ k) (p.root * z) :=
      ((differentiableAt_id.mul_const _).pow k).mdifferentiableAt
    have h4 : (fun w : ℂ => (w * z⁻¹) ^ k) ∘ (fun p => RootSpace.root p * z) =
        (fun s => (dualMap e s : ℂ)) ∘ (RootSpace.proj : RootSpace k (bandFun he) → S) :=
      funext fun p => by
        rw [comp_apply, mul_inv_cancel_right₀ (Complex.exp_ne_zero _), RootSpace.root_pow]
        rfl
    have h5 := hq.hasMFDerivAt.comp p h3
    rw [h4] at h5
    have h6 := (he.contMDiff_dualMap.mdifferentiableAt (x := p.proj)
      (by simp)).hasMFDerivAt.comp p (RootSpace.contMDiff_proj.mdifferentiableAt (x := p)
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    exact congrArg (fun L => L w) ((hasMFDerivAt_unique h6 h5).trans
      (ContinuousLinearMap.comp_zero _))
  · exact RootSpace.ext ((hce _).trans ((he.periodic t 0).trans (hce t).symm))
      ((hce' _).trans (hce' t).symm)
  · exact (hce t).symm.trans ((congrArg RootSpace.proj h).trans (hce t'))
  · refine Subset.antisymm (range_subset_iff.2 fun t => (hf _).2 (hce' t)) fun p hp => ?_
    obtain ⟨t, ht⟩ : p.proj ∈ range fun t => e (t, 0) := hlr ▸ hlevel p hp
    exact ⟨t, RootSpace.ext ((hce t).trans ht) ((hce' t).trans ((hf p).1 hp).symm)⟩

variable {b : C(S, Circle)}

/-- The root and a map that winds once along the core of the band pair to one, up to sign. -/
theorem abs_circlePairing_root (he : IsAnnularBand (𝓡 2) e)
    [CompactSpace (RootSpace k (bandFun he))]
    (o : Manifold.Orientation (𝓡 2) (RootSpace k (bandFun he)))
    (hbs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (b s : ℂ))
    (hb : HasDegree (fun s => (b s : ℂ)) (fun t => e (t, 0)) 1) :
    |circlePairing o RootSpace.root fun p => b (RootSpace.proj p)| = 1 := by
  obtain ⟨c, hc, hce⟩ := exists_core_lift (k := k) he
  obtain ⟨θ, hθ, hθ1, hθb⟩ := hb
  simpa using abs_circlePairing_root_eq he o (b := fun p => b p.proj)
    (hbs.comp RootSpace.contMDiff_proj) (fun p => Circle.norm_coe _) hc hce
    ⟨θ, hθ, hθ1, fun t => (congrArg (fun s => (b s : ℂ)) (hce t)).trans (hθb t)⟩

variable [CompactSpace S] {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]

/-- **Surfaces with two maps to the circle as cyclic coverings.**  A closed surface of genus `k + 1`
with two maps to the circle whose pairing is odd is the surface of roots of the map across a band,
with the root and the map that winds along the core, up to squares. -/
theorem exists_diffeomorph_rootSpace_of_odd (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S 2 0 0) (he : IsAnnularBand (𝓡 2) e)
    (hcon : IsConnected {s | dualMap e s = 1})
    (hbs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (b s : ℂ))
    (hb : HasDegree (fun s => (b s : ℂ)) (fun t => e (t, 0)) 1)
    (o' : Manifold.Orientation (𝓡 2) R) (hR : Surface.IsOfType R (k + 1) 0 0) {a' b' : R → ℂ}
    (ha' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a') (ha1' : ∀ s, ‖a' s‖ = 1)
    (hb' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b') (hb1' : ∀ s, ‖b' s‖ = 1) {m : ℤ} (hm : Odd m)
    (h : circlePairing o' a' b' = m) :
    ∃ (Θ : RootSpace k (bandFun he) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R) (r t : RootSpace k (bandFun he) → ℂ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ t ∧
      ∀ p, r p ^ 2 * RootSpace.root p = a' (Θ p) ∧ t p ^ 2 * b (RootSpace.proj p) = b' (Θ p) := by
  have hcov := RootSpace.isQuotientCoveringMap_proj (k := k) (F := bandFun he) fun s =>
    Circle.coe_ne_zero _
  have := connectedSpace_rootSpace he hcon (k := k)
  have := hcov.compactSpace_of_finite
  obtain ⟨j, hj, hE⟩ := exists_isOfType_of_isQuotientCoveringMap hS hcov
  obtain rfl : j = k + 1 := by
    rw [Complex.card_rootsOfUnity] at hj
    omega
  have : IsManifold (𝓡 2) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (RootSpace k (bandFun he)) := inferInstance
  have hloc := RootSpace.isLocalDiffeomorph_proj (k := k) (F := bandFun he) (𝓡 2) ∞
  let oE : Manifold.Orientation (𝓡 2) (RootSpace k (bandFun he)) :=
    o.comap RootSpace.proj (hloc.contMDiff.of_le (by simp)) fun p =>
      ((hloc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have h1 := abs_circlePairing_root (k := k) he oE hbs hb
  obtain ⟨l, hl, hl1⟩ : ∃ l : ℤ, Odd l ∧
      (circlePairing oE RootSpace.root fun p => b (RootSpace.proj p)) = l := by
    rcases (abs_eq zero_le_one).1 h1 with h1 | h1
    · exact ⟨1, odd_one, by simpa using h1⟩
    · exact ⟨-1, odd_one.neg, by simpa using h1⟩
  exact exists_diffeomorph_sq_mul_eq oE o' hE hR (RootSpace.contMDiff_root he.contMDiff_dualMap)
    (fun p => p.norm_root (Circle.norm_coe _)) (hbs.comp RootSpace.contMDiff_proj)
    (fun p => Circle.norm_coe _) ha' ha1' hb' hb1' hl hm hl1 h

end FurtherProofs.PropertyP
