/-
The step of Thurston: a map is fibred if its class is half the difference of two fibred ones.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.FibredClasses
import Canon.Manifold3.ThurstonNorm.Proofs.Forward
import Canon.Manifold3.ThurstonNorm.Proofs.Multiples
import Canon.Manifold3.ThurstonNorm.Proofs.ResolutionCore
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibred
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.CircleBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# Fibred maps and the Thurston norm

On a closed oriented three-manifold the complexity of a connected fibre of a map to the circle
bounds the Thurston norm of the class of the map, and it is the norm if the map has no critical
points.  If the norms of a fibred class and of another class add up, every root of their product is
fibred.  So a map `A` is fibred if `G` and `G A²` are and the complexities add up as the classes do.

The norm is that of manifolds charted over the half-space, so the maps are carried there first.

## Main results

* `FurtherProofs.InstantonKnot.isSmoothlyFibred_of_pow_eq_mul`
* `FurtherProofs.InstantonKnot.thurstonNormOfHom_eq_complexity`
* `FurtherProofs.InstantonKnot.isFibredMap_of_mul`
-/

noncomputable section

open Set Filter Function Topology Complex Bruschlinsky
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP Manifold3

section Norm

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M}

/-- If the norms of a fibred class `α` and of a class `β` add up, every root of `α β` is fibred. -/
theorem isSmoothlyFibred_of_pow_eq_mul (o : Manifold.Orientation (𝓡∂ 3) M)
    {α β ψ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hα : IsSmoothlyFibred α)
    (h0 : thurstonNormOfHom α ≠ 0)
    (hadd : thurstonNormOfHom (α * β) = thurstonNormOfHom α + thurstonNormOfHom β) {m : ℕ}
    (hm : 0 < m) (hψ : ψ ^ m = α * β) : IsSmoothlyFibred ψ := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have hsub := thurstonNormOfHom_mul_le (x₀ := x₀) o
  have hpow : ∀ (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) (n : ℕ),
      thurstonNormOfHom (φ ^ n) = n * thurstonNormOfHom φ := fun φ n => by
    simpa using norm_zpow_of_subadditive hsub φ n
  obtain ⟨g, hg, v, hv, htan, hpos, hgw⟩ := exists_forward_of_isSmoothlyFibred hα
  obtain ⟨h, -, hh, -, hhw⟩ := exists_smooth_regular_inducing β
  obtain ⟨n, hn, G, hG, hvG, hGw⟩ := ((eventually_gt_atTop 0).and
    (eventually_exists_forward_pow_mul hg hh hv hpos hgw hhw)).exists
  -- the norms of `α ^ n` and `β` add up as well
  have hnorm : thurstonNormOfHom (α ^ n * β) =
      thurstonNormOfHom (α ^ n) + thurstonNormOfHom β := by
    refine le_antisymm (hsub _ _) ?_
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o α)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o β)
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o (α ^ n * β))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := hsub (α ^ (k + 1) * β) (β ^ k)
    rw [mul_assoc, ← pow_succ', ← mul_pow, hpow, hpow, hadd, ← ha, ← hb, ← hc] at h1
    rw [hpow, ← ha, ← hb, ← hc]
    norm_cast at h1 ⊢
    nlinarith
  have hkey : Manifold3.FibersOverCircle (β ^ n * (α ^ n) ^ 1) :=
    fibersOverCircle_pow_mul_pow_of_norm_add o (f := g ^ (n : ℤ))
      (by simpa using Circle.contMDiff_pow hg n) hG hv htan
      (fun x => by
        have h1 : Circle.angularSpeed (𝓡∂ 3) (fun y => g y ^ n) x (v x) =
            n * Circle.angularSpeed (𝓡∂ 3) g x (v x) :=
          Circle.angularSpeed_pow (hg.of_le (by simp)) (v x) n
        rw [show ⇑(g ^ (n : ℤ)) = fun y => g y ^ n from funext fun y => by simp, h1]
        exact mul_pos (Nat.cast_pos.2 hn) (hpos x))
      hvG (fun γ => by rw [Circle.windingNumber_zpow_apply, hgw, zpow_natCast]; rfl) hGw
      (by rw [hpow]; exact mul_ne_zero (by exact_mod_cast hn.ne') h0) hnorm hn one_pos
  rw [pow_one, mul_comm, ← mul_pow, ← hψ, ← pow_mul] at hkey
  obtain ⟨g₁, hg₁, v₁, -, htan₁, hpos₁, hw₁⟩ :=
    exists_forward_of_isSmoothlyFibred (isSmoothlyFibred_of_fibersOverCircle hkey)
  obtain ⟨g₂, hg₂, hpos₂, hw₂⟩ := exists_forward_root hg₁ hpos₁ (Nat.mul_pos hm hn) hw₁
  exact isSmoothlyFibred_of_forward g₂ hg₂ (fun x => ⟨v₁ x, htan₁ x, hpos₂ x⟩) hw₂

end Norm

/-- A map to the circle turns along some vector exactly where it is regular. -/
theorem mfderiv_ne_zero_iff_exists_angularSpeed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → Circle} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x) :
    mfderiv I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x ≠ 0 ↔ ∃ X : E, 0 < Circle.angularSpeed I f x X := by
  constructor
  · intro h
    by_contra! h1
    refine h (ContinuousLinearMap.ext fun v => ?_)
    have h2 : Circle.angularSpeed I f x v = 0 := by
      refine le_antisymm (h1 v) ?_
      have h3 := h1 ((-1 : ℝ) • (show E from v))
      rw [Circle.angularSpeed_smul] at h3
      linarith
    rw [ContactClass.angularSpeed_eq_im hf] at h2
    have h3 := ContactClass.re_conj_mfderiv_eq_zero hf (fun y => Circle.norm_coe _) v
    exact (mul_eq_zero.1 (Complex.ext h3 h2 : _ = (0 : ℂ))).resolve_left fun h4 => by simp at h4
  · rintro ⟨X, hX⟩ h
    have h1 := ContactClass.angularSpeed_eq_im hf X
    rw [h] at h1
    exact hX.ne' (h1.trans ((congrArg im (mul_zero (conj (f x : ℂ)))).trans zero_im))

/-- Two maps to the circle that differ by an angle have the same class. -/
theorem loopDegree_eq_of_mul_exp {X : Type*} [TopologicalSpace X] (x₀ : X) {u v : C(X, Circle)}
    {f : X → ℝ} (hf : Continuous f) (h : ∀ y, (u y : ℂ) = v y * exp (f y * I)) :
    loopDegree x₀ u = loopDegree x₀ v := by
  let w : C(X, Circle) := ⟨fun y => Circle.exp (f y), Circle.exp.continuous.comp hf⟩
  have h1 : u = v * w := ContinuousMap.ext fun y => Circle.ext ((h y).trans (by simp [w]))
  rw [h1, loopDegree_mul, loopDegree_eq_one_of_isNull x₀ (u := w) ⟨⟨f, hf⟩, fun _ => rfl⟩, mul_one]

section Maps

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E : N → ℂ}

/-- A map to the circle, on the manifold charted over the half-space. -/
def overHalfSpace (hE : IsCircleMap E) : C(Manifold.OverHalfSpace 3 N, Circle) where
  toFun y := ⟨E ((Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm y),
    mem_sphere_zero_iff_norm.2 (hE.norm_eq_one _)⟩
  continuous_toFun := (hE.contMDiff.continuous.comp
    (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.continuous).subtype_mk _

theorem contMDiff_overHalfSpace (hE : IsCircleMap E) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (overHalfSpace hE y : ℂ) :=
  hE.contMDiff.comp (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.contMDiff

/-- The critical points do not change. -/
theorem exists_angularSpeed_pos_iff (hE : IsCircleMap E) (y : Manifold.OverHalfSpace 3 N) :
    (∃ X : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint y → X 0 = 0) ∧
      0 < Circle.angularSpeed (𝓡∂ 3) (overHalfSpace hE) y X) ↔
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E ((Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm y) ≠ 0 := by
  set d := Manifold.OverHalfSpace.diffeomorph 3 N ∞
  have h1 := mfderiv_comp y ((hE.contMDiff (d.symm y)).mdifferentiableAt (by simp))
    (d.symm.mdifferentiable (by simp) y)
  have hb : ¬ (𝓡∂ 3).IsBoundaryPoint y :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y).1
      BoundarylessManifold.isInteriorPoint
  simp only [hb, false_implies, true_and]
  rw [← mfderiv_ne_zero_iff_exists_angularSpeed
    ((contMDiff_overHalfSpace hE y).mdifferentiableAt (by simp)), not_iff_not,
    show (fun y => (overHalfSpace hE y : ℂ)) = E ∘ d.symm from rfl, h1]
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by rw [h]; rfl⟩
  obtain ⟨w, rfl⟩ := (d.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective v
  exact DFunLike.congr_fun h w

/-- The fibre over `1` does not change. -/
theorem nonempty_homeomorph_fibre (hE : IsCircleMap E) :
    Nonempty (↥(overHalfSpace hE ⁻¹' {1}) ≃ₜ {x | E x = 1}) :=
  ⟨(Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.toHomeomorph.subtype fun _ => Circle.ext_iff⟩

variable [T2Space N] [CompactSpace N]

/-- The complexity of a connected fibre is positive, and bounds the norm of its class. -/
theorem IsConnectedFibre.exists_norm_le (o : Manifold.Orientation (𝓡 3) N)
    (hE : IsConnectedFibre E) (x₀ : Manifold.OverHalfSpace 3 N) :
    ∃ c : ℕ, 0 < c ∧ complexity E = c ∧
      thurstonNormOfHom (loopDegree x₀ (overHalfSpace hE.toIsCircleMap)) ≤ c := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  obtain ⟨o'⟩ := hJ.nonempty_orientation hρ.le hE.contMDiff o
  obtain ⟨n, hS⟩ := exists_isOfType o'
  have hn := two_le_genus hS (hJ.hasDualCurves hρ.le hE.hasDualCurves)
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  obtain ⟨e'⟩ := nonempty_homeomorph_fibre hE.toIsCircleMap
  refine ⟨Surface.chiMinusOfType n 0, ?_, ?_, iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le
    (isDualSurface_of_regular (contMDiff_overHalfSpace hE.toIsCircleMap) 1 (fun y hy => ?_)
      fun γ => Circle.ofAdd_round_monodromy_exp _ _)
    (iInf_le _ (hS.hasChiMinus.of_homeomorph (e.trans e'.symm)))))⟩
  · rw [Surface.chiMinusOfType]
    omega
  · rw [hJ.complexity_eq, hS.eulerCharacteristic_eq_of_punctured, Surface.chiMinusOfType]
    push_cast
    omega
  · exact ((exists_angularSpeed_pos_iff hE.toIsCircleMap y).2
      (hE.mfderiv_ne_zero _ (Circle.ext_iff.1 hy))).imp fun X hX => ⟨hX.1, hX.2.ne'⟩

variable [ConnectedSpace N]

/-- The fibre of a map without critical points computes the norm of its class. -/
theorem thurstonNormOfHom_eq_complexity (o : Manifold.Orientation (𝓡 3) N) (hE : IsCircleMap E)
    (h : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (x₀ : Manifold.OverHalfSpace 3 N) :
    thurstonNormOfHom (loopDegree x₀ (overHalfSpace hE)) = (complexity E).toNat := by
  obtain ⟨v, hv, htan, hpos⟩ := Circle.exists_field_angularSpeed_pos (contMDiff_overHalfSpace hE)
    fun y => (exists_angularSpeed_pos_iff hE y).2 (h _)
  obtain ⟨χ, hχ, hnorm, -⟩ := exists_hasEulerChar_fibre (Manifold.OverHalfSpace.orientation 3 o)
    (contMDiff_overHalfSpace hE) hv htan hpos (φ := loopDegree x₀ (overHalfSpace hE))
    (fun γ => Circle.ofAdd_round_monodromy_exp _ _) 1
  obtain ⟨e⟩ := nonempty_homeomorph_fibre hE
  rw [hnorm, complexity, ← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e,
    AlgebraicTopology.eulerCharacteristic_eq_other, hχ.eulerCharacteristic_eq]

/-- The class of a fibred map is fibred, and its norm is at least the complexity of the map. -/
theorem IsFibredMap.isSmoothlyFibred (o : Manifold.Orientation (𝓡 3) N) (hE : IsCircleMap E)
    (h : IsFibredMap E) (x₀ : Manifold.OverHalfSpace 3 N) :
    IsSmoothlyFibred (loopDegree x₀ (overHalfSpace hE)) ∧
      (complexity E).toNat ≤ thurstonNormOfHom (loopDegree x₀ (overHalfSpace hE)) := by
  obtain ⟨u, hu, hreg, hle⟩ := h
  have hG : IsCircleMap fun y => E y * exp (u y * I) := hE.mul (.exp hu)
  rw [← loopDegree_eq_of_mul_exp x₀ (u := overHalfSpace hG) (hu.continuous.comp
    (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.continuous) fun _ => rfl,
    thurstonNormOfHom_eq_complexity o hG hreg]
  exact ⟨isSmoothlyFibred_of_forward _ (contMDiff_overHalfSpace hG)
    (fun y => (exists_angularSpeed_pos_iff hG y).2 (hreg _))
    fun γ => Circle.ofAdd_round_monodromy_exp _ _, by exact_mod_cast Int.toNat_le_toNat hle⟩

/-- A map is fibred if its class is, with a norm that is at least the complexity of the map. -/
theorem isFibredMap_of_isSmoothlyFibred (o : Manifold.Orientation (𝓡 3) N) (hE : IsCircleMap E)
    {x₀ : Manifold.OverHalfSpace 3 N} (h : IsSmoothlyFibred (loopDegree x₀ (overHalfSpace hE)))
    {c : ℕ} (h0 : 0 < c) (hc : complexity E = c)
    (hle : c ≤ thurstonNormOfHom (loopDegree x₀ (overHalfSpace hE))) : IsFibredMap E := by
  have : PathConnectedSpace (Manifold.OverHalfSpace 3 N) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  have : LocallyPathConnectedSpace (Manifold.OverHalfSpace 3 N) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) _
  set d := Manifold.OverHalfSpace.diffeomorph 3 N ∞
  obtain ⟨g, hg, v, -, htan, hpos, hgw⟩ := exists_forward_of_isSmoothlyFibred h
  have h1 : loopDegree x₀ g = loopDegree x₀ (overHalfSpace hE) := MonoidHom.ext fun γ =>
    (Circle.ofAdd_round_monodromy_exp _ _).symm.trans (hgw γ)
  -- the maps differ by an angle, which is smooth
  obtain ⟨F, hF⟩ := isNull_of_loopDegree_eq_one x₀ (u := g * (overHalfSpace hE)⁻¹)
    (mul_eq_right.1 (by rw [← loopDegree_mul, inv_mul_cancel_right, h1]))
  have h2 : ∀ x, E x * exp (F (d x) * I) = g (d x) := fun x => by
    have h3 : g (d x) = overHalfSpace hE (d x) * Circle.exp (F (d x)) := by
      rw [← hF, ContinuousMap.mul_apply, ContinuousMap.inv_apply, mul_inv_cancel_comm_assoc]
    rw [h3, Circle.coe_mul, Circle.coe_exp]
    exact congrArg (E · * _) (d.symm_apply_apply x).symm
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => F (d x) := by
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (2 * Real.pi)⁻¹ * F (d x) := by
      refine Manifold.contMDiff_of_contMDiff_exp _ (by fun_prop) ((hE.star.mul
        ⟨hg.comp d.contMDiff, fun _ => Circle.norm_coe _⟩).contMDiff.congr fun x => ?_)
      have h4 : conj (E x) * E x = 1 := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq, hE.norm_eq_one, one_pow, ofReal_one]
      show _ = conj (E x) * g (d x)
      rw [← h2, ← mul_assoc, h4, one_mul]
      push_cast
      rw [mul_inv_cancel_left₀ (by simp [Real.pi_ne_zero])]
    exact ((contMDiff_const (c := 2 * Real.pi)).mul h3).congr fun x =>
      (mul_inv_cancel_left₀ Real.two_pi_pos.ne' _).symm
  have hG : IsCircleMap fun x => E x * exp (F (d x) * I) := hE.mul (.exp hu)
  have hGg : overHalfSpace hG = g := ContinuousMap.ext fun y => Circle.ext
    ((h2 (d.symm y)).trans (by rw [d.apply_symm_apply]))
  have hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => E x * exp (F (d x) * I)) x ≠ 0 := fun x => by
    have h3 := (exists_angularSpeed_pos_iff hG (d x)).1
      ⟨v (d x), htan (d x), by rw [hGg]; exact hpos (d x)⟩
    rwa [d.symm_apply_apply] at h3
  refine ⟨fun x => F (d x), hu, hreg, ?_⟩
  have h3 := thurstonNormOfHom_eq_complexity o hG hreg x₀
  rw [hGg, h1] at h3
  rw [h3] at hle
  have h4 : c ≤ (complexity fun x => E x * exp (F (d x) * I)).toNat := by exact_mod_cast hle
  show complexity E ≤ complexity fun x => E x * exp (F (d x) * I)
  omega

end Maps

/-- **The step of Thurston.**  If `G` and `G A²` are fibred, and the complexities of the fibres add
up as the classes do, then `A` is fibred. -/
theorem isFibredMap_of_mul {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) {A G G' G'' : N → ℂ} {f f' : N → ℝ}
    {m : ℕ} (hA : IsConnectedFibre A) (hG : IsConnectedFibre G) (hG' : IsConnectedFibre G')
    (hG'' : IsConnectedFibre G'') (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f') (h' : ∀ y, G' y = G y * A y ^ 2 * exp (f y * I))
    (h'' : ∀ y, G y * G'' y = A y ^ m * exp (f' y * I)) (hm : 0 < m)
    (hc' : complexity G' = complexity G + 2 * complexity A)
    (hc'' : complexity G + complexity G'' = m * complexity A)
    (h : IsFibredMap G) (hF' : IsFibredMap G') : IsFibredMap A := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (Manifold.OverHalfSpace 3 N) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) _
  have : PathConnectedSpace (Manifold.OverHalfSpace 3 N) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  have : LocallyPathConnectedSpace (Manifold.OverHalfSpace 3 N) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) _
  obtain ⟨x₀⟩ : Nonempty (Manifold.OverHalfSpace 3 N) := inferInstance
  have hd := (Manifold.OverHalfSpace.diffeomorph 3 N ∞).symm.continuous
  let o' := Manifold.OverHalfSpace.orientation 3 o
  have hsub := thurstonNormOfHom_mul_le (x₀ := x₀) o'
  have hpow : ∀ (φ : FundamentalGroup (Manifold.OverHalfSpace 3 N) x₀ →* Multiplicative ℤ) (n : ℕ),
      thurstonNormOfHom (φ ^ n) = n * thurstonNormOfHom φ := fun φ n => by
    simpa using norm_zpow_of_subadditive hsub φ n
  -- the classes of the maps
  have hdeg : ∀ (u : C(Manifold.OverHalfSpace 3 N, Circle)) (n : ℕ),
      loopDegree x₀ (u ^ n) = loopDegree x₀ u ^ n :=
    map_pow (MonoidHom.mk' (loopDegree x₀) (loopDegree_mul x₀))
  set α := loopDegree x₀ (overHalfSpace hA.toIsCircleMap)
  set γ := loopDegree x₀ (overHalfSpace hG.toIsCircleMap)
  set γ'' := loopDegree x₀ (overHalfSpace hG''.toIsCircleMap)
  have e1 : loopDegree x₀ (overHalfSpace hG'.toIsCircleMap) = γ * α ^ 2 := by
    rw [← hdeg, ← loopDegree_mul]
    exact loopDegree_eq_of_mul_exp x₀ (hf.continuous.comp hd) fun y => h' _
  have e2 : γ * γ'' = α ^ m := by
    rw [← hdeg, ← loopDegree_mul]
    exact loopDegree_eq_of_mul_exp x₀ (hf'.continuous.comp hd) fun y => h'' _
  -- the norms are the complexities
  obtain ⟨a, ha, hca, hna⟩ := hA.exists_norm_le o x₀
  obtain ⟨c, hc, hcc, hnc⟩ := hG.exists_norm_le o x₀
  obtain ⟨d, -, hcd, hnd⟩ := hG''.exists_norm_le o x₀
  obtain ⟨a₁, ha₁⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o' α)
  obtain ⟨c₁, hc₁⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o' γ)
  obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o' γ'')
  have h1 := (hF'.isSmoothlyFibred o hG'.toIsCircleMap x₀).2.trans (e1 ▸ hsub γ (α ^ 2))
  have h2 := hsub γ γ''
  rw [hpow, ← ha₁, ← hc₁] at h1
  rw [e2, hpow, ← ha₁, ← hc₁, ← hd₁] at h2
  rw [← ha₁] at hna
  rw [← hc₁] at hnc
  rw [← hd₁] at hnd
  rw [hcc, hca] at hc'
  rw [hcc, hcd, hca] at hc''
  norm_cast at h1 h2 hna hnc hnd hc''
  obtain ⟨rfl, rfl⟩ : a₁ = a ∧ c₁ = c := by omega
  refine isFibredMap_of_isSmoothlyFibred o hA.toIsCircleMap (isSmoothlyFibred_of_pow_eq_mul o'
    (h.isSmoothlyFibred o hG.toIsCircleMap x₀).1 (by rw [← hc₁]; exact_mod_cast hc.ne')
    (le_antisymm (hsub _ _) ?_) hm e2.symm) ha hca ha₁.le
  rw [e2, hpow, ← ha₁, ← hc₁, ← hd₁]
  norm_cast
  omega

end FurtherProofs.InstantonKnot
