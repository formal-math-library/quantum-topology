/-
A closed manifold with a product context whose class is split.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Splitting
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.CommonCurve
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ProductContext
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SplitMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Twist

/-!
# Split classes of product contexts

A product context gives a map with a smaller fibre.  A twist of the manifold, which is the identity
on the side, carries this map to two others, the classes of which have the sum of that of the square
of the smaller map.  So the class of the context is split.

## Main results

* `MonopoleKnot.Sides.exists_isClassSplitting_of_twist`
* `MonopoleKnot.Sides.exists_isClassSplitting`: product contexts with split classes, for given signs
  on the two ends of a product.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Complex (exp I)
open AlgebraicTopology (eulerCharacteristic)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP InstantonKnot

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Connected fibres are carried along by diffeomorphisms. -/
private theorem isConnectedFibre_comp {σ : N → ℂ} (h : IsConnectedFibre σ)
    (Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsConnectedFibre (σ ∘ Φ) ∧ complexity (σ ∘ Φ) = complexity σ := by
  let e : {x | (σ ∘ Φ) x = 1} ≃ₜ {x | σ x = 1} := Φ.toHomeomorph.subtype fun x => Iff.rfl
  refine ⟨⟨⟨h.contMDiff.comp Φ.contMDiff, fun x => h.norm_eq_one _⟩, fun x hx h1 => ?_, ?_,
    h.hasDualCurves.of_homeomorph e.symm⟩, ?_⟩
  · refine h.mfderiv_ne_zero (Φ x) hx (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    rw [mfderiv_comp x (h.contMDiff.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))] at h1
    exact DFunLike.congr_fun h1 w
  · have := isConnected_iff_connectedSpace.1 h.isConnected
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  · rw [complexity, complexity, AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The exponential of a function has degree zero. -/
private theorem hasDegree_exp {f : N → ℝ} (hf : Continuous f) {c : ℝ → N}
    (hc : IsClosedCurve univ c) : HasDegree (fun x => exp (f x * I)) c 0 := by
  refine ⟨fun t => f (c t) / (2 * π), (hf.comp hc.continuous).div_const _, fun t => ?_, fun t => ?_⟩
  · simp only [show c (t + 1) = c t from hc.periodic t, Int.cast_zero, add_zero]
  · push_cast
    field_simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {q q' : S → ℝ}

/-- **The class of a product context is split** if a twist, which is the identity on the side,
multiplies its map `E` by its map `b`. -/
theorem exists_isClassSplitting_of_twist [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {u : S × ℝ → N} {h : N → ℝ} {a b E : N → ℂ} (oS : Manifold.Orientation (𝓡 2) S)
    (oN : Manifold.Orientation (𝓡 3) N) (H : IsProductContext u q q' h a b E) (hq : IsFlip q)
    (hq' : IsFlip q') (hg : 2 ≤ complexity E + eulerCharacteristic S) {Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N}
    {f : N → ℝ} (hΨ : ∀ y, 0 ≤ h y → Ψ y = y) (hb : ∀ y, b (Ψ y) = b y)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hE : ∀ y, E (Ψ y) = E y * (b y * exp (f y * I))) :
    ∃ θ σ c, IsClassSplitting u E θ σ c := by
  let μ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hμ : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 : ∀ t ≤ 1 / 2, μ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ t ≥ 1, μ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨θ, σ, g, hθ, hθu, hθ1, hθh, hσ, hσc, hgs, hEθ, hcut⟩ :=
    exists_eq_mul_exp oS oN H hq hq' hg hμ h0 h1
  obtain ⟨c, hc, dθ, dE, db⟩ :=
    exists_curve H hq.exists_eq_zero hq'.exists_eq_zero hμ.continuous h0 h1 hθu hθ1
  have hΨ' : ∀ y, 0 ≤ h y → Ψ.symm y = y := fun y hy =>
    (congrArg Ψ.symm (hΨ y hy).symm).trans (Ψ.symm_apply_apply y)
  have hθΨ : ∀ y, θ (Ψ y) = θ y := fun y => by
    rcases lt_or_ge (h y) 0 with hy | hy
    · have h2 : h (Ψ y) < 0 := not_le.1 fun h2 => hy.not_ge (Ψ.injective (hΨ _ h2) ▸ h2)
      rw [hθh y hy, hθh _ h2]
    · rw [hΨ y hy]
  -- the twist multiplies the smaller map by `b`
  let r : N → ℝ := fun y => f y + g y - g (Ψ y)
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r := (hf.add hgs).sub (hgs.comp Ψ.contMDiff)
  have hσΨ : ∀ y, σ (Ψ y) = σ y * (b y * exp (r y * I)) := fun y => by
    have h2 := hE y
    rw [hEθ, hEθ y, hθΨ] at h2
    have h3 : θ y ≠ 0 := norm_pos_iff.1 (hθ.norm_eq_one y ▸ one_pos)
    have h4 : exp (r y * I) = exp (f y * I) * exp (g y * I) / exp (g (Ψ y) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      simp only [r]
      push_cast
      ring
    rw [h4, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (Complex.exp_ne_zero _)]
    exact mul_left_cancel₀ h3 (by linear_combination h2)
  have hσΨ' : ∀ y, σ y = σ (Ψ.symm y) * (b y * exp (r (Ψ.symm y) * I)) := fun y => by
    have h2 := hσΨ (Ψ.symm y)
    rwa [← hb (Ψ.symm y), Ψ.apply_symm_apply] at h2
  let τ : ℤˣ → N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N := fun i => if i = 1 then Ψ else Ψ.symm
  have h1τ : τ 1 = Ψ := if_pos rfl
  have h2τ : τ (-1) = Ψ.symm := if_neg (by decide)
  have hτ : ∀ i y, 0 ≤ h y → τ i y = y := fun i y hy => by
    rcases Int.units_eq_one_or i with rfl | rfl
    exacts [h1τ ▸ hΨ y hy, h2τ ▸ hΨ' y hy]
  have hnear : ∀ s, ∀ᶠ x : S × ℝ in 𝓝 (s, (0 : ℝ)), |x.2| ≤ 1 / 2 := fun s => by
    filter_upwards [continuous_snd.abs.continuousAt.eventually_lt_const
      (show |(s, (0 : ℝ)).2| < 1 / 2 by norm_num)] with x hx using hx.le
  refine ⟨θ, fun i => σ ∘ τ i, c, ⟨hθ, ⟨μ, hμ, h0, h1, hθu⟩, hθ1,
    fun i => (isConnectedFibre_comp hσ _).1, fun i => (isConnectedFibre_comp hσ _).2.trans hσc,
    fun i => ⟨-1, by norm_num, fun s => ?_⟩, ⟨fun y => 2 * g y - r y + r (Ψ.symm y), 0, ?_,
      fun s => ?_, fun x => ?_⟩, hc, dθ, dE, fun i => ?_⟩⟩
  · filter_upwards [hnear s] with x hx
    have h2 := (H.apply_eq x.1 x.2 hx).1
    exact (congrArg σ (hτ i _ (h2 ▸ zero_le_one))).trans (hcut x.1 x.2 hx).1
  · exact ((contMDiff_const.mul hgs).sub hr).add (hr.comp Ψ.symm.contMDiff)
  · filter_upwards [hnear s] with x hx
    have h2 := (H.apply_eq x.1 x.2 hx).1
    rw [hΨ' _ (h2 ▸ zero_le_one), (hcut x.1 x.2 hx).2]
    ring
  · have h2 : exp ((2 * g x - r x + r (Ψ.symm x) : ℝ) * I) =
        exp (g x * I) ^ 2 * exp (r (Ψ.symm x) * I) / exp (r x * I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [h2, h1τ, h2τ, comp_apply, comp_apply, hσΨ x, hEθ x, ← mul_div_assoc,
      eq_div_iff (Complex.exp_ne_zero _)]
    linear_combination (θ x ^ 2 * σ x * exp (g x * I) ^ 2 * exp (r x * I)) * hσΨ' x
  · have hdeg : ∀ Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, ∃ n, HasDegree (σ ∘ Φ) c n := fun Φ =>
      exists_hasDegree ((hσ.contMDiff.continuous.comp Φ.continuous).comp hc.continuous)
        (fun t => hσ.norm_eq_one _) hc.periodic
    obtain ⟨n, hn⟩ := hdeg (.refl _ _ _)
    obtain rfl : n = 0 := by
      have h2 := ((dθ.mul hn).mul (hasDegree_exp hgs.continuous hc)).unique (funext hEθ ▸ dE)
      omega
    rcases Int.units_eq_one_or i with rfl | rfl
    · rw [h1τ, show σ ∘ Ψ = _ from funext hσΨ]
      exact hn.mul (db.mul (hasDegree_exp hr.continuous hc))
    · obtain ⟨m, hm⟩ := hdeg Ψ.symm
      have h2 := (hm.mul (db.mul (hasDegree_exp (hr.comp Ψ.symm.contMDiff).continuous hc))).unique
        (funext hσΨ' ▸ hn)
      rw [h2τ, show ((-1 : ℤˣ) : ℤ) = m by push_cast; omega]
      exact hm

/-- **Product contexts with split classes.**  They exist for all signs on the two ends of the
product of a surface and an interval that are flips. -/
theorem exists_isClassSplitting (oS : Manifold.Orientation (𝓡 2) S) (hq : IsFlip q)
    (hq' : IsFlip q') : ∃ (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : Manifold.Orientation (𝓡 3) N)
      (u : S × ℝ → N) (h : N → ℝ) (a b E θ : N → ℂ) (σ : ℤˣ → N → ℂ) (c : ℝ → N),
      IsProductContext u q q' h a b E ∧ IsClassSplitting u E θ σ c := by
  obtain ⟨M, _, _, _, _, _, o, γ, K, n, d, B, E, E', φ, C, Q, a, b, c, k, F, δ, u, h, G, -, hH, hQd,
    hQ, _, _, HF, hout, H, hm⟩ := exists_isProductContext oS hq hq' (2 - eulerCharacteristic S)
  obtain ⟨Ψ, f, hΨ, hb, hf, hFΨ⟩ := HF.exists_twist hH hQd hQ
  have hid : ∀ y, 0 ≤ k y → Ψ y = y := fun y hy => (hΨ y hy).self_of_nhds
  have hG : ∀ y, G (Ψ y) = G y * (spread C Q b y * exp (f y * I)) := fun y => by
    rcases lt_or_ge (k y) 0 with hy | hy
    · have h1 : k (Ψ y) < 0 := not_le.1 fun h1 => hy.not_ge (Ψ.injective (hid _ h1) ▸ h1)
      rw [(hout y hy.le).self_of_nhds.2, (hout _ h1.le).self_of_nhds.2, hFΨ]
    · have h1 := hFΨ y
      rw [hid y hy] at h1 ⊢
      rw [(mul_eq_left₀ (norm_pos_iff.1 (HF.norm_eq_one y ▸ one_pos))).1 h1.symm, mul_one]
  obtain ⟨θ, σ, c', hs⟩ := exists_isClassSplitting_of_twist oS C.orientation H hq hq' (by linarith)
    (fun y hy => hid y (not_lt.1 fun h1 => by
      rw [(hout y h1.le).self_of_nhds.1] at hy
      exact h1.not_ge hy)) hb hf hG
  exact ⟨C.Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, C.orientation, u, h, _, _, G, θ, σ, c', H, hs⟩

end FurtherProofs.MonopoleKnot.Sides
