/-
Tubes of knots whose parallels bound discs correspond under diffeomorphisms of the manifold.
-/
import Canon.Bridge.Proofs.Manifold.TubeDisc
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.ContactClass.NullPush
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.CoreGeneralPosition

/-!
# Tubes of unknots

A knot whose parallels bound discs off the knot bounds a smooth disc, by Dehn's lemma, and the disc
lies in a ball.  Any two balls of a connected oriented manifold correspond under a diffeomorphism.
So two such knots correspond, together with positive tubes that contain these parallels.

## Main results

* `ContactClass.exists_thickDisc`: a knot with a null push bounds a thick smooth disc.
* `ContactClass.exists_diffeomorph_stretch`: the discs of a tube are stretched by a diffeomorphism.
* `ContactClass.exists_diffeomorph_of_hasNullPush`: the tubes of two knots with null pushes
  correspond.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open Canon.Smoothing (turnPoint norm_turnPoint exists_tubeDisc)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A knot with a null push spans a thick smooth disc, which has a standard form near the knot. -/
theorem exists_thickDisc {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    (h : HasNullPush fun p => T 0 (p.1, (p.2 : ℂ))) :
    ∃ (a b : ℝ) (e : ℂ × ℝ → M), 0 < a ∧ 0 < b ∧
      (∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-1 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e p) ∧
      InjOn e (ball 0 (4 / 3) ×ˢ Ioo (-1) 1) ∧
      ∀ t ρ s : ℝ, 2 / 3 ≤ ρ → ρ < 4 / 3 → s ∈ Ioo (-1 : ℝ) 1 →
        e (ρ • turnPoint t, s) = T 0 (2 * Real.pi * t, ⟨a * (1 - ρ), b * s⟩) := by
  obtain ⟨s₀, ⟨D, hD, hDr, hDK⟩, hs₀⟩ := (h.and self_mem_nhdsWithin).exists
  replace hs₀ : 0 < s₀ := hs₀
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hs2 : (2 * s₀ : ℝ) ≠ 0 := by positivity
  let Ψ : ℝ × ℂ → M := fun p => T 0 (2 * Real.pi * p.1, (2 * s₀ : ℝ) • p.2)
  let A : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hpi)).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hs2))
  have hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w) := fun t w => by
    change T 0 (2 * Real.pi * (t + 1), _) = _
    rw [mul_add, mul_one, T.periodic]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ := fun p =>
    (A.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (T.isLocalDiffeomorphAt_self' 0 (A p))
  have hinj : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k := fun t t' w w' _ _ he => by
    obtain ⟨-, h1, k, hk⟩ := T.injective he
    exact ⟨smul_right_injective ℂ hs2 h1, k, mul_left_cancel₀ hpi (by linear_combination hk)⟩
  have hcore : ∀ t, Ψ (t, 0) = K 0 (2 * Real.pi * t) := fun t => by
    rw [← T.core]
    exact congrArg (fun w => T 0 (2 * Real.pi * t, w)) (smul_zero _)
  have hrange : (range fun t => Ψ (t, 0)) = range (K 0) := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (hcore t).symm⟩)
      (range_subset_iff.2 fun u => ⟨u / (2 * Real.pi), ?_⟩)
    exact (hcore _).trans (congrArg (K 0) (mul_div_cancel₀ u hpi))
  obtain ⟨κ, μ, τ, e, hκ, -, hμ, hτ, -, he, hei, -, her⟩ := exists_tubeDisc (Ψ := Ψ)
    (n := fun _ => 1) (X := ∅) (G := D) hper (fun p _ => hloc p) hinj contDiff_const
    (fun _ => rfl) (fun _ => norm_one) (by
      rw [empty_union, hrange]
      exact (K.isCompact_range_component 0).isClosed) (fun _ _ _ h => h.elim) hD.continuousOn
    (fun t => by
      refine (hDr (2 * Real.pi * t)).trans (congrArg (fun w => T 0 (2 * Real.pi * t, w)) ?_)
      rw [mul_one, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      ring) (fun z _ hz => by
      rw [empty_union, hrange] at hz
      obtain ⟨u, hu⟩ := hz
      exact hDK z u (hu.symm.trans (T.core 0 u).symm))
  let B : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 τ hτ.ne'))
  have hB : MapsTo B (ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-1 : ℝ) 1) (ball 0 (4 / 3) ×ˢ Ioo (-τ) τ) :=
    fun p hp => ⟨hp.1, by
      change τ * p.2 ∈ Ioo (-τ) τ
      constructor <;> nlinarith [hp.2.1, hp.2.2]⟩
  refine ⟨2 * s₀ * κ, 2 * s₀ * (μ * τ), e ∘ B, by positivity, by positivity, fun p hp =>
    (B.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (he (B p) (hB hp)),
    hei.comp B.injective.injOn hB, fun t ρ s h1 h2 hs => ?_⟩
  refine (her t ρ (τ * s) h1 h2 (by constructor <;> nlinarith [hs.1, hs.2])).trans
    (congrArg (fun w => T 0 (2 * Real.pi * t, w)) ?_)
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-- A ball of space in the cylinder about a disc that covers a neighbourhood of the disc. -/
private theorem exists_ball_disc : ∃ B : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ,
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ B ∧ Injective B ∧
      (∀ x, B x ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-1 : ℝ) 1) ∧
      (∀ x, B ((Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection x) =
        ((B x).1, -(B x).2)) ∧
      ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 11 / 10 → |p.2| ≤ 1 / 5 → ∃ v ∈ closedBall 0 1, B v = p := by
  let L₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℂ × ℝ :=
    { toFun := fun x => (⟨13 / 10 * x 0, 13 / 10 * x 1⟩, x 2)
      map_add' := fun x y => Prod.ext (Complex.ext (by simp; exact mul_add _ _ _)
          (by simp; exact mul_add _ _ _))
          (by simp)
      map_smul' := fun r x => Prod.ext (Complex.ext (by simp; exact mul_left_comm _ _ _)
          (by simp; ring)) (by simp)
      invFun := fun p => !₂[10 / 13 * p.1.re, 10 / 13 * p.1.im, p.2]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp <;> ring
      right_inv := fun p => Prod.ext (Complex.ext (by simp; ring) (by simp; ring)) (by simp) }
  let L := L₀.toContinuousLinearEquiv
  let S : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  let φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hφ : ∀ x, φ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => by
    have := φ.map_source (x := x) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ one_pos] at this
  have hφn : ∀ x, φ x = (√(1 + ‖x‖ ^ 2))⁻¹ • x := fun x => by
    simp [φ, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall]
  have hnorm : ∀ p : ℂ × ℝ, ‖L.symm p‖ ^ 2 = 100 / 169 * ‖p.1‖ ^ 2 + p.2 ^ 2 := fun p => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    change (10 / 13 * p.1.re) ^ 2 + (10 / 13 * p.1.im) ^ 2 + p.2 ^ 2 = _
    ring
  refine ⟨fun x => L (φ (S x)), fun x => ?_, fun x y h => ?_, fun x => ?_, fun x => ?_,
    fun p h1 h2 => ?_⟩
  · exact ((S.toDiffeomorph.isLocalDiffeomorph x).comp _ _
      ((Manifold.partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 3))
        one_pos).isLocalDiffeomorphAt _ _ _ (by simp [Manifold.partialDiffeomorphUnivBall]))).comp
          _ _ (L.toDiffeomorph.isLocalDiffeomorph _)
  · exact S.injective (φ.injOn (by simp [φ]) (by simp [φ]) (L.injective h))
  · have h1 := mem_ball_zero_iff.1 (hφ (S x))
    have h2 := hnorm (L (φ (S x)))
    rw [L.symm_apply_apply] at h2
    have h3 : ‖φ (S x)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (φ (S x))]
    refine ⟨mem_ball_zero_iff.2 ?_, abs_lt.1 ?_⟩
    · nlinarith [norm_nonneg (L (φ (S x))).1, sq_nonneg (L (φ (S x))).2]
    · rw [← sq_lt_one_iff_abs_lt_one]
      nlinarith [sq_nonneg ‖(L (φ (S x))).1‖]
  · set ρ := (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection
    have h1 : φ (S (ρ x)) = ρ (φ (S x)) := by
      have h2 : S (ρ x) = ρ (S x) := (map_smul ρ (2 : ℝ) x).symm
      rw [h2, hφn, hφn, LinearIsometryEquiv.norm_map, map_smul]
    have h3 : ∀ y, L (ρ y) = ((L y).1, -(L y).2) := fun y => by
      have h4 : ρ y = y - (2 * y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        have h5 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) y = y 2 := by
          rw [EuclideanSpace.inner_single_left, map_one, one_mul]
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, mul_smul,
          ofNat_smul_eq_nsmul, h5]
        simp
        module
      rw [h4]
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · change 13 / 10 * _ = 13 / 10 * _
        simp
      · change 13 / 10 * _ = 13 / 10 * _
        simp
      · change (y - (2 * y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = -(y 2)
        simp
        ring
    exact (congrArg L h1).trans (h3 _)
  · have h3 := hnorm p
    have h4 : p.2 ^ 2 ≤ (1 / 5) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h5 : ‖L.symm p‖ ^ 2 ≤ 4 / 5 := by nlinarith [norm_nonneg p.1]
    have h6 : L.symm p ∈ φ.target := by
      rw [OpenPartialHomeomorph.univBall_target _ one_pos, mem_ball_zero_iff]
      nlinarith [norm_nonneg (L.symm p)]
    set w := φ.symm (L.symm p)
    have h7 : φ w = L.symm p := φ.right_inv h6
    refine ⟨S.symm w, ?_, ?_⟩
    · have h8 : ‖w‖ ^ 2 ≤ 4 := by
        rw [← h7, hφn, norm_smul, mul_pow, norm_inv, inv_pow,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
          inv_mul_le_iff₀ (by positivity)] at h5
        linarith
      have h9 : ‖S.symm w‖ = ‖w‖ / 2 := by
        have : w = (2 : ℝ) • S.symm w := (S.apply_symm_apply w).symm
        conv_rhs => rw [this, norm_smul]
        norm_num
      rw [mem_closedBall_zero_iff, h9]
      nlinarith [norm_nonneg w]
    · change L (φ (S (S.symm w))) = p
      rw [S.apply_symm_apply, h7, L.apply_symm_apply]

omit [SigmaCompactSpace M] in
/-- The discs of a tube are stretched by a diffeomorphism of the manifold. -/
theorem exists_diffeomorph_stretch {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Ξ) ∧
      ∀ i t (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T i (t, ⟨α * w.re, β * w.im⟩) := by
  let c : ℝ → ℝ → ℝ := fun γ u => 1 + Real.smoothTransition u * (γ - 1)
  have hc : ∀ {γ : ℝ}, 0 < γ → ∀ u, 0 < c γ u := fun {γ} hγ u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    simp only [c]
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      linarith
    · nlinarith
  have hcs : ∀ γ, ContDiff ℝ ∞ (c γ) := fun γ =>
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  let Λ : ℝ → (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ) := fun u =>
    { toFun := fun p => (p.1, ⟨c α u * p.2.re, c β u * p.2.im⟩)
      map_add' := fun p q => Prod.ext rfl (Complex.ext (by simp; ring) (by simp; ring))
      map_smul' := fun r p => Prod.ext rfl (Complex.ext (by simp; ring) (by simp; ring)) }
  have hΛi : ∀ u, Injective (Λ u) := fun u p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Complex.ext_iff.1 h2
    exact Prod.ext h1 (Complex.ext (mul_left_cancel₀ (hc hα u).ne' h3)
      (mul_left_cancel₀ (hc hβ u).ne' h4))
  have hΓ : Knot.IsCoreFamily fun u p => Λ u p := by
    refine ⟨?_, fun u t w => rfl, fun u t => ?_, fun u p q h2 h1 => ?_, fun u p => ?_⟩
    · exact contDiff_snd.fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
        ((((hcs α).comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_snd.snd)).prodMk
          (((hcs β).comp contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd.snd))))
    · exact Prod.ext rfl (Complex.ext (by simp [Λ]) (by simp [Λ]))
    · obtain ⟨h3, h4⟩ := Complex.ext_iff.1 h2
      exact ⟨Complex.ext (mul_left_cancel₀ (hc hα u).ne' h3)
        (mul_left_cancel₀ (hc hβ u).ne' h4), h1⟩
    · have : fderiv ℝ (fun p => Λ u p) p = (Λ u).toContinuousLinearMap :=
        (Λ u).toContinuousLinearMap.hasFDerivAt.fderiv
      rw [this]
      exact hΛi u
  obtain ⟨Ξ, hΞo, hΞ⟩ := T.exists_diffeomorph_of_isCoreFamily fun _ => hΓ
  refine ⟨Ξ, hΞo, fun i t w hw => ?_⟩
  have := hΞ i (t, w) hw
  simpa [Λ, c] using this

/-- The thick disc of a knot with a null push lies in a ball with a given orientation; `V` are the
coordinates of the disc in the ball. -/
private theorem exists_positive_ball {V : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ} (hB : IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ B)
    (hBi : Injective B) (hBm : ∀ x, B x ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-1 : ℝ) 1)
    (hBρ : ∀ x, B ((Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection x) =
      ((B x).1, -(B x).2))
    (hV : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 11 / 10 → |p.2| ≤ 1 / 5 → B (V p) = p)
    (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    (h : HasNullPush fun p => T 0 (p.1, (p.2 : ℂ))) :
    ∃ (a b : ℝ) (i : EuclideanSpace ℝ (Fin 3) → M), 0 < a ∧ b ≠ 0 ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Injective i ∧
      (Manifold.Orientation.euclidean 3).Preserves o i ∧
      ∀ t ρ s : ℝ, |ρ - 1| ≤ 1 / 10 → |s| ≤ 1 / 5 →
        i (V (ρ • turnPoint t, s)) = T 0 (2 * Real.pi * t, ⟨a * (1 - ρ), b * s⟩) := by
  obtain ⟨a, b, e, ha, hb, he, hei, her⟩ := exists_thickDisc T h
  have hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ B) := fun x =>
    (hB x).comp _ _ (he (B x) (hBm x))
  have hii : Injective (e ∘ B) := fun x y hxy => hBi (hei (hBm x) (hBm y) hxy)
  have hVe : ∀ t ρ s : ℝ, |ρ - 1| ≤ 1 / 10 → |s| ≤ 1 / 5 → B (V (ρ • turnPoint t, s)) =
      (ρ • turnPoint t, s) ∧ ∀ s' : ℝ, |s'| ≤ 1 / 5 → e (ρ • turnPoint t, s') =
        T 0 (2 * Real.pi * t, ⟨a * (1 - ρ), b * s'⟩) := fun t ρ s hρ hs => by
    have hρ' := abs_le.1 hρ
    refine ⟨hV _ ?_ hs, fun s' hs' => her t ρ s' (by linarith [hρ'.1]) (by linarith [hρ'.2])
      (abs_lt.1 (by linarith))⟩
    rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg (by linarith [hρ'.1])]
    linarith [hρ'.2]
  rcases (Manifold.Orientation.euclidean 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    (isPreconnected_univ (α := EuclideanSpace ℝ (Fin 3))) (fun x _ => hi x) with hs | hs
  · refine ⟨a, b, e ∘ B, ha, hb.ne', hi, hii, fun x => hs x trivial, fun t ρ s h1 h2 => ?_⟩
    rw [comp_apply, (hVe t ρ s h1 h2).1, (hVe t ρ s h1 h2).2 s h2]
  set ρ₀ := (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection
  have hρ₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ρ₀ :=
    ρ₀.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  refine ⟨a, -b, (e ∘ B) ∘ ρ₀, ha, neg_ne_zero.2 hb.ne', fun x => (hρ₀ x).comp _ _ (hi _),
    hii.comp ρ₀.injective, fun x => ?_, fun t ρ s h1 h2 => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (o' := -Manifold.Orientation.euclidean 3) ?_
      (Manifold.Orientation.euclidean_reverses_reflection _ (by simp) x)
      ((hi _).contMDiffAt.mdifferentiableAt (by simp))
      ((hρ₀ x).contMDiffAt.mdifferentiableAt (by simp))
    exact Manifold.Orientation.preservesAt_neg_left_iff.2 (hs (ρ₀ x) trivial)
  · rw [comp_apply, comp_apply, hBρ, (hVe t ρ s h1 h2).1,
      (hVe t ρ s h1 h2).2 (-s) (by rwa [abs_neg]), neg_mul_comm]

/-- **Knots with null pushes correspond.**  Positive tubes whose parallels bound discs off the knots
correspond under a diffeomorphism of the manifold. -/
theorem exists_diffeomorph_of_hasNullPush [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {K K' : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {T' : Knot.Tube K'}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o)
    (h : HasNullPush fun p => T 0 (p.1, (p.2 : ℂ)))
    (h' : HasNullPush fun p => T' 0 (p.1, (p.2 : ℂ))) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Φ) ∧
      ∀ t (w : ℂ), ‖w‖ ≤ 1 → Φ (T 0 (t, w)) = T' 0 (t, w) := by
  obtain ⟨B, hB, hBi, hBm, hBρ, hBV⟩ := exists_ball_disc
  choose! V hV hBV using hBV
  obtain ⟨a, b, i, ha, hb, hi, hii, hio, hiT⟩ := exists_positive_ball hB hBi hBm hBρ hBV o T h
  obtain ⟨a', b', i', ha', hb', hi', hii', hio', hiT'⟩ :=
    exists_positive_ball hB hBi hBm hBρ hBV o T' h'
  obtain ⟨g, hgo, -, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o isOpen_univ
    isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hi hii hio
    (fun _ => trivial) hi' hii' hio' (fun _ => trivial)
  have hgT : ∀ t (w : ℂ), |w.re| ≤ a / 10 → |w.im| ≤ |b| / 5 →
      g (T 0 (t, w)) = T' 0 (t, ⟨a' / a * w.re, b' / b * w.im⟩) := fun t w h1 h2 => by
    have hρ : |(1 - w.re / a) - 1| ≤ 1 / 10 := by
      rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith
    have hs : |w.im / b| ≤ 1 / 5 := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hb)]
      linarith
    have hpi := Real.pi_pos
    have ht : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
    have hnorm : ‖((1 - w.re / a) • turnPoint (t / (2 * Real.pi)))‖ ≤ 11 / 10 := by
      have := abs_le.1 hρ
      rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have e1 := hg _ (hV (_, w.im / b) hnorm hs)
    rw [hiT _ _ _ hρ hs, hiT' _ _ _ hρ hs, ht] at e1
    have e2 : (⟨a * (1 - (1 - w.re / a)), b * (w.im / b)⟩ : ℂ) = w :=
      Complex.ext (by simp only; field_simp; exact sub_sub_cancel _ _) (by simp only; field_simp)
    have e3 : (⟨a' * (1 - (1 - w.re / a)), b' * (w.im / b)⟩ : ℂ) = ⟨a' / a * w.re, b' / b * w.im⟩ :=
      Complex.ext (by simp only; field_simp; exact sub_sub_cancel _ _) (by simp only; field_simp)
    rwa [e2, e3] at e1
  have hgK : ∀ t, g (K 0 t) = K' 0 t := fun t => by
    have h0 : (⟨a' / a * (0 : ℂ).re, b' / b * (0 : ℂ).im⟩ : ℂ) = 0 :=
      Complex.ext (by simp) (by simp)
    have := hgT t 0 (by rw [Complex.zero_re, abs_zero]; positivity)
      (by rw [Complex.zero_im, abs_zero]; positivity)
    rwa [h0, T.core, T'.core] at this
  have hsign : 0 < b' / b := by
    obtain rfl : K' = K.mapDiffeo g := Knot.Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      exact (hgK t).symm
    obtain ⟨φ, A, hφ, hdet, hev⟩ := Knot.Tube.exists_hasFDerivAt_transition T'
      (T.mapDiffeo g) hT' (hT.mapDiffeo (hgo o)) 0
    let Λ : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun w => ⟨a' / a * w.re, b' / b * w.im⟩
        map_add' := fun v w => Complex.ext (by simp; ring) (by simp; ring)
        map_smul' := fun r w => Complex.ext (by simp; ring) (by simp; exact mul_left_comm _ _ _) }
    have hφA : φ =ᶠ[𝓝 0] Λ.toContinuousLinearMap := by
      have h1 : ∀ᶠ w : ℂ in 𝓝 0, |w.re| < a / 10 := (Complex.continuous_re.abs.tendsto' 0 0
        (by simp)).eventually_lt_const (by positivity)
      have h2 : ∀ᶠ w : ℂ in 𝓝 0, |w.im| < |b| / 5 := (Complex.continuous_im.abs.tendsto' 0 0
        (by simp)).eventually_lt_const (by positivity)
      filter_upwards [hev, h1, h2] with w ⟨t, ht⟩ h1 h2
      exact T'.disc_eq_of_apply_eq (ht.symm.trans (hgT 0 w h1.le h2.le))
    have hA : A = Λ.toContinuousLinearMap :=
      hφ.unique (Λ.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq hφA)
    rw [hA] at hdet
    replace hdet : 0 < a' / a * (1 : ℂ).re * (b' / b * Complex.I.im) -
      b' / b * (1 : ℂ).im * (a' / a * Complex.I.re) := hdet
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      sub_zero] at hdet
    exact (pos_iff_pos_of_mul_pos hdet).1 (by positivity)
  set δ := min (a / 10) (|b| / 5)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨Ξ, hΞo, hΞ⟩ := exists_diffeomorph_stretch T hδ hδ
  obtain ⟨Ξ', hΞo', hΞ'⟩ := exists_diffeomorph_stretch T' (α := a' / a * δ) (β := b' / b * δ)
    (by positivity) (by positivity)
  refine ⟨Ξ.trans (g.trans Ξ'.symm), fun o => ?_, fun t w hw => ?_⟩
  · exact (hΞo o).diffeomorph_trans ((hgo o).diffeomorph_trans (hΞo' o).diffeomorph_symm)
  · change Ξ'.symm (g (Ξ (T 0 (t, w)))) = _
    have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
    have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
    rw [hΞ 0 t w hw, hgT, ← Ξ'.symm_apply_apply (T' 0 (t, w)), hΞ' 0 t w hw, mul_assoc, mul_assoc]
    · rw [abs_mul, abs_of_pos hδ]
      nlinarith [min_le_left (a / 10) (|b| / 5), abs_nonneg w.re]
    · rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_of_le_one_right hδ.le him).trans (min_le_right (a / 10) (|b| / 5))

end FurtherProofs.ContactClass
