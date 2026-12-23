/-
The turns of lifts along round circles in a disc of a surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundBand
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.GraphTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SurfaceTurn

/-!
# Turns along round circles

In a disc of the surface the normal coordinate of the horizontal vector of the plane is a function
without zeros on the domain of a lift.  Along a round circle the velocity turns once more against
the lift, with the sign of the field.  So a lift has the turns along the sides of a round band
exactly when this function turns no times along the outer side and twice the other way along the
inner one.

## Main definitions

* `FloerAnalysis.SpinClass.discVel`: a vector of the plane at the surface, in a trivialisation.

## Main results

* `FloerAnalysis.SpinClass.winds_normal_discVel`: turns of a moving vector against a lift.
* `FloerAnalysis.SpinClass.hasSideTurns_roundBand_iff`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function ComplexConjugate PoleDegree EulerVect FloerAnalysis.Isotopy
  FloerAnalysis.HS

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

/-- The normal coordinates of two vectors have the sign of their determinant with the vector of
the spinor. -/
theorem exists_im_normal_eq {v : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y Z, (conj (normal s Y) * normal s Z).im = c * triple v Y Z := by
  set N := Complex.normSq s.1 + Complex.normSq s.2 with hN
  have hN0 : 0 < N := normSq_add_pos hs
  have hl : 0 < len v := len_pos hv
  refine ⟨N * (N / len v), mul_pos hN0 (div_pos hN0 hl), fun Y Z => ?_⟩
  have hnorth : spinorRotation s (1, 0) = (N / len v) • v := by
    have h1 := spinorRotation_north h
    rw [← hN] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have htriple : triple (spinorRotation s (1, 0)) Y Z = N / len v * triple v Y Z := by
    rw [hnorth]
    simp [triple]
    ring
  rw [mul_assoc, ← htriple, hN, spinorRotation_apply]
  simp only [normal_eq, triple, Complex.normSq_apply]
  simp [sq]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  (ι : S → M) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (ψ : ℂ → S)

/-- The image of a vector of the plane in a disc of the surface. -/
def discVel (z : ℂ) : ℂ →ₗ[ℝ] ℝ × ℂ :=
  (L (ι (ψ z))).comp ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (ψ z)).toLinearMap.comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z).toLinearMap)

variable {ι L ψ} [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] {O : Set ℂ}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hψ : BP.IsDisc ψ O)

include hι hψ

/-- The side of a field in a disc is its side on the surface. -/
theorem discVel_sign {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u) {z : ℂ} (hz : z ∈ O) :
    0 < (τ : ℝ) * triple (L (ι (ψ z)) (w (ι (ψ z)))) (discVel ι L ψ z 1)
      (discVel ι L ψ z Complex.I) := by
  set φ := chartAt ℂ (ψ z)
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z
  set K : ℂ →ₗ[ℝ] ℝ × ℂ := (L (ι (ψ z))).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (ψ z)).toLinearMap
  have hc : ∀ c, K c = chartVel ι L φ (φ (ψ z)) c :=
    fun c => (chartVel_self ι L hι (ψ z) c).symm
  have hA : ∀ v, discVel ι L ψ z v = K (A v) := fun v => rfl
  rw [hA, hA, triple_change, hc, hc, ← det_eq_im]
  refine (mul_pos (hψ.det_pos z hz) (hsign _ _ (mem_chart_target ℂ (ψ z)))).trans_eq ?_
  rw [surfaceTriple, φ.left_inv (mem_chart_source ℂ _)]
  show A.det * _ = _
  ring

include hLc

/-- The image of a fixed vector is continuous on the disc. -/
theorem continuousOn_discVel (v : ℂ) : ContinuousOn (fun z => discVel ι L ψ z v) O := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (ι ∘ ψ) O := hι.comp_contMDiffOn hψ.contMDiffOn
  have hvec : Continuous fun z : ℂ =>
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, v) : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have ht := hc.continuousOn_tangentMapWithin (by simp) hψ.isOpen.uniqueMDiffOn
  have hmaps : MapsTo (fun z : ℂ =>
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, v) : TangentBundle 𝓘(ℝ, ℂ) ℂ)) O
      (Bundle.TotalSpace.proj ⁻¹' O) := fun z hz => hz
  have hall := hLc.comp_continuousOn (ht.comp hvec.continuousOn hmaps)
  refine hall.congr fun z hz => ?_
  show discVel ι L ψ z v = L (ι (ψ z)) (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ ψ) O z v)
  rw [mfderivWithin_of_isOpen hψ.isOpen hz,
    mfderiv_comp z ((hι _).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt hz)]
  rfl

/-- **A moving vector against a lift.** -/
theorem winds_normal_discVel {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {P : Set M} {r : M → ℂ × ℂ} (hr : ContinuousOn r P)
    (hrp : ∀ q ∈ P, IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0)
    {ζ v : ℝ → ℂ} (hζ : Continuous ζ) (hζO : ∀ t, ζ t ∈ O) (hζP : ∀ t, ι (ψ (ζ t)) ∈ P)
    (hv : Continuous v) (hv0 : ∀ t, v t ≠ 0) (hζp : Periodic ζ (2 * π))
    (hvp : Periodic v (2 * π)) {n j : ℤ}
    (hn : Winds (fun t => normal (r (ι (ψ (ζ t)))) (discVel ι L ψ (ζ t) 1)) n) (hj : Winds v j) :
    Winds (fun t => normal (r (ι (ψ (ζ t)))) (discVel ι L ψ (ζ t) (v t))) (n + τ * j) := by
  set s : ℝ → ℂ × ℂ := fun t => r (ι (ψ (ζ t)))
  set a : ℝ → ℂ := fun t => normal (s t) (discVel ι L ψ (ζ t) 1)
  set b : ℝ → ℂ := fun t => normal (s t) (discVel ι L ψ (ζ t) Complex.I)
  have hab : ∀ t, 0 < (τ : ℝ) * (conj (a t) * b t).im := fun t => by
    have hw := discVel_sign hι hψ hsign (w := w) (hζO t)
    have hne : L (ι (ψ (ζ t))) (w (ι (ψ (ζ t)))) ≠ 0 := fun e => by
      rw [e] at hw
      simp [triple] at hw
    obtain ⟨c, hc, he⟩ := exists_im_normal_eq hne (hrp _ (hζP t)).1 (hrp _ (hζP t)).2
    rw [he, mul_left_comm]
    exact mul_pos hc hw
  have hsc : Continuous s := hr.comp_continuous
    (hι.continuous.comp (hψ.contMDiffOn.continuousOn.comp_continuous hζ hζO)) hζP
  have hd : ∀ u : ℂ, Continuous fun t => normal (s t) (discVel ι L ψ (ζ t) u) := fun u => by
    have hD : Continuous fun t => discVel ι L ψ (ζ t) u :=
      ContinuousOn.comp_continuous (g := fun z => discVel ι L ψ z u)
        (continuousOn_discVel hι hLc hψ u) hζ hζO
    exact continuous_normal.comp (f := fun t => (s t, discVel ι L ψ (ζ t) u)) (hsc.prodMk hD)
  have hac : Continuous a := hd 1
  have hbc : Continuous b := hd Complex.I
  have hdec : ∀ t, normal (s t) (discVel ι L ψ (ζ t) (v t)) =
      ((v t).re : ℂ) * a t + ((v t).im : ℂ) * b t := fun t => by
    conv_lhs => rw [show v t = (v t).re • (1 : ℂ) + (v t).im • Complex.I by simp]
    rw [map_add, map_smul, map_smul, normal_add, normal_smul, normal_smul]
  have hap : Periodic a (2 * π) := fun t => by simp only [a, s, hζp t]
  have hbp : Periodic b (2 * π) := fun t => by simp only [b, s, hζp t]
  -- straighten the image of `i` to the one of `1` turned
  set G : ℝ → ℝ → ℂ := fun l t => ((v t).re : ℂ) * a t +
    ((v t).im : ℂ) * ((l : ℂ) * b t + ((1 - l : ℝ) : ℂ) * ((τ : ℂ) * Complex.I * a t))
  have hG0 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, G l t ≠ 0 := fun l hl t e => by
    have e1 := congrArg (fun c => (τ : ℝ) * (conj (a t) * c).im) e
    have hcalc : (τ : ℝ) * (conj (a t) * G l t).im = (v t).im *
        (l * ((τ : ℝ) * (conj (a t) * b t).im) +
          (1 - l) * ((τ : ℝ) * τ * Complex.normSq (a t))) := by
      simp [G, Complex.normSq_apply]
      ring
    simp only [mul_zero, Complex.zero_im] at e1
    rw [hcalc] at e1
    have ha0 : a t ≠ 0 := fun e0 => by simpa [e0] using hab t
    have hτ2 : (τ : ℝ) * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    rw [hτ2, one_mul] at e1
    have hpos : 0 < l * ((τ : ℝ) * (conj (a t) * b t).im) + (1 - l) * Complex.normSq (a t) := by
      rcases hl.1.eq_or_lt with h | h
      · subst h
        simpa using Complex.normSq_pos.2 ha0
      · nlinarith [mul_pos h (hab t), mul_nonneg (sub_nonneg.2 hl.2) (Complex.normSq_nonneg (a t))]
    have him : (v t).im = 0 := (mul_eq_zero.1 e1).resolve_right hpos.ne'
    have e2 : ((v t).re : ℂ) * a t = 0 := by simpa [G, him] using e
    refine hv0 t (Complex.ext ?_ him)
    simpa [ha0] using e2
  have hturn : Winds (fun t => ((v t).re : ℂ) + (v t).im * ((τ : ℂ) * Complex.I)) (τ * j) := by
    rcases hτ with rfl | rfl
    · simpa [Complex.re_add_im] using hj
    · convert hj.conj using 1
      · funext t
        apply Complex.ext <;> simp
      · ring
  have h0 : Winds (G 0) (n + τ * j) := by
    convert hn.mul hturn using 1
    funext t
    simp only [G, a, s]
    push_cast
    ring
  have h1 := winds_of_homotopy (G := G) (Continuous.continuousOn (by fun_prop)) hG0
    (fun l _ t => by simp only [G, hvp t, hap t, hbp t]) h0
  convert h1 using 1
  funext t
  rw [show normal (r (ι (ψ (ζ t)))) _ = _ from hdec t]
  simp [G]

omit hι hLc hψ in
/-- The velocities of the coordinates of a round circle. -/
theorem exists_hasFDerivAt_roundPoint {k R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (t y : ℝ) :
    ∃ d : ℝ, 0 < d ∧ fderiv ℝ (roundPoint k R δ) (t, y) (1, 0) =
        Complex.I * (roundRadius R δ y * rim t) ∧
      fderiv ℝ (roundPoint k R δ) (t, y) (0, 1) = d * rim t := by
  have hd : DifferentiableAt ℝ (roundPoint k R δ) (t, y) :=
    (contDiff_roundPoint hR).differentiable (by simp) _
  have hq : (δ * y) ^ 2 < R ^ 2 + (δ * y) ^ 2 := by nlinarith [pow_pos hR 2]
  have hsq : 0 < R ^ 2 + (δ * y) ^ 2 := lt_of_le_of_lt (sq_nonneg _) hq
  set Q := Real.sqrt (R ^ 2 + (δ * y) ^ 2)
  have hQ : |δ * y| < Q :=
    (Real.sqrt_sq_eq_abs _).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hq)
  have hQ0 : 0 < Q := (abs_nonneg _).trans_lt hQ
  refine ⟨δ * ((Q + δ * y) / Q),
    mul_pos hδ (div_pos (by linarith [neg_abs_le (δ * y)]) hQ0), ?_, ?_⟩
  · have h1 : HasDerivAt (fun u : ℝ => roundPoint k R δ (u, y))
        (Complex.I * (roundRadius R δ y * rim t)) t := by
      have h := ((((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_mul
        (roundRadius R δ y : ℂ)).const_add (k : ℂ)
      refine h.congr_deriv ?_
      simp [rim]
      ring
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      rfl).unique h1
  · have hρ : HasDerivAt (fun u : ℝ => roundRadius R δ u) (δ * ((Q + δ * y) / Q)) y := by
      have e1 : HasDerivAt (fun u : ℝ => δ * u) δ y := by
        simpa using (hasDerivAt_id y).const_mul δ
      refine (e1.add (((e1.pow 2).const_add (R ^ 2)).sqrt hsq.ne')).congr_deriv ?_
      simp only [Pi.pow_apply]
      rw [show Real.sqrt (R ^ 2 + (δ * y) ^ 2) = Q from rfl]
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      field_simp
    have h1 : HasDerivAt (fun u : ℝ => roundPoint k R δ (t, u))
        ((δ * ((Q + δ * y) / Q) : ℝ) * rim t) y := by
      have h := (hρ.ofReal_comp.mul_const (rim t)).const_add (k : ℂ)
      exact h
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
      rfl).unique h1

omit [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] hι hLc in
/-- The velocities of a round band in the disc. -/
theorem bandVel_roundBand {k R δ : ℝ} (hR : 0 < R)
    (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y) ∈ O) {p : ℝ × ℝ} (hp : |p.2| < 1) (v : ℝ × ℝ) :
    bandVel ι L (roundBand ψ k R δ) p v =
      discVel ι L ψ (roundPoint k R δ p) (fderiv ℝ (roundPoint k R δ) p v) := by
  have hz : roundPoint k R δ p ∈ O := hO p.1 p.2 (by linarith)
  have hev : roundBand ψ k R δ =ᶠ[𝓝 p] ψ ∘ roundPoint k R δ := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
      (show p ∈ {q : ℝ × ℝ | |q.2| < 1} from hp)] with q hq
    simp [roundBand, heightClamp_of_abs_le (le_of_lt (show |q.2| < 1 from hq))]
  have hd : DifferentiableAt ℝ (roundPoint k R δ) p :=
    (contDiff_roundPoint hR).differentiable (by simp) _
  have hderiv : bandDeriv (roundBand ψ k R δ) p v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (roundPoint k R δ p) (fderiv ℝ (roundPoint k R δ) p v) := by
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (roundBand ψ k R δ) p v = _
    rw [hev.mfderiv_eq, mfderiv_comp p (hψ.mdifferentiableAt hz) hd.mdifferentiableAt,
      mfderiv_eq_fderiv]
    rfl
  have hpt : roundBand ψ k R δ p = ψ (roundPoint k R δ p) := hev.eq_of_nhds
  have key : ∀ x y : S, x = y → ∀ c : ℂ,
      L (ι x) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x c) = L (ι y) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι y c) := by
    rintro x y rfl c
    rfl
  unfold bandVel
  rw [hderiv]
  exact key _ _ hpt _

/-- **The sides of a round band.**  A lift has the turns along the sides of a round band when the
normal coordinate of the horizontal vector turns no times along the outer and twice the other way
along the inner side. -/
theorem hasSideTurns_roundBand_iff {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {k R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y) ∈ O)
    {ξ : ℤ} (hξ1 : ξ = 1 ∨ ξ = -1)
    (hξ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) *
      triple (L (ι (roundBand ψ k R δ p)) (w (ι (roundBand ψ k R δ p))))
        (bandVel ι L (roundBand ψ k R δ) p (1, 0)) (bandVel ι L (roundBand ψ k R δ) p (0, 1)))
    {d : ℝ} (hd : |d| < 1) {P : Set M} {r : M → ℂ × ℂ} (hr : ContinuousOn r P)
    (hrp : ∀ q ∈ P, IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0)
    (hP : ∀ t : ℝ, ∀ s : ℤ, s = 1 ∨ s = -1 → ι (ψ (roundPoint k R δ (t, s * d))) ∈ P) :
    HasSideTurns ι L (roundBand ψ k R δ) ξ d r ↔ ∀ s : ℤ, s = 1 ∨ s = -1 →
      Winds (fun t => normal (r (ι (ψ (roundPoint k R δ (t, s * d)))))
        (discVel ι L ψ (roundPoint k R δ (t, s * d)) 1)) ((s - 1) * τ) := by
  have hpt : ∀ p : ℝ × ℝ, |p.2| < 1 → roundBand ψ k R δ p = ψ (roundPoint k R δ p) := fun p hp => by
    simp [roundBand, heightClamp_of_abs_le hp.le]
  -- the side of the band
  have hξτ : ξ = -τ := by
    obtain ⟨e, he, h1, h2⟩ := exists_hasFDerivAt_roundPoint (k := k) hR hδ 0 0
    have h := hξ (0, 0) (by simp)
    rw [bandVel_roundBand hψ hR hO (by simp), bandVel_roundBand hψ hR hO (by simp), h1, h2,
      triple_change] at h
    have hs := discVel_sign hι hψ hsign (w := w) (hO 0 0 (by norm_num))
    have key : ∀ x y : S, x = y → L (ι x) (w (ι x)) = L (ι y) (w (ι y)) := by
      rintro x y rfl
      rfl
    rw [key _ _ (hpt (0, 0) (by simp))] at h
    have him : (conj (Complex.I * (roundRadius R δ 0 * rim 0)) * ((e : ℂ) * rim 0)).im < 0 := by
      have : rim 0 = 1 := by simp [rim]
      simp [this]
      exact mul_pos (roundRadius_pos hR 0) he
    have hneg : (ξ : ℝ) * τ < 0 := by
      by_contra hge
      rcases hξ1 with rfl | rfl <;> rcases hτ with rfl | rfl <;> push_cast at hge h hs <;>
        first | (norm_num at hge; done) | nlinarith
    rcases hξ1 with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num at hneg <;> norm_num
  subst hξτ
  refine forall₂_congr fun s hs => ?_
  have hsd : |(s : ℝ) * d| < 1 := by rcases hs with rfl | rfl <;> simpa using hd
  set ζ : ℝ → ℂ := fun t => roundPoint k R δ (t, s * d)
  set v : ℝ → ℂ := fun t => Complex.I * (roundRadius R δ (s * d) * rim t)
  have hvel : ∀ t : ℝ, normal (r (ι (roundBand ψ k R δ (t, s * d))))
      (bandVel ι L (roundBand ψ k R δ) (t, s * d) (1, 0)) =
        normal (r (ι (ψ (ζ t)))) (discVel ι L ψ (ζ t) (v t)) := fun t => by
    rw [bandVel_roundBand hψ hR hO hsd, hpt _ hsd]
    obtain ⟨_, -, h1, -⟩ := exists_hasFDerivAt_roundPoint (k := k) hR hδ t (s * d)
    rw [h1]
  rw [show (fun t => normal (r (ι (roundBand ψ k R δ (t, s * d))))
    (bandVel ι L (roundBand ψ k R δ) (t, s * d) (1, 0))) = _ from funext hvel]
  have hζc : Continuous ζ :=
    (contDiff_roundPoint hR).continuous.comp (continuous_id.prodMk continuous_const)
  have hζO : ∀ t, ζ t ∈ O := fun t => hO _ _ (by linarith)
  have hζp : Periodic ζ (2 * π) := fun t => roundPoint_add_period t _
  have hv0 : ∀ t, v t ≠ 0 := fun t => by
    simp [v, rim, (roundRadius_pos (δ := δ) hR ((s : ℝ) * d)).ne', Complex.exp_ne_zero]
  have hvp : Periodic v (2 * π) := fun t => by simp only [v, periodic_rim t]
  have hv : Winds v 1 := by
    have hc : Winds (fun _ : ℝ => Complex.I * roundRadius R δ (s * d)) 0 :=
      ⟨fun _ => Complex.log (Complex.I * roundRadius R δ (s * d)), continuous_const,
        fun _ => Complex.exp_log (by simp [(roundRadius_pos (δ := δ) hR ((s : ℝ) * d)).ne']),
        by simp⟩
    convert hc.mul winds_rim using 1 <;> simp [v, mul_assoc]
  have hrc : Continuous fun t => r (ι (ψ (ζ t))) := ContinuousOn.comp_continuous (g := r) hr
    (hι.continuous.comp (hψ.contMDiffOn.continuousOn.comp_continuous hζc hζO)) fun t => hP t s hs
  have hDc : Continuous fun t => discVel ι L ψ (ζ t) 1 :=
    ContinuousOn.comp_continuous (g := fun z => discVel ι L ψ z 1)
      (continuousOn_discVel hι hLc hψ 1) hζc hζO
  have hsc : Continuous fun t => normal (r (ι (ψ (ζ t)))) (discVel ι L ψ (ζ t) 1) :=
    continuous_normal.comp (f := fun t => (r (ι (ψ (ζ t))), discVel ι L ψ (ζ t) 1)) (hrc.prodMk hDc)
  obtain ⟨n, hn⟩ := exists_winds hsc (fun t => by
    have hw := discVel_sign hι hψ hsign (w := w) (hζO t)
    refine normal_ne_zero (fun e => ?_) (hrp _ (hP t s hs)).1 (hrp _ (hP t s hs)).2
      (ne_smul_of_triple_ne_zero (Y := discVel ι L ψ (ζ t) Complex.I) fun e => ?_)
    · change L (ι (ψ (ζ t))) (w (ι (ψ (ζ t)))) = 0 at e
      rw [e] at hw
      simp [triple] at hw
    · change triple (L (ι (ψ (ζ t))) (w (ι (ψ (ζ t))))) _ _ = 0 at e
      rw [e, mul_zero] at hw
      exact lt_irrefl _ hw)
    (fun t => by simp only [hζp t])
  have hfull := winds_normal_discVel hι hLc hψ hτ hsign hr hrp hζc hζO (fun t => hP t s hs)
    (by fun_prop [rim]) hv0 hζp hvp hn hv
  constructor
  · intro h
    have := hfull.unique h
    rwa [show (s - 1) * τ = n by linarith]
  · intro h
    have := hn.unique h
    rw [show -(s * -τ) = n + τ * 1 by linarith]
    exact hfull

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
