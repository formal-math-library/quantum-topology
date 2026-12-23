/-
The angles in a ring of a Heegaard surface around an upper circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LowerWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedZeros
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SaddleTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.TurnLift

/-!
# Angles in a ring around an upper circle

A periodic map of a strip of the plane covers a ring of the surface, and the real line runs along an
upper circle. Off the zeros of the combing, which are the multiples of the period, the images of all
directions have continuous angles against the combing, and the normal has a continuous angle in the
plane of the last two vectors of the frame. On one side of the circle both grow along the period by
the rotation of the circle, with half a turn more and half a turn less.

## Main definitions

* `slitStrip a b`: the strip, slit on one side of the real line.
* `normalDet F h G z`: the orientation of the images of the coordinate directions and of the normal.

## Main results

* `exists_ringTurn`: the angles and their growth.
-/

open Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The conjugate function has the opposite angle. -/
theorem IsAngleOn.conj {X : Type*} [TopologicalSpace X] {f : X → ℂ} {a : X → ℝ} {S : Set X}
    (h : IsAngleOn f a S) : IsAngleOn (fun x => conj (f x)) (fun x => -a x) S :=
  ⟨h.continuousOn.neg, fun x hx => (h.isAngle x hx).neg_right⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ}
  {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The strip of the points whose imaginary part is between `a` and `b`, with `a < 0 < b`, slit
along the vertical lines above the multiples of `2π`, of which one piece is kept on the upper
side. -/
def slitStrip (a b : ℝ) : Set ℂ := {z | z.im ∈ Ioo a b ∧ (z.im < 0 ∨ z.re ∈ Ioo 0 (2 * π))}

theorem isOpen_slitStrip (a b : ℝ) : IsOpen (slitStrip a b) :=
  (isOpen_Ioo.preimage Complex.continuous_im).inter
    ((isOpen_Iio.preimage Complex.continuous_im).union (isOpen_Ioo.preimage Complex.continuous_re))

/-- The strip is star-shaped. -/
theorem starConvex_slitStrip {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    StarConvex ℝ (⟨π, a / 2⟩ : ℂ) (slitStrip a b) ∧ (⟨π, a / 2⟩ : ℂ) ∈ slitStrip a b := by
  have h1 : (⟨π, a / 2⟩ : ℂ).im ∈ Ioo a b := ⟨by simp; linarith, by simp; linarith⟩
  have h2 : (⟨π, a / 2⟩ : ℂ).im < 0 := by simp; linarith
  have h3 : (⟨π, a / 2⟩ : ℂ).re ∈ Ioo 0 (2 * π) :=
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  refine ⟨?_, h1, .inl h2⟩
  have him {s : Set ℝ} (hs : Convex ℝ s) : Convex ℝ (Complex.im ⁻¹' s) :=
    hs.is_linear_preimage Complex.imLm.isLinear
  exact ((him (convex_Ioo a b)).starConvex h1).inter (((him (convex_Iio 0)).starConvex h2).union
    (((convex_Ioo 0 (2 * π)).is_linear_preimage Complex.reLm.isLinear).starConvex h3))

/-- The orientation of the images of the two coordinate directions of the plane and of the normal of
the surface `h = 0`, in the frame `F`. -/
def normalDet (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ)
    (G : ℂ → M) (z : ℂ) : ℝ :=
  frameGradient F h (G z) 0 * (frameImage F G 1 z 1 * frameImage F G Complex.I z 2 -
      frameImage F G 1 z 2 * frameImage F G Complex.I z 1) -
    frameGradient F h (G z) 1 * (frameImage F G 1 z 0 * frameImage F G Complex.I z 2 -
      frameImage F G 1 z 2 * frameImage F G Complex.I z 0) +
    frameGradient F h (G z) 2 * (frameImage F G 1 z 0 * frameImage F G Complex.I z 1 -
      frameImage F G 1 z 1 * frameImage F G Complex.I z 0)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The chain rule** for the images of vectors, in a frame. -/
theorem frameImage_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : E → M} {K : E' → M} {q : E' → E} {x : E'}
    {L : E' →L[ℝ] E} (hG : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) G (q x)) (hq : HasFDerivAt q L x)
    (hK : K =ᶠ[𝓝 x] G ∘ q) (w : E') : frameImage F K w x = frameImage F G (L w) (q x) := by
  have h1 := ((hG.hasMFDerivAt.comp x hq.hasMFDerivAt).congr_of_eventuallyEq hK).mfderiv
  have h2 : ∀ {p p' : M}, p = p' → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F p).symm w = (F p').symm w := by
    rintro p _ rfl w
    rfl
  refine (h2 hK.eq_of_nhds _).trans (congrArg (F (G (q x))).symm ?_)
  exact congrArg (fun L : E' →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w) h1

/-- The directions against the combing of the images of a vector are continuous. -/
theorem continuousAt_combingTurn_frameImage (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {G : ℂ → M} {z : ℂ} (hG : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 G z) (w : ℂ) :
    ContinuousAt (fun z => combingTurn F h (G z) (frameImage F G w z)) z := by
  have h1 : ∀ i : Fin 3, ContinuousAt (fun z => frameImage F G w z i) z := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp (continuousAt_frameImage hF hG w)
  have h2 : ∀ i : Fin 3, ContinuousAt (fun z => frameGradient F h (G z) i) z := fun i =>
    (continuous_frameGradient hF hh i).continuousAt.comp hG.continuousAt
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (((h1 0).mul (ContinuousAt.sqrt (tendsto_finsetSum _ fun i _ => ((h2 i).pow 2).tendsto))).prodMk
      (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))))

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The normal and a tangent vector**, both seen from the combing. -/
theorem mul_eq_conj_combingTurn {p : M} {V : EuclideanSpace ℝ (Fin 3)}
    (hV : ∑ i, V i * frameGradient F h p i = 0) (h0 : 0 < frameGradient F h p 0) :
    (⟨frameGradient F h p 1, frameGradient F h p 2⟩ : ℂ) *
        (V 0 * (⟨frameGradient F h p 1, -frameGradient F h p 2⟩ /
          ((√(∑ i, frameGradient F h p i ^ 2) + frameGradient F h p 0 : ℝ) : ℂ)) -
            ⟨V 1, -V 2⟩) = conj (combingTurn F h p V) := by
  set S := √(∑ i, frameGradient F h p i ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S * S = frameGradient F h p 0 ^ 2 + frameGradient F h p 1 ^ 2 +
      frameGradient F h p 2 ^ 2 := by
    rw [hS, Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hV
  have h1 : ((S + frameGradient F h p 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h2 : (⟨frameGradient F h p 1, frameGradient F h p 2⟩ : ℂ) *
      (⟨frameGradient F h p 1, -frameGradient F h p 2⟩ /
        ((S + frameGradient F h p 0 : ℝ) : ℂ)) = ((S - frameGradient F h p 0 : ℝ) : ℂ) := by
    rw [mul_div_assoc', div_eq_iff h1, ← Complex.ofReal_mul]
    apply Complex.ext
    · rw [Complex.ofReal_re, Complex.mul_re]
      linear_combination -hS2
    · rw [Complex.ofReal_im, Complex.mul_im]
      ring
  rw [mul_sub, mul_left_comm, h2, combingTurn, ← hS]
  apply Complex.ext
  · simp
    linear_combination -hV
  · simp
    ring

/-- Near a zero of the combing where the first vector of the frame points to the upper side, the
normal and the image of a vector, both seen from the combing, differ by a factor without zeros. -/
theorem exists_normalFactor (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {G : ℂ → M}
    {z₀ : ℂ} (hG : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 G z₀) (hGh : ∀ᶠ z in 𝓝 z₀, h (G z) = 0)
    (hz : IsCombingZero F h (G z₀)) (h0 : 0 < frameGradient F h (G z₀) 0) {w : ℂ}
    (hw : frameImage F G w z₀ 1 = 0 → frameImage F G w z₀ 2 ≠ 0) :
    ∃ Z : ℂ → ℂ, (∀ᶠ z in 𝓝 z₀, ContinuousAt Z z) ∧ Z z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, (⟨frameGradient F h (G z) 1, frameGradient F h (G z) 2⟩ : ℂ) * Z z =
        conj (combingTurn F h (G z) (frameImage F G w z)) := by
  have hG1 : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 G z :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hG
  have hN {z : ℂ} (hz : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 G z) (i : Fin 3) :
      ContinuousAt (fun z => frameGradient F h (G z) i) z :=
    (continuous_frameGradient hF hh i).continuousAt.comp hz.continuousAt
  have hpos : ∀ᶠ z in 𝓝 z₀, 0 < frameGradient F h (G z) 0 :=
    continuousAt_const.eventually_lt (hN hG 0) h0
  refine ⟨fun z => frameImage F G w z 0 * (⟨frameGradient F h (G z) 1, -frameGradient F h (G z) 2⟩ /
    ((√(∑ i, frameGradient F h (G z) i ^ 2) + frameGradient F h (G z) 0 : ℝ) : ℂ)) -
      ⟨frameImage F G w z 1, -frameImage F G w z 2⟩, ?_, fun h1 => ?_, ?_⟩
  · filter_upwards [hG1, hpos] with z hz hz0
    have hV (i : Fin 3) : ContinuousAt (fun z => frameImage F G w z i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
        (continuousAt_frameImage hF hz w)
    have hmk {f g : ℂ → ℝ} (hf : ContinuousAt f z) (hg : ContinuousAt g z) :
        ContinuousAt (fun z => (⟨f z, g z⟩ : ℂ)) z :=
      Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hf.prodMk hg)
    exact ((Complex.continuous_ofReal.continuousAt.comp (hV 0)).mul
      ((hmk (hN hz 1) (hN hz 2).neg).div (Complex.continuous_ofReal.continuousAt.comp
        ((ContinuousAt.sqrt (tendsto_finsetSum _ fun i _ => ((hN hz i).pow 2).tendsto)).add
          (hN hz 0))) (Complex.ofReal_ne_zero.2
            (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hz0).ne'))).sub (hmk (hV 1) (hV 2).neg)
  · beta_reduce at h1
    rw [hz.1, hz.2, neg_zero, show (⟨0, 0⟩ : ℂ) = 0 from rfl, zero_div, mul_zero, zero_sub,
      neg_eq_zero] at h1
    exact hw (congrArg Complex.re h1) (neg_eq_zero.1 (congrArg Complex.im h1))
  · filter_upwards [hG1, hpos, eventually_eventually_nhds.2 hGh] with z hz hz0 hzh
    refine mul_eq_conj_combingTurn ?_ hz0
    rw [← fderiv_comp_eq_sum (hh.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp))]
    have h1 : h ∘ G =ᶠ[𝓝 z] fun _ => 0 := hzh
    rw [h1.fderiv_eq]
    simp

/-- **The turns of a ring** around an upper circle. -/
theorem exists_ringTurn [T2Space M] {β : Fin g → Circle → M} (hF : HasLooseFan o h 1 β χ F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : Continuous χ) {m : Fin g}
    (hoff : ∀ v, ‖v‖ ≤ 1 → χ v ≠ β m 1) {θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hu : IsUpperCircle o F h (β m) θ ϑ ψ ψ₀) {G : ℂ → M} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hG : ∀ z : ℂ, z.im ∈ Ioo a b → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ G z ∧ h (G z) = 0 ∧
      0 < normalDet F h G z ∧ (IsCombingZero F h (G z) → ∃ n : ℤ, z = (2 * π * n : ℝ)))
    (hper : ∀ z, G (z + (2 * π : ℝ)) = G z) (hc : ∀ x : ℝ, G x = β m (Circle.exp x)) :
    ∃ (Λ : ℂ → ℝ → ℝ) (Ψ : ℂ → ℝ),
      IsTurnLift (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z (1 : ℂ)))
        (fun z => turnVector F h (G z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z Complex.I)) Λ (slitStrip a b) ∧
      IsAngleOn (fun z => (⟨frameGradient F h (G z) 1, frameGradient F h (G z) 2⟩ : ℂ)) Ψ
        (slitStrip a b) ∧
      (∀ z : ℂ, z.im ∈ Ioo a 0 → (∀ φ, Λ (z + (2 * π : ℝ)) φ = Λ z φ + (θ + 1 / 2)) ∧
        Ψ (z + (2 * π : ℝ)) = Ψ z + (θ - 1 / 2)) ∧
      ∀ x : ℝ, x ∈ Ioo 0 (2 * π) → Λ x 0 = ϑ x ∧ Ψ x = ψ x := by
  obtain ⟨hFr, -⟩ := hF.exists_isSidePinned
  obtain ⟨⟨-, hϑc, hψc, hang, hϑ0, hϑ1, hψ0, hψ1, -, hN1, hN2, hN0⟩, ⟨m₀, hm₀⟩, -⟩ := hu
  let X : ℂ → ℂ := fun z => combingTurn F h (G z) (frameImage F G 1 z)
  let Y : ℂ → ℂ := fun z => combingTurn F h (G z) (frameImage F G Complex.I z)
  let n : ℂ → ℂ := fun z => ⟨frameGradient F h (G z) 1, frameGradient F h (G z) 2⟩
  change ∃ (Λ : ℂ → ℝ → ℝ) (Ψ : ℂ → ℝ), IsTurnLift X Y Λ (slitStrip a b) ∧
    IsAngleOn n Ψ (slitStrip a b) ∧ _
  -- the strip
  have hS : IsOpen {z : ℂ | z.im ∈ Ioo a b} := isOpen_Ioo.preimage Complex.continuous_im
  have hG1 (z : ℂ) (hz : z.im ∈ Ioo a b) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 G z :=
    (hG z hz).1.of_le (by simp)
  have hGd (z : ℂ) (hz : z.im ∈ Ioo a b) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) G z :=
    (hG1 z hz).mdifferentiableAt (by simp)
  have hXc (z : ℂ) (hz : z.im ∈ Ioo a b) : ContinuousAt X z :=
    continuousAt_combingTurn_frameImage hFr hh (hG1 z hz) 1
  have hYc (z : ℂ) (hz : z.im ∈ Ioo a b) : ContinuousAt Y z :=
    continuousAt_combingTurn_frameImage hFr hh (hG1 z hz) Complex.I
  have hNc (z : ℂ) (hz : z.im ∈ Ioo a b) (i : Fin 3) :
      ContinuousAt (fun z => frameGradient F h (G z) i) z :=
    (continuous_frameGradient hFr hh i).continuousAt.comp (hG1 z hz).continuousAt
  have hnc (z : ℂ) (hz : z.im ∈ Ioo a b) : ContinuousAt n z :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.comp ((hNc z hz 1).prodMk (hNc z hz 2))
  have hVN (z : ℂ) (hz : z.im ∈ Ioo a b) (w : ℂ) :
      ∑ i, frameImage F G w z i * frameGradient F h (G z) i = 0 := by
    rw [← fderiv_comp_eq_sum (hh.mdifferentiableAt (by simp)) (hGd z hz)]
    have h1 : h ∘ G =ᶠ[𝓝 z] fun _ => 0 :=
      mem_of_superset (hS.mem_nhds hz) fun z hz => (hG z hz).2.1
    rw [h1.fderiv_eq]
    simp
  have hn0 (z : ℂ) (hz : z.im ∈ Ioo a b) (h0 : n z = 0) : ∃ k : ℤ, z = (2 * π * k : ℝ) :=
    (hG z hz).2.2.2 ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
  have hpos (z : ℂ) (hz : z.im ∈ Ioo a b) (h0 : n z ≠ 0) : 0 < (conj (X z) * Y z).im := by
    refine pos_of_mul_pos_left ?_ (Real.sqrt_nonneg (∑ i, frameGradient F h (G z) i ^ 2))
    refine (mul_pos ?_ (hG z hz).2.2.1).trans_eq (im_conj_turnVector_mul (fun i => rfl)
      (fun i => rfl) (fun i => rfl) (hVN z hz 1) (hVN z hz Complex.I)).symm
    have h1 := Complex.normSq_pos.2 h0
    rw [Complex.normSq_apply] at h1
    linarith
  have hX0 (z : ℂ) (hz : z.im ∈ Ioo a b) (h0 : X z = 0) : ∃ k : ℤ, z = (2 * π * k : ℝ) := by
    refine hn0 z hz (by_contra fun h1 => ?_)
    have h2 := hpos z hz h1
    rw [h0, map_zero, zero_mul] at h2
    exact lt_irrefl _ h2
  have hD (z : ℂ) (hz : z ∈ slitStrip a b) : n z ≠ 0 := fun h0 => by
    obtain ⟨k, rfl⟩ := hn0 z hz.1 h0
    rcases hz.2 with h1 | h1
    · exact lt_irrefl (0 : ℝ) (by simpa only [Complex.ofReal_im] using h1)
    · rw [Complex.ofReal_re] at h1
      have h2 : (0 : ℝ) < k := pos_of_mul_pos_right h1.1 Real.two_pi_pos.le
      have h3 : (k : ℝ) < 1 := by
        by_contra! h4
        nlinarith [Real.two_pi_pos, h1.2]
      have h4 : 0 < k := by exact_mod_cast h2
      have h5 : k < 1 := by exact_mod_cast h3
      omega
  -- the angles
  obtain ⟨hstar, hmem⟩ := starConvex_slitStrip ha hb
  have hDo := isOpen_slitStrip a b
  obtain ⟨Λ, hΛ⟩ := exists_isTurnLift hstar hDo hmem
    (fun z hz => (hXc z hz.1).continuousWithinAt) (fun z hz => (hYc z hz.1).continuousWithinAt)
    fun z hz => hpos z hz.1 (hD z hz)
  obtain ⟨Ψ, hΨ⟩ := exists_isAngleOn (isSimplyConnected_of_starConvex hstar ⟨_, hmem⟩) hDo
    (fun z hz => (hnc z hz.1).continuousWithinAt) hD
  have hΛ0 : IsAngleOn X (fun z => Λ z 0) (slitStrip a b) :=
    (hΛ.isAngleOn.comp (φ := fun z : ℂ => (z, (0 : ℝ))) (by fun_prop) fun z hz =>
      ⟨hz, mem_univ _⟩).congr fun z _ => by simp
  have hreal (x : ℝ) : (x : ℂ).im ∈ Ioo a b := by simpa using ⟨ha, hb⟩
  have hreal' (x : ℝ) (hx : x ∈ Ioo 0 (2 * π)) : (x : ℂ) ∈ slitStrip a b :=
    ⟨hreal x, .inr (by simpa using hx)⟩
  have hXr (x : ℝ) : frameVelocity F (β m) x = frameImage F G 1 x := by
    have h1 := frameImage_comp (F := F) (K := fun s : ℝ => β m (Circle.exp s)) (hGd x (hreal x))
      Complex.ofRealCLM.hasFDerivAt (.of_forall fun s => (hc s).symm) 1
    exact h1.trans (by simp)
  have hϑ : IsAngleOn (fun τ : ℝ => X τ) ϑ (Ioo 0 (2 * π)) := ⟨hϑc, fun τ hτ => by
    have h1 := (hang τ hτ).1
    rw [← hc, hXr] at h1
    exact h1⟩
  have hψ : IsAngleOn (fun τ : ℝ => n τ) ψ (Ioo 0 (2 * π)) := ⟨hψc, fun τ hτ => by
    have h1 := (hang τ hτ).2
    rw [← hc] at h1
    exact h1⟩
  obtain ⟨k, hk⟩ := (hΛ0.comp (φ := fun τ : ℝ => (τ : ℂ)) Complex.continuous_ofReal.continuousOn
    hreal').exists_int hϑ isPreconnected_Ioo
  obtain ⟨l, hl⟩ := (hΨ.comp (φ := fun τ : ℝ => (τ : ℂ)) Complex.continuous_ofReal.continuousOn
    hreal').exists_int hψ isPreconnected_Ioo
  -- the period
  have hshift (z : ℂ) : (z + (2 * π : ℝ)).im = z.im := by simp
  have hperX (w z : ℂ) (hz : z.im ∈ Ioo a b) : combingTurn F h (G (z + (2 * π : ℝ)))
      (frameImage F G w (z + (2 * π : ℝ))) = combingTurn F h (G z) (frameImage F G w z) := by
    have h1 := frameImage_comp (F := F) (K := G) (x := z) (hGd (z + (2 * π : ℝ)) (by rwa [hshift]))
      ((hasFDerivAt_id z).add_const _) (.of_forall fun z => (hper z).symm) w
    rw [hper, h1]
    rfl
  have hpern (z : ℂ) : n (z + (2 * π : ℝ)) = n z := by
    change (⟨_, _⟩ : ℂ) = ⟨_, _⟩
    rw [hper]
  -- the half turn
  have h0 : (0 : ℂ).im ∈ Ioo a b := ⟨ha, hb⟩
  have hG0 : G 0 = β m 1 := by simpa using hc 0
  rw [← hG0] at hN1 hN2 hN0
  rw [one_mul] at hN0
  have hdet := (hG 0 h0).2.2.1
  rw [normalDet, hN1, hN2, zero_mul, zero_mul, sub_zero, add_zero] at hdet
  have hnear {P : ℂ → Prop} (hP : ∀ z : ℂ, z.im ∈ Ioo a b → P z) : ∀ᶠ z in 𝓝 0, P z :=
    mem_of_superset (hS.mem_nhds h0) hP
  obtain ⟨r, hr, hturn⟩ := hF.exists_turn (.inl rfl) hh hχ hoff (κ := G) (φ := id) (hG 0 h0).1
    (hnear fun z hz => (hG z hz).2.1) (.of_forall hc) contDiffAt_id rfl (by simp)
    ((F _).apply_symm_apply _) ((F _).apply_symm_apply _) hdet
  obtain ⟨A, hAc, hA, hA1⟩ := hturn (-1) (.inr rfl)
  obtain ⟨Z, hZ, hZ0, hZX⟩ := exists_normalFactor hFr hh (hG1 0 h0)
    (hnear fun z hz => (hG z hz).2.1) ⟨hN1, hN2⟩ hN0 (w := 1) fun h1 h2 => by
      rw [h1, h2, zero_mul, zero_mul, sub_zero, mul_zero] at hdet
      exact lt_irrefl _ hdet
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff_ball.1 hZX
  have hA' : IsAngleOn (fun z => conj (X z)) (fun z => -A z)
      {z | z ≠ 0 ∧ ‖z‖ < min r r' ∧ z.im ≤ 0} := by
    have h1 {z : ℂ} (hz : z ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < min r r' ∧ z.im ≤ 0}) :
        z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ -1 * z.im :=
      ⟨hz.1, hz.2.1.trans_le (min_le_left _ _), by linarith [hz.2.2]⟩
    exact IsAngleOn.conj ⟨hAc.mono fun z hz => h1 hz, fun z hz =>
      hA z (h1 hz).1 (h1 hz).2.1 (h1 hz).2.2⟩
  have hA1' (x : ℝ) (hx : x ∈ Ioo 0 (min r r')) : |-A x| < 1 / 4 ∧ |-A (-x) - 1 / 2| < 1 / 4 := by
    obtain ⟨h1, h2⟩ := hA1 x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    exact ⟨by rwa [abs_neg], by rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_neg_eq_add,
      ← neg_div]⟩
  have hsub : {z : ℂ | z.im ∈ Ioo a 0} ⊆ slitStrip a b := fun z hz =>
    ⟨⟨hz.1, hz.2.trans hb⟩, .inl hz.2⟩
  have hlow {z : ℂ} (hz : z.im ∈ Ioc a 0) : z.im ∈ Ioo a b := ⟨hz.1, hz.2.trans_lt hb⟩
  have hrot (z : ℂ) (hz : z.im ∈ Ioo a 0) : Λ (z + (2 * π : ℝ)) 0 = Λ z 0 + (θ + 1 / 2) := by
    have h1 := IsAngleOn.add_two_pi_of_lower (n := fun z => conj (X z)) (Z := 1) ha
      (fun z hz => Complex.continuous_conj.continuousAt.comp (hXc z (hlow hz)))
      (fun z hz h => hX0 z (hlow hz) ((map_eq_zero _).1 h))
      (fun z hz => congrArg conj (hperX 1 z (hlow hz))) hϑ.conj hϑ0.neg hϑ1.neg (lt_min hr hr')
      (.of_forall fun z => continuousAt_const) one_ne_zero (hA'.congr fun z _ => mul_one _) hA1'
      (w := -m₀ - 1) (by push_cast; linarith) (hΛ0.conj.mono hsub) hz
    rw [Int.cast_sub, Int.cast_neg, Int.cast_one] at h1
    linarith
  have htwist (z : ℂ) (hz : z.im ∈ Ioo a 0) : Ψ (z + (2 * π : ℝ)) = Ψ z + m₀ :=
    IsAngleOn.add_two_pi_of_lower ha (fun z hz => hnc z (hlow hz)) (fun z hz => hn0 z (hlow hz))
      (fun z _ => hpern z) hψ hψ0 hψ1 (lt_min hr hr') hZ hZ0
      (hA'.congr fun z hz => hball z (mem_ball_zero_iff.2 (hz.2.1.trans_le (min_le_right _ _))))
      hA1' (by linarith) (hΨ.mono hsub) hz
  have hconv : Convex ℝ {z : ℂ | z.im ∈ Ioo a 0} :=
    (convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt 0)
  obtain ⟨R, hR⟩ := (hΛ.isAngleOn.mono (prod_mono hsub subset_rfl)).exists_int
    ((hΛ.isAngleOn.comp (φ := fun q : ℂ × ℝ => (q.1 + (2 * π : ℝ), q.2))
      (U := {z : ℂ | z.im ∈ Ioo a 0} ×ˢ univ) (by fun_prop) fun q hq =>
        ⟨hsub (by simpa using hq.1), mem_univ _⟩).congr fun q hq =>
          congrArg₂ (fun u v : ℂ => Real.cos (2 * π * q.2) * u + Real.sin (2 * π * q.2) * v)
            (hperX 1 q.1 (hsub hq.1).1).symm (hperX Complex.I q.1 (hsub hq.1).1).symm)
    (hconv.prod convex_univ).isPreconnected
  refine ⟨fun z φ => Λ z φ + k, fun z => Ψ z + l, ⟨hΛ.isAngleOn.add_int k, fun z hz φ => ?_,
    fun z hz => (hΛ.strictMono z hz).add_const _⟩, hΨ.add_int l, fun z hz => ⟨fun φ => ?_, ?_⟩,
    fun x hx => ⟨(hk x hx).symm, (hl x hx).symm⟩⟩
  · linarith [hΛ.add_half z hz φ]
  · have h1 := hR (z, φ) ⟨hz, mem_univ _⟩
    have h2 := hR (z, 0) ⟨hz, mem_univ _⟩
    have h3 := hrot z hz
    dsimp only at h1 h2 ⊢
    linarith
  · have h1 := htwist z hz
    dsimp only
    linarith

end FurtherProofs.KuperbergFramed

end
