/-
A flow on the thickening that leaves the body through all its faces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.BodyCharts
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.RateField
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# A flow leaving the body

There is a smooth flow of a thickening along which the square of the norm grows on the sphere part
of the hollow ball, the distance to a flat disc falls on its neighbourhood's boundary, the second
radius of a handle grows on its free face, and near every torus where faces meet every rounded
defining function of the body falls.

## Main definitions

* `Handlebody.readIn e U F`: a function of coordinates as a function on the manifold.
* `Handlebody.Thickening.IsOutwardFlow`: such a flow.

## Main results

* `Handlebody.Thickening.exists_isOutwardFlow`: it exists.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology

open Kirby

namespace HandleCalculus.Handlebody

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

section Coordinates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {e : V → M} {U : Set V} {q : V}

/-- A function of the coordinates, read on the manifold. -/
def readIn (e : V → M) (U : Set V) (F : V → ℝ) : M → ℝ := F ∘ invFunOn e U

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [NormedSpace ℝ V] in
/-- In the coordinates it is the given function. -/
theorem readIn_apply (hinj : InjOn e U) (hq : q ∈ U) (F : V → ℝ) : readIn e U F (e q) = F q :=
  congrArg F (hinj.leftInvOn_invFunOn hq)

/-- A smooth function of the coordinates is smooth on the manifold. -/
theorem contMDiffAt_readIn (hU : IsOpen U) (hinj : InjOn e U) (hq : q ∈ U)
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 4) ∞ e q) {F : V → ℝ} (hF : ContDiffAt ℝ ∞ F q) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (readIn e U F) (e q) := by
  have h2 : he.localInverse (e q) = q :=
    he.localInverse_left_inv he.localInverse_mem_target
  refine (ContMDiffAt.comp (g := F) (e q) (h2.symm ▸ hF.contMDiffAt)
    he.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  have ht : Tendsto he.localInverse (𝓝 (e q)) (𝓝 q) := by
    simpa only [h2] using he.localInverse_contMDiffAt.continuousAt.tendsto
  filter_upwards [ht.eventually (hU.mem_nhds hq),
    he.localInverse.open_source.mem_nhds he.localInverse_mem_source] with z hz hzs
  conv_lhs => rw [← he.localInverse_right_inv hzs]
  exact readIn_apply hinj hz F

variable [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The rate of a function along the image of a line. -/
theorem differential_eq_of_line {G : M → ℝ} (hG : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (e q))
    (he : MDifferentiableAt 𝓘(ℝ, V) (𝓡 4) e q) {η : V} {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ => G (e (q + t • η))) d 0) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) G (e q) (differential 𝓘(ℝ, V) (𝓡 4) e q η) = d := by
  have hl : HasDerivAt (fun t : ℝ => q + t • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add q
  have hGe := hG.hasMFDerivAt.comp q he.hasMFDerivAt
  have h1 : HasFDerivAt (fun y => G (e y)) ((differential (𝓡 4) 𝓘(ℝ, ℝ) G (e q)).comp
      (differential 𝓘(ℝ, V) (𝓡 4) e q)) q := hGe.hasFDerivAt
  exact (h1.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique hd

omit [IsManifold (𝓡 4) ∞ M] in
/-- The rate of a function along an orbit. -/
theorem hasDerivAt_orbit {v : M → EuclideanSpace ℝ (Fin 4)} {γ : ℝ → M}
    (hγ : IsMIntegralCurve (I := 𝓡 4) γ fun x => v x) {x : M} (h0 : γ 0 = x) {G : M → ℝ}
    (hG : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G x) :
    HasDerivAt (fun t => G (γ t)) (differential (𝓡 4) 𝓘(ℝ, ℝ) G x (v x)) 0 := by
  subst h0
  have h : HasFDerivAt (fun t => G (γ t)) ((differential (𝓡 4) 𝓘(ℝ, ℝ) G (γ 0)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ 0)))) 0 :=
    (hG.hasMFDerivAt.comp 0 (hγ 0)).hasFDerivAt
  refine h.hasDerivAt.congr_deriv ?_
  simp

end Coordinates

/-- A complex number lengthened along itself. -/
theorem norm_add_smul_self {a : ℂ} (ha : a ≠ 0) {s : ℝ} (hs : -‖a‖ ≤ s) :
    ‖a + (s / ‖a‖) • a‖ = ‖a‖ + s := by
  have h : (0 : ℝ) < ‖a‖ := norm_pos_iff.2 ha
  have e : a + (s / ‖a‖) • a = ((‖a‖ + s) / ‖a‖) • a := by
    rw [add_div, div_self h.ne', add_smul, one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h.le), div_mul_cancel₀ _ h.ne']

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {f : Fin m ↪ Fin n} {S : Set ℂ} {ε δ : ℝ}

namespace Thickening

/-- A smooth flow that leaves the body through its faces, and near the tori where two of them
meet through all the rounded surfaces between them. -/
structure IsOutwardFlow (Θ : Thickening T f) (S : Set ℂ) (ε δ : ℝ)
    (φ : ℝ → Θ.space.carrier → Θ.space.carrier) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
    fun p : ℝ × Θ.space.carrier => φ p.1 p.2
  map_zero : ∀ x, φ 0 x = x
  map_add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  sphere_pos : ∀ p ∈ hollowBall S ε, ‖p‖ = 1 → ∃ d > 0, HasDerivAt
    (fun t => readIn Θ.ball (Metric.ball 0 (5 / 4)) (fun x => ‖x‖ ^ 2) (φ t (Θ.ball p))) d 0
  dot_pos : ∀ a ∈ S, ∀ p ∈ hollowBall S ε, ‖secondCoord p - a‖ = ε → ∃ d > 0, HasDerivAt
    (fun t => readIn Θ.ball (Metric.ball 0 (5 / 4)) (fun x => -‖secondCoord x - a‖ ^ 2)
      (φ t (Θ.ball p))) d 0
  handle_pos : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, ‖q.2‖ = 1 →
    ∃ d > 0, HasDerivAt
      (fun t => readIn (Θ.handle j) handleBox (fun z => ‖z.2‖ ^ 2) (φ t (Θ.handle j q))) d 0
  corner_neg : ∀ i, ∀ q ∈ torusCore, ∀ u ∈ Icc (-1 : ℝ) 1, ∃ a b, HasDerivAt
      (fun t => readIn (Θ.cornerCoords S ε δ i) torusBox HandleRounding.wCoord
        (φ t (Θ.cornerCoords S ε δ i q))) a 0 ∧ HasDerivAt
      (fun t => readIn (Θ.cornerCoords S ε δ i) torusBox HandleRounding.uCoord
        (φ t (Θ.cornerCoords S ε δ i q))) b 0 ∧
      cornerSign i * (a + deriv CornerRounding.profile u * b) < 0

variable {Θ : Thickening T f}

variable (h : IsHollowData T f S ε) (hr : IsHollowRadius T f S ε δ)

omit h in
include hr in
/-- In the coordinates at a torus, the line along which the first radius moves at the rate `-σ`
and the second at the rate `σ`. -/
private theorem eventually_line {σ : ℝ} (hσ : |σ| = 1) {q : ℂ × ℂ}
    (hq : q ∈ torusBox) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      q + t • ((-σ / ‖q.1‖) • q.1, (σ / ‖q.2‖) • q.2) ∈ torusBox ∧
      ‖(q + t • ((-σ / ‖q.1‖) • q.1, (σ / ‖q.2‖) • q.2)).1‖ = ‖q.1‖ - σ * t ∧
      ‖(q + t • ((-σ / ‖q.1‖) • q.1, (σ / ‖q.2‖) • q.2)).2‖ = ‖q.2‖ + σ * t ∧
      ‖(cornerStretch δ (q + t • ((-σ / ‖q.1‖) • q.1, (σ / ‖q.2‖) • q.2))).1‖ =
        1 + δ * (‖q.1‖ - σ * t - 1) ∧
      ‖(cornerStretch δ (q + t • ((-σ / ‖q.1‖) • q.1, (σ / ‖q.2‖) • q.2))).2‖ =
        1 + δ * (‖q.2‖ + σ * t - 1) := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := mem_torusBox_iff.1 hq
  set η : ℂ × ℂ := ((-σ / ‖q.1‖) • q.1, (σ / ‖q.2‖) • q.2) with hη
  have hc : Continuous fun t : ℝ => q + t • η := by fun_prop
  filter_upwards [continuous_abs.continuousAt.eventually_lt_const
      (show |(0 : ℝ)| < 1 / 2 by norm_num),
    hc.continuousAt.preimage_mem_nhds
      ((show q + (0 : ℝ) • η = q by simp).symm ▸ isOpen_torusBox.mem_nhds hq)]
    with t ht hb
  have hst : |σ * t| < 1 / 2 := by rwa [abs_mul, hσ, one_mul]
  rw [abs_lt] at hst
  obtain ⟨⟨b1, -⟩, b2, -⟩ := mem_torusBox_iff.1 hb
  have e1 : ‖(q + t • η).1‖ = ‖q.1‖ - σ * t := by
    rw [Prod.fst_add, Prod.smul_fst, hη, smul_smul,
      show t * (-σ / ‖q.1‖) = -(σ * t) / ‖q.1‖ by ring,
      norm_add_smul_self (HandleRounding.ne_zero_of_lt_norm h1) (by linarith [hst.2]),
      sub_eq_add_neg]
  have e2 : ‖(q + t • η).2‖ = ‖q.2‖ + σ * t := by
    rw [Prod.snd_add, Prod.smul_snd, hη, smul_smul,
      show t * (σ / ‖q.2‖) = σ * t / ‖q.2‖ by ring,
      norm_add_smul_self (HandleRounding.ne_zero_of_lt_norm h2) (by linarith [hst.1])]
  refine ⟨hb, e1, e2, ?_, ?_⟩
  · show ‖radialStretch δ (q + t • η).1‖ = _
    rw [norm_radialStretch (HandleRounding.ne_zero_of_lt_norm b1)
      (by nlinarith [hr.pos, hr.le]), e1]
  · show ‖radialStretch δ (q + t • η).2‖ = _
    rw [norm_radialStretch (HandleRounding.ne_zero_of_lt_norm b2)
      (by nlinarith [hr.pos, hr.le]), e2]

include h hr in
/-- Near the tori one vector has all the rates that are wanted. -/
private theorem exists_vector_corner (i : Fin m ⊕ S) {q : ℂ × ℂ}
    (hq : q ∈ torusCore) :
    ∃ v : EuclideanSpace ℝ (Fin 4),
      (∀ p ∈ hollowBall S ε, ‖p‖ = 1 → Θ.ball p = Θ.cornerCoords S ε δ i q →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => ‖x‖ ^ 2)
          (Θ.cornerCoords S ε δ i q) v) ∧
      (∀ a ∈ S, ∀ p ∈ hollowBall S ε, ‖secondCoord p - a‖ = ε →
        Θ.ball p = Θ.cornerCoords S ε δ i q → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => -‖secondCoord x - a‖ ^ 2)
          (Θ.cornerCoords S ε δ i q) v) ∧
      (∀ j, ∀ z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, ‖z.2‖ = 1 →
        Θ.handle j z = Θ.cornerCoords S ε δ i q → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (readIn (Θ.handle j) handleBox fun z => ‖z.2‖ ^ 2) (Θ.cornerCoords S ε δ i q) v) ∧
      ∀ k : ℝ, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
        (readIn (Θ.cornerCoords S ε δ i) torusBox
          fun z => -cornerSign i * (HandleRounding.wCoord z + k * HandleRounding.uCoord z))
        (Θ.cornerCoords S ε δ i q) v := by
  obtain ⟨-, hε, hin, -⟩ := h.isDotConfiguration
  obtain ⟨he, hdisj, -⟩ := Θ.cornerCoords_spec h hr
  have hδ := hr.pos
  have hδ8 := hr.le
  have hqb := torusCore_subset_torusBox hq
  obtain ⟨hinj, -⟩ := cornerStretch_spec hr.pos (by linarith)
  have hσ1 : |cornerSign i| = 1 := by rcases i with i | i <;> simp [cornerSign]
  have hline := eventually_line (δ := δ) hr hσ1 hqb
  set η : ℂ × ℂ := ((-cornerSign i / ‖q.1‖) • q.1, (cornerSign i / ‖q.2‖) • q.2)
  have hl0 := hline.self_of_nhds
  simp only [zero_smul, add_zero, mul_zero, sub_zero] at hl0
  obtain ⟨-, -, -, hs1, hs2⟩ := hl0
  have hbox : ∀ {z : ℂ × ℂ}, z ∈ torusBox →
      (|‖(cornerStretch δ z).1‖ - 1| < δ ∧ |‖(cornerStretch δ z).2‖ - 1| < δ) ∧
        cornerStretch δ z ∈ handleBox := fun hz => by
    obtain ⟨⟨a1, a2⟩, -⟩ := cornerStretch_mem hr.pos (by linarith) hz
    refine ⟨⟨a1, a2⟩, ?_, ?_⟩ <;> rw [mem_ball_zero_iff] <;>
      linarith [(abs_lt.1 a1).2, (abs_lt.1 a2).2]
  -- the rates are those along the image of the line
  have hrate : ∀ {G : Θ.space.carrier → ℝ} {d : ℝ},
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (Θ.cornerCoords S ε δ i q) →
      HasDerivAt (fun t : ℝ => G (Θ.cornerCoords S ε δ i (q + t • η))) d 0 → 0 < d →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) G (Θ.cornerCoords S ε δ i q)
        (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (Θ.cornerCoords S ε δ i) q η) :=
    fun hG hd hpos => (differential_eq_of_line hG
      ((he i q hqb).contMDiffAt.mdifferentiableAt (by simp)) hd).symm ▸ hpos
  have hball : ∀ p ∈ hollowBall S ε, ∀ F : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ F →
      Θ.ball p = Θ.cornerCoords S ε δ i q →
        MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (readIn Θ.ball (Metric.ball 0 (5 / 4)) F)
          (Θ.cornerCoords S ε δ i q) := fun p hp F hF e => e ▸
    (contMDiffAt_readIn isOpen_ball Θ.injOn_ball (mem_ball_of_norm_le_one hp.1)
      (Θ.isLocalDiffeomorphAt_ball p (mem_ball_of_norm_le_one hp.1))
        hF.contDiffAt).mdifferentiableAt (by simp)
  have hdot : ∀ {z : ℂ × ℂ} (a : S), z ∈ torusBox →
      dotCoords a ε (cornerStretch δ z) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4) ∧
      ‖secondCoord (dotCoords a ε (cornerStretch δ z)) - a‖ =
        ε * ‖(cornerStretch δ z).2‖ ∧ ε * ‖(cornerStretch δ z).2‖ < ε + δ ∧
      ‖(a : ℂ) + ε * (cornerStretch δ z).2‖ < 1 := fun {z} a hz => by
    obtain ⟨⟨a1, a2⟩, -⟩ := hbox hz
    have hlt : ε * ‖(cornerStretch δ z).2‖ < ε + δ := by
      nlinarith [mul_lt_mul_of_pos_left (abs_lt.1 a2).2 hε,
        mul_le_of_le_one_left hδ.le (show ε ≤ 1 by linarith [hin a a.2, norm_nonneg (a : ℂ)])]
    refine ⟨(Θ.ball_dotCoords_mem_body_iff hr h a.2 a1 a2).1, ?_, hlt, ?_⟩
    · rw [secondCoord_dotCoords, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε.le]
    · refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      linarith [hr.inside a a.2]
  have hsq : ∀ c : ℝ, HasDerivAt (fun t : ℝ => (1 + c * t) ^ 2) (2 * c) 0 := fun c => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + c * t) (c * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add 1
    exact (h1.pow 2).congr_deriv (by simp)
  refine ⟨differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (Θ.cornerCoords S ε δ i) q η, ?_, ?_, ?_,
    fun k => ?_⟩
  · intro p hp hp1 e
    rcases i with j | a
    · refine hrate (hball p hp _ (contDiff_norm_sq ℝ) e) (d := 2 * δ) ?_ (by linarith)
      obtain ⟨-, e'⟩ := (Θ.ball_eq_handle_iff j p (mem_ball_of_norm_le_one hp.1) _
        (hbox hqb).2).1 e
      have h1 : ‖(cornerStretch δ q).1‖ = 1 := by
        rw [← e', norm_collarMap T (f j) (by linarith [(abs_lt.1 (hbox hqb).1.1).2])] at hp1
        linarith
      refine (hsq δ).congr_of_eventuallyEq ?_
      filter_upwards [hline] with t ⟨hb, _, _, e1, _⟩
      obtain ⟨⟨a1, -⟩, hz⟩ := hbox hb
      rw [abs_lt] at a1
      have hs : cornerStretch δ (q + t • η) ∈ shell := ⟨by linarith, by linarith⟩
      have hn := norm_collarMap T (f j) (q := cornerStretch δ (q + t • η)) (by linarith)
      have hc : collarMap T (f j) (cornerStretch δ (q + t • η)) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4) := by
        rw [mem_ball_zero_iff, hn]
        linarith
      simp only [cornerCoords, Sum.elim_inl]
      rw [← (Θ.ball_eq_handle_iff j _ hc _ hz).2 ⟨hs, rfl⟩, readIn_apply Θ.injOn_ball hc, hn, e1]
      rw [hs1] at h1
      simp only [cornerSign, Sum.elim_inl]
      congr 1
      linear_combination -h1
    · obtain ⟨hb0, -, -, hw0⟩ := hdot a hqb
      have h1 : ‖(cornerStretch δ q).1‖ = 1 :=
        (norm_overDisc_eq_one_iff (q := ((cornerStretch δ q).1,
          (a : ℂ) + ε * (cornerStretch δ q).2)) hw0).1 (by
            rw [← Θ.injOn_ball hb0 (mem_ball_of_norm_le_one hp.1) e.symm] at hp1
            exact hp1)
      set W : ℝ → ℝ := fun t => ‖(a : ℂ) + ε * (cornerStretch δ (q + t • η)).2‖ ^ 2 with hW
      have hWd : DifferentiableAt ℝ W 0 := by
        refine DifferentiableAt.norm_sq ℝ (DifferentiableAt.const_add _ (.const_mul ?_ _))
        have hne : (q + (0 : ℝ) • η).2 ≠ 0 := by
          simpa using HandleRounding.ne_zero_of_lt_norm
            (mem_torusBox_iff.1 hqb).2.1
        exact ((contDiffAt_radialStretch δ hne).differentiableAt (by simp)).comp (0 : ℝ)
          (f := fun t : ℝ => (q + t • η).2) (by fun_prop)
      refine hrate (hball p hp _ (contDiff_norm_sq ℝ) e) (d := (1 - W 0) * (2 * δ)) ?_ ?_
      · refine ((((hWd.hasDerivAt.const_sub 1).mul (hsq δ)).add hWd.hasDerivAt).congr_deriv
          (by simp)).congr_of_eventuallyEq ?_
        filter_upwards [hline] with t ⟨hb, _, _, e1, _⟩
        simp only [cornerCoords, Sum.elim_inr]
        rw [readIn_apply Θ.injOn_ball (hdot a hb).1, dotCoords,
          norm_overDisc_sq (hdot a hb).2.2.2.le, e1]
        rw [hs1] at h1
        simp only [cornerSign, Sum.elim_inr, Pi.add_apply, Pi.mul_apply, W]
        congr 3
        linear_combination h1
      · refine mul_pos ?_ (by linarith)
        simp only [hW, zero_smul, add_zero]
        nlinarith [norm_nonneg ((a : ℂ) + ε * (cornerStretch δ q).2)]
  · intro b hb p hp hpb e
    rcases i with j | a
    · obtain ⟨-, e'⟩ := (Θ.ball_eq_handle_iff j p (mem_ball_of_norm_le_one hp.1) _
        (hbox hqb).2).1 e
      obtain ⟨⟨a1, a2⟩, -⟩ := hbox hqb
      have := hr.collar j _ a1 (by linarith [(abs_lt.1 a2).2]) b hb
      rw [e'] at this
      linarith
    · obtain ⟨hb0, hd0, hlt, -⟩ := hdot a hqb
      have ep := Θ.injOn_ball (mem_ball_of_norm_le_one hp.1) hb0 e
      obtain rfl : b = a := by
        by_contra hne
        have htri := norm_sub_le_norm_sub_add_norm_sub b (secondCoord p) (a : ℂ)
        rw [norm_sub_rev b (secondCoord p), hpb, ep, hd0] at htri
        linarith [hr.separated b hb a a.2 hne]
      have h2 : ‖(cornerStretch δ q).2‖ = 1 := by
        rw [ep, hd0] at hpb
        exact (mul_eq_left₀ hε.ne').1 hpb
      refine hrate (hball p hp _ (((Straightening.contDiff_secondCoord.sub
        contDiff_const).norm_sq ℝ).neg) e) (d := ε ^ 2 * (2 * δ)) ?_ (by positivity)
      refine (((hsq (-δ)).const_mul (-ε ^ 2)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [hline] with t ⟨hb, _, _, _, e2⟩
      simp only [cornerCoords, Sum.elim_inr]
      rw [readIn_apply Θ.injOn_ball (hdot a hb).1, (hdot a hb).2.1, e2]
      rw [hs2] at h2
      simp only [cornerSign, Sum.elim_inr]
      rw [show 1 + δ * (‖q.2‖ + -1 * t - 1) = 1 + -δ * t by linear_combination h2]
      ring
  · intro j z hz hz2 e
    have hzb := mem_handleBox_of_mem_bidisc hz
    rcases i with j' | a
    · obtain ⟨rfl, e'⟩ := Θ.handle_eq j j' z hzb _ (hbox hqb).2 e
      refine hrate (e ▸ (contMDiffAt_readIn (isOpen_ball.prod isOpen_ball)
        (fun x hx y hy hxy => (Θ.handle_eq j j x hx y hy hxy).2) hzb
        (Θ.isLocalDiffeomorphAt_handle j z hzb)
        (contDiffAt_snd.norm_sq ℝ)).mdifferentiableAt (by simp)) (d := 2 * δ) ?_ (by linarith)
      refine (hsq δ).congr_of_eventuallyEq ?_
      filter_upwards [hline] with t ⟨hb, _, _, _, e2⟩
      simp only [cornerCoords, Sum.elim_inl]
      rw [readIn_apply (fun x hx y hy hxy => (Θ.handle_eq j j x hx y hy hxy).2) (hbox hb).2, e2]
      rw [e', hs2] at hz2
      simp only [cornerSign, Sum.elim_inl]
      congr 1
      linear_combination hz2
    · obtain ⟨hb0, hd0, hlt, -⟩ := hdot a hqb
      obtain ⟨hs, e'⟩ := (Θ.ball_eq_handle_iff j _ hb0 z hzb).1 e.symm
      obtain ⟨-, -, -, hw0⟩ := hdot a hqb
      have hp1 : ‖dotCoords a ε (cornerStretch δ q)‖ < 1 + δ := by
        refine (sq_lt_sq₀ (norm_nonneg _) (by linarith)).1 ?_
        rw [dotCoords, norm_overDisc_sq hw0.le]
        have hu : ‖(cornerStretch δ q).1‖ ^ 2 < (1 + δ) ^ 2 := by
          nlinarith [(abs_lt.1 (hbox hqb).1.1).2, norm_nonneg (cornerStretch δ q).1]
        have hw2 : 0 < 1 - ‖(a : ℂ) + ε * (cornerStretch δ q).2‖ ^ 2 := by
          nlinarith [norm_nonneg ((a : ℂ) + ε * (cornerStretch δ q).2)]
        nlinarith [mul_lt_mul_of_pos_left hu hw2, mul_nonneg
          (sq_nonneg ‖(a : ℂ) + ε * (cornerStretch δ q).2‖)
          (show (0 : ℝ) ≤ (1 + δ) ^ 2 - 1 by nlinarith)]
      rw [← e', norm_collarMap T (f j) (by linarith [hs.2])] at hp1
      have hz1 : |‖z.1‖ - 1| < δ := abs_lt.2 ⟨by linarith, by
        linarith [mem_closedBall_zero_iff.1 hz.1]⟩
      have := hr.collar j z hz1 (by linarith) a a.2
      rw [e', hd0] at this
      linarith
  · have hF : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ =>
        -cornerSign i * (HandleRounding.wCoord z + k * HandleRounding.uCoord z)) q := by
      obtain ⟨⟨h1, -⟩, h2, -⟩ := mem_torusBox_iff.1 hqb
      have c1 := HandleRounding.contDiffAt_norm_fst (HandleRounding.ne_zero_of_lt_norm h1)
      have c2 := HandleRounding.contDiffAt_norm_snd (HandleRounding.ne_zero_of_lt_norm h2)
      exact contDiffAt_const.mul ((c1.sub c2).add
        (contDiffAt_const.mul ((c1.add c2).sub contDiffAt_const)))
    have hinj' : InjOn (Θ.cornerCoords S ε δ i) torusBox :=
      fun x hx y hy hxy => (hdisj i i x hx y hy hxy).2
    refine hrate ((contMDiffAt_readIn isOpen_torusBox hinj' hqb (he i q hqb)
      hF).mdifferentiableAt (by simp)) (d := 2) ?_ two_pos
    have hd : HasDerivAt (fun t : ℝ => -cornerSign i *
        (HandleRounding.wCoord q + k * HandleRounding.uCoord q) + 2 * t) (2 * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add _
    refine (hd.congr_deriv (mul_one 2)).congr_of_eventuallyEq ?_
    filter_upwards [hline] with t ⟨hb, e1, e2, _, _⟩
    rw [readIn_apply hinj' hb]
    simp only [HandleRounding.wCoord, HandleRounding.uCoord, e1, e2]
    rcases i with i | i <;> simp [cornerSign] <;> ring

include h hr in
/-- A point on two of the faces lies on one of the tori. -/
private theorem mem_cores_of_two_faces {x : Θ.space.carrier} :
    (∀ a ∈ S, ∀ p ∈ hollowBall S ε, ∀ p' ∈ hollowBall S ε, ‖p‖ = 1 →
      ‖secondCoord p' - a‖ = ε → Θ.ball p = x → Θ.ball p' = x →
      x ∈ Θ.cornerSet S ε δ) ∧
    (∀ j, ∀ p ∈ hollowBall S ε, ∀ z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ‖z.2‖ = 1 → Θ.ball p = x → Θ.handle j z = x → x ∈ Θ.cornerSet S ε δ) ∧
    (∀ a ∈ S, ∀ j, ∀ p ∈ hollowBall S ε, ∀ z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ‖secondCoord p - a‖ = ε → Θ.ball p = x → Θ.handle j z = x → False) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ p ∈ hollowBall S ε, ∀ p' ∈ hollowBall S ε, ‖secondCoord p - a‖ = ε →
      ‖secondCoord p' - b‖ = ε → Θ.ball p = x → Θ.ball p' = x → a = b := by
  have hinj : ∀ {p p' : EuclideanSpace ℝ (Fin 4)}, p ∈ hollowBall S ε → p' ∈ hollowBall S ε →
      Θ.ball p = Θ.ball p' → p = p' := fun hp hp' e =>
    Θ.injOn_ball (mem_ball_of_norm_le_one hp.1) (mem_ball_of_norm_le_one hp'.1) e
  refine ⟨fun a ha p hp p' hp' h1 h2 e e' => ?_, fun j p hp z hz h2 e e' => ?_,
    fun a ha j p hp z hz h2 e e' => ?_, fun a ha b hb p hp p' hp' h1 h2 e e' => ?_⟩
  · obtain rfl := hinj hp hp' (e.trans e'.symm)
    obtain ⟨q, hq1, hq2, hq⟩ := exists_dotCoords_eq h.isDotConfiguration ha h1 h2
    refine mem_iUnion.2 ⟨Sum.inr ⟨a, ha⟩, q, ⟨hq1, hq2⟩, ?_⟩
    have hs : cornerStretch δ q = q := by simp [cornerStretch, radialStretch, hq1, hq2]
    simp only [cornerCoords, Sum.elim_inr, hs, hq, e]
  · obtain ⟨h1, -⟩ := Θ.eq_of_ball_eq_handle hp.1 hz (e.trans e'.symm)
    refine mem_iUnion.2 ⟨Sum.inl j, z, ⟨h1, h2⟩, ?_⟩
    have hs : cornerStretch δ z = z := by simp [cornerStretch, radialStretch, h1, h2]
    simp only [cornerCoords, Sum.elim_inl, hs, e']
  · obtain ⟨h1, h1'⟩ := Θ.eq_of_ball_eq_handle hp.1 hz (e.trans e'.symm)
    have := hr.collar j z (by rw [h1]; simpa using hr.pos)
      ((mem_closedBall_zero_iff.1 hz.2).trans (by norm_num)) a ha
    rw [h1'] at this
    linarith [hr.pos]
  · obtain rfl := hinj hp hp' (e.trans e'.symm)
    by_contra hne
    have htri := norm_sub_le_norm_sub_add_norm_sub a (secondCoord p) b
    rw [norm_sub_rev a (secondCoord p), h1, h2] at htri
    linarith [hr.separated a ha b hb hne, hr.pos]

omit h hr in
/-- The corners lie in the cores about the tori. -/
theorem cornerSet_subset_cores {x : Θ.space.carrier} (hx : x ∈ Θ.cornerSet S ε δ) :
    x ∈ ⋃ i, Θ.cornerCoords S ε δ i '' torusCore := by
  obtain ⟨i, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, q, mem_torusCore_iff.2
    ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩, rfl⟩

include h hr in
/-- At every point one vector has all the rates that are wanted. -/
private theorem exists_vector (x : Θ.space.carrier) :
    ∃ v : EuclideanSpace ℝ (Fin 4),
      (∀ p ∈ hollowBall S ε, ‖p‖ = 1 → Θ.ball p = x → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
        (readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => ‖x‖ ^ 2) x v) ∧
      (∀ a ∈ S, ∀ p ∈ hollowBall S ε, ‖secondCoord p - a‖ = ε → Θ.ball p = x →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => -‖secondCoord x - a‖ ^ 2) x v) ∧
      (∀ j, ∀ z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, ‖z.2‖ = 1 →
        Θ.handle j z = x → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (readIn (Θ.handle j) handleBox fun z => ‖z.2‖ ^ 2) x v) ∧
      ∀ i, ∀ q ∈ torusCore, Θ.cornerCoords S ε δ i q = x → ∀ k : ℝ,
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (readIn (Θ.cornerCoords S ε δ i) torusBox
            fun z => -cornerSign i *
              (HandleRounding.wCoord z + k * HandleRounding.uCoord z)) x v := by
  obtain ⟨he, hdisj, -⟩ := Θ.cornerCoords_spec h hr
  by_cases hc : x ∈ ⋃ i, Θ.cornerCoords S ε δ i '' torusCore
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hc
    obtain ⟨v, h1, h2, h3, h4⟩ := exists_vector_corner h hr i hq
    refine ⟨v, h1, h2, h3, fun i' q' hq' e => ?_⟩
    obtain ⟨rfl, -⟩ := hdisj i' i q' (torusCore_subset_torusBox hq') q
      (torusCore_subset_torusBox hq) e
    exact h4
  obtain ⟨hsd, hbh, hdh, hdd⟩ := mem_cores_of_two_faces (x := x) h hr
  have hno : x ∉ Θ.cornerSet S ε δ := fun h' => hc (cornerSet_subset_cores h')
  have hcor : ∀ {P : Prop}, ∀ i, ∀ q ∈ torusCore,
      Θ.cornerCoords S ε δ i q = x → P := fun {P} i q hq e => by
    refine absurd ?_ hc
    exact mem_iUnion.2 ⟨i, q, hq, e⟩
  by_cases hs : ∃ p ∈ hollowBall S ε, ‖p‖ = 1 ∧ Θ.ball p = x
  · obtain ⟨p, hp, hp1, rfl⟩ := hs
    have hpb := mem_ball_of_norm_le_one hp.1
    refine ⟨differential 𝓘(ℝ, E4) (𝓡 4) Θ.ball p p, fun p' _ _ _ => ?_,
      fun a ha p' hp' h2 e => absurd (hsd a ha p hp p' hp' hp1 h2 rfl e) hno,
      fun j z hz h2 e => absurd (hbh j p hp z hz h2 rfl e) hno, fun i q hq e => hcor i q hq e⟩
    rw [differential_eq_of_line (G := readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => ‖x‖ ^ 2)
      (d := 2) ((contMDiffAt_readIn isOpen_ball Θ.injOn_ball hpb
        (Θ.isLocalDiffeomorphAt_ball p hpb)
        (contDiff_norm_sq ℝ).contDiffAt).mdifferentiableAt (by simp))
      ((Θ.isLocalDiffeomorphAt_ball p hpb).contMDiffAt.mdifferentiableAt (by simp))]
    · exact two_pos
    have hd : HasDerivAt (fun t : ℝ => ‖p + t • p‖ ^ 2) (2 * inner ℝ p p) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const p).const_add p).norm_sq
    rw [real_inner_self_eq_norm_sq, hp1] at hd
    refine (hd.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => p + t • p) 0 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show p + (0 : ℝ) • p ∈ Metric.ball (0 : E4) (5 / 4) by
        simpa using hpb))]
      with t ht
    exact readIn_apply Θ.injOn_ball ht _
  push Not at hs
  by_cases hd : ∃ a ∈ S, ∃ p ∈ hollowBall S ε, ‖secondCoord p - a‖ = ε ∧ Θ.ball p = x
  · obtain ⟨a, ha, p, hp, hpa, rfl⟩ := hd
    have hpb := mem_ball_of_norm_le_one hp.1
    set w := secondCoord p - a with hw
    refine ⟨differential 𝓘(ℝ, E4) (𝓡 4) Θ.ball p (-Straightening.join 0 w),
      fun p' hp' h1 e => absurd e (hs p' hp' h1), fun b hb p' hp' h2 e => ?_,
      fun j z hz _ e => (hdh a ha j p hp z hz hpa rfl e).elim, fun i q hq e => hcor i q hq e⟩
    obtain rfl := hdd a ha b hb p hp p' hp' hpa h2 rfl e
    rw [differential_eq_of_line
      (G := readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => -‖secondCoord x - a‖ ^ 2)
      (d := 2 * ε ^ 2) ((contMDiffAt_readIn isOpen_ball Θ.injOn_ball hpb
        (Θ.isLocalDiffeomorphAt_ball p hpb) (((Straightening.contDiff_secondCoord.sub
          contDiff_const).norm_sq ℝ).neg).contDiffAt).mdifferentiableAt (by simp))
      ((Θ.isLocalDiffeomorphAt_ball p hpb).contMDiffAt.mdifferentiableAt (by simp))]
    · have := h.isDotConfiguration.2.1
      positivity
    have h1 : HasDerivAt (fun t : ℝ => -((1 - t) ^ 2 * ε ^ 2)) (2 * ε ^ 2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).mul_const (ε ^ 2)).fun_neg
    refine h1.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => p + t • -Straightening.join 0 w) 0 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show p + (0 : ℝ) • -Straightening.join 0 w ∈
        Metric.ball (0 : E4) (5 / 4) by simpa using hpb))] with t ht
    rw [readIn_apply Θ.injOn_ball ht]
    have e : secondCoord (p + t • -Straightening.join 0 w) - a = (1 - t) • w := by
      apply Complex.ext <;> simp [secondCoord, Straightening.join, hw] <;> ring
    rw [e, norm_smul, mul_pow, hpa, Real.norm_eq_abs, sq_abs]
  push Not at hd
  by_cases hh : ∃ j, ∃ z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ‖z.2‖ = 1 ∧ Θ.handle j z = x
  · obtain ⟨j, z, hz, hz2, rfl⟩ := hh
    have hzb := mem_handleBox_of_mem_bidisc hz
    have hinj : InjOn (Θ.handle j) handleBox := fun y hy y' hy' e =>
      (Θ.handle_eq j j y hy y' hy' e).2
    refine ⟨differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (Θ.handle j) z (0, z.2),
      fun p' hp' h1 e => absurd e (hs p' hp' h1),
      fun a ha p' hp' h2 e => absurd e (hd a ha p' hp' h2), fun i y hy _ e => ?_,
        fun i q hq e => hcor i q hq e⟩
    obtain ⟨rfl, -⟩ := Θ.handle_eq i j y (mem_handleBox_of_mem_bidisc hy) z hzb e
    rw [differential_eq_of_line (G := readIn (Θ.handle i) handleBox fun z => ‖z.2‖ ^ 2)
      (d := 2) ((contMDiffAt_readIn (isOpen_ball.prod isOpen_ball) hinj hzb
        (Θ.isLocalDiffeomorphAt_handle i z hzb)
        (contDiffAt_snd.norm_sq ℝ)).mdifferentiableAt (by simp))
      ((Θ.isLocalDiffeomorphAt_handle i z hzb).contMDiffAt.mdifferentiableAt (by simp))]
    · exact two_pos
    have h1 : HasDerivAt (fun t : ℝ => ‖z.2 + t • z.2‖ ^ 2) (2 * inner ℝ z.2 z.2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const z.2).const_add z.2).norm_sq
    rw [real_inner_self_eq_norm_sq, hz2] at h1
    refine (h1.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => z + t • ((0 : ℂ), z.2)) 0 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show z + (0 : ℝ) • ((0 : ℂ), z.2) ∈ handleBox by rwa [zero_smul, add_zero]))]
      with t ht
    rw [readIn_apply hinj ht]
    rfl
  push Not at hh
  exact ⟨0, fun p hp h1 e => absurd e (hs p hp h1),
    fun a ha p hp h2 e => absurd e (hd a ha p hp h2),
    fun j z hz h2 e => absurd e (hh j z hz h2), fun i q hq e => hcor i q hq e⟩

include h hr in
/-- A flow that leaves the body exists. -/
theorem exists_isOutwardFlow : ∃ φ, Θ.IsOutwardFlow S ε δ φ := by
  classical
  obtain ⟨hS, -⟩ := h.isDotConfiguration
  have := hS.to_subtype
  obtain ⟨he, hdisj, -⟩ := Θ.cornerCoords_spec h hr
  have : LocallyCompactSpace Θ.space.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) _
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (CornerRounding.contDiff_profile.continuous_deriv (by simp)).continuousOn (s := Icc (-1 : ℝ) 1)
  set bidisc : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
  let face : (Unit ⊕ S) ⊕ (Fin m ⊕ (Fin m ⊕ S) × Bool) → Set Θ.space.carrier :=
    Sum.elim (Sum.elim (fun _ => Θ.ball '' (hollowBall S ε ∩ Metric.sphere 0 1))
        fun a => Θ.ball '' (hollowBall S ε ∩ {p | ‖secondCoord p - (a : ℂ)‖ = ε}))
      (Sum.elim (fun j => Θ.handle j '' (bidisc ∩ {z | ‖z.2‖ = 1}))
        fun ib => Θ.cornerCoords S ε δ ib.1 '' torusCore)
  let dom : (Unit ⊕ S) ⊕ (Fin m ⊕ (Fin m ⊕ S) × Bool) → Set Θ.space.carrier :=
    Sum.elim (fun _ => Θ.ball '' Metric.ball 0 (5 / 4))
      (Sum.elim (fun j => Θ.handle j '' handleBox)
        fun ib => Θ.cornerCoords S ε δ ib.1 '' torusBox)
  let fn : (Unit ⊕ S) ⊕ (Fin m ⊕ (Fin m ⊕ S) × Bool) → Θ.space.carrier → ℝ :=
    Sum.elim (Sum.elim (fun _ => readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => ‖x‖ ^ 2)
        fun a => readIn Θ.ball (Metric.ball 0 (5 / 4)) fun x => -‖secondCoord x - (a : ℂ)‖ ^ 2)
      (Sum.elim (fun j => readIn (Θ.handle j) handleBox fun z => ‖z.2‖ ^ 2)
        fun ib => readIn (Θ.cornerCoords S ε δ ib.1) torusBox
          fun z => -cornerSign ib.1 * (HandleRounding.wCoord z +
            (if ib.2 then K else -K) * HandleRounding.uCoord z))
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_ball
  have hhinj : ∀ j, InjOn (Θ.handle j) handleBox := fun j y hy y' hy' e =>
    (Θ.handle_eq j j y hy y' hy' e).2
  have hcinj : ∀ i, InjOn (Θ.cornerCoords S ε δ i) torusBox :=
    fun i y hy y' hy' e => (hdisj i i y hy y' hy' e).2
  have hbc : ∀ A ⊆ hollowBall S ε, IsClosed A → IsCompact (Θ.ball '' A) := fun A hA hAc =>
    ((isCompact_hollowBall S ε).of_isClosed_subset hAc hA).image_of_continuousOn fun p hp =>
      (Θ.isLocalDiffeomorphAt_ball p
        (mem_ball_of_norm_le_one (hA hp).1)).contMDiffAt.continuousAt.continuousWithinAt
  have hcompact : ∀ i, IsCompact (face i) := by
    rintro ((_ | a) | j | ib)
    · exact hbc _ inter_subset_left ((isClosed_hollowBall S ε).inter isClosed_sphere)
    · exact hbc _ inter_subset_left ((isClosed_hollowBall S ε).inter
        (isClosed_eq (continuous_secondCoord.sub continuous_const).norm continuous_const))
    · exact (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
        (isClosed_eq continuous_snd.norm continuous_const)).image_of_continuousOn fun z hz =>
          (Θ.isLocalDiffeomorphAt_handle j z
            (mem_handleBox_of_mem_bidisc hz.1)).contMDiffAt.continuousAt.continuousWithinAt
    · exact isCompact_torusCore.image_of_continuousOn fun z hz =>
        (he ib.1 z (torusCore_subset_torusBox
          hz)).contMDiffAt.continuousAt.continuousWithinAt
  have hsub : ∀ i, face i ⊆ dom i := by
    rintro ((_ | a) | j | ib)
    · exact image_mono fun p hp => mem_ball_of_norm_le_one hp.1.1
    · exact image_mono fun p hp => mem_ball_of_norm_le_one hp.1.1
    · exact image_mono fun z hz => mem_handleBox_of_mem_bidisc hz.1
    · exact image_mono torusCore_subset_torusBox
  have hopen : ∀ i, IsOpen (dom i) := by
    rintro (_ | j | ib)
    · exact isOpen_image_of_isLocalDiffeomorphAt isOpen_ball Θ.isLocalDiffeomorphAt_ball
    · exact isOpen_image_of_isLocalDiffeomorphAt hbox (Θ.isLocalDiffeomorphAt_handle j)
    · exact isOpen_image_of_isLocalDiffeomorphAt isOpen_torusBox (he ib.1)
  have hsmooth : ∀ i, ∀ x ∈ dom i, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fn i) x := by
    rintro ((_ | a) | j | ib) _ ⟨q, hq, rfl⟩
    · exact contMDiffAt_readIn isOpen_ball Θ.injOn_ball hq (Θ.isLocalDiffeomorphAt_ball q hq)
        (contDiff_norm_sq ℝ).contDiffAt
    · exact contMDiffAt_readIn isOpen_ball Θ.injOn_ball hq (Θ.isLocalDiffeomorphAt_ball q hq)
        (((Straightening.contDiff_secondCoord.sub contDiff_const).norm_sq ℝ).neg).contDiffAt
    · exact contMDiffAt_readIn hbox (hhinj j) hq (Θ.isLocalDiffeomorphAt_handle j q hq)
        (contDiffAt_snd.norm_sq ℝ)
    · obtain ⟨⟨h1, -⟩, h2, -⟩ := mem_torusBox_iff.1 hq
      have c1 := HandleRounding.contDiffAt_norm_fst (HandleRounding.ne_zero_of_lt_norm h1)
      have c2 := HandleRounding.contDiffAt_norm_snd (HandleRounding.ne_zero_of_lt_norm h2)
      exact contMDiffAt_readIn isOpen_torusBox (hcinj ib.1) hq (he ib.1 q hq)
        (contDiffAt_const.mul ((c1.sub c2).add
          (contDiffAt_const.mul ((c1.add c2).sub contDiffAt_const))))
  obtain ⟨V, hV, hVpos, -⟩ := HandleCalculus.exists_field_of_rates (f := fn) (W := fun _ => 0)
    (fun i => (hcompact i).isClosed) hopen hsub
    (fun i x hx => ((hsmooth i x hx).of_le (by simp)).contMDiffWithinAt)
    (fun x => by
      obtain ⟨v, h1, h2, h3, h4⟩ := exists_vector h hr x
      refine ⟨v, ?_⟩
      rintro ((_ | a) | j | ib) ⟨y, hy, e⟩
      · exact h1 y hy.1 (mem_sphere_zero_iff_norm.1 hy.2) e
      · exact h2 a a.2 y hy.1 hy.2 e
      · exact h3 j y hy.1 hy.2 e
      · exact h4 ib.1 y hy e _)
    isClosed_empty isOpen_empty (empty_subset ∅) (fun x hx => absurd hx (notMem_empty x))
    (fun _ _ _ hx => absurd hx (notMem_empty _))
  -- cut the field off outside a compact set
  obtain ⟨K₁, hK₁, hsub₁⟩ := exists_compact_superset (isCompact_iUnion hcompact)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n := ⊤)
    isOpen_interior.isClosed_compl (isCompact_iUnion hcompact).isClosed
    (disjoint_compl_left_iff_subset.2 hsub₁)
  obtain ⟨φ, hφ, h0, hint, hadd, -⟩ := Manifold.exists_contMDiff_flow
    (v := fun x => χ x • V x) (ContMDiff.smul_section χ.contMDiff hV) hK₁
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => by
      show χ x • V x = 0
      rw [show χ x = 0 from hχ0 fun hi => hx (interior_subset hi), zero_smul]
  have hrate : ∀ i, ∀ x ∈ face i, ∀ G : Θ.space.carrier → ℝ,
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G x →
        HasDerivAt (fun t => G (φ t x)) (differential (𝓡 4) 𝓘(ℝ, ℝ) G x (V x)) 0 :=
    fun i x hx G hG => by
      refine (hasDerivAt_orbit (hint x) (h0 x) hG).congr_deriv ?_
      rw [show χ x = 1 from hχ1 (mem_iUnion.2 ⟨i, hx⟩), one_smul]
  refine ⟨φ, hφ, h0, hadd, fun p hp hp1 => ?_, fun a ha p hp hpa => ?_, fun j q hq hq2 => ?_,
    fun i q hq u hu => ?_⟩
  · exact ⟨_, hVpos (.inl (.inl ())) _ ⟨p, ⟨hp, mem_sphere_zero_iff_norm.2 hp1⟩, rfl⟩,
      hrate (.inl (.inl ())) _ ⟨p, ⟨hp, mem_sphere_zero_iff_norm.2 hp1⟩, rfl⟩ _
        ((hsmooth (.inl (.inl ())) _
          ⟨p, mem_ball_of_norm_le_one hp.1, rfl⟩).mdifferentiableAt (by simp))⟩
  · exact ⟨_, hVpos (.inl (.inr ⟨a, ha⟩)) _ ⟨p, ⟨hp, hpa⟩, rfl⟩,
      hrate (.inl (.inr ⟨a, ha⟩)) _ ⟨p, ⟨hp, hpa⟩, rfl⟩ _
        ((hsmooth (.inl (.inr ⟨a, ha⟩)) _
          ⟨p, mem_ball_of_norm_le_one hp.1, rfl⟩).mdifferentiableAt (by simp))⟩
  · exact ⟨_, hVpos (.inr (.inl j)) _ ⟨q, ⟨hq, hq2⟩, rfl⟩,
      hrate (.inr (.inl j)) _ ⟨q, ⟨hq, hq2⟩, rfl⟩ _
        ((hsmooth (.inr (.inl j)) _
          ⟨q, mem_handleBox_of_mem_bidisc hq, rfl⟩).mdifferentiableAt (by simp))⟩
  · set x := Θ.cornerCoords S ε δ i q
    have hqb := torusCore_subset_torusBox hq
    obtain ⟨⟨h1, -⟩, h2, -⟩ := mem_torusBox_iff.1 hqb
    have c1 := HandleRounding.contDiffAt_norm_fst (HandleRounding.ne_zero_of_lt_norm h1)
    have c2 := HandleRounding.contDiffAt_norm_snd (HandleRounding.ne_zero_of_lt_norm h2)
    have hw := hrate (.inr (.inr (i, true))) x ⟨q, hq, rfl⟩ _
      ((contMDiffAt_readIn isOpen_torusBox (hcinj i) hqb (he i q hqb)
        (F := HandleRounding.wCoord) (c1.sub c2)).mdifferentiableAt (by simp))
    have hu' := hrate (.inr (.inr (i, true))) x ⟨q, hq, rfl⟩ _
      ((contMDiffAt_readIn isOpen_torusBox (hcinj i) hqb (he i q hqb)
        (F := HandleRounding.uCoord)
        ((c1.add c2).sub contDiffAt_const)).mdifferentiableAt (by simp))
    refine ⟨_, _, hw, hu', ?_⟩
    set a := differential (𝓡 4) 𝓘(ℝ, ℝ)
      (readIn (Θ.cornerCoords S ε δ i) torusBox HandleRounding.wCoord) x (V x)
    set b := differential (𝓡 4) 𝓘(ℝ, ℝ)
      (readIn (Θ.cornerCoords S ε δ i) torusBox HandleRounding.uCoord) x (V x)
    have hk : ∀ β : Bool, 0 < -cornerSign i * (a + (if β then K else -K) * b) := fun β => by
      have hp := hVpos (.inr (.inr (i, β))) x ⟨q, hq, rfl⟩
      have hd := hrate (.inr (.inr (i, β))) x ⟨q, hq, rfl⟩ _
        ((hsmooth (.inr (.inr (i, β))) x ⟨q, hqb, rfl⟩).mdifferentiableAt (by simp))
      have hd' : HasDerivAt (fun t => fn (.inr (.inr (i, β))) (φ t x))
          (-cornerSign i * (a + (if β then K else -K) * b)) 0 :=
        (hw.add (hu'.const_mul _)).const_mul (-cornerSign i)
      rwa [hd.unique hd'] at hp
    have hKu := abs_le.1 (hK u hu)
    have hp := hk true
    have hm := hk false
    simp only [if_true, Bool.false_eq_true, if_false] at hp hm
    rcases le_total 0 (cornerSign i * b) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hKu.2 hb]
    · nlinarith [mul_le_mul_of_nonpos_right hKu.1 hb]

end Thickening

end HandleCalculus.Handlebody

end
