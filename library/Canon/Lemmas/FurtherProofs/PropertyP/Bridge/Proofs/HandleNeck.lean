/-
The neck of genus two around a hole with a handle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HandleField
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HandleTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.HandleSurface
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnedFrame

/-!
# The neck around a handle

A cylinder whose hole has a handle contains a neck over a surface of genus two.  For every complex
structure of the cylinder there is an embedding of the neck for which the complex structure is
constant in the frame of the neck.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsHandleChart.exists_neck`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold AlgebraicTopology
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {E : N → ℂ} {ρ : ℝ}

/-- The neck around a fibre, with two maps of the fibre to the circle. -/
def IsCollar.circleNeck [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hJ : IsCollar E J ρ) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {l r : S → ℂ} (hl : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ l) (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r)
    (hl1 : ∀ s, ‖l s‖ = 1) (hr1 : ∀ s, ‖r s‖ = 1)
    (h : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u r = m) :
    SurfaceNeck where
  carrier := S
  normal := collarNormal J f
  tangent := collarTangent J f
  isStableFrame := hJ.isStableFrame hf
  left := l
  right := r
  contMDiff_left := hl
  contMDiff_right := hr
  norm_left := hl1
  norm_right := hr1
  exists_odd := h

omit [IsManifold (𝓡 3) ∞ N] in
/-- An embedding of the product of a surface and an interval is a collar for some function. -/
theorem exists_isCollar_of_injOn (hρ : 0 < ρ) (hρπ : ρ ≤ Real.pi)
    (hJ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J) (hi : InjOn J (univ ×ˢ Ioo (-ρ) ρ))
    (hl : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J (s, t)) :
    ∃ E, IsCollar E J ρ := by
  let J' : S × Ioo (-ρ) ρ → N := fun a => J (a.1, a.2)
  have hJ' : Function.Injective J' := fun a b h => by
    have h1 : (a.1, (a.2 : ℝ)) = (b.1, (b.2 : ℝ)) := hi ⟨trivial, a.2.2⟩ ⟨trivial, b.2.2⟩ h
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)
  let E : N → ℂ := Function.extend J' (fun a => Complex.exp (a.2 * Complex.I)) fun _ => -1
  have hE : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, E (J (s, t)) = Complex.exp (t * Complex.I) := fun s t ht =>
    hJ'.extend_apply (fun a => Complex.exp (a.2 * Complex.I)) _ (s, ⟨t, ht⟩)
  refine ⟨E, hρ, hJ, hi, hl, hE, fun x hx => ?_⟩
  by_cases h : ∃ a, J' a = x
  · obtain ⟨⟨s, t, ht⟩, rfl⟩ := h
    refine ⟨s, ?_⟩
    show J (s, Complex.arg (E (J (s, t)))) = J (s, t)
    rw [hE s t ht, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos |>.2]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [show E x = -1 from Function.extend_apply' _ _ x h, Complex.arg_neg_one,
      abs_of_pos Real.pi_pos] at hx
    exact absurd hx hρπ.not_gt

end Collar

theorem IsSquareTimes.pow {W : Type*} [TopologicalSpace W] {U : Set W} {F G : W → ℂ}
    (h : IsSquareTimes U F G) (m : ℕ) : IsSquareTimes U (fun w => F w ^ m) fun w => G w ^ m := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨fun w => r w ^ m, hr.pow m, fun w hw => ⟨pow_ne_zero m (h w hw).1, by
    show G w ^ m = (r w ^ m) ^ 2 * F w ^ m
    rw [(h w hw).2, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]⟩⟩

/-- Positive multiples. -/
theorem IsSquareTimes.of_pos {W : Type*} [TopologicalSpace W] {U : Set W} {F G : W → ℂ}
    (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (h : ∀ w ∈ U, F w ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ G w = r * F w) : IsSquareTimes U F G :=
  .of_slitPlane hF hG fun w hw => by
    obtain ⟨h0, r, hr, h⟩ := h w hw
    rw [h, mul_div_cancel_right₀ _ h0]
    exact .inl hr

/-- The chart of the cylinder. -/
theorem isLocalDiffeomorphAt_cylinderChart {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {κ : ℂ × ℝ → N} {δ : ℝ} (hδ : δ ≠ 0) (t₀ : ℝ)
    {p : ℝ × ℂ × ℝ} (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ p.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ × ℝ) (𝓘(ℝ).prod (𝓡 3)) ∞
      (fun p : ℝ × ℂ × ℝ => (t₀ + δ * p.1, κ p.2)) p := by
  let A : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    { toEquiv := (Equiv.mulLeft₀ δ hδ).trans (Equiv.addLeft t₀)
      contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      contMDiff_invFun := (contDiff_const.mul (contDiff_const.add contDiff_id)).contMDiff }
  have h1 := (A.isLocalDiffeomorph p.1).prodMap h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  exact h1

namespace HoledCylinder.IsHandleChart

variable {C : HoledCylinder} {κ : ℂ × ℝ → C} {t₀ δ : ℝ} {Φ : ℂ × ℝ → ℝ}

theorem exists_neck (hC : C.IsHandleChart κ t₀ δ Φ) (hΦ : IsHandle Φ) {v : C → ℍ[ℝ]}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1) :
    ∃ (K : SurfaceNeck) (k : K.piece → C.piece) (ε : ℝ),
      (K.complexity = 2 ∧ ∃ m : ℕ, ∀ s, K.left s = K.right s ^ m) ∧ 0 < ε ∧ Piece.IsPart k ∧
      Piece.CarriesField k (fun _ => unitI) (fun x => v (C.base x).2) ∧
      (∀ x, ∃ p : ℝ × ℂ × ℝ, p.2.1 ≠ 0 ∧ C.base (k x) = (t₀ + δ * p.1, κ p.2) ∧
        turnedHeight Φ p = ε * ‖K.plane x‖ ∧ ∃ r : ℝ, 0 < r ∧ turnedHole Φ p = r * K.plane x) ∧
      ∀ p : ℝ × ℂ × ℝ, p.2.1 ≠ 0 →
        turnedHeight Φ p ∈ Ioo (ε * Real.exp (-1)) (ε * Real.exp 1) →
          ∀ y, C.base y = (t₀ + δ * p.1, κ p.2) → y ∈ range k := by
  obtain ⟨ε₁, X, c, M, hε₁, hX⟩ := hΦ.exists_isHandleTurn
  obtain ⟨S, _, _, _, _, _, _, j, ρ, hρ, hS, hj, hjB, hji, hjl, hjF, hjs, hodd⟩ := hΦ.exists_tube
  obtain ⟨rl, m, hrl, hrl'⟩ := hC.exists_left
  obtain ⟨rr, hrr, hrr'⟩ := hC.exists_right
  have hδ := hC.pos
  -- the size of the neck
  obtain ⟨ε, hε, hε1, hερ, hεπ⟩ : ∃ ε > 0, ε * Real.exp 1 < ε₁ ∧ ε * Real.exp 1 < ρ ∧
      δ * (ε * Real.exp 1) < Real.pi := by
    have he := Real.exp_pos 1
    have h1 : 0 < min ε₁ (min ρ (Real.pi / δ)) :=
      lt_min hX.pos (lt_min hρ (div_pos Real.pi_pos hδ))
    refine ⟨min ε₁ (min ρ (Real.pi / δ)) / 2 / Real.exp 1, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ he.ne']
    have h2 : min ε₁ (min ρ (Real.pi / δ)) / 2 < min ε₁ (min ρ (Real.pi / δ)) := half_lt_self h1
    refine ⟨h2.trans_le (min_le_left _ _),
      h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    rw [mul_comm, ← lt_div_iff₀ hδ]
    exact h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the collar
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 δ⁻¹ (inv_ne_zero hδ.ne'))
  have hA (u : ℝ) : A u = u * δ⁻¹ := rfl
  let D : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (S × ℝ) :=
    (Diffeomorph.refl (𝓡 2) S ∞).prodCongr A.toDiffeomorph
  let J : S × ℝ → C := fun a => κ (j (D a))
  let R : ℝ := min (δ * ρ) Real.pi
  have hJ0 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ J :=
    hC.contMDiffOn.comp_contMDiff (hj.comp D.contMDiff) fun a => hjB _
  have hR {u : ℝ} (hu : u ∈ Ioo (-R) R) : A u ∈ Ioo (-ρ) ρ := by
    have h1 := (abs_lt.2 hu).trans_le (min_le_left _ _)
    rw [hA, ← div_eq_mul_inv]
    exact abs_lt.1 (by rwa [abs_div, abs_of_pos hδ, div_lt_iff₀' hδ])
  obtain ⟨E, hJ⟩ : ∃ E, IsCollar E J R := by
    refine exists_isCollar_of_injOn (lt_min (mul_pos hδ hρ) Real.pi_pos) (min_le_right _ _) hJ0
      ?_ ?_
    · rintro ⟨s, u⟩ ⟨-, hu⟩ ⟨s', u'⟩ ⟨-, hu'⟩ h
      exact D.injective (hji ⟨trivial, hR hu⟩ ⟨trivial, hR hu'⟩ (hC.injOn (hjB _) (hjB _) h))
    · exact fun s u hu => ((D.isLocalDiffeomorph (s, u)).comp _ _ (hjl s _ (hR hu))).comp _ _
        (hC.isLocalDiffeomorphAt (hjB _))
  -- the neck
  let ζ : S → ℂ := fun s => (j (s, 0)).1
  have hζ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ζ :=
    contDiff_fst.contMDiff.comp (hj.comp (contMDiff_id.prodMk contMDiff_const))
  have hζ0 (s) : ζ s ≠ 0 := (hjB _).1
  have hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => ζ s / ‖ζ s‖ := fun s => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z / ‖z‖) (ζ s) :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (contDiffAt_norm ℝ (hζ0 s))).inv (by simpa using hζ0 s))
    exact h1.contMDiffAt.comp s (hζ s)
  have hr1 (s) : ‖ζ s / ‖ζ s‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hζ0 s))]
  set K : SurfaceNeck := hJ.circleNeck C.isLocalFrameOn (l := fun s => (ζ s / ‖ζ s‖) ^ m)
    ((contDiff_id.pow m).comp_contMDiff hr) hr (fun s => by rw [norm_pow, hr1, one_pow]) hr1 hodd
  have hK : K.complexity = 2 := by
    show -eulerCharacteristic S = 2
    rw [hS, neg_neg]
  -- the map
  let p : ℂ × K → ℝ × ℂ × ℝ := fun w => (ε * w.1.re, j (w.2, ε * w.1.im))
  let q : ℂ × K → ℝ × ℂ × ℝ := fun w => X (p w)
  let g : ℂ × K → ℝ × C := fun w => (t₀ + δ * (q w).1, κ (q w).2)
  have him {w} (hw : w ∈ K.region) : |ε * w.1.im| < ε * Real.exp 1 := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_mul_of_pos_left ((Complex.abs_im_le_norm _).trans_lt hw.2) hε
  have hpt {w} (hw : w ∈ K.region) : closedPoint Φ (p w) = ε * w.1 := by
    have h1 := hjF w.2 _ (abs_lt.1 ((him hw).trans hερ))
    rw [closedPoint, h1]
    exact Complex.ext (by simp [p]) (by simp)
  have hpU {w} (hw : w ∈ K.region) : p w ∈ closedTube Φ ε₁ := by
    refine ⟨(hjB _).1, ?_, ?_⟩
    · rw [hpt hw]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') (SurfaceNeck.ne_zero_of_mem hw)
    · rw [hpt hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact (mul_lt_mul_of_pos_left hw.2 hε).trans hε1
  have hpos {w} (hw : w ∈ K.region) : turnedHeight Φ (q w) = ε * ‖w.1‖ := by
    rw [hX.turnedHeight_apply (hpU hw), hpt hw, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
  have hq0 {w} (hw : w ∈ K.region) : (q w).2.1 ≠ 0 := by
    obtain ⟨r, h1, h2⟩ := hX.angle_apply (hpU hw)
    exact h2 ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 h1.ne') (hpU hw).1
  have hqh {w} (hw : w ∈ K.region) : 0 < turnedHeight Φ (q w) := by
    rw [hpos hw]
    exact mul_pos hε (norm_pos_iff.2 (SurfaceNeck.ne_zero_of_mem hw))
  have hqR {w} (hw : w ∈ K.region) : q w ∈ handleRegion :=
    hΦ.mem_of_turnedHeight_pos (hq0 hw) (hqh hw)
  have hqz {w} (hw : w ∈ K.region) : ∃ r : ℝ, 0 < r ∧ turnedHole Φ (q w) = r * w.1 := by
    obtain ⟨r, h1, h2⟩ := hX.turnedHole_apply (hpU hw)
    exact ⟨r * ε, mul_pos h1 hε, by rw [h2, hpt hw, Complex.ofReal_mul, mul_assoc]⟩
  -- the map is smooth
  have hre : ContDiff ℝ ∞ fun z : ℂ => ε * z.re := contDiff_const.mul Complex.reCLM.contDiff
  have him' : ContDiff ℝ ∞ fun z : ℂ => ε * z.im := contDiff_const.mul Complex.imCLM.contDiff
  have hp : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ × ℝ) ∞ p :=
    (hre.contMDiff.comp contMDiff_fst).prodMk_space
      (hj.comp (contMDiff_snd.prodMk (him'.contMDiff.comp contMDiff_fst)))
  have hq : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ × ℝ) ∞ q K.region :=
    hX.contDiffOn.contMDiffOn.comp hp.contMDiffOn fun w hw => hpU hw
  have hgs : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) ∞ g K.region := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ × ℝ) 𝓘(ℝ) ∞ fun p : ℝ × ℂ × ℝ => t₀ + δ * p.1 :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).contMDiff
    exact (h1.comp_contMDiffOn hq).prodMk (hC.contMDiffOn.comp
      (contDiff_snd.contMDiff.comp_contMDiffOn hq) fun w hw => (hqR hw).2)
  have hgi : InjOn g K.region := fun w hw w' hw' h => by
    have h1 : q w = q w' := Prod.ext
      (mul_left_cancel₀ hδ.ne' (add_left_cancel (congrArg Prod.fst h)))
      (hC.injOn (hqR hw).2 (hqR hw').2 (congrArg Prod.snd h))
    have h2 := hX.injOn (hpU hw) (hpU hw') h1
    have h3 := hji ⟨trivial, abs_lt.1 ((him hw).trans hερ)⟩
      ⟨trivial, abs_lt.1 ((him hw').trans hερ)⟩ (congrArg Prod.snd h2)
    exact Prod.ext (Complex.ext (mul_left_cancel₀ hε.ne' (congrArg Prod.fst h2))
      (mul_left_cancel₀ hε.ne' (congrArg Prod.snd h3))) (congrArg Prod.fst h3)
  -- the labels
  obtain ⟨r, hrc, hrl⟩ : ∃ r : Fin 2 → ℂ × K → ℂ, (∀ i, ContinuousOn (r i) K.region) ∧
      ∀ i, ∀ w ∈ K.region, r i w ≠ 0 ∧ C.label i (g w) = r i w ^ 2 * K.label i w := by
    have hqc : ContinuousOn q K.region := hq.continuousOn
    have h0 : IsSquareTimes (K.region : Set (ℂ × K)) (fun w => K.right w.2) fun w => (q w).2.1 := by
      have h1 : IsSquareTimes (K.region : Set (ℂ × K)) (fun w => K.right w.2) fun w => ζ w.2 :=
        .of_pos (K.contMDiff_right.continuous.comp continuous_snd).continuousOn
          (hζ.continuous.comp continuous_snd).continuousOn fun w _ =>
            ⟨norm_ne_zero_iff.1 ((hr1 w.2).trans_ne one_ne_zero), ‖ζ w.2‖,
              norm_pos_iff.2 (hζ0 w.2), by
                show ζ w.2 = ‖ζ w.2‖ * (ζ w.2 / ‖ζ w.2‖)
                rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hζ0 w.2)))]⟩
      have h2 := IsSquareTimes.of_homotopy (U := (K.region : Set (ℂ × K)))
        (K := fun a => (j (a.2.2, a.1 * (ε * a.2.1.im))).1)
        (continuous_fst.comp (hj.continuous.comp (by fun_prop))).continuousOn
        fun t _ w _ => (hjB _).1
      simp only [zero_mul, one_mul] at h2
      exact (h1.trans h2).trans (.of_pos (continuous_fst.comp (continuous_snd.comp
        hp.continuous)).continuousOn (continuous_fst.comp_continuousOn
          (continuous_snd.comp_continuousOn hqc)) fun w hw => ⟨(hjB _).1, hX.angle_apply (hpU hw)⟩)
    have hqn {w} (hw : w ∈ K.region) : turnedHole Φ (q w) ≠ 0 := by
      obtain ⟨r, h2, h3⟩ := hqz hw
      exact h3 ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (SurfaceNeck.ne_zero_of_mem hw)
    have h1 : IsSquareTimes (K.region : Set (ℂ × K)) (fun w => w.1)
        fun w => (q w).1 + Φ (q w).2 * Complex.I := by
      have h2 : ContinuousOn (fun w => turnedHole Φ (q w)) K.region :=
        hΦ.contDiffOn_turnedHole.continuousOn.comp hqc fun w hw => hq0 hw
      have h3 : ContinuousOn (fun w => ((q w).1 + Φ (q w).2 * Complex.I : ℂ)) K.region :=
        (Complex.continuous_ofReal.comp_continuousOn (continuous_fst.comp_continuousOn hqc)).add
          ((Complex.continuous_ofReal.comp_continuousOn (hΦ.contDiffOn.continuousOn.comp
            (continuous_snd.comp_continuousOn hqc) fun w hw => hq0 hw)).mul continuousOn_const)
      have h4 := IsSquareTimes.of_homotopy (U := (K.region : Set (ℂ × K)))
        (K := fun a => (1 - a.1) * turnedHole Φ (q a.2) +
          a.1 * ((q a.2).1 + Φ (q a.2).2 * Complex.I)) ?_ fun t _ w hw h0 => ?_
      · simp only [Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero, Complex.ofReal_one,
          sub_self, zero_add] at h4
        exact (IsSquareTimes.of_pos continuous_fst.continuousOn h2 fun w hw =>
          ⟨SurfaceNeck.ne_zero_of_mem hw, hqz hw⟩).trans h4
      · have h5 : Continuous fun a : ℝ × (ℂ × K) => (a.1 : ℂ) :=
          Complex.continuous_ofReal.comp continuous_fst
        exact ((continuous_const.sub h5).continuousOn.mul (h2.comp continuousOn_snd fun a ha =>
          ha.2)).add (h5.continuousOn.mul (h3.comp continuousOn_snd fun a ha => ha.2))
      · have h5 : (q w).1 = 0 := by
          have h6 := congrArg Complex.re h0
          simp only [turnedHole, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, Complex.zero_re] at h6
          linarith
        have h6 : turnedHole Φ (q w) = (q w).1 + Φ (q w).2 * Complex.I := by
          rw [turnedHole, h5, Real.smoothTransition.one_of_one_le (by norm_num), one_mul,
            add_sub_cancel, Complex.mk_eq_add_mul_I]
        rw [← h6, ← add_mul, sub_add_cancel, one_mul] at h0
        exact hqn hw h0
    have h2 : IsSquareTimes (K.region : Set (ℂ × K)) (fun w => K.right w.2)
        fun w => C.right (κ (q w).2) := h0.trans ⟨fun w => rr (q w).2,
          hrr.comp (continuous_snd.comp_continuousOn hqc) fun w hw => (hqR hw).2, fun w hw => by
            have h3 := hrr' _ (hqR hw).2
            exact ⟨fun h4 : rr (q w).2 = 0 => C.right_ne_zero _ (h3.trans (by rw [h4]; ring)), h3⟩⟩
    have h3 : IsSquareTimes (K.region : Set (ℂ × K)) (fun w => K.left w.2 * w.1)
        fun w => C.left (κ (q w).2) * C.hole (t₀ + δ * (q w).1, κ (q w).2) := by
      have h4 {w} (hw : w ∈ K.region) : (q w).1 ≠ 0 ∨ Φ (q w).2 ≠ 0 := by
        by_contra! h4
        exact hqn hw (turnedHole_eq_zero_iff.2 h4)
      refine ((h0.pow m).mul h1).trans ⟨fun w => rl (q w), hrl.comp hqc fun w hw =>
        ⟨(hqR hw).1, (hqR hw).2, h4 hw⟩, fun w hw => ?_⟩
      have h5 := hrl' _ (hqR hw).1 _ (hqR hw).2 (h4 hw)
      refine ⟨fun h6 : rl (q w) = 0 => hqn hw (turnedHole_eq_zero_iff.2
        ((hC.hole_eq_zero (hqR hw).1 (hqR hw).2).1 ?_)), h5⟩
      refine (mul_eq_zero.1 (h5.trans ?_)).resolve_left (C.left_ne_zero _)
      rw [show rl ((q w).1, (q w).2) = 0 from h6]
      ring
    obtain ⟨r₀, hr₀, h₀⟩ := h3
    obtain ⟨r₁, hr₁, h₁⟩ := h2
    exact ⟨![r₀, r₁], Fin.forall_fin_two.2 ⟨hr₀, hr₁⟩, Fin.forall_fin_two.2 ⟨h₀, h₁⟩⟩
  have hg : MapsTo g K.region C.part := fun w hw => by
    refine ⟨hC.mem_region (hqR hw).1 (hqR hw).2, fun h1 => ?_⟩
    obtain ⟨r, h2, h3⟩ := hqz hw
    rw [turnedHole_eq_zero_iff.2 ((hC.hole_eq_zero (hqR hw).1 (hqR hw).2).1 h1)] at h3
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (SurfaceNeck.ne_zero_of_mem hw) h3.symm
  -- the frames
  obtain ⟨P, hP, hP0, hP1, hPe⟩ : ∃ P : ℝ × (ℂ × K) → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i k, ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ) ∞ (fun a => P a i k)
        (univ ×ˢ K.region)) ∧
      (∀ t, ∀ w ∈ K.region, (P (t, w)).det ≠ 0) ∧ (∀ w ∈ K.region, P (0, w) = 1) ∧
      ∀ i, ∀ w ∈ K.region, mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) g w
        (stableFrame planeFrame K.normal K.tangent i w) =
          ∑ k, P (1, w) i k • cylinderFrame C.frame k (g w) := by
    obtain ⟨P, hP, hP0, hP1, hPe⟩ := hJ.exists_framePath C.isLocalFrameOn t₀ (mul_pos hδ hε)
    have h1 : (fun w : ℂ × K => (t₀ + δ * ε * w.1.re, J (w.2, δ * ε * w.1.im))) =
        fun w => (t₀ + δ * (p w).1, κ (p w).2) := funext fun w => by
      refine Prod.ext (congrArg (t₀ + ·) (mul_assoc _ _ _)) ?_
      show κ (j (w.2, δ * ε * w.1.im * δ⁻¹)) = κ (j (w.2, ε * w.1.im))
      rw [mul_assoc δ, mul_comm δ, mul_inv_cancel_right₀ hδ.ne']
    refine exists_turnedFramePath (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
      contDiff_polarFrame K.region.isOpen isOpen_handleRegion (hΦ.isOpen_closedTube ε₁)
      (fun p hp => linearIndependent_polarFrame hp.2.1)
      (κ := fun p => (t₀ + δ * p.1, κ p.2))
      (fun p hp => isLocalDiffeomorphAt_cylinderChart hδ.ne' t₀ (hC.isLocalDiffeomorphAt hp.2))
      hp.contMDiffOn (fun w hw => hpU hw) hX.contDiffOn hX.contDiffOn_path
      (fun t p hp => hX.path_mem t hp) (fun p hp => hX.path_zero hp) (fun p hp => hX.path_one hp)
      hX.contDiffOn_matrix (fun t p hp => hX.det_ne_zero t hp) (fun p hp => hX.matrix_zero hp)
      (fun p hp => hX.fderiv_apply hp) (fun i k => (hP i k).contMDiffOn)
      (fun t w hw => hP0 t w ?_) (fun w _ => hP1 w) fun i w hw => ?_
    · have h2 := him hw
      rw [mul_assoc, abs_mul, abs_of_pos hδ]
      exact lt_min (mul_lt_mul_of_pos_left (h2.trans hερ) hδ)
        ((mul_lt_mul_of_pos_left h2 hδ).trans hεπ)
    · have h2 : ∀ g' : ℂ × K → ℝ × C, g' = (fun w => (t₀ + δ * (p w).1, κ (p w).2)) →
          mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) g' w
            (stableFrame planeFrame K.normal K.tangent i w) =
              ∑ k, P (1, w) i k • cylinderFrame C.frame k (g' w) →
          mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3))
            (fun w => (t₀ + δ * (p w).1, κ (p w).2)) w
            (stableFrame planeFrame K.normal K.tangent i w) =
              ∑ k, P (1, w) i k • cylinderFrame C.frame k (t₀ + δ * (p w).1, κ (p w).2) := by
        rintro _ rfl h
        exact h
      exact h2 _ h1 (hPe i w)
  -- the complex structures
  obtain ⟨Q, hQ, hQ1, hQ0, hQv⟩ := exists_boxFieldPath (v := fun y => v (κ y))
    (hv.comp_contMDiffOn hC.contMDiffOn).contDiffOn fun y _ => hv1 _
  have hqs : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun a : ℝ × (ℂ × K) => Q (a.1, (q a.2).2)) (univ ×ˢ K.region) := by
    have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ, ℝ × ℂ × ℝ) ∞
        (fun a : ℝ × (ℂ × K) => (a.1, (q a.2).2)) (univ ×ˢ K.region) :=
      contMDiffOn_fst.prodMk_space (contDiff_snd.contMDiff.comp_contMDiffOn
        (hq.comp contMDiffOn_snd fun a ha => ha.2))
    exact hQ.contMDiffOn.comp h1 fun a ha => hq0 ha.2
  obtain ⟨k, hkp, hkv, hk⟩ : ∃ k : K.piece → C.piece, Piece.IsPart k ∧
      Piece.CarriesField k (fun _ => unitI) (fun x => v (C.base x).2) ∧
        ∀ x, C.base (k x) = g (K.base x) := by
    have h := IsLabelling.isPart_and_carriesField_map (hA := K.isLabelling)
      (hE := SurfaceNeck.finrank_neck) (he := K.isLocalFrameOn) (hA' := C.isLabelling)
      (hE' := HoledCylinder.finrank_cylinder) (he' := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
      hg (fun i w hw => (hrl i w hw).2) hgs hrc hgi hP hP0 hP1 hPe hqs (fun _ _ _ => hQ1 _)
      (s := fun _ => unitI) (s' := fun p => v p.2) (fun _ _ => hQ0 _) fun w hw => by
        obtain ⟨h1, h2⟩ := hΦ.norm_lt_of_turnedHeight_pos (hq0 hw) (hqh hw)
        exact hQv _ (hq0 hw) h2.le ((Complex.abs_im_le_norm (capCoord (q w)).1).trans (by linarith))
    exact ⟨_, h.1, h.2, fun x => IsLabelling.base_map hg (fun i w hw => (hrl i w hw).2) x⟩
  refine ⟨K, k, ε, ⟨hK, m, fun _ => rfl⟩, hε, hkp, hkv, fun x => ?_, fun a ha hah y hy => ?_⟩
  · have hx := SurfaceNeck.base_mem x
    exact ⟨q (K.base x), hq0 hx, hk x, hpos hx, hqz hx⟩
  · obtain ⟨b, hb, hba⟩ := hX.exists_eq ha ⟨(mul_pos hε (Real.exp_pos _)).trans hah.1,
      hah.2.trans hε1⟩
    have h1 : ‖closedPoint Φ b‖ ∈ Ioo (ε * Real.exp (-1)) (ε * Real.exp 1) := by
      rwa [← hX.turnedHeight_apply hb, hba]
    obtain ⟨s, hs⟩ := hjs b.2 (hΦ.closedTube_subset hε₁ hb).2
      ((Complex.abs_im_le_norm (closedPoint Φ b)).trans_lt (h1.2.trans hερ))
    have h2 : p ((ε⁻¹ : ℝ) * closedPoint Φ b, s) = b := by
      refine Prod.ext ?_ (Eq.trans ?_ hs)
      · show ε * ((ε⁻¹ : ℝ) * closedPoint Φ b).re = b.1
        rw [Complex.re_ofReal_mul, mul_inv_cancel_left₀ hε.ne']
        rfl
      · show j (s, ε * ((ε⁻¹ : ℝ) * closedPoint Φ b).im) = _
        rw [Complex.im_ofReal_mul, mul_inv_cancel_left₀ hε.ne']
        rfl
    have h3 : ((ε⁻¹ : ℝ) * closedPoint Φ b, s) ∈ range K.base := by
      rw [SurfaceNeck.range_base]
      show Real.exp (-1) < ‖(ε⁻¹ : ℝ) * closedPoint Φ b‖ ∧
        ‖(ε⁻¹ : ℝ) * closedPoint Φ b‖ < Real.exp 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hε).le,
        lt_inv_mul_iff₀ hε, inv_mul_lt_iff₀ hε]
      exact h1
    obtain ⟨x, hx⟩ := h3
    have h4 : C.base (k x) = C.base y := by
      rw [hk, hx, hy]
      show (t₀ + δ * (X (p _)).1, κ (X (p _)).2) = _
      rw [h2, hba]
    obtain ⟨g', hg'⟩ := HoledCylinder.base_eq_iff.1 h4
    exact ⟨g' • x, (hkp.map_smul g' x).trans hg'⟩

end HoledCylinder.IsHandleChart

end FurtherProofs.PropertyP
