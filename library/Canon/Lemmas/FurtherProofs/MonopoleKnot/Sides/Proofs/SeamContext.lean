/-
The context with which the induction over a hierarchy starts on a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.HandleMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Spread
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SeamSide
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.DualCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MirrorContext
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SideSheet

/-!
# The context on a closure

Let the seam of a closure of `M` be the identity on a handle of the auxiliary surface.  Then the two
coordinates of the handle are maps of the closure to the circle.  With the map that turns outside
`M` they form a context, with which the induction over a hierarchy of `M` starts.

## Main results

* `MonopoleKnot.Sides.IsSide.isConnectedFibre`
* `MonopoleKnot.Sides.IsSide.isContext`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real ComplexConjugate
open Sutured (SuturedManifold)
open Canon.Sutured (rateAlong turnRate)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP InstantonKnot

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {Q : Set (Surface.standard g)}

/-- At a point over `Q` there is a vector along which the maps of the surface change as along a
given vector of the surface, while the angle turns at a given rate. -/
theorem exists_vector (S : Seam B E E' h) (hQ : ∀ q ∈ Q, h (E.kB q) = E'.kB q) (hb : Q ⊆ d.body)
    (hQo : IsOpen Q) {q : Surface.standard g} (hq : q ∈ Q) {θ : ℝ} (hθ : θ ∈ Icc 0 π)
    (u : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ∃ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) (turn S) (S.cap (q, θ)) = s ∧ ∀ {f : Surface.standard g → ℂ},
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (spread S Q f) (S.cap (q, θ)) →
          MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f q →
            rateAlong (fun _ => v) (fun y => (spread S Q f y).im) (S.cap (q, θ)) =
              mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (f x).im) q u := by
  obtain ⟨φ, τ, hφ, h1, h2⟩ := exists_chart S hQ hb hQo hq hθ
  have hd := hφ.mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v = mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) φ (q, τ)
    (show EuclideanSpace ℝ (Fin 2) × ℝ from (u, -(s / 2))) := ⟨_, rfl⟩
  have hcomp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : S.Y → V}
      {F' : Surface.standard g × ℝ → V} {D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] V},
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F (S.cap (q, θ)) → (∀ᶠ w in 𝓝 (q, τ), F (φ w) = F' w) →
      HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) F' (q, τ) D →
        mfderiv (𝓡 3) 𝓘(ℝ, V) F (S.cap (q, θ)) v = D (u, -(s / 2)) := by
    intro V _ _ F F' D hF he hD
    rw [← h1] at hF ⊢
    rw [← hD.mfderiv, ← EventuallyEq.mfderiv_eq (f₁ := F ∘ φ) he, mfderiv_comp _ hF hd, hv]
    rfl
  refine ⟨v, ?_, fun {f} hf hf' => ?_⟩
  · have h3 : ∀ᶠ w in 𝓝 (q, τ), turn S (φ w) = exp ((-2 * w.2 : ℝ) * I) := h2.mono fun w h => h.2
    have h4 : HasDerivAt (fun t : ℝ => exp ((-2 * t : ℝ) * I))
        (-2 * I * exp ((-2 * τ : ℝ) * I)) τ := by
      simpa [mul_comm, mul_assoc] using
        (((hasDerivAt_id τ).const_mul (-2)).ofReal_comp.mul_const I).cexp
    have h5 := HasMFDerivAt.comp (g := fun t : ℝ => exp ((-2 * t : ℝ) * I)) (f := Prod.snd) (q, τ)
      h4.hasFDerivAt.hasMFDerivAt (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (q, τ))
    have h6 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (turn S) (S.cap (q, θ)) :=
      (contMDiffAt_turn S (cap_mem_outer S hQ hb hq hθ)).mdifferentiableAt (by simp)
    rw [turnRate_eq_im h6, complexRate, hcomp h6 h3 h5, ← h1, h3.self_of_nhds]
    change (conj (exp ((-2 * τ : ℝ) * I)) *
      ((-(s / 2) : ℝ) • (-2 * I * exp ((-2 * τ : ℝ) * I)) : ℂ)).im = s
    have h7 : exp ((-2 * τ : ℝ) * I) * conj (exp ((-2 * τ : ℝ) * I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [Complex.real_smul, show conj (exp ((-2 * τ : ℝ) * I)) *
      ((-(s / 2) : ℝ) * (-2 * I * exp ((-2 * τ : ℝ) * I))) = s * I by
        push_cast at h7 ⊢
        linear_combination s * I * h7]
    simp
  · have him : ∀ z : ℂ, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.im z := fun z =>
      Complex.imCLM.differentiableAt.mdifferentiableAt
    refine hcomp (F := fun y => (spread S Q f y).im) ((him _).comp _ hf) ?_
      (((him _).comp q hf').hasMFDerivAt.comp (f := Prod.fst) (q, τ)
        (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (q, τ)))
    filter_upwards [h2] with w hw
    obtain ⟨⟨hwq, t, ht, e⟩, -⟩ := hw
    rw [← e, spread_cap S hQ hb hwq ht]
    rfl

variable {S : Seam B E E' h} {k : S.Y → ℝ} {F : S.Y → ℂ} {δ : ℝ}

/-- On the circle `-1` is the real number that is not `1`. -/
theorem eq_neg_one_iff_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) : z = -1 ↔ z.im = 0 ∧ z ≠ 1 := by
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro rfl
    exact ⟨by simp, by norm_num⟩
  · have h3 : (z.re : ℂ) = z := Complex.ext rfl h1.symm
    rw [← h3, Complex.norm_real, Real.norm_eq_abs] at hz
    rcases eq_or_eq_neg_of_abs_eq hz with h4 | h4
    · exact absurd (by rw [← h3, h4, Complex.ofReal_one]) h2
    · rw [← h3, h4, Complex.ofReal_neg, Complex.ofReal_one]

/-- Outside the side the map is `-1` where the angle is. -/
theorem IsSide.eq_neg_one_iff (H : IsSide S k F δ) {y : S.Y} (hy : k y < 0) :
    F y = -1 ↔ turn S y = -1 := by
  obtain ⟨r, hr, h1, -⟩ := H.exists_rates y hy
  rw [eq_neg_one_iff_im_eq_zero (H.norm_eq_one y), eq_neg_one_iff_im_eq_zero (norm_turn S y), h1,
    mul_eq_zero, or_iff_right hr.ne', ne_eq, H.eq_one_iff]

/-- The product piece over the body is outside the side. -/
theorem IsSide.height_jB (H : IsSide S k F δ) {q : Surface.standard g} (hq : q ∈ d.body) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) : k (S.jW (B.jB (q, θ))) < 0 := by
  refine H.height_of_notMem _ fun ⟨m, hm, e⟩ => ?_
  obtain ⟨i, p, hp, rfl, -⟩ := (B.eq_iff m hm (q, θ) ⟨d.body_subset_punctured hq, hθ⟩).1
    (S.isOpenEmbedding_jW.injective e)
  exact d.band_notMem_body i hp hq

/-- The level `-1` outside the side is connected. -/
theorem IsSide.isPreconnected_level (H : IsSide S k F δ) :
    IsPreconnected {y | k y < 0 ∧ F y = -1} := by
  have hπ : π / 2 ∈ Ioo 0 π := ⟨by positivity, half_lt_self Real.pi_pos⟩
  let P : Surface.standard g → S.Y := fun q => S.jW (B.jB (q, π / 2))
  have hP : ContinuousOn P d.punctured := fun q hq =>
    ((S.isLocalDiffeomorph_jW _).contMDiffAt.continuousAt.comp_of_eq
      ((B.isLocalDiffeomorphAt_jB _ ⟨hq, hπ⟩).contMDiffAt.continuousAt.comp_of_eq
        (f := fun q => (q, π / 2)) (by fun_prop) rfl) rfl).continuousWithinAt
  have hlevel : {y | k y < 0 ∧ F y = -1} = P '' {q | q ∈ d.punctured ∧ k (P q) < 0} := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, hq, rfl⟩ := exists_of_turn_eq_neg_one S (H.mem_outer y h1)
        ((H.eq_neg_one_iff h1).1 h2)
      exact ⟨q, ⟨hq, h1⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h1⟩, rfl⟩
      exact ⟨h1, (H.eq_neg_one_iff h1).2 (turn_middle S hq)⟩
  have hband : ∀ i z r, r ∈ Ioo (0 : ℝ) (1 / 2) → (k (P (d.band i (z, r))) < 0 ↔ Real.sinh r < δ) :=
    fun i z r hr => by
      have hs := Real.sinh_pos_iff.2 hr.1
      have e : B.jA (K.lift (Real.sinh r, γ.collarToBoundary i (z, 0))) =
          B.jB (d.band i (z, r), π / 2) :=
        (B.eq_iff _ (K.lift_mem_interior hs) (_, π / 2) ⟨d.band_mem_punctured i hr.2, hπ⟩).2
          ⟨i, (z, r), hr, rfl, by simp [BoundaryCollar.arm_apply, elliptic]⟩
      have h1 := H.height_lift _ hs (γ.collarToBoundary i (z, 0))
      rwa [e] at h1
  have hbody : IsConnected d.body := isConnected_iff_connectedSpace.2 d.isOfType_body.connectedSpace
  rw [hlevel]
  obtain ⟨q₀, hq₀⟩ := hbody.nonempty
  refine (isPreconnected_of_forall q₀ fun q hq => ?_).image P (hP.mono fun q hq => hq.1)
  rcases d.mem_body_or_band hq.1 with h1 | ⟨i, ⟨z, r⟩, hr, rfl⟩
  · exact ⟨d.body, fun q hq => ⟨d.body_subset_punctured hq, H.height_jB hq hπ⟩, hq₀, h1,
      hbody.isPreconnected⟩
  · refine ⟨d.body ∪ (fun s => d.band i (z, s)) '' Icc 0 r, ?_, Or.inl hq₀, Or.inr ⟨r, ?_, rfl⟩,
      hbody.isPreconnected.union (d.band i (z, 0)) (d.band_zero_mem_body i z) ⟨0, ?_, rfl⟩
        (isPreconnected_Icc.image _ ?_)⟩
    · rintro _ (h1 | ⟨s, hs, rfl⟩)
      · exact ⟨d.body_subset_punctured h1, H.height_jB h1 hπ⟩
      · rcases hs.1.eq_or_lt with rfl | h0
        · exact ⟨d.band_mem_punctured i (by norm_num), H.height_jB (d.band_zero_mem_body i z) hπ⟩
        · have h1 : s ∈ Ioo (0 : ℝ) (1 / 2) := ⟨h0, hs.2.trans_lt hr.2⟩
          exact ⟨d.band_mem_punctured i h1.2, (hband i z s h1).2
            ((Real.sinh_le_sinh.2 hs.2).trans_lt ((hband i z r hr).1 hq.2))⟩
    · exact ⟨hr.1.le, le_rfl⟩
    · exact ⟨le_rfl, hr.1.le⟩
    · exact ((d.continuous_band i).comp (by fun_prop)).continuousOn

/-- **The map that turns outside the side has a connected fibre.** -/
theorem IsSide.isConnectedFibre (H : IsSide S k F δ) [CompactSpace E.S] {t : ℕ}
    (ht : Surface.IsOfType {y | F y = 1} t 0 0) (h2 : 2 ≤ t) : IsConnectedFibre F := by
  have h1 : {y | F y = 1} = range fun x : E.S => S.jS (0, x) :=
    ext fun y => (H.eq_one_iff y).trans (turn_eq_one_iff S)
  have hJ : Continuous fun x : E.S => S.jS (0, x) := continuous_iff_continuousAt.2 fun x =>
    (S.isLocalDiffeomorphAt_jS (0, x) (mem_bandOpens.2 (by simp [Real.pi_pos])))
      |>.contMDiffAt.continuousAt.comp_of_eq (f := fun x : E.S => ((0 : ℝ), x)) (by fun_prop) rfl
  let e : E.S ≃ₜ {y | F y = 1} := (hJ.isClosedEmbedding fun x x' e =>
    S.jS_zero_injective e).isEmbedding.toHomeomorph.trans (.setCongr h1.symm)
  refine ⟨⟨H.contMDiff, H.norm_eq_one⟩, fun y hy h1 => ?_,
    isConnected_iff_connectedSpace.2 ht.connectedSpace,
    (hasDualCurves_of_two_le (ht.of_homeomorph e.symm) h2).of_homeomorph
      ((Homeomorph.Set.univ E.S).trans e)⟩
  have h3 : k y < 0 := not_le.1 fun h3 => by
    have h4 := H.re_neg y h3
    rw [hy, Complex.one_re] at h4
    exact h4.not_gt one_pos
  obtain ⟨v, hv, -⟩ := H.exists_turn y h3.le
  have h4 : complexRate (fun _ => v) F y = 0 := by
    rw [complexRate, h1]
    rfl
  rw [turnRate_eq_im (H.contMDiff.mdifferentiableAt (by simp)), h4, mul_zero, Complex.zero_im] at hv
  exact hv.false

variable {a b : Surface.standard g → ℂ} {c : ℝ → Surface.standard g}

/-- **The context on a closure.** -/
theorem IsSide.isContext (H : IsSide S k F δ) (hH : IsHandlePair Q a b c)
    (hQd : ∀ i w, d.disc i w ∉ Q) (hQ : ∀ q ∈ Q, h (E.kB q) = E'.kB q) [CompactSpace E.S] {t : ℕ}
    (ht : Surface.IsOfType {y | F y = 1} t 0 0) (h2 : 2 ≤ t) :
    IsContext k (spread S Q a) (spread S Q b) F := by
  have hb : Q ⊆ d.body := fun q hq => d.mem_body.2 fun i u e => absurd (e ▸ hq) (hQd i u)
  obtain ⟨C, hCQ, hC, hC1⟩ := hH.exists_isCompact
  have hmem : ∀ q, a q = -1 → q ∈ Q := fun q hq => by
    by_contra h1
    have h3 := (hC1 q fun h4 => h1 (hCQ h4)).1.symm.trans hq
    norm_num at h3
  have hsa := contMDiff_spread S hQ hb hC hCQ (fun q hq => (hC1 q hq).1) hH.isOpen hH.contMDiff_left
  have hsb := contMDiff_spread S hQ hb hC hCQ (fun q hq => (hC1 q hq).2) hH.isOpen
    hH.contMDiff_right
  have hcap : ∀ q ∈ Q, ∀ θ ∈ Icc 0 π, k (S.cap (q, θ)) < 0 := fun q hq θ hθ => by
    rcases cap_cases S hQ hq hθ with h1 | h1
    · exact h1 ▸ H.height_of_notMem _ fun ⟨m, _, e⟩ => S.jS_zero_ne _ _ e.symm
    · exact S.cap_of_mem h1 ▸ H.height_jB (hb hq) h1
  have hlevel : ∀ y, spread S Q a y = -1 → ∃ q ∈ Q, ∃ θ ∈ Icc 0 π, S.cap (q, θ) = y ∧ a q = -1 ∧
      spread S Q b y = b q := fun y hy => by
    by_cases h1 : y ∈ S.cap '' (Q ×ˢ Icc 0 π)
    · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := h1
      exact ⟨q, hq, θ, hθ, rfl, (spread_cap S hQ hb hq hθ).symm.trans hy, spread_cap S hQ hb hq hθ⟩
    · rw [spread_of_notMem S h1] at hy
      norm_num at hy
  have hrates : ∀ y, spread S Q a y = -1 → ∀ r s t, ∃ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) (fun y => (spread S Q a y).im) y = r ∧
        (spread S Q b y = -1 → rateAlong (fun _ => v) (fun y => (spread S Q b y).im) y = s) ∧
          turnRate (fun _ => v) F y = t := fun y hy r s t => by
    obtain ⟨q, hq, θ, hθ, rfl, h1, h3⟩ := hlevel y hy
    obtain ⟨ρ, hρ, -, h4⟩ := H.exists_rates _ (hcap q hq θ hθ)
    obtain ⟨u, hu, hu'⟩ : ∃ u : EuclideanSpace ℝ (Fin 2),
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (a y).im) q u = r ∧
          (b q = -1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (b y).im) q u = s) := by
      by_cases h5 : b q = -1
      · obtain ⟨u, hu⟩ := hH.surjective q h1 h5 (r, s)
        have h6 : ∀ {f : Surface.standard g → ℂ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f →
            MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (f y).im) q := fun hf =>
          (Complex.imCLM.contDiff.contMDiff.comp hf).mdifferentiableAt (by simp)
        have h7 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun y => ((a y).im, (b y).im)) q
            ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (a y).im) q).prod
              (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (b y).im) q)) :=
          ⟨(h6 hH.contMDiff_left).continuousAt.prodMk (h6 hH.contMDiff_right).continuousAt,
            (h6 hH.contMDiff_left).hasMFDerivAt.2.prodMk (h6 hH.contMDiff_right).hasMFDerivAt.2⟩
        rw [h7.mfderiv] at hu
        exact ⟨u, congrArg Prod.fst hu, fun _ => congrArg Prod.snd hu⟩
      · obtain ⟨u, hu⟩ := hH.surjective_left q h1 r
        exact ⟨u, hu, fun h6 => absurd h6 h5⟩
    obtain ⟨v, hv, hv'⟩ := exists_vector S hQ hb hH.isOpen hq hθ u (t / ρ)
    refine ⟨v, (hv' (hsa.mdifferentiableAt (by simp))
      (hH.contMDiff_left.mdifferentiableAt (by simp))).trans hu, fun h5 => (hv'
        (hsb.mdifferentiableAt (by simp)) (hH.contMDiff_right.mdifferentiableAt (by simp))).trans
          (hu' (h3.symm.trans h5)), ?_⟩
    rw [h4, hv, mul_div_cancel₀ _ hρ.ne']
  have hone : ∀ y, 0 ≤ k y → ∀ᶠ z in 𝓝 y, spread S Q a z = 1 ∧ spread S Q b z = 1 := fun y hy => by
    have h1 : y ∉ S.cap '' (C ×ˢ Icc 0 π) := fun ⟨⟨q, θ⟩, ⟨hq, hθ⟩, e⟩ =>
      (e ▸ hcap q (hCQ hq) θ hθ).not_ge hy
    exact (eventually_spread_eq_one S hQ hb hC hCQ (fun q hq => (hC1 q hq).1) h1).and
      (eventually_spread_eq_one S hQ hb hC hCQ (fun q hq => (hC1 q hq).2) h1)
  have him {f : S.Y → ℂ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (z) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) z :=
    (Complex.imCLM.contDiff.contMDiff.comp hf).mdifferentiableAt (by simp)
  have hone' : {y | F y = 1} = range fun x : E.S => S.jS (0, x) :=
    ext fun y => (H.eq_one_iff y).trans (turn_eq_one_iff S)
  have him' : ∀ {y}, F y = 1 → ∀ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) (fun z => (F z).im) y = turnRate (fun _ => v) F y := fun h1 v => by
    rw [turnRate, h1]
    simp
  refine { H, H.isConnectedFibre ht h2 with
    contMDiff_left := hsa
    contMDiff_right := hsb
    norm_left := norm_spread S hH.norm_left
    norm_right := norm_spread S hH.norm_right
    surjective_mfderiv := fun y h1 h3 h4 => (surjective_mfderiv_three_iff (him hsa y) (him hsb y)
      (him H.contMDiff y)).2 fun r s t => ?_
    odd_ncard := ?_
    isPreconnected_level := H.isPreconnected_level
    eventually_eq_one := hone
    surjective_turn := fun y h1 h3 u => ?_
    exists_dual := ?_ }
  · obtain ⟨v, h5, h6, h7⟩ := hrates y h3 r s t
    exact ⟨v, h5, h6 h4, (him' h1 v).trans h7⟩
  · obtain ⟨q₀, hq₀⟩ := ncard_eq_one.1 hH.ncard_eq_one
    have h1 : {y | F y = 1 ∧ spread S Q a y = -1 ∧ spread S Q b y = -1} = {S.jS (0, E.kB q₀)} := by
      ext y
      constructor
      · rintro ⟨h3, h4, h5⟩
        obtain ⟨q, hq, θ, hθ, rfl, h6, h7⟩ := hlevel y h4
        obtain rfl := hq₀.subset ⟨h6, h7.symm.trans h5⟩
        rcases cap_cases S hQ hq hθ with h8 | h8
        · exact h8
        · obtain ⟨x, hx⟩ := hone'.subset h3
          exact absurd (hx.trans (S.cap_of_mem h8)) (S.jS_zero_ne _ _)
      · rintro rfl
        obtain ⟨h3, h4⟩ := hq₀.superset rfl
        have h5 := hmem q₀ h3
        have h6 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
        rw [← S.cap_zero]
        exact ⟨hone'.symm.subset ⟨_, (S.cap_zero q₀).symm⟩, (spread_cap S hQ hb h5 h6).trans h3,
          (spread_cap S hQ hb h5 h6).trans h4⟩
    rw [h1, ncard_singleton]
    exact odd_one
  · obtain ⟨v, h5, h6, h7⟩ := hrates y h1 u.1 u.2.1 u.2.2
    exact ⟨v, Prod.ext h5 (Prod.ext (h6 h3) h7)⟩
  · have hπ' : π / 2 ∈ Ioo 0 π := ⟨by positivity, half_lt_self Real.pi_pos⟩
    have hπ := Ioo_subset_Icc_self hπ'
    have hset : {y | F y = -1 ∧ spread S Q a y = -1} =
        (fun q => S.cap (q, π / 2)) '' {q | a q = -1} := by
      ext y
      constructor
      · rintro ⟨h1, h3⟩
        obtain ⟨q, hq, θ, hθ, rfl, h4, -⟩ := hlevel y h3
        have h5 := (H.eq_neg_one_iff (hcap q hq θ hθ)).1 h1
        refine ⟨q, h4, ?_⟩
        rcases cap_cases S hQ hq hθ with h6 | h6
        · rw [(turn_eq_one_iff S).2 ⟨_, h6.symm⟩] at h5
          norm_num at h5
        · obtain ⟨q', hq', h7⟩ := exists_of_turn_eq_neg_one S (cap_mem_outer S hQ hb hq hθ) h5
          rw [S.cap_of_mem h6] at h7
          rw [(Prod.mk.inj (B.injOn_jB ⟨hq', hπ'⟩ ⟨d.body_subset_punctured (hb hq), h6⟩
            (S.isOpenEmbedding_jW.injective h7))).2]
      · rintro ⟨q, h1, rfl⟩
        have h3 := hmem q h1
        refine ⟨(H.eq_neg_one_iff (hcap q h3 _ hπ)).2 ?_, (spread_cap S hQ hb h3 hπ).trans h1⟩
        exact (congrArg (turn S) (S.cap_of_mem hπ')).trans
          (turn_middle S (d.body_subset_punctured (hb h3)))
    have hcc := hH.isClosedCurve
    refine ⟨spread S Q a, fun t => S.cap (c t, π / 2), hsa, norm_spread S hH.norm_left, fun y hy =>
      (hone y hy).mono fun _ h => h.1, fun y h1 h3 => ?_, ⟨?_, fun t => ?_, fun t => ?_⟩,
      fun s hs t ht e => ?_, ?_, ?_⟩
    · refine (Canon.surjective_mfderiv_pair_iff (him H.contMDiff y) (him hsa y)).2 fun s t => ?_
      obtain ⟨v, h4, -, h5⟩ := hrates y h3 t 0 (-s)
      refine ⟨v, ?_, h4⟩
      rw [turnRate, h1, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero,
        zero_mul, sub_zero, neg_one_mul, neg_inj] at h5
      exact h5
    · exact S.continuousOn_cap.comp_continuous (hcc.continuous.prodMk continuous_const) fun t =>
        ⟨d.body_subset_punctured (hb (hmem _ (hcc.mem t))), hπ⟩
    · exact congrArg (fun q => S.cap (q, π / 2)) (hcc.periodic t)
    · exact hset.symm.subset ⟨_, hcc.mem t, rfl⟩
    · exact hH.injOn hs ht (eq_of_cap_eq S hQ hb (hmem _ (hcc.mem s)) (hmem _ (hcc.mem t)) hπ hπ e)
    · rw [hset, ← hH.range_eq, ← range_comp]
      rfl
    · obtain ⟨θ, h1, h3, h4⟩ := hH.hasDegree
      exact ⟨θ, h1, h3, fun t => (spread_cap S hQ hb (hmem _ (hcc.mem t)) hπ).trans (h4 t)⟩

end FurtherProofs.MonopoleKnot.Sides
