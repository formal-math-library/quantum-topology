/-
Coordinates round a coupon over a surface, and its legs in them.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Box
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Cube
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Perturb
import Canon.Lemmas.RibbonGraph.Surface.Generic.Legs
import Canon.Lemmas.RibbonGraph.Surface.Generic.Tube
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Lemmas.RibbonGraph.Surface.SquareTube
import Canon.Lemmas.TangleGeneral.SmoothGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Coordinates round a coupon

The square of a coupon is the flat unit square of suitable coordinates `(n, x, y)` of the space
around it: `x` runs along its bases, `y` is the height in the square, and `n` leads to its front.
A leg leaves the square across a base, so near its end it is the graph of two functions of `y`, and
its framing is, up to a positive factor and a multiple of the velocity, the image of a vector
`(1, a, 0)`.

## Main definitions

* `FurtherNotions.CouponCube.thickSquare`: the neighbourhoods of the flat unit square.
* `FurtherNotions.CouponCube.IsSquareChart`: such coordinates.

## Main results

* `FurtherNotions.CouponCube.exists_squareChart`: they exist.
* `FurtherNotions.CouponCube.exists_height_parameter`: a framed curve parametrised by its height.
* `FurtherNotions.CouponCube.exists_legHeight`: one leg.
* `FurtherNotions.CouponCube.exists_legHeights`: all legs of a coupon.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB Function Filter Bundle
open FurtherNotions.SurfaceDeformation
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.CouponCube

/-! ### The coordinates -/

section

/-- The open box of the points whose distance from the flat unit square `{0} × [0, 1]²` is less
than `r` in every coordinate. -/
def thickSquare (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (-r) r ×ˢ Ioo (-r) (1 + r) ×ˢ Ioo (-r) (1 + r)

/-- A smooth map of the line into a short neighbourhood of the unit interval that is the identity
on a shorter one. -/
theorem exists_longClock {r : ℝ} (hr : 0 < r) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ s, θ s ∈ Ioo (-(2 * r)) (1 + 2 * r)) ∧ ∀ s ∈ Icc (-r) (1 + r), θ s = s := by
  have h0 : 0 < 1 + 2 * r := by linarith
  obtain ⟨ρ, h1, h2, h3⟩ := exists_smooth_retraction (δ := r / (1 + 2 * r)) (by positivity)
  refine ⟨fun s => -r + (1 + 2 * r) * ρ ((s + r) / (1 + 2 * r)),
    contDiff_const.add (contDiff_const.mul (h1.comp (by fun_prop))), fun s => ?_, fun s hs => ?_⟩
  · have h4 := h2 ((s + r) / (1 + 2 * r))
    have h5 := mul_lt_mul_of_pos_left h4.1 h0
    have h6 := mul_lt_mul_of_pos_left h4.2 h0
    rw [mul_neg, mul_div_cancel₀ _ h0.ne'] at h5
    rw [mul_add, mul_div_cancel₀ _ h0.ne'] at h6
    constructor <;> linarith
  · have h := (h3 ((s + r) / (1 + 2 * r)) ⟨div_nonneg (by linarith [hs.1]) h0.le,
      (div_le_one h0).2 (by linarith [hs.2])⟩).eq_of_nhds
    simp only [h, id_eq]
    rw [mul_div_cancel₀ _ h0.ne']
    ring

/-- The neighbourhoods of the flat unit square. -/
theorem exists_thickSquare_subset {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (h : ∀ q ∈ unitSquare, (0, q) ∈ V) : ∃ r > 0, thickSquare r ⊆ V := by
  have hc : IsCompact (Prod.mk (0 : ℝ) '' unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨δ, hδ, hδV⟩ := hc.exists_thickening_subset_open hV
    (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)
  refine ⟨δ / 2, by positivity, fun p ⟨h1, h2, h3⟩ => hδV (Metric.mem_thickening_iff.2
    ⟨_, ⟨(max 0 (min 1 p.2.1), max 0 (min 1 p.2.2)), ⟨clamp_mem _, clamp_mem _⟩, rfl⟩, ?_⟩)⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine (max_le ?_ (max_le ?_ ?_)).trans_lt (half_lt_self hδ)
  · rw [sub_zero]
    exact (abs_lt.2 h1).le
  · exact abs_sub_clamp_le (by positivity) h2.1.le h2.2.le
  · exact abs_sub_clamp_le (by positivity) h3.1.le h3.2.le

/-- A smooth map of space into a neighbourhood of the flat unit square that is the identity near
it. -/
theorem exists_spaceClock {r : ℝ} (hr : 0 < r) : ∃ Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Λ ∧
    (∀ p, Λ p ∈ thickSquare (2 * r)) ∧ ∀ p ∈ thickSquare r, Λ p = p := by
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := exists_clock 0 hr
  obtain ⟨η, hη, hη1, hη2⟩ := exists_longClock hr
  refine ⟨fun p => (θ p.1, η p.2.1, η p.2.2), (hθ.comp contDiff_fst).prodMk
    ((hη.comp (contDiff_fst.comp contDiff_snd)).prodMk (hη.comp (contDiff_snd.comp contDiff_snd))),
    fun p => ⟨?_, hη1 _, hη1 _⟩, fun p hp => ?_⟩
  · have := hθ1 p.1
    rw [sub_zero] at this
    exact abs_lt.1 this
  · obtain ⟨h1, h2, h3⟩ := hp
    show (θ p.1, η p.2.1, η p.2.2) = p
    rw [hθ2 p.1 (by rw [sub_zero]; exact (abs_lt.2 h1).le), hη2 _ (Ioo_subset_Icc_self h2),
      hη2 _ (Ioo_subset_Icc_self h3)]

/-- The neighbourhoods of the flat unit square grow with their thickness. -/
theorem thickSquare_mono {r r' : ℝ} (h : r ≤ r') : thickSquare r ⊆ thickSquare r' :=
  prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) (prod_mono
    (Ioo_subset_Ioo (neg_le_neg h) (add_le_add_right h 1))
    (Ioo_subset_Ioo (neg_le_neg h) (add_le_add_right h 1)))

/-- The neighbourhoods of the flat unit square are open. -/
theorem isOpen_thickSquare (r : ℝ) : IsOpen (thickSquare r) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The map `Ψ` of space into `M × ℝ` embeds the neighbourhood of width `r` of the flat unit square
over the open set `U`, at heights in `(0, 1)`, with its orientation, and it is the square `κ` on the
plane of the flat square. -/
structure IsSquareChart (U : Opens M) (κ : ℝ × ℝ → M × ℝ) (Ψ : ℝ × ℝ × ℝ → M × ℝ) (r : ℝ) :
    Prop where
  pos : 0 < r
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Ψ
  injOn : InjOn Ψ (thickSquare r)
  det3_pos : ∀ p ∈ thickSquare r, 0 < det3 (spaceDeriv Ψ p (1, 0, 0)) (spaceDeriv Ψ p (0, 1, 0))
    (spaceDeriv Ψ p (0, 0, 1))
  square : ∀ q : ℝ × ℝ, (0, q) ∈ thickSquare r → Ψ (0, q) = κ q
  mem : ∀ p ∈ thickSquare r, (Ψ p).1 ∈ U ∧ (Ψ p).2 ∈ Ioo (0 : ℝ) 1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **Coordinates round a coupon**: the square of a coupon is the flat unit square of smooth
coordinates of the space around it. -/
theorem exists_squareChart [T2Space M] (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons) :
    ∃ (Ψ : ℝ × ℝ × ℝ → M × ℝ) (r : ℝ), IsSquareChart U (S.plaque c) Ψ r := by
  obtain ⟨T, W, hW, hQW, hT, hT0, -, hdet, -, hinj, hN⟩ := exists_tubes (ι := Unit)
    (κ := fun _ _ => S.plaque c)
    (fun _ => ((S.plaque_contMDiff c).1.prodMk (S.plaque_contMDiff c).2.contMDiff).comp
      contDiff_snd.contMDiff)
    (fun _ _ _ => S.plaque_immersion c) (fun _ _ _ => S.plaque_upward c)
    (fun _ _ _ _ q hq q' hq' h => ⟨rfl, (S.plaque_injective c c q q' hq hq' h).2⟩)
    (N := {p | p.2.1 ∈ U ∧ p.2.2 ∈ Ioo (0 : ℝ) 1})
    ((U.isOpen.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)))
    (fun _ _ _ q hq => S.plaque_mem c q hq)
  set J : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun p => (0, p.2.1, p.2.2, p.1) with hJ
  have hJs : ContDiff ℝ ∞ J := by fun_prop
  obtain ⟨r, hr, hrW⟩ := exists_thickSquare_subset (hW.preimage hJs.continuous)
    fun q hq => hQW 0 (left_mem_Icc.2 zero_le_one) q hq
  obtain ⟨Λ, hΛ, hΛ1, hΛ2⟩ := exists_spaceClock (half_pos hr)
  rw [mul_div_cancel₀ _ two_ne_zero] at hΛ1
  have hsub : thickSquare (r / 2) ⊆ thickSquare r := thickSquare_mono (half_le_self hr.le)
  have hΨ : ∀ p ∈ thickSquare (r / 2), T () (J (Λ p)) = T () (J p) := fun p hp => by rw [hΛ2 p hp]
  refine ⟨fun p => T () (J (Λ p)), r / 2, half_pos hr, ?_, ?_, fun p hp => ?_, fun q hq => ?_,
    fun p _ => hN () _ (hrW (hΛ1 p))⟩
  · exact (hT ()).comp_contMDiff (hJs.comp hΛ).contMDiff fun p => hrW (hΛ1 p)
  · intro p hp p' hp' h
    simp only [hΨ p hp, hΨ p' hp'] at h
    have h1 := (hinj () () _ (hrW (hsub hp)) _ (hrW (hsub hp')) rfl h).2
    simp only [hJ, Prod.mk.injEq, true_and] at h1
    exact Prod.ext h1.2.2 (Prod.ext h1.1 h1.2.1)
  · set K : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) with hK
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun u => T () (0, u))
        (K p) := mdifferentiableAt_slice hW (hT ()) (hrW (hsub hp))
    have hv : ∀ v, spaceDeriv (fun p => T () (J (Λ p))) p v =
        spaceDeriv (fun u => T () (0, u)) (K p) (K v) := by
      intro v
      have h1 : (fun p => T () (J (Λ p))) =ᶠ[𝓝 p] fun p => T () (0, K p) := by
        filter_upwards [(isOpen_thickSquare (r / 2)).mem_nhds hp] with p' hp'
        exact hΨ p' hp'
      rw [spaceDeriv_congr h1, spaceDeriv_comp_model (g := fun u => T () (0, u)) hd
        K.differentiableAt, K.fderiv]
    rw [hv, hv, hv]
    have h2 := hdet () _ (hrW (hsub hp))
    have h3 : ∀ a b c : ℝ × ℝ × ℝ, det3 a b c = det3 c a b := fun a b c => by
      unfold det3
      ring
    rw [h3] at h2
    exact h2
  · exact (hΨ _ hq).trans (hT0 () 0 q.1 q.2)

end

/-! ### The legs -/

section

/-- A framed curve through a point of a space with coordinates `(n, x, y)`, given by `P`, which
crosses there the level of `y` within the level of `n`, with the framing on the side of growing
`n`, can be parametrised by `y`: it is `y ↦ P (f y, g y, y)`, and the framing is `(1, a y, 0)` up
to a positive factor and a multiple of the velocity. -/
theorem exists_height_parameter {P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Γ N : ℝ → ℝ × ℝ × ℝ}
    {O : Set (ℝ × ℝ × ℝ)} {J : Set ℝ} (hO : IsOpen O) (hJ : IsOpen J) {p : ℝ × ℝ × ℝ} {s₀ : ℝ}
    (hp : p ∈ O) (hs₀ : s₀ ∈ J) (hP : ContDiffOn ℝ ∞ P O) (hΓ : ContDiffOn ℝ ∞ Γ J)
    (hN : ContDiffOn ℝ ∞ N J) (hinj : Injective (fderiv ℝ P p)) (h0 : P p = Γ s₀)
    {D n : ℝ × ℝ × ℝ} (hD : fderiv ℝ P p D = deriv Γ s₀) (hD1 : D.1 = 0) (hD2 : D.2.2 ≠ 0)
    (hn : fderiv ℝ P p n = N s₀) (hn1 : 0 < n.1) :
    ∃ σ f g a : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ a ∧
      σ p.2.2 = s₀ ∧ f p.2.2 = p.1 ∧ g p.2.2 = p.2.1 ∧
      ∀ᶠ y in 𝓝 p.2.2, (f y, g y, y) ∈ O ∧ P (f y, g y, y) = Γ (σ y) ∧ σ y ∈ J ∧
        0 < D.2.2 * deriv σ y ∧ ∃ m > (0 : ℝ), ∃ l : ℝ, N (σ y) =
          m • fderiv ℝ P (f y, g y, y) (1, a y, 0) + l • deriv Γ (σ y) := by
  have hbij : Bijective (fderiv ℝ P p) := ⟨hinj,
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ P p).toLinearMap)).1 hinj⟩
  obtain ⟨V, W, Q, hV, hpV, hVO, hW, hPW, hQ, hQV, hQW⟩ :=
    TangleGeneral.exists_smoothLocalInverse hO hP hp hbij
  set J₁ : Set ℝ := J ∩ Γ ⁻¹' W with hJ₁
  have hJ₁o : IsOpen J₁ := hΓ.continuousOn.isOpen_inter_preimage hJ hW
  have hs₁ : s₀ ∈ J₁ := ⟨hs₀, by rw [mem_preimage, ← h0]; exact hPW⟩
  set u : ℝ → ℝ × ℝ × ℝ := fun s => Q (Γ s) with hu
  have hus : ContDiffOn ℝ ∞ u J₁ := hQ.comp (hΓ.mono inter_subset_left) fun s hs => hs.2
  have hu0 : u s₀ = p := by rw [hu]; simp only [← h0]; exact (hQV p hpV).2
  have huV : ∀ s ∈ J₁, u s ∈ V ∧ P (u s) = Γ s := fun s hs => hQW _ hs.2
  set v : ℝ → ℝ × ℝ × ℝ := fun s => deriv u s with hv
  have hvs : ContDiffOn ℝ ∞ v J₁ := hus.deriv_of_isOpen hJ₁o (by simp)
  set k : ℝ → ℝ × ℝ × ℝ := fun s => fderiv ℝ Q (Γ s) (N s) with hk
  have hks : ContDiffOn ℝ ∞ k J₁ :=
    ((hQ.fderiv_of_isOpen hW (m := ∞) (by simp)).comp (hΓ.mono inter_subset_left)
      fun s hs => hs.2).clm_apply (hN.mono inter_subset_left)
  have hPat : ∀ w ∈ V, DifferentiableAt ℝ P w := fun w hw =>
    (hP.contDiffAt (hO.mem_nhds (hVO hw))).differentiableAt (by simp)
  have hud : ∀ s ∈ J₁, HasDerivAt u (v s) s := fun s hs =>
    ((hus.contDiffAt (hJ₁o.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  -- the differential of `P` carries `v` and `k` to the velocity and the framing
  have hPv : ∀ s ∈ J₁, fderiv ℝ P (u s) (v s) = deriv Γ s := by
    intro s hs
    have h2 := (hPat _ (huV s hs).1).hasFDerivAt.comp_hasDerivAt s (hud s hs)
    have h3 : P ∘ u =ᶠ[𝓝 s] Γ := by
      filter_upwards [hJ₁o.mem_nhds hs] with r hr using (huV r hr).2
    rw [← h3.deriv_eq, h2.deriv]
  have hPk : ∀ s ∈ J₁, fderiv ℝ P (u s) (k s) = N s := by
    intro s hs
    have h1 : HasFDerivAt Q (fderiv ℝ Q (Γ s)) (Γ s) :=
      ((hQ.contDiffAt (hW.mem_nhds hs.2)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (hPat _ (huV s hs).1).hasFDerivAt.comp (Γ s) h1
    have h3 : P ∘ Q =ᶠ[𝓝 (Γ s)] id := by
      filter_upwards [hW.mem_nhds hs.2] with r hr using (hQW r hr).2
    have h4 := h2.fderiv.symm.trans h3.fderiv_eq
    rw [fderiv_id] at h4
    exact congrArg (fun L => L (N s)) h4
  have hv0 : v s₀ = D := hinj (by rw [hD, ← hPv s₀ hs₁, hu0])
  have hk0 : k s₀ = n := hinj (by rw [hn, ← hPk s₀ hs₁, hu0])
  -- the coefficients of the framing
  set A : ℝ → ℝ := fun s => (k s).2.1 * (v s).2.2 - (k s).2.2 * (v s).2.1 with hA
  set B : ℝ → ℝ := fun s => (k s).1 * (v s).2.2 - (k s).2.2 * (v s).1 with hB
  have hAs : ContDiffOn ℝ ∞ A J₁ :=
    (hks.snd.fst.mul hvs.snd.snd).sub (hks.snd.snd.mul hvs.snd.fst)
  have hBs : ContDiffOn ℝ ∞ B J₁ := (hks.fst.mul hvs.snd.snd).sub (hks.snd.snd.mul hvs.fst)
  set J₂ : Set ℝ := J₁ ∩ (fun s => (D.2.2 * (v s).2.2, D.2.2 * B s)) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
    with hJ₂
  have hJ₂o : IsOpen J₂ := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hJ₁o (isOpen_Ioi.prod isOpen_Ioi)
    exact (continuousOn_const.mul hvs.snd.snd.continuousOn).prodMk
      (continuousOn_const.mul hBs.continuousOn)
  have hs₂ : s₀ ∈ J₂ := by
    refine ⟨hs₁, ?_, ?_⟩
    · show 0 < D.2.2 * (v s₀).2.2
      rw [hv0]
      exact mul_self_pos.2 hD2
    · show 0 < D.2.2 * ((k s₀).1 * (v s₀).2.2 - (k s₀).2.2 * (v s₀).1)
      rw [hv0, hk0, hD1]
      have := mul_pos hn1 (mul_self_pos.2 hD2)
      linarith
  have hB0 : ∀ s ∈ J₂, B s ≠ 0 := fun s hs h0 => by
    have : 0 < D.2.2 * B s := hs.2.2
    simp [h0] at this
  -- the parameter as a function of `y`
  set h : ℝ → ℝ := fun s => (u s).2.2 with hh
  have hhd : ∀ s ∈ J₁, HasDerivAt h (v s).2.2 s := fun s hs => by
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := u s)).comp_hasDerivAt s (hud s hs)
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := (u s).2)).comp_hasDerivAt s h1
  have hhb : Bijective (fderiv ℝ h s₀) := by
    have h1 : ∀ r : ℝ, fderiv ℝ h s₀ r = r * D.2.2 := fun r => by
      rw [(hhd s₀ hs₁).hasFDerivAt.fderiv, hv0]
      simp
    refine ⟨fun r r' hr => ?_, fun r => ⟨r / D.2.2, ?_⟩⟩
    · rw [h1, h1] at hr
      exact mul_right_cancel₀ hD2 hr
    · rw [h1, div_mul_cancel₀ _ hD2]
  obtain ⟨V', W', ρ, hV', hsV', hV'J, hW', hsW', hρ, hρV', hρW'⟩ :=
    TangleGeneral.exists_smoothLocalInverse hJ₂o
      ((hus.mono inter_subset_left).snd.snd : ContDiffOn ℝ ∞ h J₂) hs₂ hhb
  rw [hu0] at hsW'
  have hρJ : ∀ y ∈ W', ρ y ∈ J₂ := fun y hy => hV'J (hρW' y hy).1
  have hfg : ContDiffOn ℝ ∞ (fun y => u (ρ y)) W' :=
    (hus.mono inter_subset_left).comp hρ fun y hy => hρJ y hy
  have ha : ContDiffOn ℝ ∞ (fun y => A (ρ y) / B (ρ y)) W' :=
    ((hAs.mono inter_subset_left).comp hρ fun y hy => hρJ y hy).div
      ((hBs.mono inter_subset_left).comp hρ fun y hy => hρJ y hy) fun y hy => hB0 _ (hρJ y hy)
  have hext : ∀ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ W' →
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ =ᶠ[𝓝 p.2.2] φ := fun φ hφ =>
    Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt <| by
      filter_upwards [hW'.mem_nhds hsW'] with y hy using hφ.contDiffAt (hW'.mem_nhds hy)
  obtain ⟨σ, hσ, hσe⟩ := hext ρ hρ
  obtain ⟨f, hf, hfe⟩ := hext _ hfg.fst
  obtain ⟨g, hg, hge⟩ := hext _ hfg.snd.fst
  obtain ⟨a, has, hae⟩ := hext _ ha
  have hρ0 : ρ p.2.2 = s₀ := by
    have := (hρV' s₀ hsV').2
    rwa [hu0] at this
  refine ⟨σ, f, g, a, hσ, hf, hg, has, hσe.eq_of_nhds.trans hρ0, ?_, ?_, ?_⟩
  · rw [hfe.eq_of_nhds, hρ0, hu0]
  · rw [hge.eq_of_nhds, hρ0, hu0]
  filter_upwards [hW'.mem_nhds hsW', hσe.eventually_nhds, hfe, hge, hae] with y hy h0 h2 h3 h4
  have h1 : σ =ᶠ[𝓝 y] ρ := h0
  have hJy := hρJ y hy
  have hσy : σ y = ρ y := h1.eq_of_nhds
  have huy : (f y, g y, y) = u (ρ y) := by
    rw [h2, h3]
    exact Prod.ext rfl (Prod.ext rfl (hρW' y hy).2.symm)
  rw [huy, hσy, h4]
  have hv2 : 0 < D.2.2 * (v (ρ y)).2.2 := hJy.2.1
  have hB2 : 0 < D.2.2 * B (ρ y) := hJy.2.2
  have hv2' : (v (ρ y)).2.2 ≠ 0 := fun h0 => by simp [h0] at hv2
  refine ⟨hVO (huV _ hJy.1).1, (huV _ hJy.1).2, hJy.1.1, ?_, ?_⟩
  · have h5 : HasDerivAt ρ (deriv ρ y) y :=
      ((hρ.contDiffAt (hW'.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
    have h6 := (hhd _ hJy.1).comp y h5
    have h7 : h ∘ ρ =ᶠ[𝓝 y] id := by
      filter_upwards [hW'.mem_nhds hy] with r hr using (hρW' r hr).2
    have h8 : (v (ρ y)).2.2 * deriv ρ y = 1 := by
      rw [← h6.deriv, h7.deriv_eq, deriv_id]
    rw [h1.deriv_eq, eq_inv_of_mul_eq_one_right h8, ← div_eq_mul_inv,
      ← mul_div_mul_right _ _ hv2']
    exact div_pos hv2 (mul_self_pos.2 hv2')
  · refine ⟨B (ρ y) / (v (ρ y)).2.2, ?_, (k (ρ y)).2.2 / (v (ρ y)).2.2, ?_⟩
    · rw [← mul_div_mul_left _ _ hD2]
      exact div_pos hB2 hv2
    · rw [← hPk _ hJy.1, ← hPv _ hJy.1, ← map_smul, ← map_smul, ← map_add]
      congr 1
      have hB' := hB0 _ hJy
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        simp only [hB]
        ring
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
        rw [div_mul_div_comm, mul_comm (B (ρ y)), mul_div_mul_right _ _ hB']
        field_simp
        simp only [hA]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- **A leg by height.** In coordinates `Ψ` round a square a framed curve attached to its base `top`
is, near its end, the graph over the height `y` of two functions `f` and `g`, at the distance `τ y`
from the end, and its framing is the image of `(1, a y, 0)` up to a positive factor and a multiple
of the velocity. -/
theorem exists_legHeight {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → M × ℝ} {e top : Bool}
    {x₀ : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ γ)
    (hν : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun s =>
      (⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
    (hν3 : ContDiff ℝ ∞ fun s => (ν s).2.2) (h : IsSurfaceLegAt γ ν κ e top x₀)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {U : Opens M} {Ψ : ℝ × ℝ × ℝ → M × ℝ} {r : ℝ}
    (hΨ : IsSquareChart U κ Ψ r) :
    ∃ f g a τ : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ τ ∧
      f (level top) = 0 ∧ g (level top) = x₀ ∧ τ (level top) = 0 ∧
      ∀ᶠ y in 𝓝 (level top), (f y, g y, y) ∈ thickSquare r ∧
        γ (fromEnd e (τ y)) = Ψ (f y, g y, y) ∧ 0 < outward top * deriv τ y ∧
          ∃ m > (0 : ℝ), ∃ l : ℝ, ν (fromEnd e (τ y)) =
            m • spaceDeriv Ψ (f y, g y, y) (1, a y, 0) +
              l • spaceDeriv γ (fromEnd e (τ y)) 1 := by
  obtain ⟨h0, ⟨a₀, b, hb, hvel⟩, hpos⟩ := h
  have hr := hΨ.pos
  have hW := isOpen_thickSquare r
  set p : ℝ × ℝ × ℝ := (0, x₀, level top) with hp
  have hx : p ∈ thickSquare r := by
    refine ⟨⟨by simp [hp, hr], hr⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · show -r < x₀
      linarith [hx₀.1]
    · show x₀ < 1 + r
      linarith [hx₀.2]
    · show -r < level top
      cases top <;> simp only [level] <;> norm_num <;> linarith
    · show level top < 1 + r
      cases top <;> simp only [level] <;> norm_num <;> linarith
  have hTp : Ψ p = γ (level e) := (hΨ.square _ hx).trans h0.symm
  set x := (γ (level e)).1 with hxdef
  have hTm : ∀ w, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Ψ w :=
    fun w => hΨ.contMDiff.mdifferentiableAt (by simp)
  have hγm : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) γ s :=
    fun s => hγ.mdifferentiableAt (by simp)
  -- the differential of `Ψ` at the attached end
  obtain ⟨L, hL⟩ := exists_spaceDerivCLM Ψ p
  have hdet : 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) := by
    simpa only [hL] using hΨ.det3_pos p hx
  have hLi : Injective L := injective_of_det3_pos L hdet
  obtain ⟨n, hn⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hLi (ν (level e))
  have hκ : ∀ v : ℝ × ℝ, spaceDeriv κ (x₀, level top) v = L (0, v.1, v.2) := by
    intro v
    have hι : HasFDerivAt (fun q : ℝ × ℝ => ((0 : ℝ), q.1, q.2))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) (x₀, level top) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_fst.prodMk hasFDerivAt_snd)
    have h1 : (fun q : ℝ × ℝ => Ψ (0, q.1, q.2)) =ᶠ[𝓝 (x₀, level top)] κ := by
      filter_upwards [(show Continuous fun q : ℝ × ℝ => ((0 : ℝ), q.1, q.2) by
        fun_prop).continuousAt.preimage_mem_nhds (hW.mem_nhds hx)] with q hq
      exact hΨ.square q hq
    rw [← spaceDeriv_congr h1, spaceDeriv_comp_model (g := Ψ)
      (ι := fun q : ℝ × ℝ => ((0 : ℝ), q.1, q.2)) (hTm _) hι.differentiableAt, hι.fderiv, hL]
    rfl
  have hn1 : 0 < n.1 := by
    have h1 : 0 < det3 (L (0, 1, 0)) (L (0, 0, 1)) (L n) := by
      rw [show L n = ν (level e) from hn]
      simpa only [hκ] using hpos
    rw [det3_map] at h1
    simpa [det3] using pos_of_mul_pos_right h1 hdet.le
  have he : outward e * outward e = 1 := by cases e <;> simp [outward]
  have hD : L (-outward e • (0, a₀, b * outward top)) = spaceDeriv γ (level e) 1 := by
    have h1 : L (0, a₀, b * outward top) = -outward e • spaceDeriv γ (level e) 1 := by
      rw [hvel, hκ, hκ, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [map_smul, h1, smul_smul, neg_mul_neg, he, one_smul]
  -- read everything in the chart around the end
  set c := chartAt (ℝ × ℝ) x with hc
  have hO : IsOpen (thickSquare r ∩ (fun w => (Ψ w).1) ⁻¹' c.source) :=
    hW.inter (c.open_source.preimage (continuous_fst.comp hΨ.contMDiff.continuous))
  have hJ : IsOpen ((fun s => (γ s).1) ⁻¹' c.source) :=
    c.open_source.preimage (continuous_fst.comp hγ.continuous)
  have hpc : (Ψ p).1 ∈ c.source := by rw [hTp]; exact mem_chart_source _ _
  have hfT : ∀ w, (Ψ w).1 ∈ c.source → ∀ v, fderiv ℝ (chartCoord x Ψ) w v =
      mapDeriv c (Ψ w).1 (spaceDeriv Ψ w v) := fun w hwc v => fderiv_chartCoord (hTm w) hwc v
  have hfγ : ∀ s, (γ s).1 ∈ c.source → deriv (chartCoord x γ) s =
      mapDeriv c (γ s).1 (spaceDeriv γ s 1) := fun s hs => by
    rw [← fderiv_apply_one_eq_deriv]
    exact fderiv_chartCoord (hγm s) hs 1
  have hinj : Injective (fderiv ℝ (chartCoord x Ψ) p) := by
    have h1 : ⇑(fderiv ℝ (chartCoord x Ψ) p) = mapDeriv c (Ψ p).1 ∘ L := by
      funext v
      rw [hfT p hpc, ← hL]
      rfl
    rw [h1]
    exact (mapDeriv_chart_injective hpc).comp hLi
  obtain ⟨σ, f, g, a, hσ, hf, hg, ha, hσ0, hf0, hg0, hall⟩ := exists_height_parameter
    (P := chartCoord x Ψ) (Γ := chartCoord x γ) (N := fun s => mapDeriv c (γ s).1 (ν s)) hO hJ
    (p := p) (s₀ := level e) ⟨hx, hpc⟩ (mem_chart_source _ _)
    (fun w hw => (contDiffAt_chartCoord hΨ.contMDiff.contMDiffAt hw.2).contDiffWithinAt)
    (fun s hs => (contDiffAt_chartCoord hγ.contMDiffAt hs).contDiffWithinAt)
    (contDiffOn_mapDeriv_chart hν hν3 x) hinj (by simp only [chartCoord, hTp])
    (D := -outward e • (0, a₀, b * outward top)) (n := n)
    (by rw [hfT p hpc, ← hL, hD, hfγ _ (mem_chart_source _ _), hTp]) (by simp)
    (by cases e <;> cases top <;> simp [outward, hb.ne'])
    (by rw [hfT p hpc, ← hL, hTp, show L n = ν (level e) from hn]) hn1
  have hτ : ∀ y, fromEnd e (-outward e * (σ y - level e)) = σ y := fun y => by
    rw [fromEnd, ← mul_assoc, mul_neg, he]
    ring
  refine ⟨f, g, a, fun y => -outward e * (σ y - level e), hf, hg, ha,
    contDiff_const.mul (hσ.sub contDiff_const), hf0, hg0, ?_, hall.mono ?_⟩
  · show -outward e * (σ (level top) - level e) = 0
    rw [show σ (level top) = level e from hσ0, sub_self, mul_zero]
  rintro y ⟨hy, hP, hσy, hd, m, hm, l, hN⟩
  have hTy : Ψ (f y, g y, y) = γ (σ y) := eq_of_chartCoord_eq hy.2 hσy hP
  simp only [hτ]
  refine ⟨hy.1, hTy.symm, ?_, m, hm, l, ?_⟩
  · have h1 : deriv (fun y => -outward e * (σ y - level e)) y = -outward e * deriv σ y := by
      rw [deriv_const_mul _ ((hσ.differentiable (by simp) y).sub_const _), deriv_sub_const]
    have h2 : (-outward e • ((0 : ℝ), a₀, b * outward top)).2.2 * deriv σ y =
        b * (outward top * (-outward e * deriv σ y)) := by
      simp only [Prod.smul_snd, smul_eq_mul]
      ring
    rw [h2] at hd
    rw [h1]
    exact pos_of_mul_pos_right hd hb.le
  · refine mapDeriv_chart_injective hσy ?_
    rw [map_add, map_smul, map_smul, ← hfγ _ hσy]
    refine hN.trans ?_
    rw [hfT _ hy.2, hTy]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The legs at a base of a coupon are attached at growing places of the base. -/
theorem exists_places (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons) (top : Bool) :
    ∃ a : Fin (S.graph.legs c top).length → ℝ, StrictMono a ∧ ∀ i, a i ∈ Ioo (0 : ℝ) 1 ∧
      IsSurfaceLegAt (S.strand ((S.graph.legs c top).get i).1)
        (S.framing ((S.graph.legs c top).get i).1) (S.plaque c) ((S.graph.legs c top).get i).2
        top (a i) := by
  obtain ⟨xs, hxs, hx, hleg⟩ := S.legs_attached c top
  obtain ⟨hl, hget⟩ := List.forall₂_iff_get.1 hleg
  refine ⟨fun i => xs.get (Fin.cast hl i), fun i j hij => ?_, fun i =>
    ⟨hx _ (List.get_mem _ _), hget i i.2 (hl ▸ i.2)⟩⟩
  exact hxs.strictMono_get (show Fin.cast hl i < Fin.cast hl j from hij)

/-- **The legs of a coupon by height.** In coordinates `Ψ` round a coupon of a diagram the legs of
the coupon are, near it, graphs over the height `y` of functions `u` and `v`, at the distance `τ y`
from their ends, which start at growing places of the bases. Their framing is the image of
`(1, f y, 0)` up to a positive factor and a multiple of the velocity. -/
theorem exists_legHeights (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons)
    {Ψ : ℝ × ℝ × ℝ → M × ℝ} {r : ℝ} (h : IsSquareChart U (S.plaque c) Ψ r) :
    ∃ (d w : ℝ) (a : ∀ top, Fin (S.graph.legs c top).length → ℝ)
      (u v f τ : ∀ top, Fin (S.graph.legs c top).length → ℝ → ℝ), 0 < d ∧ d ≤ r ∧ 0 < w ∧
      (∀ top, StrictMono (a top)) ∧ (∀ top i, a top i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ top i, ContDiff ℝ ∞ (u top i)) ∧ (∀ top i, ContDiff ℝ ∞ (v top i)) ∧
      (∀ top i, ContDiff ℝ ∞ (f top i)) ∧ (∀ top i, ContDiff ℝ ∞ (τ top i)) ∧
      (∀ top i, u top i (level top) = 0) ∧ (∀ top i, v top i (level top) = a top i) ∧
      (∀ top i, τ top i (level top) = 0) ∧
      (∀ top i y, |y - level top| < d → (u top i y, v top i y, y) ∈ thickSquare r ∧
        S.strand ((S.graph.legs c top).get i).1
            (fromEnd ((S.graph.legs c top).get i).2 (τ top i y)) =
          Ψ (u top i y, v top i y, y) ∧
        0 < outward top * deriv (τ top i) y ∧ ∃ m > (0 : ℝ), ∃ l : ℝ,
          S.framing ((S.graph.legs c top).get i).1
              (fromEnd ((S.graph.legs c top).get i).2 (τ top i y)) =
            m • spaceDeriv Ψ (u top i y, v top i y, y) (1, f top i y, 0) +
              l • spaceDeriv (S.strand ((S.graph.legs c top).get i).1)
                (fromEnd ((S.graph.legs c top).get i).2 (τ top i y)) 1) ∧
      ∀ top i s, |s| < w → ∃ y, |y - level top| < d ∧ τ top i y = s := by
  choose a ha hleg using exists_places S c
  have hone := fun top i => exists_legHeight
    ((S.strand_contMDiff ((S.graph.legs c top).get i).1).1.prodMk
      (S.strand_contMDiff ((S.graph.legs c top).get i).1).2.contMDiff)
    (S.framing_contMDiff ((S.graph.legs c top).get i).1).1
    (S.framing_contMDiff ((S.graph.legs c top).get i).1).2 (hleg top i).2 (hleg top i).1 h
  choose u v f τ hu hv hf hτ hu0 hv0 hτ0 hall using hone
  choose d hd hball using fun top => Metric.eventually_nhds_iff.1 (eventually_all.2 (hall top))
  set D := min r (min (d true) (d false)) with hD
  have hD0 : 0 < D := lt_min h.pos (lt_min (hd _) (hd _))
  have hDd : ∀ top, D ≤ d top := by
    intro top
    cases top
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
  have hnear : ∀ top i y, |y - level top| < D → _ := fun top i y hy =>
    hball top (y := y) (by rw [Real.dist_eq]; exact hy.trans_le (hDd top)) i
  -- the distances near zero are reached
  have hw : ∀ top i, ∀ᶠ s in 𝓝 (0 : ℝ), ∃ y, |y - level top| < D ∧ τ top i y = s := by
    intro top i
    have h1 : HasStrictDerivAt (τ top i) (deriv (τ top i) (level top)) (level top) :=
      (hτ top i).contDiffAt.hasStrictDerivAt (by simp)
    have h2 : deriv (τ top i) (level top) ≠ 0 := fun h0 => by
      have := (hnear top i (level top) (by simpa using hD0)).2.2.1
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    have h3 := HasStrictDerivAt.map_nhds_eq h1 h2
    rw [hτ0] at h3
    have h4 : τ top i '' {y | |y - level top| < D} ∈ 𝓝 (0 : ℝ) := by
      rw [← h3]
      refine image_mem_map ?_
      filter_upwards [Metric.ball_mem_nhds (level top) hD0] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    exact h4
  obtain ⟨w, hw0, hw1⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun top => eventually_all.2 (hw top))
  exact ⟨D, w, a, u, v, f, τ, hD0, min_le_left _ _, hw0, ha, fun top i => (hleg top i).1, hu, hv,
    hf, hτ, hu0, hv0, hτ0, hnear, fun top i s hs =>
      hw1 (y := s) (by rwa [Real.dist_eq, sub_zero]) top i⟩

end

end FurtherNotions.CouponCube

end
