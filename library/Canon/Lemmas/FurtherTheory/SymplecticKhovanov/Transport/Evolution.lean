/-
Transport along paths of the base of a tame family, with rescaling.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.DrivenFlow
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Family

/-!
# Evolutions of a tame family

A smooth path `b` of parameters and a real number `σ` give a field along the family: the orthogonal
lift of the velocity of `b` less `σ` times the Liouville field of the fibres.  Its flow carries
fibres to fibres, for all times and all points, and multiplies their symplectic forms by
`exp (-σ t)`.  Here the path and `σ` depend smoothly on further parameters, and so does the flow.

## Main definitions and results

* `SeidelSmith.Transport.IsLine`: the integral curves of the field, without coordinates.
* `SeidelSmith.Transport.IsEvolution`: the flow and its properties.
* `SeidelSmith.Transport.IsTameFamily.exists_isEvolution`: it exists.
-/

open Function Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

/-- The derivative in the time of a derivative in space is the derivative in space of the
velocity. -/
theorem hasDerivAt_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    {g : E → F} (hg : ∀ y, HasDerivAt (fun s => f (s, y)) (g y) t) (y v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => f (s, y)) y v) (fderiv ℝ g y v) t := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hsl : ∀ s z w, fderiv ℝ (fun y => f (s, y)) z w = fderiv ℝ f (s, z) (0, w) := fun s z w =>
    DFunLike.congr_fun (((hf.differentiable (by simp) (s, z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s z)).fderiv) w
  have hgf : g = fun z => fderiv ℝ f (t, z) (1, 0) := funext fun z => by
    refine (hg z).unique ?_
    exact HasFDerivAt.comp_hasDerivAt_of_eq t (hf.differentiable (by simp) (t, z)).hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)) rfl
  have h2 : ∀ a : ℝ × E, HasFDerivAt (fun q => fderiv ℝ f q a)
      ((ContinuousLinearMap.apply ℝ F a).comp (fderiv ℝ (fderiv ℝ f) (t, y))) (t, y) := fun a =>
    (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp (t, y)
      (hdf.differentiable (by simp) (t, y)).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ f (t, y) := hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have h3 : fderiv ℝ g y v = fderiv ℝ (fderiv ℝ f) (t, y) (1, 0) (0, v) := by
    have h4 : HasFDerivAt (fun z => fderiv ℝ f (t, z) (1, 0)) _ y :=
      (h2 (1, 0)).comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    rw [hgf, h4.fderiv]
    exact hs (0, v) (1, 0)
  simp only [hsl, h3]
  exact HasFDerivAt.comp_hasDerivAt_of_eq t (h2 (0, v))
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)) rfl

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G : B × E → W} {N : Set (B × E)} {Λ : B × E → B →L[ℝ] E} {Z : B × E → E}

/-- The velocity of a curve in the family keeps the value of `G`. -/
theorem fderiv_velocity (hG : ContDiff ℝ ∞ G) {β : ℝ → B} {u : ℝ → E} {I : Set ℝ} {s : ℝ}
    (hI : UniqueDiffWithinAt ℝ I s) (hs : s ∈ I) (hu : ∀ t ∈ I, u t ∈ level G (β t)) {w : B} {V : E}
    (hβ : HasDerivWithinAt β w I s) (hV : HasDerivWithinAt u V I s) :
    fderiv ℝ G (β s, u s) (w, V) = 0 := by
  have h1 : HasDerivWithinAt (fun t => G (β t, u t)) _ I s :=
    HasFDerivAt.comp_hasDerivWithinAt_of_eq s
      (hG.differentiable (by simp) (β s, u s)).hasFDerivAt (hβ.prodMk hV) rfl
  exact hI.eq_deriv _ h1 ((hasDerivWithinAt_const s I (0 : W)).congr hu (hu s hs))

/-- The velocity at `p` over the velocity `w` of the parameter, with the rescaling `σ`. -/
def drive (Λ : B × E → B →L[ℝ] E) (Z : B × E → E) (σ : ℝ) (w : B) (p : B × E) : E :=
  Λ p w - σ • Z p

namespace IsLift

/-- The velocity keeps the values of `G`. -/
theorem fderiv_drive (h : IsLift G N Λ Z) (hG : ContDiff ℝ ∞ G)
    (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) {p : B × E} (hp : p ∈ N) (σ : ℝ) (w : B) :
    fderiv ℝ G p (w, drive Λ Z σ w p) = 0 := by
  have h1 : ((w, drive Λ Z σ w p) : B × E) = (w, Λ p w) - σ • (0, Z p) := by simp [drive]
  rw [h1, map_sub, map_smul, h.fderiv_lift p hp, fderiv_inr hG hd, h.slope_radial p hp, smul_zero,
    sub_zero]

/-- The velocity is orthogonal to the fibre up to a multiple of the position. -/
theorem inner_drive (h : IsLift G N Λ Z) {p : B × E} (hp : p ∈ N) (σ : ℝ) (w : B) {v : E}
    (hv : slope G p v = 0) : ⟪drive Λ Z σ w p + ((σ / 2 : ℝ) : ℂ) • p.2, v⟫_ℂ = 0 := by
  have h1 : drive Λ Z σ w p + ((σ / 2 : ℝ) : ℂ) • p.2 =
      Λ p w - (σ : ℂ) • (Z p - ((1 / 2 : ℝ) : ℂ) • p.2) := by
    rw [drive, ← Complex.coe_smul σ]
    push_cast
    module
  rw [h1, inner_sub_left, inner_smul_left, h.inner_lift p hp v hv, h.inner_radial p hp v hv,
    mul_zero, sub_zero]

/-- The velocity is determined by these two properties. -/
theorem eq_drive (h : IsLift G N Λ Z) (hG : ContDiff ℝ ∞ G)
    (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) {p : B × E} (hp : p ∈ N) {σ : ℝ} {w : B} {V : E}
    (hV : fderiv ℝ G p (w, V) = 0)
    (ho : ∀ v, slope G p v = 0 → ⟪V + ((σ / 2 : ℝ) : ℂ) • p.2, v⟫_ℂ = 0) : V = drive Λ Z σ w p := by
  have h1 : slope G p (V - drive Λ Z σ w p) = 0 := by
    rw [← fderiv_inr hG hd, show ((0, V - drive Λ Z σ w p) : B × E) = (w, V) - (w, drive Λ Z σ w p)
      from by simp, map_sub, hV, h.fderiv_drive hG hd hp, sub_zero]
  have h2 : V - drive Λ Z σ w p = (V + ((σ / 2 : ℝ) : ℂ) • p.2) -
      (drive Λ Z σ w p + ((σ / 2 : ℝ) : ℂ) • p.2) := by abel
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
  nth_rw 1 [h2]
  rw [inner_sub_left, ho _ h1, h.inner_drive hp σ w h1, sub_zero]

/-- The velocity is a field that multiplies the symplectic form of the fibres by `-σ`. -/
theorem im_inner_fderiv_drive [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] (h : IsLift G N Λ Z)
    (hG : ContDiff ℝ ∞ G) (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) {c : B} {z : E}
    (hp : (c, z) ∈ N) (σ : ℝ) (w : B) {v v' : E} (hv : slope G (c, z) v = 0)
    (hv' : slope G (c, z) v' = 0) :
    (⟪fderiv ℝ (fun z => drive Λ Z σ w (c, z)) z v, v'⟫_ℂ).im +
      (⟪v, fderiv ℝ (fun z => drive Λ Z σ w (c, z)) z v'⟫_ℂ).im = -σ * (⟪v, v'⟫_ℂ).im := by
  let ν : B × E → E := fun p => drive Λ Z σ w p + (σ / 2) • p.2
  have hν : ContDiff ℝ ∞ ν := ((h.contDiff_lift.clm_apply contDiff_const).sub
    (contDiff_const.smul h.contDiff_radial)).add (contDiff_const.smul contDiff_snd)
  have hνp := (hν.differentiable (by simp) (c, z)).hasFDerivAt
  have h1 : ∀ a, fderiv ℝ (fun z => drive Λ Z σ w (c, z)) z a =
      fderiv ℝ ν (c, z) (0, a) - (σ / 2) • a := fun a => by
    have h2 : HasFDerivAt (fun z => drive Λ Z σ w (c, z)) _ z :=
      ((hνp.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) c z)).sub
        ((hasFDerivAt_id z).const_smul (σ / 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp [ν])
    rw [h2.fderiv]
    simp
  have h3 := congrArg Complex.im (inner_fderiv_comm hG hd h.isOpen hp (h.surjective _ hp)
    (hν.differentiable (by simp) _) (fun q hq v hv => by
      have h4 := h.inner_drive hq σ w hv
      rwa [Complex.coe_smul] at h4) hv hv')
  have h5 : (⟪v, fderiv ℝ ν (c, z) (0, v')⟫_ℂ).im = -(⟪fderiv ℝ ν (c, z) (0, v'), v⟫_ℂ).im := by
    rw [← inner_conj_symm, Complex.conj_im]
  simp only [h1, inner_sub_left, inner_sub_right, Complex.sub_im, h3, h5]
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.im_ofReal_mul]
  ring

variable {β β' : ℝ → B} {u : ℝ → E} {σ : ℝ}

/-- Along a solution near the family the value of `G` does not change. -/
theorem hasDerivAt_comp (h : IsLift G N Λ Z) (hG : ContDiff ℝ ∞ G)
    (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) {t : ℝ} (hβ : HasDerivAt β (β' t) t)
    (hu : HasDerivAt u (drive Λ Z σ (β' t) (β t, u t)) t) (hN : (β t, u t) ∈ N) :
    HasDerivAt (fun t => G (β t, u t)) 0 t := by
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq t
    (hG.differentiable (by simp) (β t, u t)).hasFDerivAt (hβ.prodMk hu) rfl
  rwa [h.fderiv_drive hG hd hN] at h1

/-- **A solution that starts in the family stays in it.** -/
theorem mem_level (h : IsLift G N Λ Z) (hG : ContDiff ℝ ∞ G)
    (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) (hβ : ∀ t, HasDerivAt β (β' t) t)
    (hu : ∀ t, HasDerivAt u (drive Λ Z σ (β' t) (β t, u t)) t) {J : Set ℝ} (hJ : IsPreconnected J)
    (hN : ∀ t ∈ J, u t ∈ level G (β t) → (β t, u t) ∈ N) {r : ℝ} (hr : r ∈ J)
    (h0 : u r ∈ level G (β r)) {s : ℝ} (hs : s ∈ J) : u s ∈ level G (β s) := by
  let g : ℝ → W := fun t => G (β t, u t)
  have hc : Continuous fun t => (β t, u t) := continuous_iff_continuousAt.2 fun t =>
    (hβ t).continuousAt.prodMk (hu t).continuousAt
  have hg : Continuous g := hG.continuous.comp hc
  have hint : ∀ t ∈ J, g t = 0 → t ∈ interior {t | g t = 0} := fun t ht h1 => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (h.isOpen.preimage hc) t (hN t ht h1)
    refine mem_interior.2 ⟨Metric.ball t ε, fun x hx => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩
    have hder : ∀ x ∈ Metric.ball t ε, HasDerivAt g 0 x := fun x hx =>
      h.hasDerivAt_comp hG hd (hβ x) (hu x) (hb hx)
    exact (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hder x hx).deriv) hx (Metric.mem_ball_self hε)).trans h1
  show s ∈ {t | g t = 0}
  exact interior_subset (hJ.subset_left_of_subset_union (u := interior {t | g t = 0})
    (v := {t | g t ≠ 0}) isOpen_interior (isOpen_ne_fun hg continuous_const)
    (disjoint_left.2 fun t h1 h2 => h2 (show t ∈ {t | g t = 0} from interior_subset h1))
    (fun t ht => (eq_or_ne (g t) 0).imp (hint t ht) id) ⟨r, hr, hint r hr h0⟩ hs)

end IsLift

/-- The curve `u` follows over the times `I` the family along the path `β` of the base, with the
rescaling `σ`: its velocity plus `σ / 2` times its position is orthogonal to the fibre. -/
def IsLine (G : B × E → W) (β : ℝ → B) (σ : ℝ) (u : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, u s ∈ level G (β s) ∧ ∃ V, HasDerivWithinAt u V I s ∧
    ∀ v, slope G (β s, u s) v = 0 → ⟪V + ((σ / 2 : ℝ) : ℂ) • u s, v⟫_ℂ = 0

/-- For parameters `q` in `S` and times `r`, `s` in `J` the map `φ q r s` is the transport from the
time `r` to the time `s` along the path `b (q, ·)` of the base, with the rescaling `σ q`; it is a
smooth family of diffeomorphisms of the whole space. -/
structure IsEvolution {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (G : B × E → W)
    (b : Q × ℝ → B) (σ : Q → ℝ) (S : Set Q) (J : Set ℝ) (φ : Q → ℝ → ℝ → E → E) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : Q × ℝ × ℝ × E => φ p.1 p.2.1 p.2.2.1 p.2.2.2
  self : ∀ q r y, φ q r r y = y
  comp : ∀ q r s t y, φ q s t (φ q r s y) = φ q r t y
  mem : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), φ q r s y ∈ level G (b (q, s))
  slope_fderiv : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), ∀ v,
    slope G (b (q, s), φ q r s y) (fderiv ℝ (φ q r s) y v) = slope G (b (q, r), y) v
  velocity : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)),
    ∃ V, HasDerivAt (fun t => φ q r t y) V s ∧ ∀ v, slope G (b (q, s), φ q r s y) v = 0 →
      ⟪V + ((σ q / 2 : ℝ) : ℂ) • φ q r s y, v⟫_ℂ = 0
  unique : ∀ q ∈ S, ∀ r s, Icc r s ⊆ J → ∀ u, IsLine G (fun t => b (q, t)) (σ q) u (Icc r s) →
    ∀ t ∈ Icc r s, u t = φ q r t (u r)
  symplectic : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), ∀ v w,
    slope G (b (q, r), y) v = 0 → slope G (b (q, r), y) w = 0 →
      Real.exp (σ q * (s - r)) * (⟪fderiv ℝ (φ q r s) y v, fderiv ℝ (φ q r s) y w⟫_ℂ).im =
        (⟪v, w⟫_ℂ).im

/-- **Evolutions exist.** -/
theorem IsTameFamily.exists_isEvolution [FiniteDimensional ℝ B] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ W] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] {O K : Set B} (h : IsTameFamily G O) (hK : IsCompact K) (hKO : K ⊆ O)
    {b : Q × ℝ → B} (hb : ContDiff ℝ ∞ b) {σ : Q → ℝ} (hσ : ContDiff ℝ ∞ σ) {S : Set Q} {J : Set ℝ}
    (hJ : J.OrdConnected) (hbK : ∀ q ∈ S, ∀ s ∈ J, b (q, s) ∈ K) :
    ∃ φ, IsEvolution G b σ S J φ := by
  obtain ⟨Λ, Z, N, C, hL, hC, hΛ, hZ, hN⟩ := h.exists_isLift hK hKO
  have hG := h.contDiff
  have hd := h.differentiable
  have hdb : ContDiff ℝ ∞ fun p : Q × ℝ => fderiv ℝ b p (0, 1) :=
    (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let X : (Q × ℝ) × E → E := fun p => drive Λ Z (σ p.1.1) (fderiv ℝ b p.1 (0, 1)) (b p.1, p.2)
  have hX : ContDiff ℝ ∞ X :=
    ((hL.contDiff_lift.comp ((hb.comp contDiff_fst).prodMk contDiff_snd)).clm_apply
      (hdb.comp contDiff_fst)).sub ((hσ.comp (contDiff_fst.comp contDiff_fst)).smul
        (hL.contDiff_radial.comp ((hb.comp contDiff_fst).prodMk contDiff_snd)))
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘc⟩ := exists_drivenFlow ((0, 1) : Q × ℝ) hX
    (c := fun a => C * ‖fderiv ℝ b a (0, 1)‖ + |σ a.1|)
    ((continuous_const.mul hdb.continuous.norm).add (hσ.continuous.comp continuous_fst).abs)
    fun a y => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := ((Λ (b a, y)).le_opNorm (fderiv ℝ b a (0, 1))).trans
        (mul_le_mul_of_nonneg_right (hΛ (b a, y)) (norm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (hZ (b a, y)) (abs_nonneg (σ a.1))
      simp only at h1 h2
      nlinarith [norm_nonneg y, abs_nonneg (σ a.1)]
  let φ : Q → ℝ → ℝ → E → E := fun q r s y => Θ (s - r) (q, r) y
  have hφ : ContDiff ℝ ∞ fun p : Q × ℝ × ℝ × E => φ p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hΘ.comp (f := fun p : Q × ℝ × ℝ × E => (p.2.2.1 - p.2.1, (p.1, p.2.1), p.2.2.2)) (by fun_prop)
  have hmove : ∀ (q : Q) (r s : ℝ), (q, r) + (s - r) • ((0, 1) : Q × ℝ) = (q, s) := fun q r s => by
    simp
  have hder : ∀ q r s y, HasDerivAt (fun t => φ q r t y) (X ((q, s), φ q r s y)) s :=
    fun q r s y => by
      have h1 := (hΘd (s - r) (q, r) y).comp_sub_const s r
      rwa [hmove] at h1
  have hβ : ∀ q t, HasDerivAt (fun t => b (q, t)) (fderiv ℝ b (q, t) (0, 1)) t := fun q t =>
    HasFDerivAt.comp_hasDerivAt_of_eq t (hb.differentiable (by simp) (q, t)).hasFDerivAt
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id t)) rfl
  have hmem : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)),
      φ q r s y ∈ level G (b (q, s)) := fun q hq r hr s hs y hy => by
    refine hL.mem_level hG hd (β := fun t => b (q, t)) (u := fun t => φ q r t y) (σ := σ q) (hβ q)
      (fun t => hder q r t y) hJ.isPreconnected (fun t ht h1 => hN _ (hbK q hq t ht) _ h1) hr ?_ hs
    simpa [φ, hΘ0] using hy
  have hmemN : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), (b (q, s), φ q r s y) ∈ N :=
    fun q hq r hr s hs y hy => hN _ (hbK q hq s hs) _ (hmem q hq r hr s hs y hy)
  have hφs : ∀ q r s, ContDiff ℝ ∞ (φ q r s) := fun q r s =>
    hφ.comp (f := fun y : E => (q, r, s, y)) (by fun_prop)
  -- off the family the values of `G` are kept as well, near its points
  have hslope : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), ∀ v,
      slope G (b (q, s), φ q r s y) (fderiv ℝ (φ q r s) y v) = slope G (b (q, r), y) v := by
    intro q hq r hr s hs y hy v
    have hc : Continuous fun z : E × ℝ => (b (q, z.2), φ q r z.2 z.1) :=
      (hb.continuous.comp (by fun_prop)).prodMk
        (hφ.continuous.comp (f := fun z : E × ℝ => (q, r, z.2, z.1)) (by fun_prop))
    have hev : ∀ᶠ y' in 𝓝 y, ∀ t ∈ uIcc r s, (b (q, t), φ q r t y') ∈ N :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht =>
        hc.continuousAt.eventually
          (hL.isOpen.mem_nhds (hmemN q hq r hr t (hJ.uIcc_subset hr hs ht) y hy))
    have heq : (fun y' => G (b (q, s), φ q r s y')) =ᶠ[𝓝 y] fun y' => G (b (q, r), y') := by
      filter_upwards [hev] with y' hy'
      have h1 := (convex_uIcc r s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => G (b (q, t), φ q r t y')) (f' := fun _ => 0) (C := 0)
        (fun t ht => (hL.hasDerivAt_comp hG hd (β' := fun t => fderiv ℝ b (q, t) (0, 1)) (σ := σ q)
          (hβ q t) (hder q r t y') (hy' t ht)).hasDerivWithinAt)
        (fun _ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
      simpa [φ, hΘ0] using h1
    have h2 : ∀ (c : B) (z : E), HasFDerivAt (fun y' => G (c, y'))
        ((fderiv ℝ G (c, z)).comp (.inr ℝ B E)) z := fun c z =>
      (hG.differentiable (by simp) (c, z)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) c z)
    have h3 := ((h2 (b (q, s)) (φ q r s y)).comp y
      ((hφs q r s).differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq heq.symm
    have h4 := DFunLike.congr_fun (h3.unique (h2 (b (q, r)) y)) v
    simpa [fderiv_inr hG hd] using h4
  refine ⟨φ, hφ, fun q r y => by simp [φ, hΘ0], fun q r s t y => ?_, hmem, hslope,
    fun q hq r hr s hs y hy => ⟨_, hder q r s y, fun v hv =>
      hL.inner_drive (hmemN q hq r hr s hs y hy) _ _ hv⟩, fun q hq r s hrs u hu t ht => ?_,
    fun q hq r hr s hs y hy v w hv hw => ?_⟩
  · have h1 := hΘc (t - s) (s - r) (q, r) y
    rw [hmove, sub_add_sub_cancel] at h1
    exact h1.symm
  · rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hlt
    · obtain rfl : t = r := le_antisymm ht.2 ht.1
      simp [φ, hΘ0]
    -- the velocity of a line is that of the flow
    have hvel : ∀ x ∈ Icc r s, HasDerivWithinAt u (X ((q, x), u x)) (Icc r s) x := fun x hx => by
      obtain ⟨hux, V, hV, ho⟩ := hu x hx
      exact hV.congr_deriv (hL.eq_drive hG hd (hN _ (hbK q hq x (hrs hx)) _ hux)
        (fderiv_velocity hG (uniqueDiffOn_Icc hlt x hx) hx (fun t ht => (hu t ht).1)
          (hβ q x).hasDerivWithinAt hV) ho)
    have h1 := FlowOrbit.eqOn_of_hasDerivWithinAt
      (F := fun p : ℝ × E => ((1 : ℝ), X ((q, p.1), p.2))) (f := fun x => (x, u x))
      (g := fun x => (x, φ q r x (u r))) (a := r) (b := s) (c := r)
      (contDiff_const.prodMk ((hX.of_le (by simp)).comp (by fun_prop))) ⟨le_rfl, hlt.le⟩
      (fun x hx => (hasDerivWithinAt_id x _).prodMk (hvel x hx))
      (fun x _ => (hasDerivWithinAt_id x _).prodMk (hder q r x (u r)).hasDerivWithinAt)
      (by simp [φ, hΘ0])
    exact congrArg Prod.snd (h1 ht)
  · have hD : ∀ a t, HasDerivAt (fun t => fderiv ℝ (φ q r t) y a)
        (fderiv ℝ (fun z => drive Λ Z (σ q) (fderiv ℝ b (q, t) (0, 1)) (b (q, t), z)) (φ q r t y)
          (fderiv ℝ (φ q r t) y a)) t := fun a t => by
      have h1 := hasDerivAt_fderiv_apply (f := fun p : ℝ × E => φ q r p.1 p.2)
        (hφ.comp (f := fun p : ℝ × E => (q, r, p.1, p.2)) (by fun_prop)) (hder q r t) y a
      have h2 : HasFDerivAt (fun z => X ((q, t), z)) _ (φ q r t y) :=
        ((hX.comp (f := fun z : E => ((q, t), z)) (by fun_prop)).differentiable (by simp)
          (φ q r t y)).hasFDerivAt
      have h3 : HasFDerivAt (fun y => X ((q, t), φ q r t y)) _ y :=
        h2.comp y ((hφs q r t).differentiable (by simp) y).hasFDerivAt
      rw [h3.fderiv] at h1
      exact h1
    let F : ℝ → ℝ := fun t => Real.exp (σ q * (t - r)) *
      (⟪fderiv ℝ (φ q r t) y v, fderiv ℝ (φ q r t) y w⟫_ℂ).im
    have hF : ∀ t ∈ uIcc r s, HasDerivWithinAt F 0 (uIcc r s) t := fun t ht => by
      have htJ := hJ.uIcc_subset hr hs ht
      have h1 : HasDerivAt (fun t => Real.exp (σ q * (t - r)))
          (Real.exp (σ q * (t - r)) * σ q) t := by
        simpa using (((hasDerivAt_id t).sub_const r).const_mul (σ q)).exp
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.inner ℂ (hD v t) (hD w t))
      have h3 := hL.im_inner_fderiv_drive hG hd (hmemN q hq r hr t htJ y hy) (σ q)
        (fderiv ℝ b (q, t) (0, 1)) ((hslope q hq r hr t htJ y hy v).trans hv)
        ((hslope q hq r hr t htJ y hy w).trans hw)
      refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt
      simp only [Function.comp_apply, Complex.imCLM_apply, Complex.add_im]
      rw [add_comm] at h3
      rw [h3]
      ring
    have h1 := (convex_uIcc r s).norm_image_sub_le_of_norm_hasDerivWithin_le hF
      (C := 0) (fun _ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
    have h2 : φ q r r = id := funext fun y => by simp [φ, hΘ0]
    have h3 : F r = (⟪v, w⟫_ℂ).im := by simp [F, h2]
    exact h1.trans h3

end SeidelSmith.Transport
