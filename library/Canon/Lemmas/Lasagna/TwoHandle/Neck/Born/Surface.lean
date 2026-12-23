/-
The born sphere in a handle.
-/
import Canon.Lemmas.Lasagna.SurfaceConstField
import Canon.Lemmas.Lasagna.TwoHandle.Cores
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Arc
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Profile
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# The born sphere in a handle

The zero set of the born level, put into a handle chart by `(w, s) ↦ (w, bornArc s)`, is a closed
surface framed by the vector `I` of the second coordinate.  Where it is outside the ball it
consists of the flat discs through the two new points, oriented as the new cores.

## Main definitions and results

* `Lasagna.HandleChart.bornCarrier`, `bornFrames`, `bornNormal`: the three sets.
* `Lasagna.HandleChart.exists_bornSurface`: **the surface**.
* `Lasagna.BornSphere.outer_iff`: its positive bases over the flat discs.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna

open LevelSheet BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace BornSphere

variable (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The chart coordinates over the slice. -/
def bornPoint (q : Slice) : ℂ × ℂ := (q.1, bornArc k i q.2)

/-- The chart coordinates over a tangent vector of the slice. -/
def bornVector (q u : Slice) : ℂ × ℂ := (u.1, u.2 • deriv (bornArc k i) q.2)

variable {k i} {r : ℝ}

/-- The points of the born sphere are in the domain of the chart. -/
theorem bornPoint_mem (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (hq : q ∈ bornSet r) :
    bornPoint k i q ∈ handleDomain := by
  have h := (mem_of_bornLevel_eq_zero hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2
  exact HandleChart.mem_handleDomain (by linarith [norm_le_of_bornDepth_le hr.1 h, hr.1])
    (norm_bornArc_lt_one k i hq.2)

/-- Over a flat disc the level only sees the time of the arc. -/
theorem fderiv_bornLevel_outer (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (hq : ‖q.1‖ ≤ 2 - r)
    (u : Slice) : fderiv ℝ (bornLevel r) q u = -(Real.cos (Real.pi * q.2) * Real.pi) * u.2 := by
  have hd := ((contDiff_bornLevel hr).differentiable (by simp) q).hasFDerivAt
  have hw : fderiv ℝ (bornLevel r) q (u.1, 0) = 0 := by
    have hl : HasDerivAt (fun t : ℝ => (q.1 + t • u.1, q.2)) ((u.1, (0 : ℝ)) : Slice) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u.1).const_add q.1
    refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique
      ((hasDerivAt_const (0 : ℝ) (bornLevel r q)).congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun t : ℝ => bornDepth r (q.1 + t • u.1)) (𝓝 0) (𝓝 (bornDepth r q.1)) := by
      have : Continuous fun t : ℝ => bornDepth r (q.1 + t • u.1) := by
        unfold bornDepth
        fun_prop
      simpa using this.tendsto 0
    have h0 : bornDepth r q.1 < 1 / 8 := by
      unfold bornDepth
      have : 1 ≤ (2 - ‖q.1‖) / r := by rw [le_div_iff₀ hr.1]; linarith
      linarith
    filter_upwards [hc.eventually (gt_mem_nhds h0)] with t ht
    simp only [Function.comp_apply, bornLevel, bornBend_eq_zero ht.le, bornBend_eq_zero h0.le]
  have e : u = (u.1, 0) + u.2 • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp
  rw [e, map_add, map_smul, hw, fderiv_bornLevel_arc hr]
  simp [mul_comm, mul_left_comm]

/-- A zero over a flat disc is at an end of the arc. -/
theorem eq_zero_or_one_of_outer (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (hq : q ∈ bornSet r)
    (hw : ‖q.1‖ ≤ 2 - r) : q.2 = 0 ∨ q.2 = 1 := by
  have h0 : bornDepth r q.1 ≤ 1 / 8 := by
    unfold bornDepth
    have : 1 ≤ (2 - ‖q.1‖) / r := by rw [le_div_iff₀ hr.1]; linarith [hr.1]
    linarith
  have h := hq.1
  rw [bornLevel, bornBend_eq_zero h0, zero_sub, neg_eq_zero] at h
  by_contra hne
  rw [not_or] at hne
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hq.2.1.lt_of_ne (Ne.symm hne.1)))
    (mul_lt_of_lt_one_right Real.pi_pos (hq.2.2.lt_of_ne hne.2))).ne' h

/-- The points over a flat disc. -/
theorem mem_bornSet_outer (hr : r ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 2 - r) {s : ℝ}
    (hs : s = 0 ∨ s = 1) : ((w, s) : Slice) ∈ bornSet r := by
  have h0 : bornDepth r w ≤ 1 / 8 := by
    unfold bornDepth
    have : 1 ≤ (2 - ‖w‖) / r := by rw [le_div_iff₀ hr.1]; linarith [hr.1]
    linarith
  refine ⟨?_, by rcases hs with rfl | rfl <;> norm_num⟩
  rw [bornLevel, bornBend_eq_zero h0]
  rcases hs with rfl | rfl <;> simp

/-- **Positive bases over the flat discs**: positive exactly when the first coordinates are
positive against the cosine of the time. -/
theorem outer_iff (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (hq : ‖q.1‖ ≤ 2 - r)
    (hs : q.2 = 0 ∨ q.2 = 1) (u v : Slice) :
    (fderiv ℝ (bornLevel r) q u = 0 ∧ fderiv ℝ (bornLevel r) q v = 0 ∧
        ∀ n, 0 < fderiv ℝ (bornLevel r) q n → 0 < sliceDet n u v) ↔
      u.2 = 0 ∧ v.2 = 0 ∧
        Real.cos (Real.pi * q.2) * (u.1.re * v.1.im - u.1.im * v.1.re) < 0 := by
  have hc : Real.cos (Real.pi * q.2) = 1 ∨ Real.cos (Real.pi * q.2) = -1 := by
    rcases hs with h | h <;> simp [h]
  have hne : -(Real.cos (Real.pi * q.2) * Real.pi) ≠ 0 := by
    rcases hc with h | h <;> rw [h] <;> simp [Real.pi_ne_zero]
  simp only [fderiv_bornLevel_outer hr hq, mul_eq_zero, hne, false_or, sliceDet_apply]
  refine and_congr_right fun hu => and_congr_right fun hv => ?_
  simp only [hu, hv, zero_mul, sub_zero]
  constructor
  · intro h
    have h' := h (0, -Real.cos (Real.pi * q.2)) (by rcases hc with e | e <;> rw [e] <;>
      simp [Real.pi_pos])
    simp only [Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, zero_add] at h'
    rcases hc with e | e <;> rw [e] at h' ⊢ <;> linarith
  · intro h n hn
    rcases hc with e | e <;> rw [e] at h hn <;> nlinarith [Real.pi_pos, hn, h]

end BornSphere

namespace HandleChart

variable (H : HandleChart o g η T) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (r : ℝ)

/-- The points of the born sphere. -/
def bornCarrier : Set W := (fun q => H i (bornPoint k i q)) '' bornSet r

/-- Its framing: the vector `I` of the second coordinate. -/
def bornNormal : Set (TangentBundle (𝓡∂ 4) W) :=
  (fun q => H.push i (bornPoint k i q) (0, Complex.I)) '' bornSet r

/-- Its positive bases. -/
def bornFrames : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) :=
  {p | ∃ q ∈ bornSet r, ∃ u v : Slice, fderiv ℝ (bornLevel r) q u = 0 ∧
    fderiv ℝ (bornLevel r) q v = 0 ∧
    (∀ n, 0 < fderiv ℝ (bornLevel r) q n → 0 < sliceDet n u v) ∧
    p = (H.push i (bornPoint k i q) (bornVector k i q u),
      H.push i (bornPoint k i q) (bornVector k i q v))}

variable {r}

/-- **The born sphere is a surface** without boundary. -/
theorem exists_bornSurface (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ S : Surface (𝓡∂ 4) W, S.carrier = H.bornCarrier k i r ∧ S.boundary = ∅ ∧
      S.frames = H.bornFrames k i r ∧ S.normal = H.bornNormal k i r := by
  obtain ⟨S₀, hc₀, hb₀, hf₀, -⟩ := BornSphere.exists_bornSurface hr
  obtain ⟨δ, η', hbox⟩ := exists_arcBox k i
  let J : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, arcTube k i q.2)
  have hJ : ContDiff ℝ ∞ J := contDiff_fst.prodMk ((contDiff_arcTube k i).comp contDiff_snd)
  have hJd : ∀ q, HasFDerivAt J ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((fderiv ℝ (arcTube k i) q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) q := fun q =>
    hasFDerivAt_fst.prodMk
      (((contDiff_arcTube k i).differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd)
  set U : Set (ℂ × ℂ) := ball 0 2 ×ˢ arcBox δ η'
  have hU : IsOpen U := isOpen_ball.prod (isOpen_arcBox _ _)
  have hlift : ∀ q ∈ bornSet r, lift q ∈ U ∧ J (lift q) = bornPoint k i q := fun q hq => by
    refine ⟨⟨(bornPoint_mem (k := k) (i := i) hr hq).1, ?_, ?_⟩, ?_⟩
    · simp only [lift_apply, mem_preimage, Complex.ofReal_re]
      exact ⟨by linarith [hbox.pos, hq.2.1], by linarith [hbox.pos, hq.2.2]⟩
    · simp [lift_apply, hbox.thick_pos]
    · simp [J, lift_apply, bornPoint, arcTube_ofReal]
  have harc : ∀ q : Slice, ∀ u : ℝ,
      fderiv ℝ (arcTube k i) (q.2 : ℂ) (u : ℂ) = u • deriv (bornArc k i) q.2 := fun q u => by
    have h1 : HasDerivAt (fun s : ℝ => arcTube k i (s : ℂ)) (fderiv ℝ (arcTube k i) (q.2 : ℂ) 1)
        q.2 := (((contDiff_arcTube k i).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq
      q.2 (Complex.ofRealCLM.hasDerivAt (x := q.2)) rfl
    rw [show (fun s : ℝ => arcTube k i (s : ℂ)) = bornArc k i from
      funext (arcTube_ofReal k i)] at h1
    rw [h1.deriv, ← map_smul]
    simp
  have hvec : ∀ q ∈ bornSet r, ∀ u : Slice,
      fderiv ℝ J (lift q) (lift u) = bornVector k i q u := fun q _ u => by
    rw [(hJd _).fderiv]
    refine Prod.ext rfl ?_
    simp only [lift_apply, bornVector, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
    exact harc q u.2
  obtain ⟨S₁, hc₁, hb₁, hf₁, -⟩ := S₀.exists_image hU.uniqueMDiffOn
    (by rw [hc₀]; rintro _ ⟨q, hq, rfl⟩; exact (hlift q hq).1) hJ.contMDiff.contMDiffOn
    (by
      rw [hc₀]
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
      refine Prod.ext (congrArg Prod.fst e :) (hbox.injOn (hlift q hq).1.2 (hlift q' hq').1.2 ?_)
      exact congrArg Prod.snd e)
    fun x hx => by
      rw [hc₀] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      rw [mfderivWithin_of_isOpen hU (hlift q hq).1, mfderiv_eq_fderiv, (hJd _).fderiv]
      intro a b e
      exact Prod.ext (congrArg Prod.fst e :) ((hbox.bijective_fderiv (hlift q hq).1.2).1
        (congrArg Prod.snd e :))
  have htJ : ∀ q ∈ bornSet r, ∀ u : Slice,
      tangentMapWithin 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) J U (liftVec q u) =
        ⟨bornPoint k i q, bornVector k i q u⟩ := fun q hq u => by
    rw [tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt (hlift q hq).1)
      (hJ.contMDiff.mdifferentiable (by simp) _)]
    refine Bundle.TotalSpace.ext (hlift q hq).2 (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) J (lift q) (lift u) = _
    rw [mfderiv_eq_fderiv]
    exact hvec q hq u
  have hfr₁ : S₁.frames = {p | ∃ q ∈ bornSet r, ∃ u v : Slice, fderiv ℝ (bornLevel r) q u = 0 ∧
      fderiv ℝ (bornLevel r) q v = 0 ∧
      (∀ n, 0 < fderiv ℝ (bornLevel r) q n → 0 < sliceDet n u v) ∧
      p = (⟨bornPoint k i q, bornVector k i q u⟩, ⟨bornPoint k i q, bornVector k i q v⟩)} := by
    rw [hf₁, hf₀]
    ext p
    constructor
    · rintro ⟨_, ⟨q, u, v, hq, -, hu, hv, hd, rfl⟩, rfl⟩
      exact ⟨q, hq, u, v, hu, hv, hd, Prod.ext (htJ q hq u) (htJ q hq v)⟩
    · rintro ⟨q, hq, u, v, hu, hv, hd, rfl⟩
      exact ⟨_, ⟨q, u, v, hq, hq.1, hu, hv, hd, rfl⟩, Prod.ext (htJ q hq u) (htJ q hq v)⟩
  obtain ⟨S₂, hc₂, hb₂, hf₂, hn₂⟩ := S₁.exists_constFraming ((0 : ℂ), Complex.I) (fun p hp => by
    rw [hfr₁] at hp
    obtain ⟨q, hq, u, v, hu, hv, -, rfl⟩ := hp
    intro h
    obtain ⟨a, b, hab⟩ := (Submodule.mem_span_pair (R := ℝ) (M := ℂ × ℂ)).1 h
    have hu2 : fderiv ℝ (bornLevel r) q (a • u + b • v) = 0 := by simp [hu, hv]
    have h1 : a • u.1 + b • v.1 = 0 := congrArg Prod.fst hab
    have h2 : (a * u.2 + b * v.2) • deriv (bornArc k i) q.2 = Complex.I := by
      rw [add_smul, mul_smul, mul_smul]
      exact congrArg Prod.snd hab
    rw [show a • u + b • v = (a * u.2 + b * v.2) • ((0 : ℂ), (1 : ℝ)) from
      Prod.ext (by simpa using h1) (by simp), map_smul, fderiv_bornLevel_arc hr, smul_eq_mul,
      mul_eq_zero, neg_eq_zero, mul_eq_zero, or_iff_left Real.pi_ne_zero] at hu2
    rcases hu2 with e | e
    · rw [e, zero_smul] at h2
      exact Complex.I_ne_zero h2.symm
    -- at the middle of the arc the velocity is not vertical
    have hs : q.2 = 1 / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hq.2.1],
          by nlinarith [Real.pi_pos]⟩).ne' e
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, hq.2.2])).ne e
    have hre : (deriv (bornArc k i) q.2).re ≠ 0 := by
      rw [hs]
      exact (deriv_bornArc_half_re k i).ne
    have h3 := congrArg Complex.re h2
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.I_re, mul_eq_zero, hre,
      or_false] at h3
    rw [h3, zero_smul] at h2
    exact Complex.I_ne_zero h2.symm)
  have hcar₁ : S₁.carrier = bornPoint k i '' bornSet r := by
    rw [hc₁, hc₀, image_image]
    exact image_congr fun q hq => (hlift q hq).2
  rw [hcar₁] at hc₂ hn₂
  have hdom : S₂.carrier ⊆ handleDomain := by
    rw [hc₂]
    rintro _ ⟨q, hq, rfl⟩
    exact bornPoint_mem hr hq
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := S₂.exists_image isOpen_handleDomain.uniqueMDiffOn hdom
    (H.contMDiffOn i) (fun a ha b hb e => (H.injective' i i a (hdom ha) b (hdom hb) e).2)
    fun x hx => by
      rw [mfderivWithin_of_isOpen isOpen_handleDomain (hdom hx)]
      exact H.mfderiv_injective i (hdom hx)
  have ht : ∀ q ∈ bornSet r, ∀ x : ℂ × ℂ, tangentMapWithin 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) handleDomain
      ⟨bornPoint k i q, x⟩ = H.push i (bornPoint k i q) x := fun q hq x =>
    tangentMapWithin_eq_tangentMap (isOpen_handleDomain.uniqueMDiffWithinAt (bornPoint_mem hr hq))
      (H.mdifferentiableAt i (bornPoint_mem hr hq))
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [hSc, hc₂, image_image]
    rfl
  · rw [hSb, hb₂, hb₁, hb₀, image_empty, image_empty]
  · rw [hSf, hf₂, hfr₁]
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, u, v, hu, hv, hd, rfl⟩, rfl⟩
      exact ⟨q, hq, u, v, hu, hv, hd, Prod.ext (ht q hq _) (ht q hq _)⟩
    · rintro ⟨q, hq, u, v, hu, hv, hd, rfl⟩
      exact ⟨_, ⟨q, hq, u, v, hu, hv, hd, rfl⟩, Prod.ext (ht q hq _) (ht q hq _)⟩
  · rw [hSn, hn₂, image_image, image_image]
    exact image_congr fun q hq => ht q hq _

end HandleChart

end Lasagna

end
