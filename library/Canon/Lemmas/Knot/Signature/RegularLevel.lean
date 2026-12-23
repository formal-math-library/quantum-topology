/-
The surface cut out by a regular level of a circle-valued map that agrees with a surface near the
knot.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.Complement
import Canon.Lemmas.Analysis.CircleValued
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.OrientedSpanNormal
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.SeifertRegularLevel
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Oriented surfaces from regular levels

Let `H` be a smooth circle-valued map on the complement of a knot `K` and `c` a regular value.
If near `K` the level `H = c` is an oriented surface `P` of `K` whose normal increases `H`, and
the level is bounded, the component of `K` in `K ∪ {H = c}` is again an oriented surface of `K`,
with normal field the normalised gradient of `H`.

## Main results

* `Knot.IsSurfaceAt.eq_or_eq_neg`: two unit normals at a point of a surface agree up to sign.
* `Knot.exists_isOrientedSurface_of_level`: the surface.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter AddCircle

namespace Knot

/-- Two unit vectors that are orthogonal to the velocities of all curves of a surface starting at
one of its points are equal or opposite. -/
theorem IsSurfaceAt.eq_or_eq_neg {F : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3)} (h : IsSurfaceAt F q) (hqF : q ∈ F)
    {a b : EuclideanSpace ℝ (Fin 3)} (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
    (ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = q → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ a w = 0)
    (hb : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = q → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ b w = 0) :
    a = b ∨ a = -b := by
  obtain ⟨φ, hφ, hqφ, hF⟩ := h
  have hq0 : φ q ∈ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := chart_mem_of_mem hF hqφ hqF
  have hray : ∀ i : Fin 3, i ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      φ q + s • EuclideanSpace.single i (1 : ℝ) ∈ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
    intro i hi s _
    have : (φ q) 0 = 0 := hq0
    simp [this, Ne.symm hi]
  set e := fderiv ℝ φ.symm (φ q) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hax := inner_eq_mul_of_surface_chart hφ hF hqφ (hray 1 (by decide)) (hray 2 (by decide)) ha
  have hbx := inner_eq_mul_of_surface_chart hφ hF hqφ (hray 1 (by decide)) (hray 2 (by decide)) hb
  have hcb : inner ℝ b e ≠ 0 := by
    intro h0
    have := hbx b
    rw [h0, mul_zero, real_inner_self_eq_norm_sq, hb1] at this
    norm_num at this
  have hab : a = (inner ℝ a e / inner ℝ b e) • b := by
    refine ext_inner_right ℝ fun x => ?_
    rw [real_inner_smul_left, hax x, hbx x]
    field_simp
    ring
  have habs : |inner ℝ a e / inner ℝ b e| = 1 := by
    have := congrArg norm hab
    rw [norm_smul, ha1, hb1, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rcases (abs_eq zero_le_one).1 habs with h1 | h1
  · left; rw [hab, h1, one_smul]
  · right; rw [hab, h1, neg_one_smul]

/-- The normalised dual vector of a functional pairs positively exactly where the functional
does. -/
theorem inner_normalize_toDual_symm (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (NormedSpace.normalize
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm φ)) w =
      ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm φ‖⁻¹ * φ w := by
  rw [NormedSpace.normalize, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]

/-- A curve that stays in a set for small non-negative times may be replaced by one with the same
start and velocity that stays in it for all non-negative times. -/
theorem exists_curve_forall_mem {G : Set (EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ)
    (hγ : ∀ s, 0 ≤ s → s < δ → γ s ∈ G) (hd : HasDerivWithinAt γ w (Ici 0) 0) :
    ∃ γ' : ℝ → EuclideanSpace ℝ (Fin 3), (∀ s, 0 ≤ s → γ' s ∈ G) ∧ γ' 0 = γ 0 ∧
      HasDerivWithinAt γ' w (Ici 0) 0 := by
  refine ⟨fun s => if s < δ then γ s else γ 0, fun s hs => ?_, by simp [hδ], ?_⟩
  · by_cases h : s < δ
    · simp [h, hγ s hs h]
    · simp [h, hγ 0 le_rfl hδ]
  · refine hd.congr_of_eventuallyEq ?_ (by simp [hδ])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with s hs
    simp [mem_Iio.1 hs]

/-- **A surface from a regular level.**  Let `H` be a smooth circle-valued map off the knot `K`,
`c` a regular value, `P` an oriented surface of `K` with normal `N` and `W` an open set that
contains `K`, such that off `K` the level `H = c` and `P` have the same points in `W`, the
differential of `H` is positive on `N` there, and the level is bounded.  Then some oriented
surface of `K` lies in the union of `K` with the level. -/
theorem exists_isOrientedSurface_of_level {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {H : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hH : HasSmoothLiftsOn H K.carrierᶜ) {c : AddCircle (4 * Real.pi)}
    (hc : IsRegularValueOn H K.carrierᶜ c)
    (hb : Bornology.IsBounded {x | x ∉ K.carrier ∧ H x = c})
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : IsSeifertMatrix.IsOrientedSurface K P N) {W : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : IsOpen W) (hKW : K.carrier ⊆ W)
    (heq : ∀ x ∈ W, x ∉ K.carrier → (x ∈ P ↔ H x = c))
    (hpos : ∀ x ∈ W, x ∈ P → x ∉ K.carrier → ∀ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = H y) → 0 < fderiv ℝ f x (N x)) :
    ∃ F ν, IsSeifertMatrix.IsOrientedSurface K F ν ∧
      ∀ x ∈ F, x ∈ K.carrier ∨ H x = c := by
  classical
  obtain ⟨⟨gP, hgP⟩, hPs, hPe, hNs, hN1, hPo⟩ := hP
  have hKcl : IsClosed K.carrier := K.isClosed_carrier
  set G : Set (EuclideanSpace ℝ (Fin 3)) := K.carrier ∪ {x | H x = c} with hG
  have hKP : K.carrier ⊆ P := fun p hp => (hPe p hp).mem hp
  have hGP : G ∩ W = P ∩ W := by
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      by_cases hxK : x ∈ K.carrier
      · exact ⟨hKP hxK, hxW⟩
      · exact ⟨(heq x hxW hxK).2 (hx.resolve_left hxK), hxW⟩
    · rintro ⟨hx, hxW⟩
      by_cases hxK : x ∈ K.carrier
      · exact ⟨Or.inl hxK, hxW⟩
      · exact ⟨Or.inr ((heq x hxW hxK).1 hx), hxW⟩
  have hGcl : IsClosed G := isClosed_union_levelSet_of_hasSmoothLiftsOn hKcl hH c
  have hGc : IsCompact G := by
    refine Metric.isCompact_of_isClosed_isBounded hGcl
      ((K.isCompact_carrier.isBounded.union hb).subset ?_)
    rintro x (hx | hx)
    · exact Or.inl hx
    · by_cases hxK : x ∈ K.carrier
      · exact Or.inl hxK
      · exact Or.inr ⟨hxK, hx⟩
  have hint : ∀ p ∈ G \ K.carrier, IsSurfaceAt G p := fun p hp =>
    isSurfaceAt_levelSet_of_isRegularValueOn hKcl hH hc hp
  have hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt G K.carrier p := fun p hp =>
    (hPe p hp).of_inter_eq hW (hKW hp) hGP.symm rfl
  -- local lifts
  have hlift : ∀ x ∈ K.carrierᶜ, ∃ (V : Set (EuclideanSpace ℝ (Fin 3)))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ K.carrierᶜ ∧
      ContDiffOn ℝ ∞ f V ∧ ∀ y ∈ V, (f y : AddCircle (4 * Real.pi)) = H y := by
    intro x hx
    obtain ⟨U, hU, hxU, f, hf, hfH⟩ := hH x hx
    exact ⟨U ∩ K.carrierᶜ, f, hU.inter hKcl.isOpen_compl, ⟨hxU, hx⟩, inter_subset_right,
      hf.mono inter_subset_left, fun y hy => hfH y hy.1⟩
  choose! V g hVo hxV hVK hg hgH using hlift
  have hD : ∀ x ∈ K.carrierᶜ, ∀ y ∈ V x, fderiv ℝ (g y) y = fderiv ℝ (g x) y := by
    intro x hx y hy
    have hyK := hVK x hx hy
    exact fderiv_eq_of_lifts (hVo y hyK) (hxV y hyK) (hg y hyK) (hgH y hyK) (hVo x hx) hy
      (hg x hx) (hgH x hx)
  have hreg : ∀ x ∈ K.carrierᶜ, H x = c → fderiv ℝ (g x) x ≠ 0 := fun x hx hxc =>
    hc x hx hxc (V x) (g x) (hVo x hx) (hxV x hx) (hg x hx) (hgH x hx)
  let grad : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun φ => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm φ
  have hgrad_ne : ∀ φ, φ ≠ 0 → grad φ ≠ 0 := fun φ hφ h =>
    hφ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h)
  set μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => NormedSpace.normalize (grad (fderiv ℝ (g x) x)) with hμ
  have hμ1 : ∀ x ∈ K.carrierᶜ, H x = c → ‖μ x‖ = 1 := fun x hx hxc =>
    NormedSpace.norm_normalize (hgrad_ne _ (hreg x hx hxc))
  have hμcont : ∀ x ∈ K.carrierᶜ, H x = c → ContinuousAt μ x := by
    intro x hx hxc
    have h1 : ContinuousAt (fun y => grad (fderiv ℝ (g x) y)) x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.continuousAt.comp
        (((hg x hx).continuousOn_fderiv_of_isOpen (hVo x hx) (by simp)).continuousAt
          ((hVo x hx).mem_nhds (hxV x hx)))
    have h2 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) => NormedSpace.normalize u)
        (grad (fderiv ℝ (g x) x)) :=
      (continuous_norm.continuousAt.inv₀
        (norm_ne_zero_iff.2 (hgrad_ne _ (hreg x hx hxc)))).smul continuousAt_id
    refine (ContinuousAt.comp (f := fun y => grad (fderiv ℝ (g x) y)) h2 h1).congr ?_
    filter_upwards [(hVo x hx).mem_nhds (hxV x hx)] with y hy
    show NormedSpace.normalize (grad (fderiv ℝ (g x) y)) =
      NormedSpace.normalize (grad (fderiv ℝ (g y) y))
    rw [hD x hx y hy]
  have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 self_mem_Ici
  have hμorth : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ G) → γ 0 ∉ K.carrier → HasDerivWithinAt γ w (Ici 0) 0 →
      inner ℝ (μ (γ 0)) w = 0 := by
    intro γ w hγ hxK hγ'
    have hxc : H (γ 0) = c := (hγ 0 le_rfl).resolve_left hxK
    have hcont : ContinuousWithinAt γ (Ici 0) 0 := hγ'.continuousWithinAt
    have hgc : ContinuousAt (g (γ 0)) (γ 0) :=
      (hg _ hxK).continuousOn.continuousAt ((hVo _ hxK).mem_nhds (hxV _ hxK))
    have h1 : HasDerivWithinAt (g (γ 0) ∘ γ) (fderiv ℝ (g (γ 0)) (γ 0) w) (Ici 0) 0 :=
      (((hg _ hxK).contDiffAt ((hVo _ hxK).mem_nhds (hxV _ hxK))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivWithinAt 0 hγ'
    have hpi : (0 : ℝ) < |4 * Real.pi| := abs_pos.2 (by positivity)
    have h2 : HasDerivWithinAt (g (γ 0) ∘ γ) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (g (γ 0) (γ 0))).congr_of_eventuallyEq ?_ rfl
      filter_upwards [hcont.preimage_mem_nhdsWithin ((hVo _ hxK).mem_nhds (hxV _ hxK)),
        self_mem_nhdsWithin, (hgc.comp_continuousWithinAt hcont).eventually
          (Metric.ball_mem_nhds (g (γ 0) (γ 0)) hpi)] with s hsV hs hsd
      have hsK : γ s ∉ K.carrier := hVK _ hxK hsV
      have hsc : H (γ s) = c := (hγ s hs).resolve_left hsK
      refine eq_of_coe_eq_of_abs_sub_lt (p := 4 * Real.pi) ?_ ?_
      · rw [Function.comp_apply, hgH _ hxK _ hsV, hgH _ hxK _ (hxV _ hxK), hsc, hxc]
      · rwa [Function.comp_apply, Real.dist_eq] at hsd
    have h3 : fderiv ℝ (g (γ 0)) (γ 0) w = 0 := huniq.eq_deriv _ h1 h2
    show inner ℝ (NormedSpace.normalize (grad (fderiv ℝ (g (γ 0)) (γ 0)))) w = 0
    rw [inner_normalize_toDual_symm, h3, mul_zero]
  -- curves of the level near the knot are curves of `P`
  have hcurve : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ G) → γ 0 ∈ W → HasDerivWithinAt γ w (Ici 0) 0 →
      inner ℝ (N (γ 0)) w = 0 ∧ ∀ i t, γ 0 = K i t →
        0 ≤ (Matrix.of ![w.ofLp, (N (γ 0)).ofLp, (deriv (K i) t).ofLp]).det := by
    intro γ w hγ h0 hd
    obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.1
      (hd.continuousWithinAt.preimage_mem_nhdsWithin (hW.mem_nhds h0))
    obtain ⟨γ', hγ', h0', hd'⟩ := exists_curve_forall_mem (G := P) hδ (fun s hs hsδ => by
      have hsW : γ s ∈ W :=
        hδW ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs]; exact hsδ, hs⟩
      exact ((hGP ▸ ⟨hγ s hs, hsW⟩ : γ s ∈ P ∩ W)).1) hd
    have := hPo γ' w hγ' hd'
    rwa [h0'] at this
  -- near the knot the gradient is the normal of `P`
  have hagree : ∀ x ∈ W, x ∉ K.carrier → H x = c → μ x = N x := by
    intro x hxW hxK hxc
    have hxP : x ∈ P := (heq x hxW hxK).2 hxc
    have hxG : x ∈ G := Or.inr hxc
    rcases (hint x ⟨hxG, hxK⟩).eq_or_eq_neg hxG (hN1 x hxP) (hμ1 x hxK hxc)
      (fun γ w hγ h0 hd => by
        have := (hcurve γ w hγ (h0 ▸ hxW) hd).1
        rwa [h0] at this)
      (fun γ w hγ h0 hd => by
        have := hμorth γ w hγ (h0 ▸ hxK) hd
        rwa [h0] at this) with h | h
    · exact h.symm
    · exfalso
      have h1 := hpos x hxW hxP hxK (V x) (g x) (hVo x hxK) (hxV x hxK) (hg x hxK) (hgH x hxK)
      have h2 : inner ℝ (μ x) (N x) = ‖grad (fderiv ℝ (g x) x)‖⁻¹ * fderiv ℝ (g x) x (N x) :=
        inner_normalize_toDual_symm _ _
      have h3 : 0 < inner ℝ (μ x) (N x) := by
        rw [h2]
        exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hgrad_ne _ (hreg x hxK hxc)))) h1
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hμ1 x hxK hxc] at h3
      norm_num at h3
  -- the normal field
  set ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => if x ∈ W then N x else μ x with hν
  have hνW : ∀ x ∈ W, ν x = N x := fun x hx => if_pos hx
  have hνK : ∀ x ∈ G, x ∉ K.carrier → ν x = μ x := by
    intro x hx hxK
    by_cases hxW : x ∈ W
    · rw [hνW x hxW, hagree x hxW hxK (hx.resolve_left hxK)]
    · exact if_neg hxW
  have hνc : ContinuousOn ν G := by
    intro x hx
    by_cases hxW : x ∈ W
    · refine (hNs.continuous.continuousAt.congr ?_).continuousWithinAt
      filter_upwards [hW.mem_nhds hxW] with y hy using (hνW y hy).symm
    · have hxK : x ∉ K.carrier := fun h => hxW (hKW h)
      refine ((hμcont x hxK (hx.resolve_left hxK)).continuousWithinAt).congr_of_eventuallyEq ?_
        (hνK x hx hxK)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hKcl.isOpen_compl.mem_nhds hxK),
        self_mem_nhdsWithin] with y hy hyG using hνK y hyG hy
  have hν1 : ∀ x ∈ G, ‖ν x‖ = 1 := by
    intro x hx
    by_cases hxW : x ∈ W
    · rw [hνW x hxW]
      exact hN1 x ((hGP ▸ ⟨hx, hxW⟩ : x ∈ P ∩ W)).1
    · have hxK : x ∉ K.carrier := fun h => hxW (hKW h)
      rw [hνK x hx hxK]
      exact hμ1 x hxK (hx.resolve_left hxK)
  have hνo : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ G) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 := by
    intro γ w hγ hd
    by_cases hxW : γ 0 ∈ W
    · rw [hνW _ hxW]
      exact (hcurve γ w hγ hxW hd).1
    · have hxK : γ 0 ∉ K.carrier := fun h => hxW (hKW h)
      rw [hνK _ (hγ 0 le_rfl) hxK]
      exact hμorth γ w hγ hxK hd
  have hspan := IsOrientedSpan.of_connectedComponentIn (K := K) hGc hint hedge hνc hν1 hνo
  obtain ⟨g', hg'⟩ := hspan.exists_isOfType_link
  obtain ⟨ν', hν', hνF⟩ := exists_contDiff_normal_of_charts hspan.isClosed hspan.isSurfaceAt
    hspan.isSurfaceWithEdgeAt hspan.continuousOn hspan.norm_eq_one hspan.inner_eq_zero
  refine ⟨_, ν', ⟨⟨g', hg'⟩, hspan.isSurfaceAt, hspan.isSurfaceWithEdgeAt, hν',
    fun p hp => by rw [hνF p hp, hspan.norm_eq_one p hp], fun γ w hγ hd => ⟨?_, ?_⟩⟩,
    fun x hx => connectedComponentIn_subset G (K 0 0) hx⟩
  · rw [hνF _ (hγ 0 le_rfl)]
    exact hspan.inner_eq_zero γ w hγ hd
  · intro i t hi
    have h0 : γ 0 ∈ W := hKW (hi ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩)
    rw [hνF _ (hγ 0 le_rfl), hνW _ h0]
    exact (hcurve γ w (fun s hs => connectedComponentIn_subset G (K 0 0) (hγ s hs)) h0 hd).2 i t hi

end Knot
