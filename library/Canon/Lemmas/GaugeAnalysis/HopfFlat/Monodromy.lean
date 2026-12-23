/-
The monodromy of a flat connection on the complement of the Hopf link with its arc.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Developing
import Canon.Lemmas.InstantonFloer.HopfModel.Irreducible
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# The monodromy on the complement of the Hopf link with its arc

In the coordinates `(z, w)` the cone over the complement is covered by three star-shaped charts,
in each of which `z` and `w` avoid a half line.  The first two meet where `z` is not real and
`w` is not positive, so the developing maps differ there by one constant for `Im z > 0` and one
for `Im z < 0`, and likewise the first and the third.  After normalising the upper constants to
`1` the two lower ones are the monodromy.  It determines the connection up to gauge, and around
the circles that link the arc the holonomy is conjugate to its commutator.

## Main results

* `GaugeAnalysis.HopfFlat.exists_isMonodromy`: every flat connection has a monodromy.
* `GaugeAnalysis.HopfFlat.exists_gauge_of_conj`: conjugate monodromies give gauge equivalent
  connections.
* `GaugeAnalysis.HopfFlat.IsMonodromy.re_holonomyAround_arcCircle`: the holonomy around the circles
  that link the arc has the real part of the commutator.
-/

open scoped Quaternion ContDiff Topology Real
open Metric Filter SingularInstanton

noncomputable section

namespace GaugeAnalysis.HopfFlat

/-! ### The charts -/

/-- The numbers that are not non-negative reals. -/
def negSlit : Set ℂ := {z | -z ∈ Complex.slitPlane}

/-- The three charts in pairs of complex numbers. -/
def chartPair : Fin 3 → Set (ℂ × ℂ) :=
  ![negSlit ×ˢ negSlit, Complex.slitPlane ×ˢ negSlit, negSlit ×ˢ Complex.slitPlane]

/-- The three charts in the cone over the complement. -/
def chart (i : Fin 3) : Set ℍ[ℝ] := coordPair ⁻¹' chartPair i

/-- The cone over the complement of the Hopf link with its arc. -/
def cone : Set ℍ[ℝ] := {y | coordPair y ∈ twoCone}

/-- The plane without the non-negative reals is open. -/
theorem isOpen_negSlit : IsOpen negSlit :=
  Complex.isOpen_slitPlane.preimage continuous_neg

/-- The plane without the non-negative reals is star-shaped around `-1`. -/
theorem starConvex_negSlit : StarConvex ℝ (-1) negSlit := fun z hz a b ha hb hab => by
  have h : a • (1 : ℂ) + b • -z ∈ Complex.slitPlane :=
    Complex.starConvex_one_slitPlane hz ha hb hab
  show -(a • (-1 : ℂ) + b • z) ∈ Complex.slitPlane
  simpa [smul_neg, add_comm] using h

/-- The charts are open. -/
theorem isOpen_chart (i : Fin 3) : IsOpen (chart i) := by
  refine IsOpen.preimage coordPair.continuous ?_
  fin_cases i
  · exact isOpen_negSlit.prod isOpen_negSlit
  · exact Complex.isOpen_slitPlane.prod isOpen_negSlit
  · exact isOpen_negSlit.prod Complex.isOpen_slitPlane

/-- Each chart is star-shaped. -/
theorem exists_starConvex_chart (i : Fin 3) : ∃ c, StarConvex ℝ c (chart i) := by
  have key : ∀ p : ℂ × ℂ, StarConvex ℝ p (chartPair i) → ∃ c, StarConvex ℝ c (chart i) :=
    fun p hp => ⟨ofCoordPair p, fun y hy a b ha hb hab => by
      show coordPair (a • ofCoordPair p + b • y) ∈ chartPair i
      rw [map_add, map_smul, map_smul, coordPair_ofCoordPair]
      exact hp hy ha hb hab⟩
  fin_cases i
  · exact key (-1, -1) (starConvex_negSlit.prod starConvex_negSlit)
  · exact key (1, -1) (Complex.starConvex_one_slitPlane.prod starConvex_negSlit)
  · exact key (-1, 1) (starConvex_negSlit.prod Complex.starConvex_one_slitPlane)

/-- Membership in the first chart. -/
theorem mem_chart_zero {y : ℍ[ℝ]} : y ∈ chart 0 ↔
    ((coordPair y).1.re < 0 ∨ (coordPair y).1.im ≠ 0) ∧
      ((coordPair y).2.re < 0 ∨ (coordPair y).2.im ≠ 0) := by
  simp [chart, chartPair, negSlit, Complex.mem_slitPlane_iff]

/-- Membership in the second chart. -/
theorem mem_chart_one {y : ℍ[ℝ]} : y ∈ chart 1 ↔
    (0 < (coordPair y).1.re ∨ (coordPair y).1.im ≠ 0) ∧
      ((coordPair y).2.re < 0 ∨ (coordPair y).2.im ≠ 0) := by
  simp [chart, chartPair, negSlit, Complex.mem_slitPlane_iff]

/-- Membership in the third chart. -/
theorem mem_chart_two {y : ℍ[ℝ]} : y ∈ chart 2 ↔
    ((coordPair y).1.re < 0 ∨ (coordPair y).1.im ≠ 0) ∧
      (0 < (coordPair y).2.re ∨ (coordPair y).2.im ≠ 0) := by
  simp [chart, chartPair, negSlit, Complex.mem_slitPlane_iff]

/-- The three charts cover the cone and lie in it. -/
theorem mem_cone_iff {y : ℍ[ℝ]} : y ∈ cone ↔ ∃ i, y ∈ chart i := by
  rw [Fin.exists_fin_succ, Fin.exists_fin_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mem_chart_zero, mem_chart_one,
    mem_chart_two, cone, twoCone, Set.mem_ofPred_eq, ne_eq, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im]
  rcases lt_trichotomy (coordPair y).1.re 0 with h | h | h <;>
    rcases lt_trichotomy (coordPair y).2.re 0 with h' | h' | h' <;>
    simp [h, h', ne_of_lt, ne_of_gt, lt_asymm] <;> tauto

/-- A chart avoids `0` and projects radially into the complement. -/
theorem chart_subset (i : Fin 3) :
    ∀ y ∈ chart i, y ≠ 0 ∧ ‖y‖⁻¹ • y ∈ greatHopf.complement := fun y hy => by
  have h : coordPair y ∈ twoCone := mem_cone_iff.2 ⟨i, hy⟩
  exact ⟨fun e => h.1 (by simp [e]), normalize_mem_complement_of_mem h⟩

/-- The preimage of a product of two preconnected sets is preconnected. -/
theorem isPreconnected_preimage_prod {S T : Set ℂ} (hS : IsPreconnected S)
    (hT : IsPreconnected T) : IsPreconnected (coordPair ⁻¹' (S ×ˢ T)) := by
  have h : coordPair ⁻¹' (S ×ˢ T) = ofCoordPair '' (S ×ˢ T) := by
    ext y
    constructor
    · exact fun hy => ⟨coordPair y, hy, ofCoordPair_coordPair y⟩
    · rintro ⟨p, hp, rfl⟩
      simpa [coordPair_ofCoordPair] using hp
  rw [h]
  exact (hS.prod hT).image _ (by unfold ofCoordPair; fun_prop)

/-- The plane without the non-negative reals is preconnected. -/
theorem isPreconnected_negSlit : IsPreconnected negSlit :=
  (starConvex_negSlit.isPathConnected (by simp [negSlit, Complex.one_mem_slitPlane])
    ).isConnected.isPreconnected

/-! ### Developing maps on overlaps -/

variable {B B' : Form} {O : Set ℍ[ℝ]} {W W' : ℍ[ℝ] → ℍ[ℝ]}

/-- A developing map times a unit constant is a developing map. -/
theorem IsDeveloping.mul_const (h : IsDeveloping B O W) (hO : IsOpen O) {k : ℍ[ℝ]}
    (hk : ‖k‖ = 1) : IsDeveloping B O fun y => W y * k where
  smooth := h.smooth.mul contDiffOn_const
  norm_eq y hy := by rw [norm_mul, h.norm_eq y hy, hk, one_mul]
  fderiv_apply y hy v := by
    have hd := ((h.smooth.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    rw [(hd.mul_const' k).fderiv]
    simp [h.fderiv_apply y hy, mul_assoc]

/-- The conjugate of a developing map has derivative `star W ω`. -/
theorem IsDeveloping.hasFDerivAt_star (h : IsDeveloping B O W) (hO : IsOpen O) {V : Set ℍ[ℝ]}
    (hre : ∀ a, ∀ x ∈ V, (B a x).re = 0) {y : ℍ[ℝ]} (hy : y ∈ O) (hyV : ‖y‖⁻¹ • y ∈ V) :
    HasFDerivAt (fun z => star (W z))
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]) (star (W y))).comp (radialForm B y)) y := by
  have hd := ((h.smooth.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  refine hd.star.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [h.fderiv_apply y hy, Quaternion.star_eq_neg.2 (re_radialForm hre hyV v)]

/-- Over an open preconnected set two developing maps differ by a unit constant. -/
theorem exists_transition {O' P : Set ℍ[ℝ]} {V : Set ℍ[ℝ]}
    (hre : ∀ a, ∀ x ∈ V, (B a x).re = 0) (h : IsDeveloping B O W) (h' : IsDeveloping B O' W')
    (hO : IsOpen O) (hO' : IsOpen O') (hP : IsOpen P) (hPc : IsPreconnected P)
    (hsub : P ⊆ O ∩ O') (hV : ∀ y ∈ P, ‖y‖⁻¹ • y ∈ V) {y₀ : ℍ[ℝ]} (hy₀ : y₀ ∈ P) :
    ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ ∀ y ∈ P, W' y = W y * k := by
  refine ⟨star (W y₀) * W' y₀, by rw [norm_mul, norm_star, h.norm_eq _ (hsub hy₀).1,
    h'.norm_eq _ (hsub hy₀).2, one_mul], fun y hy => ?_⟩
  have hd : ∀ z ∈ P, HasFDerivAt (fun z => star (W z) * W' z) (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) z := by
    intro z hz
    have h1 := h.hasFDerivAt_star hO hre (hsub hz).1 (hV z hz)
    have h2 := ((h'.smooth.contDiffAt (hO'.mem_nhds (hsub hz).2)).differentiableAt
      (by simp)).hasFDerivAt
    refine (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [h'.fderiv_apply z (hsub hz).2, mul_assoc]
  have hc := hP.is_const_of_fderiv_eq_zero hPc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hy hy₀
  rw [← hc, ← mul_assoc, mul_star_of_norm_eq_one (h.norm_eq y (hsub hy).1), one_mul]

/-- The monodromy `(K₁, K₂)` of a connection form and developing maps on the three charts that
show it. -/
structure IsMonodromy (B : Form) (W : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (K₁ K₂ : ℍ[ℝ]) : Prop where
  /-- The maps are developing maps on the charts. -/
  developing : ∀ i, IsDeveloping B (chart i) (W i)
  /-- The first constant is a unit quaternion. -/
  norm_one : ‖K₁‖ = 1
  /-- The second constant is a unit quaternion. -/
  norm_two : ‖K₂‖ = 1
  /-- The second map is the first for `Im z > 0`. -/
  one_pos : ∀ y ∈ chart 0, y ∈ chart 1 → 0 < (coordPair y).1.im → W 1 y = W 0 y
  /-- The second map is the first times `K₁` for `Im z < 0`. -/
  one_neg : ∀ y ∈ chart 0, y ∈ chart 1 → (coordPair y).1.im < 0 → W 1 y = W 0 y * K₁
  /-- The third map is the first for `Im w > 0`. -/
  two_pos : ∀ y ∈ chart 0, y ∈ chart 2 → 0 < (coordPair y).2.im → W 2 y = W 0 y
  /-- The third map is the first times `K₂` for `Im w < 0`. -/
  two_neg : ∀ y ∈ chart 0, y ∈ chart 2 → (coordPair y).2.im < 0 → W 2 y = W 0 y * K₂

/-- A flat connection on the complement has a monodromy. -/
theorem exists_isMonodromy (hB : ∀ a, SmoothOn (B a) greatHopf.complement)
    (hre : ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0)
    (hflat : ∀ a, ∀ x ∈ greatHopf.complement, curvatureForm B a x = 0) :
    ∃ W K₁ K₂, IsMonodromy B W K₁ K₂ := by
  have hdev : ∀ i, ∃ W, IsDeveloping B (chart i) W := fun i => by
    obtain ⟨c, hc⟩ := exists_starConvex_chart i
    exact exists_isDeveloping hB hre hflat (isOpen_chart i) (chart_subset i) hc
  choose D hD using hdev
  have hu : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hl : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
  have key : ∀ (i : Fin 3) {S T : Set ℂ}, IsOpen S → IsOpen T → IsPreconnected S →
      IsPreconnected T → (coordPair ⁻¹' (S ×ˢ T) ⊆ chart 0 ∩ chart i) →
      ∀ p ∈ S ×ˢ T, ∃ k, ‖k‖ = 1 ∧ ∀ y ∈ coordPair ⁻¹' (S ×ˢ T), D i y = D 0 y * k :=
    fun i S T hS hT hS' hT' hsub p hp =>
      exists_transition hre (hD 0) (hD i) (isOpen_chart 0) (isOpen_chart i)
        ((hS.prod hT).preimage coordPair.continuous) (isPreconnected_preimage_prod hS' hT') hsub
        (fun y hy => (chart_subset 0 y (hsub hy).1).2)
        (y₀ := ofCoordPair p) (by rwa [Set.mem_preimage, coordPair_ofCoordPair])
  have ho1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have ho2 : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hneg : (-1 : ℂ) ∈ negSlit := by simp [negSlit, Complex.one_mem_slitPlane]
  obtain ⟨a, ha, hA⟩ := key 1 ho1 isOpen_negSlit hu isPreconnected_negSlit
    (fun y ⟨h1, h2⟩ => ⟨mem_chart_zero.2 ⟨Or.inr h1.ne', by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h2⟩, mem_chart_one.2 ⟨Or.inr h1.ne', by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h2⟩⟩)
    (Complex.I, -1) ⟨by simp, hneg⟩
  obtain ⟨b, hb, hB'⟩ := key 1 ho2 isOpen_negSlit hl isPreconnected_negSlit
    (fun y ⟨h1, h2⟩ => ⟨mem_chart_zero.2 ⟨Or.inr h1.ne, by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h2⟩, mem_chart_one.2 ⟨Or.inr h1.ne, by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h2⟩⟩)
    (-Complex.I, -1) ⟨by simp, hneg⟩
  obtain ⟨c, hc, hC⟩ := key 2 isOpen_negSlit ho1 isPreconnected_negSlit hu
    (fun y ⟨h1, h2⟩ => ⟨mem_chart_zero.2 ⟨by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h1, Or.inr h2.ne'⟩, mem_chart_two.2 ⟨by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h1, Or.inr h2.ne'⟩⟩)
    (-1, Complex.I) ⟨hneg, by simp⟩
  obtain ⟨d, hd, hD'⟩ := key 2 isOpen_negSlit ho2 isPreconnected_negSlit hl
    (fun y ⟨h1, h2⟩ => ⟨mem_chart_zero.2 ⟨by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h1, Or.inr h2.ne⟩, mem_chart_two.2 ⟨by
      simpa [negSlit, Complex.mem_slitPlane_iff] using h1, Or.inr h2.ne⟩⟩)
    (-1, -Complex.I) ⟨hneg, by simp⟩
  refine ⟨fun i y => D i y * (![1, star a, star c] : Fin 3 → ℍ[ℝ]) i, b * star a, d * star c,
    fun i => (hD i).mul_const (isOpen_chart i) (by fin_cases i <;> simp [ha, hc]),
    by simp [ha, hb], by simp [hc, hd], ?_, ?_, ?_, ?_⟩ <;> intro y h0 h1 him <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  · rw [hA y ⟨him, h0.2⟩, mul_assoc, mul_star_of_norm_eq_one ha, mul_one]
  · rw [hB' y ⟨him, h0.2⟩, mul_assoc]
  · rw [hC y ⟨h0.1, him⟩, mul_assoc, mul_star_of_norm_eq_one hc, mul_one]
  · rw [hD' y ⟨h0.1, him⟩, mul_assoc]

/-! ### Gauge transformations from monodromies -/

variable {F F' : Fin 3 → ℍ[ℝ] → ℍ[ℝ]} {K₁ K₂ L₁ L₂ q : ℍ[ℝ]}

/-- Connections with conjugate monodromies are gauge equivalent. -/
theorem exists_gauge_of_conj (hre' : ∀ a, ∀ x ∈ greatHopf.complement, (B' a x).re = 0)
    (hF : IsMonodromy B F K₁ K₂) (hF' : IsMonodromy B' F' L₁ L₂) (hq : ‖q‖ = 1)
    (h₁ : K₁ * q = q * L₁) (h₂ : K₂ * q = q * L₂) :
    ∃ g ∈ gaugeGroup greatHopf.complement,
      ∀ a, ∀ x ∈ greatHopf.complement, B' a x = gaugeTransform g B a x := by
  classical
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  let G : Fin 3 → ℍ[ℝ] → ℍ[ℝ] := fun i y => F i y * q * star (F' i y)
  have hstep : ∀ {k l : ℍ[ℝ]}, ‖l‖ = 1 → k * q = q * l → ∀ u u' : ℍ[ℝ],
      u * k * q * star (u' * l) = u * q * star u' := fun {k l} hl h u u' => by
    rw [star_mul, mul_assoc u, h, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc l,
      mul_star_of_norm_eq_one hl, one_mul]
  have h01 : ∀ y ∈ chart 0, y ∈ chart 1 → G 1 y = G 0 y := fun y h0 h1 => by
    rcases lt_trichotomy (coordPair y).1.im 0 with h | h | h
    · simp only [G, hF.one_neg y h0 h1 h, hF'.one_neg y h0 h1 h, hstep hF'.norm_one h₁]
    · have e0 := (mem_chart_zero.1 h0).1
      have e1 := (mem_chart_one.1 h1).1
      simp [h] at e0 e1
      linarith
    · simp only [G, hF.one_pos y h0 h1 h, hF'.one_pos y h0 h1 h]
  have h02 : ∀ y ∈ chart 0, y ∈ chart 2 → G 2 y = G 0 y := fun y h0 h1 => by
    rcases lt_trichotomy (coordPair y).2.im 0 with h | h | h
    · simp only [G, hF.two_neg y h0 h1 h, hF'.two_neg y h0 h1 h, hstep hF'.norm_two h₂]
    · have e0 := (mem_chart_zero.1 h0).2
      have e1 := (mem_chart_two.1 h1).2
      simp [h] at e0 e1
      linarith
    · simp only [G, hF.two_pos y h0 h1 h, hF'.two_pos y h0 h1 h]
  let g : ℍ[ℝ] → ℍ[ℝ] := fun y => if y ∈ chart 0 then G 0 y else if y ∈ chart 1 then G 1 y
    else G 2 y
  have hg : ∀ i, ∀ y ∈ chart i, g y = G i y := by
    have h12 : ∀ y ∈ chart 1, y ∈ chart 2 → y ∈ chart 0 := fun y h1 h2 =>
      mem_chart_zero.2 ⟨(mem_chart_two.1 h2).1, (mem_chart_one.1 h1).2⟩
    intro i y hy
    simp only [g]
    split_ifs with h0 h1
    · fin_cases i
      · rfl
      · exact (h01 y h0 hy).symm
      · exact (h02 y h0 hy).symm
    · fin_cases i
      · exact absurd hy h0
      · rfl
      · exact absurd (h12 y h1 hy) h0
    · fin_cases i
      · exact absurd hy h0
      · exact absurd hy h1
      · rfl
  have hloc : ∀ i, ∀ y ∈ chart i, g =ᶠ[𝓝 y] G i := fun i y hy =>
    mem_of_superset ((isOpen_chart i).mem_nhds hy) fun z hz => hg i z hz
  have hnorm : ∀ i, ∀ y ∈ chart i, ‖g y‖ = 1 := fun i y hy => by
    simp [hg i y hy, G, (hF.developing i).norm_eq y hy, (hF'.developing i).norm_eq y hy, hq]
  have hd : ∀ i, ∀ y ∈ chart i, ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasFDerivAt g L y ∧
      ∀ v, L v = -(radialForm B y v * g y) + g y * radialForm B' y v := by
    intro i y hy
    have h1 := (((hF.developing i).smooth.contDiffAt
      ((isOpen_chart i).mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (hF'.developing i).hasFDerivAt_star (isOpen_chart i) hre' hy (chart_subset i y hy).2
    refine ⟨_, (((h1.mul_const' q).mul' h2).congr_of_eventuallyEq (hloc i y hy)), fun v => ?_⟩
    simp [hg i y hy, G, (hF.developing i).fderiv_apply y hy, mul_assoc, add_comm]
  have hsm : SmoothOn g greatHopf.complement := by
    intro y hy
    have hy' : ‖y‖⁻¹ • y ∈ cone := (mem_complement_greatHopf_iff.1 hy).2
    obtain ⟨i, hi⟩ := mem_cone_iff.1 hy'
    have hy0 : y ≠ 0 := fun e => (chart_subset i _ hi).1 (by simp [e])
    have hG : ContDiffAt ℝ ∞ (G i) (‖y‖⁻¹ • y) :=
      (((hF.developing i).smooth.contDiffAt ((isOpen_chart i).mem_nhds hi)).mul
        contDiffAt_const).mul ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp _
          ((hF'.developing i).smooth.contDiffAt ((isOpen_chart i).mem_nhds hi)))
    exact (ContDiffAt.comp (g := g) (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y
      (hG.congr_of_eventuallyEq (hloc i _ hi))
      (contDiffAt_inv_norm_smul hy0)).contDiffWithinAt
  refine ⟨g, ⟨hsm, fun x hx => ?_⟩, fun a x hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_cone_iff.1 (mem_complement_greatHopf_iff.1 hx).2
    exact hnorm i x hi
  · have hx1 := (mem_complement_greatHopf_iff.1 hx).1
    obtain ⟨i, hi⟩ := mem_cone_iff.1 (mem_complement_greatHopf_iff.1 hx).2
    obtain ⟨L, hL, hLv⟩ := hd i x hi
    have hne : g x ≠ 0 := fun e => by simpa [e] using hnorm i x hi
    rw [gaugeTransform, frameDeriv_eq_of_hasFDerivAt a hL, hLv, radialForm_frame B a hx1,
      radialForm_frame B' a hx1, mul_add, mul_neg, ← mul_assoc, ← mul_assoc, add_neg_cancel_left,
      inv_mul_cancel₀ hne, one_mul]

/-! ### The circles around the arc -/

/-- The circle of radius `r` around the arc: the radial projection of
`(1 + i r cos τ, 1 + i r sin τ)`. -/
def arcCircle (r τ : ℝ) : ℍ[ℝ] :=
  (√(2 + r ^ 2))⁻¹ • ((1 : ℍ[ℝ]) + (r * Real.cos τ) • imUnit 0 + imUnit 1 +
    (r * Real.sin τ) • imUnit 2)

/-- The coordinates of the circle around the arc. -/
theorem coordPair_arcCircle (r τ : ℝ) : coordPair (arcCircle r τ) =
    (√(2 + r ^ 2))⁻¹ • ((⟨1, r * Real.cos τ⟩ : ℂ), (⟨1, r * Real.sin τ⟩ : ℂ)) := by
  rw [arcCircle, map_smul]
  simp [coordPair_apply, coordOne_apply, coordTwo_apply, imUnit_coords, re_imUnit]

/-- The circle around the arc is a loop of the complement. -/
theorem isHopfLoop_arcCircle {r : ℝ} (hr : r ≠ 0) : IsHopfLoop (arcCircle r) := by
  have hk : 0 < (√(2 + r ^ 2))⁻¹ := by positivity
  refine ⟨by unfold arcCircle; fun_prop, fun τ => by simp [arcCircle], fun τ => ?_⟩
  refine mem_complement_greatHopf_iff.2 ⟨?_, ?_⟩
  · rw [arcCircle, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine inv_mul_eq_one₀ (by positivity) |>.2 ?_
    rw [← Real.sqrt_sq (norm_nonneg (_ : ℍ[ℝ])), sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    congr 1
    simp [re_imUnit, imUnit_coords]
    linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq τ
  · rw [coordPair_arcCircle]
    refine smul_mem_twoCone hk ⟨fun h => one_ne_zero (congrArg Complex.re h),
      fun h => one_ne_zero (congrArg Complex.re h), ?_⟩
    by_cases h : Real.cos τ = 0
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hs : Real.sin τ ≠ 0 := fun e => by simpa [e, h] using Real.sin_sq_add_cos_sq τ
      simp [hr, hs]
    · exact Or.inl (by simp [hr, h])

/-- The real part of the holonomy around a circle that links the arc is that of the commutator of
the monodromy. -/
theorem IsMonodromy.re_holonomyAround_arcCircle (hB : ∀ a, SmoothOn (B a) greatHopf.complement)
    (hre : ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0) (hF : IsMonodromy B F K₁ K₂)
    {r : ℝ} (hr : 0 < r) :
    (holonomyAround B (arcCircle r)).re = (star K₂ * star K₁ * K₂ * K₁).re := by
  set c := arcCircle r
  have hc := isHopfLoop_arcCircle hr.ne'
  obtain ⟨u, hu0, hu, hhu⟩ := hc.exists_solution (hc.continuous_alongCurve hB)
  have hstep : ∀ i (a b : ℝ), a ≤ b → (∀ t ∈ Set.Icc a b, c t ∈ chart i) →
      star (F i (c b)) * u b = star (F i (c a)) * u a := by
    intro i a b hab hin
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun t => star (F i (c t)) * u t) 0 t := fun t ht => by
      have h1 := ((hF.developing i).hasFDerivAt_star (isOpen_chart i) hre (hin t ht)
        (chart_subset i _ (hin t ht)).2).comp_hasDerivAt t
          ((hc.contDiff.differentiable (by simp)) t).hasDerivAt
      refine (h1.mul (hu t)).congr_deriv ?_
      simp [c, alongCurve_eq_radialForm B (arcCircle r) (hc.mem t).1, mul_assoc]
    exact constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  have hk : 0 < (√(2 + r ^ 2))⁻¹ := by positivity
  have h1 : ∀ τ, Real.sin τ ≠ 0 → c τ ∈ chart 1 := fun τ h => mem_chart_one.2 <| by
    simp [c, coordPair_arcCircle, hk, hr.ne', h, ne_of_gt (inv_pos.1 hk)]
  have h2 : ∀ τ, Real.cos τ ≠ 0 → c τ ∈ chart 2 := fun τ h => mem_chart_two.2 <| by
    simp [c, coordPair_arcCircle, hk, hr.ne', h, ne_of_gt (inv_pos.1 hk)]
  have h0 : ∀ τ, Real.sin τ ≠ 0 → Real.cos τ ≠ 0 → c τ ∈ chart 0 := fun τ h h' =>
    mem_chart_zero.2 ⟨(mem_chart_two.1 (h2 τ h')).1, (mem_chart_one.1 (h1 τ h)).2⟩
  have hz : ∀ τ, (coordPair (c τ)).1.im = (√(2 + r ^ 2))⁻¹ * (r * Real.cos τ) ∧
      (coordPair (c τ)).2.im = (√(2 + r ^ 2))⁻¹ * (r * Real.sin τ) := fun τ => by
    simp [c, coordPair_arcCircle]
  have hπ := Real.pi_pos
  have hsin : ∀ t ∈ Set.Ioo 0 π, 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin' : ∀ t ∈ Set.Ioo π (2 * π), Real.sin t < 0 := fun t ht => by
    have h := hsin (t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.sin_sub_pi] at h
    linarith
  have hcos : ∀ t ∈ Set.Ioo (-(π / 2)) (π / 2), 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ht
  have hcos' : ∀ t ∈ Set.Ioo (π / 2) (3 * π / 2), Real.cos t < 0 := fun t ht =>
    Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])
  have hcos'' : ∀ t ∈ Set.Ioo (3 * π / 2) (5 * π / 2), 0 < Real.cos t := fun t ht => by
    rw [← Real.cos_sub_two_pi]
    exact hcos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have s1 := hstep 2 0 (π / 4) (by positivity) fun t ht =>
    h2 t (hcos t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have s2 := hstep 1 (π / 4) (3 * π / 4) (by linarith) fun t ht =>
    h1 t (hsin t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have s3 := hstep 2 (3 * π / 4) (5 * π / 4) (by linarith) fun t ht =>
    h2 t (hcos' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne
  have s4 := hstep 1 (5 * π / 4) (7 * π / 4) (by linarith) fun t ht =>
    h1 t (hsin' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne
  have s5 := hstep 2 (7 * π / 4) (2 * π) (by linarith) fun t ht =>
    h2 t (hcos'' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have p1 := hsin (π / 4) ⟨by positivity, by linarith⟩
  have q1 := hcos (π / 4) ⟨by linarith, by linarith⟩
  have p3 := hsin (3 * π / 4) ⟨by positivity, by linarith⟩
  have q3 := hcos' (3 * π / 4) ⟨by linarith, by linarith⟩
  have p5 := hsin' (5 * π / 4) ⟨by linarith, by linarith⟩
  have q5 := hcos' (5 * π / 4) ⟨by linarith, by linarith⟩
  have p7 := hsin' (7 * π / 4) ⟨by linarith, by linarith⟩
  have q7 := hcos'' (7 * π / 4) ⟨by linarith, by linarith⟩
  have m : ∀ t, Real.sin t ≠ 0 → Real.cos t ≠ 0 →
      c t ∈ chart 0 ∧ c t ∈ chart 1 ∧ c t ∈ chart 2 := fun t h h' => ⟨h0 t h h', h1 t h, h2 t h'⟩
  obtain ⟨a1, b1, d1⟩ := m _ p1.ne' q1.ne'
  obtain ⟨a3, b3, d3⟩ := m _ p3.ne' q3.ne
  obtain ⟨a5, b5, d5⟩ := m _ p5.ne q5.ne
  obtain ⟨a7, b7, d7⟩ := m _ p7.ne q7.ne'
  have hn : ∀ {x : ℝ}, x < 0 → (√(2 + r ^ 2))⁻¹ * (r * x) < 0 := fun hx =>
    mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg hr hx)
  have hp : ∀ {x : ℝ}, 0 < x → 0 < (√(2 + r ^ 2))⁻¹ * (r * x) := fun hx =>
    mul_pos hk (mul_pos hr hx)
  rw [hF.two_pos _ a1 d1 ((hz _).2 ▸ hp p1)] at s1
  rw [hF.one_pos _ a1 b1 ((hz _).1 ▸ hp q1), hF.one_neg _ a3 b3 ((hz _).1 ▸ hn q3)] at s2
  rw [hF.two_pos _ a3 d3 ((hz _).2 ▸ hp p3), hF.two_neg _ a5 d5 ((hz _).2 ▸ hn p5)] at s3
  rw [hF.one_neg _ a5 b5 ((hz _).1 ▸ hn q5), hF.one_pos _ a7 b7 ((hz _).1 ▸ hp q7)] at s4
  rw [hF.two_neg _ a7 d7 ((hz _).2 ▸ hn p7), show c (2 * π) = c 0 from hc.periodic.eq] at s5
  rw [hu0, mul_one] at s1
  set b := star (F 2 (c 0)) with hb
  have hw0 : ‖F 2 (c 0)‖ = 1 := (hF.developing 2).norm_eq _ (h2 0 (by simp))
  have hK₁ := mul_star_of_norm_eq_one hF.norm_one
  have hK₂ := mul_star_of_norm_eq_one hF.norm_two
  simp only [star_mul, mul_assoc] at s2 s3 s4 s5
  have e3 : star (F 0 (c (3 * π / 4))) * u (3 * π / 4) = K₁ * b := by
    rw [← s1, ← s2, ← mul_assoc K₁, hK₁, one_mul]
  have e5 : star (F 0 (c (5 * π / 4))) * u (5 * π / 4) = K₂ * (K₁ * b) := by
    rw [← e3, ← s3, ← mul_assoc K₂, hK₂, one_mul]
  rw [e5] at s4
  rw [s4] at s5
  have hfin : u (2 * π) = F 2 (c 0) * (star K₂ * (star K₁ * (K₂ * (K₁ * b)))) := by
    rw [← s5, ← mul_assoc, mul_star_of_norm_eq_one hw0, one_mul]
  rw [hhu, hfin, re_mul_comm, hb]
  simp only [mul_assoc, star_mul_of_norm_eq_one hw0, mul_one]

end GaugeAnalysis.HopfFlat
