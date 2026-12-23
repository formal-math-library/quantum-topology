/-
The multiplicity of a Whitney disk in a symmetric product of the plane at a point off the curves
depends only on the class of the disk.
-/
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation

/-!
# The multiplicity of a class of disks is well defined, in the plane

Let `q : ℂ^d → X` be a quotient map whose fibres are the orbits of the permutations of the
entries, as for a symmetric product of the plane, and let `w` be a point of the plane.  The
product of the differences `p k - w` over the entries of a tuple does not depend on the order
of the entries, so it is a continuous function on `X`, which vanishes exactly on the divisor of
the unordered tuples that contain `w`.  Along a disk `u` in `X` that crosses this divisor
transversally, this function has a transverse zero at every crossing, of the sign of the
crossing, so that the multiplicity of `u` at `w` is the number of turns of the function along
the boundary of `u`.  On the tori of two families of curves that avoid `w` the function has no
zero, and the number of turns does not change along a homotopy of Whitney disks.

## Main results

* `HeegaardFloer.MultiplicityUnique.hasWinding_of_homotopy`: the number of turns along the unit
  circle does not change along a continuous family of functions without zeros on the circle.
* `HeegaardFloer.MultiplicityUnique.hasWinding_of_hasMultiplicity`: the multiplicity of a disk
  at `w` is the number of turns of the function of the divisor of `w` along its boundary.
* `HeegaardFloer.MultiplicityUnique.hasMultiplicity_unique_of_homotopicWith`: two Whitney disks
  that are homotopic through Whitney disks have the same multiplicity at a point off the
  curves.
-/

noncomputable section

namespace HeegaardFloer

namespace MultiplicityUnique

open scoped Manifold ContDiff Topology Real
open Complex Metric ModelDisk Set Filter

/-! ### Homotopy invariance of the winding -/

/-- Two functions on the unit circle whose quotient has positive real part wind equally. -/
theorem hasWinding_of_re_div_pos {g h : ℂ → ℂ} {n : ℤ} (hg : HasWinding g n)
    (hgc : ContinuousOn g (sphere 0 1)) (hhc : ContinuousOn h (sphere 0 1))
    (hre : ∀ z : ℂ, ‖z‖ = 1 → 0 < (h z / g z).re) : HasWinding h n := by
  have hq : HasWinding (fun z => h z / g z) 0 :=
    hasWinding_of_re_pos (hhc.div hgc fun z hz => hg.ne_zero (mem_sphere_zero_iff_norm.1 hz)) hre
  have := (hg.mul hq).congr (h := h) fun z hz => by
    have := hg.ne_zero hz
    field_simp
  simpa using this

/-- **Homotopy invariance of the winding.**  Along a continuous family of functions without
zeros on the unit circle the number of turns does not change. -/
theorem hasWinding_of_homotopy {F : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → F s z ≠ 0) {n : ℤ}
    (h0 : HasWinding (F 0) n) : HasWinding (F 1) n := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) :=
    isCompact_Icc.prod (isCompact_sphere 0 1)
  have hKne : (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1).Nonempty :=
    ⟨(0, 1), ⟨by simp, by simp⟩⟩
  -- a positive lower bound of the modulus
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hF)
  have hm : 0 < ‖F p₀.1 p₀.2‖ :=
    norm_pos_iff.2 (hne p₀.1 hp₀.1 p₀.2 (mem_sphere_zero_iff_norm.1 hp₀.2))
  -- uniform continuity
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF) _ hm
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcont : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (F s) (sphere 0 1) := fun s hs =>
    hF.comp (f := fun z : ℂ => (s, z)) (by fun_prop) fun z hz => ⟨hs, hz⟩
  have key : ∀ k : ℕ, k ≤ N + 1 → HasWinding (F ((k : ℝ) / ((N : ℝ) + 1))) n := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using h0
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hk
      have hs : (k : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hN0]; linarith⟩
      have hs' : ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hN0]; push_cast; linarith⟩
      refine hasWinding_of_re_div_pos (ih (by omega)) (hcont _ hs) (hcont _ hs') fun z hz => ?_
      have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
      have hd :
          dist (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1), z) ((k : ℝ) / ((N : ℝ) + 1), z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have : ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) - (k : ℝ) / ((N : ℝ) + 1) =
            1 / ((N : ℝ) + 1) := by
          push_cast
          ring
        rw [this, abs_of_pos (by positivity)]
        exact hN
      have h1 := hδF _ ⟨hs', hz'⟩ _ ⟨hs, hz'⟩ hd
      have h2 : ‖F p₀.1 p₀.2‖ ≤ ‖F ((k : ℝ) / ((N : ℝ) + 1)) z‖ :=
        isMinOn_iff.1 hmin ((k : ℝ) / ((N : ℝ) + 1), z) ⟨hs, hz'⟩
      set A := F ((k : ℝ) / ((N : ℝ) + 1)) z with hA
      set B := F (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) z with hB
      have hA0 : A ≠ 0 := hne _ hs z hz
      have h3 : ‖B / A - 1‖ < 1 := by
        have : B / A - 1 = (B - A) / A := by field_simp
        rw [this, norm_div, div_lt_one (norm_pos_iff.2 hA0)]
        rw [dist_eq_norm] at h1
        exact lt_of_lt_of_le h1 h2
      have h4 := (abs_re_le_norm (B / A - 1)).trans_lt h3
      rw [sub_re, one_re] at h4
      linarith [(abs_lt.1 h4).1]
  have := key (N + 1) le_rfl
  have h1 : ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 := by
    push_cast
    exact div_self hN0.ne'
  rwa [h1] at this

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

/-! ### The function that vanishes on the divisor of a point -/

/-- The product of the differences `p k - w` over the entries of a tuple of complex numbers:
it vanishes exactly when the tuple contains `w`. -/
def tupleValue (w : ℂ) (p : Fin d → ℂ) : ℂ :=
  ∏ k, (p k - w)

/-- The product of the differences does not depend on the order of the entries. -/
theorem tupleValue_comp_perm (w : ℂ) (p : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    tupleValue w (p ∘ σ) = tupleValue w p :=
  Equiv.prod_comp σ fun k => p k - w

/-- The product of the differences is a continuous function of the tuple. -/
theorem continuous_tupleValue (w : ℂ) : Continuous (tupleValue (d := d) w) :=
  continuous_finsetProd _ fun k _ => (continuous_apply k).sub continuous_const

/-- The product of the differences vanishes exactly on the tuples with an entry `w`. -/
theorem tupleValue_eq_zero_iff {w : ℂ} {p : Fin d → ℂ} :
    tupleValue w p = 0 ↔ ∃ k, p k = w := by
  unfold tupleValue
  rw [Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- The function on a symmetric product of the plane that sends an unordered tuple to the
product of the differences of its entries and `w`. -/
def divisorValue (q : (Fin d → ℂ) → X) (w : ℂ) (x : X) : ℂ :=
  open Classical in if h : ∃ p, q p = x then tupleValue w h.choose else 1

variable {q : (Fin d → ℂ) → X}

omit [TopologicalSpace X] in
/-- On the class of a tuple the function is the product of the differences of its entries and
`w`. -/
theorem divisorValue_apply
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (w : ℂ) (p : Fin d → ℂ) : divisorValue q w (q p) = tupleValue w p := by
  have h : ∃ p', q p' = q p := ⟨p, rfl⟩
  unfold divisorValue
  rw [dif_pos h]
  obtain ⟨σ, hσ⟩ := (hfib _ _).1 h.choose_spec
  conv_rhs => rw [hσ]
  exact (tupleValue_comp_perm w _ σ).symm

/-- The function of the divisor of a point is continuous on the symmetric product. -/
theorem continuous_divisorValue (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (w : ℂ) : Continuous (divisorValue q w) := by
  rw [hq.continuous_iff]
  have : divisorValue q w ∘ q = tupleValue w := funext fun p => divisorValue_apply hfib w p
  rw [this]
  exact continuous_tupleValue w

omit [TopologicalSpace X] in
/-- The function of the divisor of `w` vanishes exactly on the unordered tuples that contain
`w`. -/
theorem divisorValue_eq_zero_iff (hq : Function.Surjective q)
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {w : ℂ} {x : X} : divisorValue q w x = 0 ↔ ∃ p, q p = x ∧ ∃ k, p k = w := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := hq x
    rw [divisorValue_apply hfib, tupleValue_eq_zero_iff] at h
    exact ⟨p, rfl, h⟩
  · rintro ⟨p, rfl, hk⟩
    rw [divisorValue_apply hfib, tupleValue_eq_zero_iff]
    exact hk

/-- A quotient map whose fibres are the orbits of the permutations of the entries is open, for
tuples of points of any space. -/
theorem isOpenMap_of_fibres {T : Type*} [TopologicalSpace T] {q : (Fin d → T) → X}
    (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → T, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ) :
    IsOpenMap q := by
  intro U hU
  rw [← hq.isOpen_preimage]
  have : q ⁻¹' (q '' U) =
      ⋃ σ : Equiv.Perm (Fin d), (fun p : Fin d → T => p ∘ σ) ⁻¹' U := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨p', hp', h⟩
      obtain ⟨σ, rfl⟩ := (hfib p' p).1 h
      refine ⟨σ⁻¹, ?_⟩
      have : (p' ∘ ⇑σ) ∘ ⇑σ⁻¹ = p' := by
        funext k
        simp
      rwa [this]
    · rintro ⟨σ, h⟩
      exact ⟨p ∘ σ, h, ((hfib p (p ∘ σ)).2 ⟨σ, rfl⟩).symm⟩
  rw [this]
  exact isOpen_iUnion fun σ =>
    hU.preimage (continuous_pi fun k => continuous_apply (σ k))

/-! ### The derivative at a transverse crossing -/

/-- The product of a function that vanishes at a point, where it is differentiable, and a
function that is continuous there is differentiable at the point. -/
theorem hasFDerivAt_mul_of_eq_zero {f h : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z₀ : ℂ}
    (hf : HasFDerivAt f L z₀) (h0 : f z₀ = 0) (hh : ContinuousAt h z₀) :
    HasFDerivAt (fun z => f z * h z) (h z₀ • L) z₀ := by
  refine HasFDerivAt.of_isLittleO ?_
  have h1 : (fun z => (f z - L (z - z₀)) * h z) =o[𝓝 z₀]
      fun z => (z - z₀) * (1 : ℂ) := by
    have ho : (fun z => f z - L (z - z₀)) =o[𝓝 z₀] fun z => z - z₀ := by
      simpa [h0] using hf.isLittleO
    exact ho.mul_isBigO (hh.isBigO_one ℂ)
  have h2 : (fun z => L (z - z₀) * (h z - h z₀)) =o[𝓝 z₀]
      fun z => (z - z₀) * (1 : ℂ) := by
    refine (L.isBigO_sub (𝓝 z₀) z₀).mul_isLittleO ?_
    rw [Asymptotics.isLittleO_one_iff]
    have : Tendsto (fun z => h z - h z₀) (𝓝 z₀) (𝓝 (h z₀ - h z₀)) :=
      hh.tendsto.sub tendsto_const_nhds
    simpa using this
  refine ((h1.add h2).congr_right fun z => mul_one _).congr_left fun z => ?_
  simp only [h0, zero_mul, sub_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The extension of a disk by a constant is continuous on the closed unit disk. -/
theorem continuousOn_diskExtension (u : C(closedBall (0 : ℂ) 1, X)) :
    ContinuousOn (diskExtension u) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall (0 : ℂ) 1).domRestrict (diskExtension u) = u := by
    funext z
    simp only [Set.domRestrict_apply, diskExtension]
    rw [dif_pos z.2]
  rw [h]
  exact u.continuous

/-- At a transverse crossing of the divisor of `w`, the function of the divisor along the disk
is differentiable, and its derivative has the sign of the crossing. -/
theorem exists_hasFDerivAt_divisorValue (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {w : ℂ} {u : C(closedBall (0 : ℂ) 1, X)} {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {ε : ℤ}
    (h : IsTransverseCrossing q w u z₀ ε) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => divisorValue q w (diskExtension u z)) L z₀ ∧
        (ε = 1 ∨ ε = -1) ∧ 0 < ε * L.det := by
  obtain ⟨huniq, r, L, hr0, hrc, hev, hL, hε, hdet⟩ := h
  have hL' : HasFDerivAt (fun z => r z - w) L z₀ := by
    have : (fun z => chartAt ℂ w (r z)) = r := by
      funext z
      rfl
    rw [this] at hL
    exact hL.sub_const w
  obtain ⟨p₀, hp₀⟩ := hq.surjective (diskExtension u z₀)
  obtain ⟨k₀, hk₀, hk₀u⟩ := huniq p₀ hp₀
  set Fr : (Fin d → ℂ) → ℂ := fun p => ∏ k ∈ Finset.univ.erase k₀, (p k - w)
    with hFrdef
  have hFr : Continuous Fr :=
    continuous_finsetProd _ fun k _ => (continuous_apply k).sub continuous_const
  have hfac : ∀ p, tupleValue w p = (p k₀ - w) * Fr p := fun p =>
    (Finset.mul_prod_erase Finset.univ (fun k => p k - w) (Finset.mem_univ k₀)).symm
  set c := Fr p₀ with hcdef
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk =>
    sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hk) (hk₀u k h)
  -- the other entries stay away from `w`
  obtain ⟨η, hη, hηk⟩ : ∃ η > 0, ∀ k, k ≠ k₀ → η < ‖p₀ k - w‖ := by
    let f : Fin d → ℝ := fun k => if k = k₀ then 1 else ‖p₀ k - w‖
    have : Nonempty (Fin d) := ⟨k₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_min f
    have hpos : ∀ k, 0 < f k := fun k => by
      by_cases hk : k = k₀
      · simp [f, hk]
      · simp only [f, if_neg hk]
        exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hk (hk₀u k h))
    refine ⟨f i / 2, half_pos (hpos i), fun k hk => ?_⟩
    have h1 := hi k
    have h2 : f k = ‖p₀ k - w‖ := by simp only [f, if_neg hk]
    rw [h2] at h1
    linarith [hpos i]
  have hcu : ContinuousAt (diskExtension u) z₀ :=
    (continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)) ball_subset_closedBall)
  have hopen := isOpenMap_of_fibres hq hfib
  have hlift : ∀ N ∈ 𝓝 p₀, ∀ᶠ z in 𝓝 z₀, ∃ p' ∈ N, q p' = diskExtension u z := by
    intro N hN
    have hmem : q '' N ∈ 𝓝 (diskExtension u z₀) := by
      rw [← hp₀]
      exact hopen.image_mem_nhds hN
    filter_upwards [hcu hmem] with z hz
    obtain ⟨p', hp', h⟩ := hz
    exact ⟨p', hp', h⟩
  have hN₀ : {p : Fin d → ℂ | ∀ k, k ≠ k₀ → η < ‖p k - w‖} ∈ 𝓝 p₀ := by
    have : {p : Fin d → ℂ | ∀ k, k ≠ k₀ → η < ‖p k - w‖} =
        ⋂ k, {p : Fin d → ℂ | k ≠ k₀ → η < ‖p k - w‖} := by
      ext p
      simp
    rw [this]
    refine (Filter.iInter_mem).2 fun k => ?_
    by_cases hk : k = k₀
    · simp [hk]
    · have ho : IsOpen {p : Fin d → ℂ | η < ‖p k - w‖} :=
        isOpen_lt continuous_const (((continuous_apply k).sub continuous_const).norm)
      exact mem_of_superset (ho.mem_nhds (hηk k hk)) fun p hp _ => hp
  have hrη : ∀ᶠ z in 𝓝 z₀, ‖r z - w‖ < η := by
    have ht : Tendsto (fun z => ‖r z - w‖) (𝓝 z₀) (𝓝 0) := by
      have := (hrc.sub (continuousAt_const (y := w))).norm
      simpa [ContinuousAt, hr0] using this
    exact ht.eventually (Iio_mem_nhds hη)
  have hnear : ∀ e > 0, ∀ᶠ z in 𝓝 z₀,
      ∃ p', q p' = diskExtension u z ∧ r z = p' k₀ ∧ ‖Fr p' - c‖ < e := by
    intro e he
    have hNe : {p : Fin d → ℂ | ‖Fr p - c‖ < e} ∈ 𝓝 p₀ := by
      have ho : IsOpen {p : Fin d → ℂ | ‖Fr p - c‖ < e} :=
        isOpen_lt ((hFr.sub continuous_const).norm) continuous_const
      exact ho.mem_nhds (by simpa [hcdef] using he)
    filter_upwards [hlift _ (Filter.inter_mem hN₀ hNe), hev, hrη] with z hz1 hz2 hrz
    obtain ⟨p', ⟨hp'1, hp'2⟩, hqp'⟩ := hz1
    obtain ⟨p'', hqp'', k, hk⟩ := hz2
    refine ⟨p', hqp', ?_, hp'2⟩
    obtain ⟨σ, rfl⟩ := (hfib p' p'').1 (hqp'.trans hqp''.symm)
    by_contra hne
    have hσk : σ k ≠ k₀ := fun h => hne (by rw [← hk, Function.comp_apply, h])
    have h1 := hp'1 (σ k) hσk
    rw [show p' (σ k) = r z from hk] at h1
    exact lt_irrefl _ (h1.trans hrz)
  set g : ℂ → ℂ := fun z => divisorValue q w (diskExtension u z) with hgdef
  set hfun : ℂ → ℂ := fun z => if r z = w then c else g z / (r z - w) with hhdef
  have hh0 : hfun z₀ = c := by simp [hhdef, hr0]
  have hgeq : ∀ᶠ z in 𝓝 z₀, g z = (r z - w) * hfun z := by
    filter_upwards [hnear 1 one_pos] with z hz
    obtain ⟨p', hqp', hrz, -⟩ := hz
    by_cases hw : r z = w
    · simp only [hhdef, if_pos hw, hgdef, ← hqp', divisorValue_apply hfib, hfac, ← hrz, hw,
        sub_self, zero_mul]
    · have : r z - w ≠ 0 := sub_ne_zero.2 hw
      simp only [hhdef, if_neg hw]
      field_simp
  have hhc : ContinuousAt hfun z₀ := by
    rw [Metric.continuousAt_iff]
    intro e he
    rw [← Metric.eventually_nhds_iff]
    filter_upwards [hnear e he] with z hz
    obtain ⟨p', hqp', hrz, hlt⟩ := hz
    rw [hh0, dist_eq_norm]
    by_cases hw : r z = w
    · simpa [hhdef, hw] using he
    · have hne : p' k₀ - w ≠ 0 := by
        rw [← hrz]
        exact sub_ne_zero.2 hw
      have : hfun z = Fr p' := by
        simp only [hhdef, if_neg hw, hgdef, ← hqp', divisorValue_apply hfib, hfac, ← hrz]
        rw [hrz]
        field_simp
      rw [this]
      exact hlt
  have hder : HasFDerivAt g (c • L) z₀ := by
    have := hasFDerivAt_mul_of_eq_zero hL' (by simp [hr0]) hhc
    rw [hh0] at this
    exact this.congr_of_eventuallyEq hgeq
  refine ⟨c • L, hder, hε, ?_⟩
  rw [clm_det_smul]
  have hcpos : 0 < normSq c := normSq_pos.2 hc
  have : (ε : ℝ) * (normSq c * L.det) = normSq c * (ε * L.det) := by ring
  rw [this]
  exact mul_pos hcpos hdet

/-! ### Multiplicity and winding -/

/-- The multiplicity at `w` of a disk in a symmetric product of the plane is the number of
turns, along the boundary of the disk, of the product of the differences of the points of the
disk and `w`. -/
theorem hasWinding_of_hasMultiplicity (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {w : ℂ} {u : C(closedBall (0 : ℂ) 1, X)} {n : ℤ} (h : HasMultiplicity q w u n) :
    HasWinding (fun z => divisorValue q w (diskExtension u z)) n := by
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  refine hasWinding_sum_of_transverse
    ((continuous_divisorValue hq hfib w).comp_continuousOn (continuousOn_diskExtension u))
    (fun z hz => ?_) fun z₀ hz₀ => ?_
  · change divisorValue q w (diskExtension u z) = 0 ↔ z ∈ Z
    rw [divisorValue_eq_zero_iff hq.surjective hfib]
    exact hZ z hz
  · obtain ⟨h1, hcross⟩ := hcr z₀ hz₀
    exact ⟨h1, exists_hasFDerivAt_divisorValue hq hfib h1 hcross⟩

omit [TopologicalSpace X] in
/-- The function of the divisor of a point off the curves has no zero on the tori. -/
theorem divisorValue_ne_zero_of_mem_torus
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {c : Fin d → Set ℂ} {w : ℂ} (hw : ∀ k, w ∉ c k) {x : X} (hx : x ∈ torus.model q c) :
    divisorValue q w x ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [divisorValue_apply hfib, Ne, tupleValue_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact hw k (hk ▸ hp k)

open Classical in
/-- Along a homotopy of Whitney disks in a symmetric product of the plane, the number of turns
of the function of the divisor of a point off the curves does not change. -/
theorem hasWinding_divisorValue_of_homotopicWith (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Set ℂ} {w : ℂ} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) {x y : X}
    {u v : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u v (IsWhitneyDisk (torus.model q a) (torus.model q b) x y)) {n : ℤ}
    (hn : HasWinding (fun z => divisorValue q w (diskExtension u z)) n) :
    HasWinding (fun z => divisorValue q w (diskExtension v z)) n := by
  obtain ⟨H⟩ := huv
  set Hext : ℝ → ℂ → X := fun s z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then H (projIcc 0 1 zero_le_one s, ⟨z, hz⟩) else x
    with hHext
  have hHs : ∀ (s : ℝ) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1),
      Hext s z = H (projIcc 0 1 zero_le_one s, ⟨z, sphere_subset_closedBall hz⟩) := by
    intro s z hz
    simp only [hHext]
    rw [dif_pos (sphere_subset_closedBall hz)]
  have hcH : ContinuousOn (fun p : ℝ × ℂ => Hext p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1).domRestrict
          (fun p : ℝ × ℂ => Hext p.1 p.2) =
        fun p => H (projIcc 0 1 zero_le_one p.1.1,
          ⟨p.1.2, sphere_subset_closedBall p.2.2⟩) := by
      funext p
      simp only [Set.domRestrict_apply]
      exact hHs p.1.1 p.1.2 p.2.2
    rw [this]
    exact H.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      divisorValue q w (Hext s z) ≠ 0 := by
    intro s _ z hz
    have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
    rw [hHs s z hz']
    have hW := H.prop (projIcc 0 1 zero_le_one s)
    rcases le_total 0 z.re with hre | hre
    · exact divisorValue_ne_zero_of_mem_torus hfib hwa
        (hW.2.2.1 ⟨z, sphere_subset_closedBall hz'⟩ hz hre)
    · exact divisorValue_ne_zero_of_mem_torus hfib hwb
        (hW.2.2.2 ⟨z, sphere_subset_closedBall hz'⟩ hz hre)
  have h0 : HasWinding (fun z => divisorValue q w (Hext 0 z)) n := by
    refine hn.congr fun z hz => ?_
    have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
    rw [hHs 0 z hz', projIcc_left, diskExtension, dif_pos (sphere_subset_closedBall hz')]
    exact congrArg _ (H.apply_zero _).symm
  have h1 := hasWinding_of_homotopy (F := fun s z => divisorValue q w (Hext s z))
    ((continuous_divisorValue hq hfib w).comp_continuousOn hcH) hne h0
  refine h1.congr fun z hz => ?_
  have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
  rw [hHs 1 z hz', projIcc_right, diskExtension, dif_pos (sphere_subset_closedBall hz')]
  exact congrArg _ (H.apply_one _)

/-- **The multiplicity is well defined on classes, in the plane.**  Two Whitney disks in a
symmetric product of the plane that are homotopic through Whitney disks have the same
multiplicity at a point off the curves. -/
theorem hasMultiplicity_unique_of_homotopicWith (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → ℂ, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Set ℂ} {w : ℂ} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) {x y : X}
    {u v : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u v (IsWhitneyDisk (torus.model q a) (torus.model q b) x y))
    {n n' : ℤ} (hn : HasMultiplicity q w u n) (hn' : HasMultiplicity q w v n') : n = n' :=
  (hasWinding_divisorValue_of_homotopicWith hq hfib hwa hwb huv
    (hasWinding_of_hasMultiplicity hq hfib hn)).unique (hasWinding_of_hasMultiplicity hq hfib hn')

end MultiplicityUnique

end HeegaardFloer
