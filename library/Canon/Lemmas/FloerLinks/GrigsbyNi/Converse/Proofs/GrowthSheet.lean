/-
Sheets of the exterior of a link that are linear on the tubes.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthCollar
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.PairExterior
import Canon.Lemmas.Knot.TubeScale

/-!
# Sheets linear on the tubes

A map to the circle of the complement of a link is linear on a tube when it is a power of the
angle of the circle times a power of the angle of the disc. Moving a point along a line of the
tube turns such a map at a constant speed, so a sheet of the exterior keeps its Euler bound when
the tubes are made thinner.

## Main definitions

* `FloerLinks.GrigsbyNi.IsLinearSheet`
* `FloerLinks.GrigsbyNi.lineMove`

## Main results

* `FloerLinks.GrigsbyNi.eulerBound_scale`
* `FloerLinks.GrigsbyNi.IsLinearSheet.scale`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {m : ℕ} {L : Link (𝓡 3) SphereThree m}

/-- The map `φ` has a regular sheet of Euler bound `a` in the exterior of the tubes and is, on
the tube `i`, the product of the powers `c i` and `e i` of the two angles. -/
structure IsLinearSheet (T : Tube L) (φ : SphereThree → ℂ) (c e : Fin m → ℤ) (a : ℕ) : Prop where
  /-- The map is smooth on the complement of the link. -/
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ (L.complement : Set SphereThree)
  /-- It has values in the circle there. -/
  norm_eq_one : ∀ x ∈ (L.complement : Set SphereThree), ‖φ x‖ = 1
  /-- It is linear on every tube. -/
  linear : ∀ i θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 →
    φ (T i (θ, w)) = (Circle.exp (c i * θ) : ℂ) * (w / (‖w‖ : ℂ)) ^ e i
  /-- The sheet is regular in the exterior. -/
  regular : ∀ x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ, φ x = 1 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0
  /-- The sheet has the Euler bound `a`. -/
  eulerBound : EulerBound {x | x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ x = 1} a

/-- The point moved for the time `x` along the line of direction `v` of a tube. -/
def lineMove (v : ℝ × ℝ) (x : ℝ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1 * Circle.exp (2 * π * (v.1 * x)), p.2 * (Circle.exp (2 * π * (v.2 * x)) : ℂ))

/-- A move along a line keeps the radius. -/
@[simp] theorem norm_lineMove (v : ℝ × ℝ) (x : ℝ) (p : Circle × ℂ) :
    ‖(lineMove v x p).2‖ = ‖p.2‖ := by
  rw [lineMove, norm_mul, Circle.norm_coe, mul_one]

/-- No move in no time. -/
@[simp] theorem lineMove_zero (v : ℝ × ℝ) (p : Circle × ℂ) : lineMove v 0 p = p := by
  simp [lineMove]

/-- A tube takes points off its core to the complement. -/
theorem circleTube_mem_complement (T : Tube L) (i : Fin m) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    T.circleTube i p ∈ (L.complement : Set SphereThree) :=
  tube_mem_complement T i _ hp

/-- A point of a tube is in the exterior when its radius is at least one. -/
theorem circleTube_mem_exterior_iff (T : Tube L) (i : Fin m) (p : Circle × ℂ) :
    T.circleTube i p ∈ (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 1))ᶜ ↔ 1 ≤ ‖p.2‖ := by
  refine ⟨fun h => not_lt.1 fun h' => h (mem_iUnion.2
    ⟨i, p, ⟨trivial, mem_ball_zero_iff.2 h'⟩, rfl⟩), fun h hx => ?_⟩
  obtain ⟨j, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hx
  rcases eq_or_ne j i with rfl | hji
  · obtain rfl := T.injective_circleTube j he
    exact h.not_gt (mem_ball_zero_iff.1 hq)
  · exact disjoint_left.1 (T.disjoint_range_circleTube hji) ⟨q, rfl⟩ ⟨p, he.symm⟩

/-- The exterior misses the link. -/
theorem exterior_subset_complement (T : Tube L) :
    (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 1))ᶜ ⊆ (L.complement : Set SphereThree) :=
  fun x hx => (L.mem_complement x).2 fun i θ h => hx ((mem_iUnion_circleTube_image_iff T).2
    ⟨i, θ, 0, mem_ball_self one_pos, (T.core i θ).trans h⟩)

/-- The exterior is closed. -/
theorem isClosed_exterior (T : Tube L) :
    IsClosed (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 1))ᶜ :=
  (isOpen_iUnion fun j => (T.isOpenEmbedding_circleTube j).isOpenMap _
    (isOpen_univ.prod isOpen_ball)).isClosed_compl

/-- Thinner tubes leave out the exterior and a layer about every torus. -/
theorem exterior_scale (T : Tube L) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (⋃ j, (T.scale r hr.ne').circleTube j '' (univ ×ˢ ball 0 1))ᶜ =
      (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 1))ᶜ ∪
        ⋃ j, T.circleTube j '' (univ ×ˢ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) := by
  have hsc : ∀ j (p : Circle × ℂ), (T.scale r hr.ne').circleTube j p =
      T.circleTube j (p.1, (r : ℂ) * p.2) := fun _ _ => rfl
  have hn : ∀ w : ℂ, ‖(r : ℂ) * w‖ = r * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hpt : ∀ j (p : Circle × ℂ), T.circleTube j p ∈
      ⋃ k, (T.scale r hr.ne').circleTube k '' (univ ×ˢ ball 0 1) ↔ ‖p.2‖ < r := by
    intro j p
    constructor
    · intro h
      obtain ⟨k, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 h
      rw [hsc] at he
      rcases eq_or_ne k j with rfl | hkj
      · rw [← T.injective_circleTube k he, hn]
        nlinarith [mem_ball_zero_iff.1 hq]
      · exact absurd ⟨p, he.symm⟩ (disjoint_left.1 (T.disjoint_range_circleTube hkj) ⟨_, rfl⟩)
    · refine fun h => mem_iUnion.2 ⟨j, (p.1, (r : ℂ)⁻¹ * p.2), ⟨trivial, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
          inv_mul_lt_iff₀ hr, mul_one]
        exact h
      · rw [hsc]
        show T.circleTube j (p.1, (r : ℂ) * ((r : ℂ)⁻¹ * p.2)) = T.circleTube j p
        rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  ext x
  by_cases hx : x ∈ (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 1))ᶜ
  · refine iff_of_true (fun h => ?_) (Or.inl hx)
    obtain ⟨k, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 h
    refine hx (mem_iUnion.2 ⟨k, (q.1, (r : ℂ) * q.2), ⟨trivial, ?_⟩, (hsc k q).symm.trans he⟩)
    rw [mem_ball_zero_iff, hn]
    nlinarith [mem_ball_zero_iff.1 hq, norm_nonneg q.2]
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
    rw [mem_compl_iff, hpt, not_lt]
    refine ⟨fun h => Or.inr (mem_iUnion.2
      ⟨i, p, ⟨trivial, h, (mem_ball_zero_iff.1 hp).le⟩, rfl⟩), fun h => ?_⟩
    obtain ⟨j, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 (h.resolve_left hx)
    rcases eq_or_ne j i with rfl | hji
    · exact T.injective_circleTube j he ▸ hq.1
    · exact absurd ⟨p, he.symm⟩ (disjoint_left.1 (T.disjoint_range_circleTube hji) ⟨_, rfl⟩)

/-- **A layer that slides to the torus.** If the sheet points of the layer between the radii `r`
and one slide along the tubes into the exterior, the sheet in the exterior of the thinner tubes
has the Euler bound of the sheet in the exterior. -/
theorem eulerBound_scale (T : Tube L) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {ρ : SphereThree → ℂ}
    (hρ : ContinuousOn ρ (L.complement : Set SphereThree))
    {mv : Fin m → ℝ × (Circle × ℂ) → Circle × ℂ}
    (hmv : ∀ i, ContinuousOn (mv i)
      (Icc 0 1 ×ˢ {p | r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1 ∧ ρ (T.circleTube i p) = 1}))
    (hnorm : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Circle × ℂ, r ≤ ‖p.2‖ → ‖p.2‖ ≤ 1 →
      ρ (T.circleTube i p) = 1 →
      ‖(mv i (s, p)).2‖ = (1 - s) * ‖p.2‖ + s ∧ ρ (T.circleTube i (mv i (s, p))) = 1)
    (hfix : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Circle × ℂ, r ≤ ‖p.2‖ → ‖p.2‖ ≤ 1 →
      ρ (T.circleTube i p) = 1 → s = 0 ∨ ‖p.2‖ = 1 → mv i (s, p) = p) {a : ℕ}
    (h : EulerBound {x | x ∈ (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 1))ᶜ ∧ ρ x = 1} a) :
    EulerBound {x | x ∈ (⋃ j, (T.scale r hr.ne').circleTube j '' (univ ×ˢ ball 0 1))ᶜ ∧
      ρ x = 1} a := by
  classical
  set X := (⋃ j, T.circleTube j '' (univ ×ˢ ball 0 1))ᶜ
  set K : Fin m → Set (Circle × ℂ) :=
    fun i => {p | r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1 ∧ ρ (T.circleTube i p) = 1}
  set P : Set SphereThree := ⋃ i, T.circleTube i '' K i
  have hK : ∀ i, IsCompact (K i) := fun i => by
    set R : Set (Circle × ℂ) := univ ×ˢ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
    have hR : IsCompact R :=
      isCompact_univ.prod ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
        continuous_const)) fun w hw => mem_closedBall_zero_iff.2 hw.2)
    have hc : ContinuousOn (fun p => ρ (T.circleTube i p)) R :=
      hρ.comp (T.isOpenEmbedding_circleTube i).continuous.continuousOn fun p hp =>
        circleTube_mem_complement T i (norm_pos_iff.1 (hr.trans_le hp.2.1))
    convert hR.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hR.isClosed
      (isClosed_singleton (x := (1 : ℂ)))) inter_subset_left using 1
    ext p
    exact ⟨fun hp => ⟨⟨trivial, hp.1, hp.2.1⟩, hp.2.2⟩, fun hp => ⟨hp.1.2.1, hp.1.2.2, hp.2⟩⟩
  have hPi : ∀ i, IsClosed (T.circleTube i '' K i) := fun i =>
    ((hK i).image (T.isOpenEmbedding_circleTube i).continuous).isClosed
  have hset : {x | x ∈ (⋃ j, (T.scale r hr.ne').circleTube j '' (univ ×ˢ ball 0 1))ᶜ ∧ ρ x = 1} =
      {x | x ∈ X ∧ ρ x = 1} ∪ P := by
    rw [exterior_scale T hr hr1]
    ext x
    constructor
    · rintro ⟨hx | hx, h1⟩
      · exact Or.inl ⟨hx, h1⟩
      · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨i, p, ⟨hp.1, hp.2, h1⟩, rfl⟩)
    · rintro (⟨hx, h1⟩ | hx)
      · exact ⟨Or.inl hx, h1⟩
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨Or.inr (mem_iUnion.2 ⟨i, p, ⟨trivial, hp.1, hp.2.1⟩, rfl⟩), hp.2.2⟩
  rw [hset]
  -- the slide
  set ι : Fin m × (Circle × ℂ) → SphereThree := fun q => T.circleTube q.1 q.2
  have hι : Injective ι := by
    rintro ⟨i, p⟩ ⟨j, q⟩ (he : T.circleTube i p = T.circleTube j q)
    rcases eq_or_ne i j with rfl | hij
    · rw [T.injective_circleTube i he]
    · exact absurd ⟨q, he.symm⟩ (disjoint_left.1 (T.disjoint_range_circleTube hij) ⟨p, rfl⟩)
  set H : ℝ × SphereThree → SphereThree := fun q =>
    extend ι (fun y => T.circleTube y.1 (mv y.1 (q.1, y.2))) id q.2
  have hH : ∀ i s p, H (s, T.circleTube i p) = T.circleTube i (mv i (s, p)) := fun i s p =>
    hι.extend_apply (fun y : Fin m × (Circle × ℂ) => T.circleTube y.1 (mv y.1 (s, y.2))) id (i, p)
  have hcon : ContinuousOn H (Icc 0 1 ×ˢ P) := by
    rw [show Icc (0 : ℝ) 1 ×ˢ P = ⋃ i, Icc (0 : ℝ) 1 ×ˢ (T.circleTube i '' K i) from prod_iUnion]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => isClosed_Icc.prod (hPi i))
      fun i => ?_
    set e := (T.isOpenEmbedding_circleTube i).toOpenPartialHomeomorph (T.circleTube i)
    have he : ∀ p, e.symm (T.circleTube i p) = p := fun p =>
      (T.isOpenEmbedding_circleTube i).toOpenPartialHomeomorph_left_inv _
    refine (((T.isOpenEmbedding_circleTube i).continuous.comp_continuousOn ((hmv i).comp
      (continuousOn_fst.prodMk ((e.continuousOn_symm.mono ?_).comp continuousOn_snd
        fun q hq => hq.2)) ?_))).congr ?_
    · rintro _ ⟨p, -, rfl⟩
      simp [e]
    · rintro ⟨s, x⟩ ⟨hs, p, hp, rfl⟩
      refine ⟨hs, ?_⟩
      show e.symm (T.circleTube i p) ∈ _
      rw [he]
      exact hp
    · rintro ⟨s, x⟩ ⟨-, p, -, rfl⟩
      rw [hH]
      exact congrArg (fun y => T.circleTube i (mv i (s, y))) (he p).symm
  refine eulerBound_union_collar ?_ (isClosed_iUnion_of_finite hPi) hcon ?_ ?_ ?_ ?_ h
  · exact (hρ.mono (exterior_subset_complement T)).preimage_isClosed_of_isClosed
      (isClosed_exterior T) (isClosed_singleton (x := (1 : ℂ)))
  · intro s hs x hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2⟩ := hnorm i s hs p hp.1 hp.2.1 hp.2.2
    rw [hH]
    exact mem_iUnion.2 ⟨i, _, ⟨by rw [h1]; nlinarith [hs.1, hs.2, hp.1],
      by rw [h1]; nlinarith [hs.1, hs.2, hp.2.1], h2⟩, rfl⟩
  · intro x hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    rw [hH, hfix i 0 ⟨le_rfl, zero_le_one⟩ p hp.1 hp.2.1 hp.2.2 (Or.inl rfl)]
  · intro x hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2⟩ := hnorm i 1 ⟨zero_le_one, le_rfl⟩ p hp.1 hp.2.1 hp.2.2
    rw [hH]
    exact ⟨(circleTube_mem_exterior_iff T i _).2 (by rw [h1]; simp), h2⟩
  · intro s hs x hx hxA
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    rw [hH, hfix i s hs p hp.1 hp.2.1 hp.2.2
      (Or.inr (le_antisymm hp.2.1 ((circleTube_mem_exterior_iff T i p).1 hxA.1)))]

/-- Where a map turns at a nonzero speed along a curve through a point of its sheet, the sheet is
regular. -/
theorem mfderiv_im_ne_zero_of_curve {ρ : SphereThree → ℂ} {γ : ℝ → SphereThree} {f : ℝ → ℝ}
    {t d : ℝ} (hρ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ρ y).im) (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t)
    (hf : ∀ᶠ x in 𝓝 t, ρ (γ x) = (Circle.exp (2 * π * f x) : ℂ)) (hd : HasDerivAt f d t)
    (hd0 : d ≠ 0) (h1 : ρ (γ t) = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ρ y).im) (γ t) ≠ 0 := fun h0 => by
  have hc := mfderiv_comp t hρ hγ
  rw [h0, ContinuousLinearMap.zero_comp] at hc
  have hs : HasDerivAt (fun x => Real.sin (2 * π * f x))
      (Real.cos (2 * π * f t) * (2 * π * d)) t := (hd.const_mul (2 * π)).sin
  have hev : ((fun y => (ρ y).im) ∘ γ) =ᶠ[𝓝 t] fun x => Real.sin (2 * π * f x) := by
    filter_upwards [hf] with x hx
    rw [comp_apply, hx, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hc
  have h2 := DFunLike.congr_fun hc (1 : ℝ)
  change fderiv ℝ (fun x => Real.sin (2 * π * f x)) t 1 = 0 at h2
  rw [hs.hasFDerivAt.fderiv] at h2
  have hcos : Real.cos (2 * π * f t) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, ← hf.self_of_nhds, h1, Complex.one_re]
  simp [hcos, hd0, Real.pi_ne_zero] at h2

/-- A line of a tube is a smooth curve. -/
theorem contMDiff_lineMove (T : Tube L) (i : Fin m) (v : ℝ × ℝ) (p : Circle × ℂ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun x => T.circleTube i (lineMove v x p) := by
  have he : (fun x => T.circleTube i (lineMove v x p)) = fun x =>
      T i (Complex.arg (p.1 : ℂ) + 2 * π * (v.1 * x),
        p.2 * (Circle.exp (2 * π * (v.2 * x)) : ℂ)) := funext fun x => by
    rw [← T.circleTube_exp, Circle.exp_add, Circle.exp_arg]
    rfl
  rw [he]
  have hg : ContDiff ℝ ∞ fun x : ℝ => (Circle.exp (2 * π * (v.2 * x)) : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.mul contDiff_id))).mul contDiff_const).cexp
  exact (T.contMDiff_self i).comp ((contDiff_const.add (contDiff_const.mul
    (contDiff_const.mul contDiff_id))).contMDiff.prodMk_space (contDiff_const.mul hg).contMDiff)

namespace IsLinearSheet

variable {T : Tube L} {φ : SphereThree → ℂ} {c e : Fin m → ℤ} {a : ℕ}

/-- The map on a tube read on the circle. -/
theorem apply_circleTube (h : IsLinearSheet T φ c e a) (i : Fin m) {p : Circle × ℂ}
    (h0 : p.2 ≠ 0) (h2 : ‖p.2‖ < 2) :
    φ (T.circleTube i p) = (p.1 : ℂ) ^ c i * (p.2 / (‖p.2‖ : ℂ)) ^ e i := by
  rw [← Circle.coe_zpow, ← Circle.exp_arg p.1, ← Circle.exp_intCast_mul]
  exact h.linear i _ _ h0 h2

/-- Along a line the map turns at a constant speed. -/
theorem apply_lineMove (h : IsLinearSheet T φ c e a) (i : Fin m) {p : Circle × ℂ} (h0 : p.2 ≠ 0)
    (h2 : ‖p.2‖ < 2) (v : ℝ × ℝ) (x : ℝ) :
    φ (T.circleTube i (lineMove v x p)) = φ (T.circleTube i p) *
      (Circle.exp (2 * π * ((c i * v.1 + e i * v.2) * x)) : ℂ) := by
  rw [h.apply_circleTube i (by simp [lineMove, h0]) (by rwa [norm_lineMove]),
    h.apply_circleTube i h0 h2, norm_lineMove,
    show 2 * π * ((c i * v.1 + e i * v.2) * x) =
      c i * (2 * π * (v.1 * x)) + e i * (2 * π * (v.2 * x)) by ring,
    Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul]
  simp only [lineMove, Circle.coe_mul, Circle.coe_zpow, mul_zpow, mul_div_right_comm]
  ring

/-- A radial move keeps the map. -/
theorem apply_radial (h : IsLinearSheet T φ c e a) (i : Fin m) {p : Circle × ℂ} (h0 : p.2 ≠ 0)
    (h2 : ‖p.2‖ < 2) {u : ℝ} (hu : 0 < u) (hu2 : u * ‖p.2‖ < 2) :
    φ (T.circleTube i (p.1, (u : ℂ) * p.2)) = φ (T.circleTube i p) := by
  have hn : ‖(u : ℂ) * p.2‖ = u * ‖p.2‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
  rw [h.apply_circleTube i (p := (p.1, (u : ℂ) * p.2))
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hu.ne') h0) (by rw [hn]; exact hu2),
    h.apply_circleTube i h0 h2]
  simp only [hn, Complex.ofReal_mul]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hu.ne')]

/-- Since the sheet is regular on every torus, no two powers vanish together. -/
theorem slope_ne_zero (h : IsLinearSheet T φ c e a) (i : Fin m) : c i ≠ 0 ∨ e i ≠ 0 := by
  by_contra! hce
  obtain ⟨hc, he⟩ := hce
  have hev : ∀ᶠ y in 𝓝 (T.circleTube i (1, 1)), (φ y).im = 0 := by
    refine mem_of_superset (((T.isOpenEmbedding_circleTube i).isOpenMap _
      (isOpen_univ.prod ((isOpen_compl_singleton (x := (0 : ℂ))).inter
        (isOpen_lt continuous_norm continuous_const)))).mem_nhds
      ⟨(1, 1), ⟨trivial, one_ne_zero, show ‖(1 : ℂ)‖ < 2 by simp⟩, rfl⟩) ?_
    rintro _ ⟨p, ⟨-, hp0, hp2⟩, rfl⟩
    simp [h.apply_circleTube i hp0 hp2, hc, he]
  refine h.regular _ ((circleTube_mem_exterior_iff T i (1, 1)).2 (by simp)) ?_ ?_
  · simp [h.apply_circleTube i (p := (1, 1)) one_ne_zero (by simp), hc, he]
  · have hev' : (fun y => (φ y).im) =ᶠ[𝓝 (T.circleTube i (1, 1))] fun _ => (0 : ℝ) := hev
    rw [hev'.mfderiv_eq]
    exact mfderiv_const

/-- **Thinner tubes.** A linear sheet is one of thinner tubes, with the same Euler bound. -/
theorem scale (h : IsLinearSheet T φ c e a) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsLinearSheet (T.scale r hr.ne') φ c e a where
  contMDiffOn := h.contMDiffOn
  norm_eq_one := h.norm_eq_one
  linear i θ w hw hw2 := by
    have hn : ‖(r : ℂ) * w‖ = r * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [Tube.scale_apply, h.linear i θ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hw)
      (by rw [hn]; nlinarith [norm_nonneg w]), hn, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  regular x hx h1 := by
    rw [exterior_scale T hr hr1] at hx
    rcases hx with hx | hx
    · exact h.regular x hx h1
    obtain ⟨i, p, ⟨-, hp, hp1⟩, rfl⟩ := mem_iUnion.1 hx
    have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (hr.trans_le hp)
    have hp2 : ‖p.2‖ < 2 := hp1.trans_lt one_lt_two
    set v : ℝ × ℝ := (c i, e i)
    have hz : T.circleTube i (lineMove v 0 p) = T.circleTube i p := by rw [lineMove_zero]
    have hat : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (T.circleTube i p) :=
      (Complex.imCLM.contMDiff.contMDiffAt.comp _ (h.contMDiffOn.contMDiffAt
        ((L.complement).isOpen.mem_nhds (circleTube_mem_complement T i hp0)))).mdifferentiableAt
        (by simp)
    have hd : (c i : ℝ) * c i + (e i : ℝ) * e i ≠ 0 := by
      rcases h.slope_ne_zero i with hn | hn
      · have : (c i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
        nlinarith [mul_self_pos.2 this, mul_self_nonneg (e i : ℝ)]
      · have : (e i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
        nlinarith [mul_self_pos.2 this, mul_self_nonneg (c i : ℝ)]
    rw [← hz]
    exact mfderiv_im_ne_zero_of_curve (f := fun x => ((c i : ℝ) * c i + e i * e i) * x)
      (by rw [hz]; exact hat) ((contMDiff_lineMove T i v p).mdifferentiableAt (by simp))
      (Eventually.of_forall fun x => by rw [h.apply_lineMove i hp0 hp2, h1, one_mul])
      ((hasDerivAt_id (0 : ℝ)).const_mul _) (by simpa using hd) (by rw [hz]; exact h1)
  eulerBound := by
    refine eulerBound_scale T hr hr1 h.contMDiffOn.continuousOn
      (mv := fun _ q => (q.2.1, (((1 - q.1) + q.1 / ‖q.2.2‖ : ℝ) : ℂ) * q.2.2))
      (fun i => ?_) (fun i s hs p hp hp1 h1 => ?_) (fun i s hs p hp hp1 h1 h2 => ?_) h.eulerBound
    · refine continuous_snd.fst.continuousOn.prodMk
        ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuous_snd.snd.continuousOn)
      exact (continuous_const.sub continuous_fst).continuousOn.add
        (continuous_fst.continuousOn.div continuous_snd.snd.norm.continuousOn fun q hq =>
          (hr.trans_le hq.2.1).ne')
    · have hpos : 0 < ‖p.2‖ := hr.trans_le hp
      have h0 : p.2 ≠ 0 := norm_pos_iff.1 hpos
      have hu : 0 < (1 - s) + s / ‖p.2‖ := by
        rcases hs.1.lt_or_eq with hs0 | hs0
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (div_pos hs0 hpos)
        · rw [← hs0]; norm_num
      have hn : ((1 - s) + s / ‖p.2‖) * ‖p.2‖ = (1 - s) * ‖p.2‖ + s := by
        field_simp
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, hn]
      · exact (h.apply_radial i h0 (hp1.trans_lt one_lt_two) hu
          (by rw [hn]; nlinarith [hs.1, hs.2])).trans h1
    · have hu : (1 - s) + s / ‖p.2‖ = 1 := by
        rcases h2 with rfl | h2
        · simp
        · rw [h2]; ring
      simp [hu]

end IsLinearSheet

end FloerLinks.GrigsbyNi

end
