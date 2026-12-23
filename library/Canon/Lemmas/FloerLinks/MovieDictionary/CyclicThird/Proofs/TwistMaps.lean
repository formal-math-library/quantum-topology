/-
Twists of space about triple points, supported as near to them as wished.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.TwistDetour

/-!
# Twists near a triple point

The twist round a triple point can be supported in as short an interval of time and as small a
disc of the plane as wished.  So next to a triple point whose middle crossing with the top or the
bottom branch is positive there are such twists making all triple points positive, and next to
every triple point there are twists leaving only triple points of the former kind.

## Main definitions

* `FloerLinks.CyclicThird.HasTwistMaps`: small twists that leave no triple point of a kind.

## Main results

* `FloerLinks.CyclicThird.hasTwistMaps_positive`, `FloerLinks.CyclicThird.hasTwistMaps_half`:
  the twists.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Knot
open Diagram (PlaneDiagram planeDet SameParam vertProj IsTripleTime spaceTwist sqDist)

namespace FloerLinks.CyclicThird

variable {n : ℕ} {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {e : ℝ} {i j k : Fin n} {s₀ t₀ r₀ : ℝ}

/-- For every size there is a family of maps of space, which at the opposite amplitude undo one
another and rest away from that size about the time `e` and the point `c`, such that the links
moved by the amplitude one avoid `Bad` at all times near `e`. -/
def HasTwistMaps (Bad : ℝ → ℝ → ℝ → Prop)
    (F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (e : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ δ₀ > 0, ∀ δ > 0,
    ∃ D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => D q.1.1 q.1.2 q.2) ∧
        (∀ u p, D 0 u p = p) ∧ (∀ r u p, D (-r) u (D r u p) = p) ∧
        (∀ r u p, δ ≤ |u - e| ∨ δ ≤ dist (vertProj p) c → D r u p = p) ∧
        ∀ u, |u - e| < δ₀ → AvoidsTriplesAt Bad fun i t => D 1 u (F u i t)

/-- Smaller cylinders are in position for a twist too. -/
theorem isTwistable_mono {M : Set (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 2)}
    {r r' : ℝ} {U₁ U₀ : Set ℝ} (h : Diagram.IsTwistable M c r U₁ U₀) (hr' : 0 ≤ r') (hle : r' ≤ r) :
    Diagram.IsTwistable M c r' U₁ U₀ :=
  have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr' hle 2
  ⟨fun p hp hd => h.loc p hp (hd.trans_le hsq),
    fun p hp p' hp' hd => h.top p hp p' hp' (hd.trans_le hsq),
    fun p hp p' hp' hd => h.low p hp p' hp' (hd.trans_le hsq)⟩

/-- **Small twists.**  About a triple time the twists by `θ` rotate the top branch by `θ` at the
triple point and make no others. -/
theorem hasTwistMaps (Bad : ℝ → ℝ → ℝ → Prop) (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2) (θ : ℝ)
    (hgood : ¬ Bad
      (planeDet (Diagram.planeRot θ (deriv (fun t => vertProj (F e i t)) s₀))
        (deriv (fun t => vertProj (F e j t)) t₀))
      (planeDet (Diagram.planeRot θ (deriv (fun t => vertProj (F e i t)) s₀))
        (deriv (fun t => vertProj (F e k t)) r₀))
      (planeDet (deriv (fun t => vertProj (F e j t)) t₀)
        (deriv (fun t => vertProj (F e k t)) r₀))) :
    HasTwistMaps Bad F e (vertProj (F e i s₀)) := by
  have hpos₁ := sub_pos.2 h₁₂
  have hpos₂ := sub_pos.2 h₂₃
  set g : ℝ := min (F e i s₀ 2 - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2) / 4 with hg_def
  have hg : 0 < g := by positivity
  have hg₁ : 4 * g ≤ F e i s₀ 2 - F e j t₀ 2 := by
    linarith [min_le_left (F e i s₀ 2 - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2)]
  have hg₂ : 4 * g ≤ F e j t₀ 2 - F e k r₀ 2 := by
    linarith [min_le_right (F e i s₀ 2 - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2)]
  obtain ⟨δ₀, hδ₀, R₀, hR₀, Z, hZ, hZe, htw₀, hgen⟩ := he.exists_isTwistable F hF hg hg₁ hg₂
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  set c := vertProj (F e i s₀)
  obtain ⟨R, hR, hRle, hRδ⟩ : ∃ R > 0, R ≤ R₀ ∧ R ≤ δ :=
    ⟨min R₀ δ, lt_min hR₀ hδ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η₁, hη₁, hnear⟩ := Metric.continuousAt_iff.1
    (hZ e (by simpa using hδ₀)).continuousAt (δ / 4) (by linarith)
  obtain ⟨η, hη, hηδ, hη1, hη₀⟩ : ∃ η > 0, η ≤ δ ∧ 2 * η < η₁ ∧ 2 * η < δ₀ :=
    ⟨min δ (min η₁ δ₀ / 4), lt_min hδ (by positivity), min_le_left _ _,
      by linarith [min_le_right δ (min η₁ δ₀ / 4), min_le_left η₁ δ₀],
      by linarith [min_le_right δ (min η₁ δ₀ / 4), min_le_right η₁ δ₀]⟩
  -- the amplitude, and a time that follows `u` near `e` and stays near `e`
  let b : ContDiffBump e := ⟨η / 2, η, by linarith, by linarith⟩
  let b' : ContDiffBump e := ⟨η, 2 * η, hη, by linarith⟩
  set ν : ℝ → ℝ := fun u => e + b' u * (u - e) with hνdef
  have hν : ∀ u, |ν u - e| ≤ 2 * η := fun u => by
    rw [hνdef, add_sub_cancel_left]
    rcases lt_or_ge (dist u e) (2 * η) with h | h
    · rw [abs_mul, abs_of_nonneg b'.nonneg]
      rw [Real.dist_eq] at h
      nlinarith [b'.le_one (x := u), b'.nonneg (x := u), abs_nonneg (u - e)]
    · rw [b'.zero_of_le_dist h, zero_mul, abs_zero]
      linarith
  have hνeq : ∀ u, |u - e| ≤ η → ν u = u := fun u hu => by
    simp [hνdef, b'.one_of_mem_closedBall (x := u) (by rwa [Metric.mem_closedBall, Real.dist_eq])]
  set z₁ : ℝ := F e i s₀ 2
  set U₁ : Set ℝ := Ioo (z₁ - g) (z₁ + g)
  set U₀ : Set ℝ := Iio (z₁ - 2 * g)
  let κ₁ : ℝ → ℝ := fun d => smoothTransition (((R / 2) ^ 2 - d) / ((R / 2) ^ 2 - (R / 4) ^ 2))
  let κ₂ : ℝ → ℝ := fun z => smoothTransition ((4 * g ^ 2 - (z - z₁) ^ 2) / (3 * g ^ 2))
  have hden : 0 < (R / 2) ^ 2 - (R / 4) ^ 2 := by nlinarith
  have hκ₁s : ContDiff ℝ ∞ κ₁ :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hκ₂s : ContDiff ℝ ∞ κ₂ := smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  have hκ₁_one : ∀ d, d < (R / 4) ^ 2 → κ₁ d = 1 := fun d hd =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ hden]; linarith)
  have hκ₁_zero : ∀ d, (R / 2) ^ 2 ≤ d → κ₁ d = 0 := fun d hd =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  have h1 : ∀ z ∈ U₁, κ₂ z = 1 := fun z hz =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; nlinarith [hz.1, hz.2])
  have h0 : ∀ z ∈ U₀, κ₂ z = 0 := fun z hz =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mem_Iio.1 hz]) (by positivity))
  have hνd : ∀ u, |ν u - e| < δ₀ := fun u => (hν u).trans_lt hη₀
  have hcen : ContDiff ℝ ∞ fun u => Z (ν u) :=
    contDiff_iff_contDiffAt.2 fun u => (hZ _ (hνd u)).comp u
      (contDiff_const.add (b'.contDiff.mul (contDiff_id.sub contDiff_const))).contDiffAt
  refine ⟨fun r u => spaceTwist κ₁ κ₂ (r * (θ * b u)) (Z (ν u)), ?_, fun u p => ?_,
    fun r u p => ?_, fun r u p hfar => ?_, fun u hu => ?_⟩
  · exact (Diagram.contDiff_spaceTwist hκ₁s hκ₂s).comp
      (((contDiff_fst.comp contDiff_fst).mul (contDiff_const.mul
        (b.contDiff.comp (contDiff_snd.comp contDiff_fst)))).prodMk
        ((hcen.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
  · simp only [zero_mul, Diagram.spaceTwist_zero]
  · simp only [neg_mul, Diagram.spaceTwist_neg_spaceTwist]
  · rcases hfar with h | h
    · simp only [b.zero_of_le_dist (x := u) (by rw [Real.dist_eq]; linarith), mul_zero,
        Diagram.spaceTwist_zero]
    · refine Diagram.eq_of_vertProj_eq_of_height_eq ?_ (Diagram.spaceTwist_apply_two _ _ _ _ _)
      have hd : dist (Z (ν u)) c < δ / 4 := by
        simpa [hZe, c] using hnear (x := ν u) (by rw [Real.dist_eq]; linarith [hν u])
      have hfar' : R / 2 ≤ dist (vertProj p) (Z (ν u)) := by
        linarith [dist_triangle (vertProj p) (Z (ν u)) c]
      rw [Diagram.vertProj_spaceTwist, Diagram.planeTwist_of_mul_eq_zero]
      rw [hκ₁_zero _ (Diagram.sqDist_eq _ _ ▸ pow_le_pow_left₀ (by linarith) hfar' 2), mul_zero]
  simp only [one_mul]
  by_cases hb : b u = 0
  · have hue : u ≠ e := fun h => by
      rw [h, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at hb
      exact one_ne_zero hb
    have hG := hgen u hu hue
    simp only [hb, mul_zero, Diagram.spaceTwist_zero]
    refine ⟨fun l τ => hG.deriv_ne_zero l τ, fun l₁ l₂ l₃ τ₁ τ₂ τ₃ e12 e23 hh12 hh23 _ => ?_⟩
    have hne : ∀ {l l' : Fin n} {τ τ' : ℝ}, F u l' τ' 2 < F u l τ 2 → ¬ SameParam l l' τ τ' :=
      fun hlt hsp => (ne_of_gt hlt) (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
        (PlaneDiagram.link_apply_eq_of_sameParam (F u) hsp))
    rcases hG.no_triple l₁ l₂ l₃ τ₁ τ₂ τ₃ e12 e23 with h | h | h
    exacts [hne hh12 h, hne hh23 h, hne (hh23.trans hh12) h]
  have hbu : |u - e| < η := by
    by_contra h
    exact hb (b.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h))
  rw [hνeq u hbu.le]
  have hM := isTwistable_mono (htw₀ u hu) hR.le hRle
  have hmem : ∀ l τ, F u l τ ∈ range fun q : Fin n × ℝ => F u q.1 q.2 :=
    fun l τ => ⟨(l, τ), rfl⟩
  have himm : ∀ l τ, deriv (fun τ => vertProj (F u l τ)) τ ≠ 0 := fun l τ => by
    by_cases hue : u = e
    · rw [hue]
      exact he.deriv_ne_zero l τ
    · exact (hgen u hu hue).deriv_ne_zero l τ
  refine ⟨fun l τ => Diagram.deriv_vertProj_spaceTwist_ne_zero hκ₁s (r₂ := R / 2) (r₃ := R)
    (by linarith) (by linarith) hκ₁_zero isOpen_Ioo isOpen_Iio h1 h0 _ _
    (((F u).contDiff l).differentiable (by simp) τ) (hM.loc _ (hmem l τ)) (himm l τ),
    fun l₁ l₂ l₃ τ₁ τ₂ τ₃ hq12 hq23 hh12 hh23 hweak => ?_⟩
  simp only [Diagram.spaceTwist_apply_two] at hh12 hh23
  obtain ⟨e12, e23⟩ := Diagram.vertProj_eq_of_vertProj_spaceTwist_eq (r₂ := R / 2) (r₃ := R)
    (by linarith) (by linarith) hκ₁_zero h1 h0 _ hM
    (hmem l₁ τ₁) (hmem l₂ τ₂) (hmem l₃ τ₃) hq12 hq23 (ne_of_gt hh12) (ne_of_gt hh23)
    (ne_of_gt (hh23.trans hh12))
  by_cases hue : u = e
  swap
  · have hne : ∀ {l l' : Fin n} {τ τ' : ℝ}, F u l' τ' 2 < F u l τ 2 → ¬ SameParam l l' τ τ' :=
      fun hlt hsp => (ne_of_gt hlt) (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
        (PlaneDiagram.link_apply_eq_of_sameParam (F u) hsp))
    rcases (hgen u hu hue).no_triple l₁ l₂ l₃ τ₁ τ₂ τ₃ e12 e23 with h | h | h
    exacts [hne hh12 h, hne hh23 h, hne (hh23.trans hh12) h]
  subst hue
  obtain ⟨d₁, d₂, d₃⟩ := planeDet_twisted (κ₁ := κ₁) (κ₂ := κ₂) he h₁₂ h₂₃ (r₁ := R / 4)
    (by positivity) hκ₁_one isOpen_Ioo isOpen_Iio h1 h0 ⟨by linarith, by linarith⟩
    (show F u j t₀ 2 ∈ U₀ from mem_Iio.2 (by linarith))
    (show F u k r₀ 2 ∈ U₀ from mem_Iio.2 (by linarith)) θ e12 e23 hh12 hh23
  simp only [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), mul_one,
    hZe] at hweak
  rw [d₁, d₂, d₃] at hweak
  exact hgood hweak

/-- Twists for the links turned upside down are twists for the links, signs read in the other
order. -/
theorem HasTwistMaps.turn {Bad : ℝ → ℝ → ℝ → Prop} (hsymm : ∀ x y z, Bad x y z → Bad z y x)
    {c : EuclideanSpace ℝ (Fin 2)}
    (h : HasTwistMaps Bad (fun u => turnLink (F u)) e (reflectPlane c)) :
    HasTwistMaps Bad F e c := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨D, hD, hzero, hinv, hfar, hav⟩ := h δ hδ
  refine ⟨fun r u p => turnOver (D r u (turnOver p)),
    turnOver.contDiff.comp (hD.comp (contDiff_fst.prodMk (turnOver.contDiff.comp contDiff_snd))),
    fun u p => by simp [hzero, turnOver_turnOver],
    fun r u p => by simp [hinv, turnOver_turnOver], fun r u p hp => ?_, fun u hu => ?_⟩
  · have hiso : dist (reflectPlane (vertProj p)) (reflectPlane c) = dist (vertProj p) c := by
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, reflectPlane_apply]
      simp [dist_eq_norm, ← sub_eq_neg_add, norm_sub_rev]
    show turnOver (D r u (turnOver p)) = p
    rw [hfar r u _ (hp.imp_right fun hd => by rwa [vertProj_turnOver, hiso]), turnOver_turnOver]
  · obtain ⟨himm, htri⟩ := hav u hu
    simp only [turnLink_apply] at himm htri
    refine ⟨fun l τ h0 => ?_, fun i j k s t r h₁ h₂ z₁ z₂ hw => ?_⟩
    · simp only [vertProj_turnOver, deriv_reflectPlane_comp,
        map_eq_zero_iff _ reflectPlane.injective] at h0
      exact himm l τ h0
    · simp only [vertProj_turnOver, turnOver_apply_two, neg_lt_neg_iff, deriv_reflectPlane_comp,
        planeDet_reflectPlane] at h₁ h₂ z₁ z₂ hw
      refine htri k j i r t s (reflectPlane.injective h₂).symm (reflectPlane.injective h₁).symm
        z₂ z₁ (hsymm _ _ _ ?_)
      convert hw using 1 <;> simp only [planeDet] <;> ring

/-- **The positive twists.**  Where the middle branch crosses the top or the bottom one positively
small twists leave only triple points with three positive crossings. -/
theorem hasTwistMaps_positive (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hmid : ¬ HasNegativeMiddle
      (planeDet (deriv (fun t => vertProj (F e i t)) s₀) (deriv (fun t => vertProj (F e j t)) t₀))
      (planeDet (deriv (fun t => vertProj (F e i t)) s₀) (deriv (fun t => vertProj (F e k t)) r₀))
      (planeDet (deriv (fun t => vertProj (F e j t)) t₀)
        (deriv (fun t => vertProj (F e k t)) r₀))) :
    HasTwistMaps HasNonpositive F e (vertProj (F e i s₀)) := by
  rcases not_and_or.1 hmid with hm | hm
  · have hd := planeDet_deriv_turnLink (F e) j i t₀ s₀
    obtain ⟨θ, h₁, h₂⟩ := exists_planeRot_positive
      ((isTripleTime_turnLink he).deriv_ne_zero k r₀) (hd ▸ not_le.1 hm)
    refine HasTwistMaps.turn (fun x y z h => by simp only [HasNonpositive] at h ⊢; tauto) ?_
    rw [he.eq₁₂, he.eq₂₃, ← vertProj_turnOver, ← turnLink_apply]
    refine hasTwistMaps _ (fun l => ?_)
      (isTripleTime_turnLink he).swap₁₂.swap₂₃.swap₁₂ ?_ ?_ θ ?_
    · simp only [turnLink_apply]
      exact turnOver.contDiff.comp (hF l)
    · simp only [turnLink_apply, turnOver_apply_two]
      linarith
    · simp only [turnLink_apply, turnOver_apply_two]
      linarith
    · simp only [HasNonpositive, not_or, not_le]
      exact ⟨h₁, h₂, hd ▸ not_le.1 hm⟩
  · obtain ⟨θ, h₁, h₂⟩ := exists_planeRot_positive (he.deriv_ne_zero i s₀) (not_le.1 hm)
    refine hasTwistMaps _ hF he h₁₂ h₂₃ θ ?_
    simp only [HasNonpositive, not_or, not_le]
    exact ⟨h₁, h₂, not_le.1 hm⟩

/-- **The half twists.**  Where the top branch crosses the middle one negatively small twists
leave only triple points at which this crossing is positive. -/
theorem hasTwistMaps_half (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hneg : planeDet (deriv (fun t => vertProj (F e i t)) s₀)
      (deriv (fun t => vertProj (F e j t)) t₀) ≤ 0) :
    HasTwistMaps HasNegativeMiddle F e (vertProj (F e i s₀)) := by
  have hne := he.transversal i j s₀ t₀ he.eq₁₂ he.not_sameParam₁₂
  refine hasTwistMaps _ hF he h₁₂ h₂₃ π fun h => ?_
  have h' : planeDet (-deriv (fun t => vertProj (F e i t)) s₀)
      (deriv (fun t => vertProj (F e j t)) t₀) ≤ 0 := by
    rw [← Diagram.planeRot_pi]
    exact h.1
  simp only [planeDet, PiLp.neg_apply, neg_mul] at h' hneg hne
  exact hne (by linarith)

end FloerLinks.CyclicThird

end
