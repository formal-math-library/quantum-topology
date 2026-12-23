/-
The two sides of a thin circle in the four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Degree
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Dilation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Squeeze

/-!
# The two sides of a thin circle

The closed four-manifold of a triangle of surgeries, cut along a level `Y`, is the projective plane
and the product `ℝ × Y` joined along a circle: a circle of latitude of a line in the plane, and the
core of a tube in the level at the time zero.  Both tubes can be as thin as one wants.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.preserves_diffeomorph`: diffeomorphisms of the plane keep
  the orientations.
* `FurtherProofs.InstantonKnot.Circuit.exists_circleSum`: the two sides.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Topology Manifold
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (pairing)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {k : Fin 3}

/-- Every diffeomorphism of the projective plane keeps the orientations. -/
theorem preserves_diffeomorph (o : Manifold.Orientation (𝓡 4) ProjectivePlane)
    (g : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane) : o.Preserves o g := fun p =>
  (o.preservesAt_or_neg o ((g.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
    (by simp)).bijective).resolve_right fun h =>
      HandleCalculus.ProjectivePlane.false_of_preservesAt_neg ⟨g, g.continuous⟩
        (g.contMDiff.mdifferentiableAt (by simp)) h fun _ h => g.injective h

/-- A diagonal map carries the plane less a small solid torus of dimension three to the part of the
closed manifold cut along a level. -/
private theorem monomial_single_mem_iff (k : Fin 3) (A : ℝ) (p : ProjectivePlane) :
    (imbalance (monomial (Equiv.subLeft (k + 2)) (Pi.single k A) p) ≠ 0 ∧
      angle (monomial (Equiv.subLeft (k + 2)) (Pi.single k A) p) ≠ -root k) ↔
    ¬(share 0 p = share 1 p ∧ share 2 p ≤ 1 / (2 * Real.exp A ^ 2 + 1)) := by
  have hD := sum_exp_mul_share_pos (Equiv.subLeft (k + 2)) (Pi.single k A) p
  rw [imbalance_ne_zero_and_angle_ne_iff, share_monomial, share_monomial, share_monomial,
    div_left_inj' hD.ne', div_le_div_iff_of_pos_right hD]
  have h2 (k : Fin 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ Equiv.subLeft (k + 2) k = 2 ∧
    Equiv.subLeft (k + 2) (k + 1) = 1 ∧ Equiv.subLeft (k + 2) (k + 2) = 0 := by decide +revert
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2 k
  have h8 := sum_share p
  rw [Fin.sum_univ_three] at h8
  rw [h5, h6, h7, Pi.single_eq_same, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4, Real.exp_zero,
    one_pow, one_mul, one_mul, le_div_iff₀ (by positivity), eq_comm, not_iff_not]
  refine and_congr_right fun h9 => ?_
  constructor <;> intro h10 <;> linarith

/-- The angle of the solid tori is that along the circles of latitude. -/
private theorem fst_tube_monomial (s : Fin 3 → ℝ) (p : ProjectivePlane) :
    (tube k (monomial (Equiv.subLeft (k + 2)) s p)).1 = direction (pairing p (1, 0)) := by
  have hD := sum_exp_mul_share_pos (Equiv.subLeft (k + 2)) s p
  have h1 (k : Fin 3) : Equiv.subLeft (k + 2) (k + 1) = 1 ∧ Equiv.subLeft (k + 2) (k + 2) = 0 := by
    decide +revert
  rw [tube, pairing_monomial, (h1 k).1, (h1 k).2, mul_div_right_comm, ← Complex.ofReal_div]
  obtain h2 | h2 := eq_or_ne (pairing p (1, 0)) 0
  · rw [h2, mul_zero]
  · conv_lhs => rw [← norm_mul_direction (pairing p (1, 0)), ← mul_assoc, ← Complex.ofReal_mul]
    exact direction_real_mul (mul_pos (div_pos (by positivity) hD) (norm_pos_iff.2 h2)) _

/-- The distance from the core at the time zero. -/
private def far (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞) (k : Fin 3)
    (p : ProjectivePlane) : ℝ :=
  ‖(c.symm (angle p), (tube k p).2)‖

variable {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}

private theorem continuousAt_angle {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    ContinuousAt angle p :=
  ContinuousAt.comp (f := fun p => -imbalance p)
    (contMDiffAt_direction (neg_ne_zero.2 hp)).continuousAt continuous_imbalance.neg.continuousAt

private theorem continuousOn_far (hc' : c.target = {-root k}ᶜ) :
    ContinuousOn (far c k) {p | imbalance p ≠ 0 ∧ angle p ≠ -root k} := by
  intro p hp
  have h2 : ContinuousAt c.symm (angle p) :=
    (c.contMDiffOn_invFun.continuousOn).continuousAt (c.open_target.mem_nhds (hc' ▸ hp.2))
  refine ContinuousAt.continuousWithinAt ((h2.comp (continuousAt_angle hp.1)).norm.max ?_)
  simp only [norm_tube]
  exact (((continuous_share 0).mul (continuous_share 1)).mul
    (continuous_share 2)).sqrt.continuousAt.div continuous_imbalance.norm.continuousAt
      (norm_ne_zero_iff.2 hp.1)

/-- The distance tends to infinity at the end of the part of the plane. -/
private theorem isClosed_far_le (hc : c.source = univ) (hc' : c.target = {-root k}ᶜ) (β : ℝ) :
    IsClosed {p | (imbalance p ≠ 0 ∧ angle p ≠ -root k) ∧ far c k p ≤ β} := by
  let C : Set ProjectivePlane :=
    {p | √(share 0 p * share 1 p * share 2 p) ≤ β * ‖imbalance p‖}
  have h1 : IsClosed C := isClosed_le (((continuous_share 0).mul (continuous_share 1)).mul
    (continuous_share 2)).sqrt (continuous_const.mul continuous_imbalance.norm)
  have h2 (p : ProjectivePlane) (hp : p ∈ C) : imbalance p ≠ 0 := by
    intro h
    have h3 (k : Fin 3) : 0 < share k p :=
      (share_nonneg k p).lt_of_ne' (share_ne_zero_of_imbalance_eq_zero h k)
    have h4 : √(share 0 p * share 1 p * share 2 p) ≤ β * ‖imbalance p‖ := hp
    rw [h, norm_zero, mul_zero] at h4
    exact h4.not_gt (Real.sqrt_pos.2 (mul_pos (mul_pos (h3 0) (h3 1)) (h3 2)))
  have h3 : IsClosed (c '' Icc (-β) β) := (isCompact_Icc.image_of_continuousOn
    (c.contMDiffOn_toFun.continuousOn.mono (hc ▸ subset_univ _))).isClosed
  refine (congrArg IsClosed ?_).mpr (ContinuousOn.preimage_isClosed_of_isClosed
    (fun p hp => (continuousAt_angle (h2 p hp)).continuousWithinAt) h1 h3)
  ext p
  constructor
  · rintro ⟨hp, hpβ⟩
    obtain ⟨h4, h5⟩ := max_le_iff.1 hpβ
    refine ⟨?_, _, abs_le.1 h4, c.right_inv (hc'.ge hp.2)⟩
    rwa [norm_tube, div_le_iff₀ (norm_pos_iff.2 hp.1)] at h5
  · rintro ⟨hp, s, hs, hsp⟩
    have h4 : angle p ≠ -root k := hc'.le (hsp ▸ c.map_source (hc ▸ trivial))
    refine ⟨⟨h2 p hp, h4⟩, max_le ?_ ?_⟩
    · show |c.symm (angle p)| ≤ β
      rw [← hsp]
      exact (congrArg abs (c.left_inv (hc ▸ trivial))).trans_le (abs_le.2 hs)
    · show ‖(tube k p).2‖ ≤ β
      rw [norm_tube, div_le_iff₀ (norm_pos_iff.2 (h2 p hp))]
      exact hp

/-- The times of the other arcs are bounded. -/
private theorem exists_forall_mem_arc (hc' : c.target = {-root k}ᶜ) :
    ∃ m : ℝ, ∀ z ∈ c.target, m < |c.symm z| → z ∈ arc k := by
  have h0 : -root k ∈ arc k := by
    show ((-root k : Circle) * conj (root k : ℂ) : ℂ).re < -1 / 2
    rw [Circle.coe_neg, neg_mul, Complex.mul_conj, Circle.normSq_coe]
    norm_num
  have h1 : IsCompact (arc k)ᶜ := (isOpen_arc k).isClosed_compl.isCompact
  have h2 : ContinuousOn (fun z => |c.symm z|) (arc k)ᶜ :=
    (c.contMDiffOn_invFun.continuousOn.mono fun z (hz : z ∉ arc k) =>
      hc'.ge fun h => hz (h ▸ h0)).abs
  obtain ⟨m, hm⟩ := h1.bddAbove_image h2
  refine ⟨m, fun z _ hz => ?_⟩
  by_contra h3
  exact (hm (mem_image_of_mem _ h3)).not_gt hz

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {τ : Circle × ℂ → Y} {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}
  [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (hτ : IsTube τ) {oC : Manifold.Orientation (𝓡 4) (Circuit hτ)}

/-- The side of the plane. -/
private theorem exists_planeSide (hP : ((-Kirby.ProjectivePlane.orientation).restrictOpens
      planePart).Preserves oC (plane hτ)) (hc : c.source = univ) (hc' : c.target = {-root k}ᶜ)
    {r ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ') (hr : 2 * ρ' ≤ r) (hr' : r < 1 / 16) (β₀ : ℝ) :
    let core (r : ℝ) : Set ProjectivePlane := latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r}
    ∃ β ≥ β₀, 0 < β ∧
      ∃ (β₂ : ℝ) (J : PartialDiffeomorph (𝓡 4) (𝓡 4) ProjectivePlane (Circuit hτ) ∞),
        J.source = (core ρ)ᶜ ∧
        (∀ p ∉ core ρ, (-Kirby.ProjectivePlane.orientation).PreservesAt oC J p) ∧
        (∃ s : (Fin 3 → ℝ) → Fin 3 → ℝ, ∀ p ∉ core ρ, ∃ q : planePart, J p = plane hτ q ∧
          angle q ≠ -root k ∧ far c k q ≤ β₂ ∧ (p ∉ core r → far c k q ≤ β) ∧
            q = monomial (Equiv.subLeft (k + 2)) (s fun j => share j p) p) ∧
        (∃ s, ∀ p ∉ core r, ∃ q : planePart, J p = plane hτ q ∧
          q = monomial (Equiv.subLeft (k + 2)) s p) ∧
        ∀ q : planePart, angle q ≠ -root k → far c k q ≤ β + 1 →
          ∃ p ∉ core ρ', J p = plane hτ q := by
  intro core
  let d (p : ProjectivePlane) : ℝ := (1 / 2 - share 1 p) ^ 2 + share 2 p
  have hd : Continuous d :=
    ((continuous_const.sub (continuous_share 1)).pow 2).add (continuous_share 2)
  have hcore {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1 / 8) (p : ProjectivePlane) :
      p ∉ core r ↔ r ^ 2 < d p := by
    have h1 : p ∈ core r ↔ p ∈ {p | d p ≤ r ^ 2} := Set.ext_iff.1 (latitudeMap_image_eq h0 hr) p
    rw [h1, mem_ofPred_eq, not_le]
  have hρr : ρ < r := by linarith
  have hρc := hcore hρ.le (hρr.trans (hr'.trans (by norm_num)))
  -- the wall
  set A : ℝ := 1 / ρ ^ 2
  set a : ℝ := 1 / (2 * Real.exp A ^ 2 + 1)
  have ha : 0 < a := by positivity
  have hwall (p : ProjectivePlane) (h1 : share 0 p = share 1 p) (h2 : share 2 p ≤ a) :
      d p < ρ ^ 2 := by
    have h3 := sum_share p
    rw [Fin.sum_univ_three] at h3
    have h4 : a * (2 * Real.exp A ^ 2 + 1) = 1 := by
      simp only [a]
      field_simp
    have h5 : A * ρ ^ 2 = 1 := by
      simp only [A]
      field_simp
    have h6 := Real.add_one_le_exp A
    have h7 := share_nonneg 2 p
    have h8 := share_le_one 2 p
    have h9 : 0 < A := by positivity
    have h10 : a * (2 * A) < 1 := by nlinarith
    have h11 : a < ρ ^ 2 / 2 := by
      have h12 : 0 < ρ ^ 2 := by positivity
      nlinarith
    have h12 : 1 / 2 - share 1 p = share 2 p / 2 := by linarith
    show (1 / 2 - share 1 p) ^ 2 + share 2 p < ρ ^ 2
    rw [h12]
    nlinarith
  let D := monomialDiffeomorph (Equiv.subLeft (k + 2)) (Pi.single k A)
  have hD (p : ProjectivePlane) : (imbalance (D p) ≠ 0 ∧ angle (D p) ≠ -root k) ↔
      ¬(share 0 p = share 1 p ∧ share 2 p ≤ a) := monomial_single_mem_iff k A p
  have hbdd (σ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane)
      (hσ : ∀ p, share 0 p = share 1 p → share 2 p ≤ a → σ p = p) {r : ℝ} (hr : ρ ^ 2 ≤ r) :
      ∃ β, ∀ p, r ≤ d p → far c k (D (σ p)) ≤ β := by
    have h1 : IsCompact ((fun p => D (σ p)) '' {p | r ≤ d p}) :=
      (isClosed_le continuous_const hd).isCompact.image (D.continuous.comp σ.continuous)
    obtain ⟨β, hβ⟩ := h1.bddAbove_image ((continuousOn_far (c := c) hc').mono (by
      rintro _ ⟨p, hp, rfl⟩
      refine (hD (σ p)).2 fun h2 => ?_
      have h3 : σ p = p := σ.injective (hσ _ h2.1 h2.2)
      rw [h3] at h2
      exact (hwall p h2.1 h2.2).not_ge (hr.trans hp)))
    exact ⟨β, fun p hp => hβ ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩
  obtain ⟨β₁, hβ₁⟩ := hbdd (Diffeomorph.refl _ _ _) (fun _ _ _ => rfl) (r := r ^ 2)
    (pow_le_pow_left₀ hρ.le hρr.le 2)
  set β : ℝ := max β₀ (max β₁ 1)
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨σ, ⟨s, hs⟩, hσa, hσr, hσV⟩ := exists_squeeze (r := r) ha (hρ.trans hρr) hr'
    ((isClosed_far_le hc hc' (β + 1)).preimage D.continuous).isOpen_compl
    fun p h1 h2 h3 => (hD p).1 h3.1 ⟨h1, h2⟩
  obtain ⟨β₂, hβ₂⟩ := hbdd σ hσa le_rfl
  obtain ⟨j, hj, hj'⟩ := exists_planeMap hτ k
  have : Nonempty ProjectivePlane := ⟨(toPlane (Classical.arbitrary _) : ProjectivePlane)⟩
  have hjs (p : ProjectivePlane) (hp : p ∉ core ρ) : D (σ p) ∈ j.source := by
    rw [hj]
    refine (hD (σ p)).2 fun h2 => ?_
    have h3 : σ p = p := σ.injective (hσa _ h2.1 h2.2)
    rw [h3] at h2
    exact (hwall p h2.1 h2.2).not_gt ((hρc p).1 hp)
  obtain ⟨J, hJs, -, hJ⟩ := exists_partialDiffeomorph_of_injOn (I := 𝓡 4) (J := 𝓡 4) (n := ∞)
    (f := fun p => j (D (σ p))) (U := (core ρ)ᶜ)
    (fun p hp => ((σ.trans D).isLocalDiffeomorph p).comp _ _
      (j.isLocalDiffeomorphAt _ _ _ (hjs p hp)))
    (fun p hp q hq hpq => σ.injective (D.injective (j.injOn (hjs p hp) (hjs q hq) hpq)))
    (by
      rw [show (core ρ)ᶜ = {p | ρ ^ 2 < d p} from Set.ext hρc]
      exact isOpen_lt continuous_const hd)
  have hJp (p : ProjectivePlane) (hp : p ∉ core ρ) :
      J p = plane hτ ⟨D (σ p), (hj.le (hjs p hp)).1⟩ :=
    (congrFun hJ p).trans (hj' ⟨D (σ p), (hj.le (hjs p hp)).1⟩)
  refine ⟨β, le_max_left _ _, one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _)), β₂, J,
    hJs, fun p hp => ?_,
    ⟨fun x j => (Pi.single k A : Fin 3 → ℝ) j + s x (Equiv.subLeft (k + 2) j), fun p hp => ?_⟩,
    ⟨Pi.single k A, fun p hp => ?_⟩, fun q hq hqβ => ?_⟩
  · let q : planePart := ⟨D (σ p), (hj.le (hjs p hp)).1⟩
    have h1 : MDifferentiableAt (𝓡 4) (𝓡 4) j q :=
      (j.isLocalDiffeomorphAt _ _ _ (hjs p hp)).contMDiffAt.mdifferentiableAt (by simp)
    have h2 := ((-Kirby.ProjectivePlane.orientation).restrictOpens_preserves planePart
      q).of_comp_right ((hP q).congr_of_eventuallyEq (g := j ∘ Subtype.val)
        (Eventually.of_forall fun q => (hj' q).symm)) h1
          (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    exact hJ ▸ Orientation.PreservesAt.comp h2 (preserves_diffeomorph _ (σ.trans D) p) h1
      ((σ.trans D).contMDiff.mdifferentiableAt (by simp))
  · refine ⟨_, hJp p hp, (hj.le (hjs p hp)).2, hβ₂ p ((hρc p).1 hp).le, fun hpr => ?_, ?_⟩
    · have h1 := (hcore (hρ.le.trans hρr.le) (by linarith) p).1 hpr
      exact (congrArg (fun p => far c k (D p)) (hσr p h1)).trans_le ((hβ₁ p h1.le).trans hβ1)
    · show monomial _ _ (σ p) = _
      rw [hs, monomial_monomial, Equiv.trans_refl]
  · have h1 := (hcore (hρ.le.trans hρr.le) (by linarith) p).1 hp
    exact ⟨_, hJp p ((hρc p).2 ((pow_lt_pow_left₀ hρr hρ.le two_ne_zero).trans h1)),
      congrArg D (hσr p h1)⟩
  · obtain ⟨p, hp⟩ : ∃ p, D (σ p) = q := ⟨σ.symm (D.symm q), by simp⟩
    have h1 : ρ' ^ 2 < d p := by
      refine lt_of_not_ge fun h1 => hσV p (h1.trans (pow_le_pow_left₀ (by linarith)
        (by linarith) 2)) ?_
      show (imbalance (D (σ p)) ≠ 0 ∧ angle (D (σ p)) ≠ -root k) ∧ far c k (D (σ p)) ≤ β + 1
      rw [hp]
      exact ⟨⟨q.2, hq⟩, hqβ⟩
    exact ⟨p, (hcore (hρ.le.trans hρ'.le) (by linarith) p).2 h1, (hJp p ((hρc p).2
      ((pow_le_pow_left₀ hρ.le hρ'.le 2).trans_lt h1))).trans (congrArg _ (Subtype.ext hp))⟩

variable [IsManifold (𝓡 3) ∞ Y'] {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'}
  (hC : (Surface.circleOrientation.prod (o.restrictOpens hτ.exterior)).Preserves oC (outer hτ))
  (h : IsFilling k τ χ τ') (hχ : ∀ y ∈ hτ.exterior, o.PreservesAt o' χ y)
  (hco : Manifold3.realLine.Preserves Surface.circleOrientation c)
include hC h hχ hco

/-- The coordinates over the line, and the part of the plane which they miss. -/
private theorem exists_line (hc : c.source = univ) (hc' : c.target = {-root k}ᶜ) :
    ∃ Λ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (ℝ × Y') (Circuit hτ) ∞,
      (∀ q ∈ Λ.source, levelMap hτ χ τ' k (Λ q) = (c q.1, q.2)) ∧
      (∀ q ∈ Λ.source, Λ q ∈ range (outer hτ) ∪ height hτ ⁻¹' arc k ∧
        (Manifold3.realLine.prod o').PreservesAt oC Λ q) ∧ ∃ β₀, ∀ β ≥ β₀,
        (∀ q ∉ tubeBox τ' β, q ∈ Λ.source) ∧
        (∀ p : planePart, ∀ q ∉ tubeBox τ' β, Λ q = plane hτ p → β < far c k p) ∧
        ∀ x, height hτ x ≠ -root k → (∃ q ∉ tubeBox τ' β, Λ q = x) ∨
          ∃ p : planePart, plane hτ p = x ∧ far c k p ≤ β := by
  obtain ⟨L, hL, hLs, hLt⟩ := exists_levels hτ h
  obtain ⟨β₀, hβ₀⟩ := exists_forall_mem_arc hc'
  let e : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) (ℝ × Y') (Circle × Y') ∞ :=
    c.prod (Diffeomorph.refl (𝓡 3) Y' ∞).toPartialDiffeomorph
  let Λ := e.trans L.symm
  have hΛ (q : ℝ × Y') : q ∈ Λ.source ↔ (c q.1, q.2) ∈ L.target :=
    ⟨fun hq => hq.2, fun hq => ⟨⟨hc ▸ trivial, trivial⟩, hq⟩⟩
  have hct (s : ℝ) : c s ∈ c.target := c.map_source (hc ▸ trivial)
  have hcs (s : ℝ) : c.symm (c s) = s := c.left_inv (hc ▸ trivial)
  have hlev (q : ℝ × Y') (hq : q ∈ Λ.source) : levelMap hτ χ τ' k (Λ q) = (c q.1, q.2) :=
    (hL _).symm.trans (L.right_inv ((hΛ q).1 hq))
  have h0 (p : planePart) : (tube k (p : ProjectivePlane)).2 = 0 ↔
      (tube 0 (p : ProjectivePlane)).2 = 0 := by
    rw [← norm_eq_zero, norm_tube, ← norm_tube 0, norm_eq_zero]
  have hw (a : Circle) (w : ℂ) : τ' (a, w) ∈ χ.target ↔ w ≠ 0 := by
    rw [h.target_eq]
    refine not_congr ⟨fun ⟨b, hb⟩ => (congrArg Prod.snd (h.right.injective hb)).symm, fun hw => ?_⟩
    exact ⟨a, by rw [hw]⟩
  refine ⟨Λ, hlev, fun q hq => ?_, β₀, fun β hβ => ?_⟩
  · have h1 : Λ q ∈ L.source := L.map_target ((hΛ q).1 hq)
    have h2 : oC.PreservesAt (Surface.circleOrientation.prod o') (levelMap hτ χ τ' k) (Λ q) := by
      obtain ⟨y, hy⟩ | hq := hLs.le h1
      · exact hy ▸ preservesAt_levelMap_outer hτ hC h hχ y
      · exact preservesAt_levelMap hτ hC h hχ hq
    refine ⟨hLs.le h1, h2.of_comp_left ((Orientation.PreservesAt.prodMap (hco q.1)
      (o'.preservesAt_id q.2)
      ((c.isLocalDiffeomorphAt _ _ _ (hc ▸ trivial)).contMDiffAt.mdifferentiableAt (by simp))
        mdifferentiableAt_id).congr_of_eventuallyEq ?_)
      (funext hL ▸ (L.isLocalDiffeomorphAt _ _ _ h1).contMDiffAt.mdifferentiableAt (by simp))
      ((Λ.isLocalDiffeomorphAt _ _ _ hq).contMDiffAt.mdifferentiableAt (by simp))⟩
    filter_upwards [Λ.open_source.mem_nhds hq] with q hq
    exact (hlev q hq).symm
  have h1 (q : ℝ × Y') (hq : q ∉ tubeBox τ' β) : q ∈ Λ.source := by
    obtain ⟨s, y⟩ := q
    rw [hΛ, hLt]
    by_cases hy : y ∈ χ.target
    · exact Or.inl hy
    · rw [h.target_eq, mem_compl_iff, not_not] at hy
      obtain ⟨a, rfl⟩ := hy
      refine Or.inr (hβ₀ _ (hct s) ?_)
      rw [h.right.mem_tubeBox_iff, not_le] at hq
      rw [hcs]
      exact hβ.trans_lt (hq.trans_eq (by simp [Prod.norm_def]))
  refine ⟨h1, fun p q hq hqp => ?_, fun x hx => ?_⟩
  · have h2 := hlev q (h1 q hq)
    rw [hqp, levelMap_plane] at h2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h5 : q = (c.symm (angle p), τ' ((tube k (p : ProjectivePlane)).1, (tube k p).2)) :=
      Prod.ext ((hcs _).symm.trans (congrArg c.symm h3.symm)) h4.symm
    rw [h5, h.right.mem_tubeBox_iff, not_le] at hq
    exact hq
  · by_cases hxL : x ∈ L.source
    · have h2 : ((height hτ x, (L x).2) : Circle × Y') = L x :=
        Prod.ext ((levelMap_fst hτ h x).symm.trans (congrArg Prod.fst (hL x)).symm) rfl
      have h3 : c (c.symm (height hτ x)) = height hτ x := c.right_inv (hc'.ge hx)
      by_cases hq : (c.symm (height hτ x), (L x).2) ∈ tubeBox τ' β
      · obtain ⟨h4, ⟨a, w⟩, h5, h6⟩ := hq
        have h7 : (height hτ x, (a, w)) ∈ (chart k).target := by
          rw [chart_target]
          have h8 := hLt.le (L.map_source hxL)
          rw [← h2, ← h6] at h8
          exact h8.imp_left (hw a w).1
        have h8 := (chart k).map_target h7
        obtain ⟨h9, h10⟩ := Prod.mk.inj ((chart_apply k _).symm.trans ((chart k).right_inv h7))
        rw [chart_source] at h8
        let p : planePart := ⟨(chart k).symm (height hτ x, (a, w)), h8.2.2⟩
        refine Or.inr ⟨p, L.injOn (hLs.ge ?_) hxL ?_, ?_⟩
        · by_cases hw : (tube 0 (p : ProjectivePlane)).2 = 0
          · rw [chart_target] at h7
            exact Or.inr (h9 ▸ h7.resolve_left
              (not_not.2 ((congrArg Prod.snd h10).symm.trans ((h0 p).2 hw))) :)
          · exact Or.inl ⟨(angle p, ⟨_, hτ.tube_mem_exterior_iff.2 hw⟩),
              ((plane_eq_outer_iff hτ).2 ⟨hw, rfl, rfl⟩).symm⟩
        · rw [hL, levelMap_plane, ← h2]
          exact Prod.ext h9 ((congrArg τ' h10).trans h6)
        · exact (congrArg₂ (fun z (q : Circle × ℂ) => ‖(c.symm z, q.2)‖) h9 h10).trans_le
            (max_le h4 h5)
      · refine Or.inl ⟨_, hq, ?_⟩
        show L.symm (c (c.symm (height hτ x)), (L x).2) = x
        rw [h3, h2]
        exact L.left_inv hxL
    · rw [hLs] at hxL
      obtain ⟨hxo, hxa⟩ := not_or.1 hxL
      obtain ⟨p, rfl⟩ := (exists_plane_or_outer hτ x).resolve_right hxo
      have h2 : (tube 0 (p : ProjectivePlane)).2 = 0 := by
        by_contra h2
        exact hxo ⟨(angle p, ⟨_, hτ.tube_mem_exterior_iff.2 h2⟩),
          ((plane_eq_outer_iff hτ).2 ⟨h2, rfl, rfl⟩).symm⟩
      have h3 : |c.symm (angle p)| ≤ β :=
        (not_lt.1 fun h3 => hxa (hβ₀ _ (hc'.ge hx) h3)).trans hβ
      refine Or.inr ⟨p, rfl, max_le h3 ?_⟩
      exact ((congrArg norm ((h0 p).2 h2)).trans norm_zero).trans_le ((abs_nonneg _).trans h3)

/-- The side of the cylinder. -/
private theorem exists_lineSide [T2Space Y'] (hc : c.source = univ)
    (hc' : c.target = {-root k}ᶜ) : ∃ β₀, ∀ β ≥ β₀, 0 < β → ∀ β₂ ε : ℝ, 0 < ε →
      ∃ (b b' : ℝ) (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (ℝ × Y') (Circuit hτ) ∞),
        0 < b ∧ b < b' ∧ b' < ε ∧ Φ.source = (tubeBox τ' b)ᶜ ∧
        (∀ q ∈ Φ.source, Φ q ∈ range (outer hτ) ∪ height hτ ⁻¹' arc k ∧
          (Manifold3.realLine.prod o').PreservesAt oC Φ q) ∧
        (∀ x ∈ Φ.target, height hτ x ≠ -root k) ∧
        (∀ x, height hτ x ≠ -root k → (∃ q ∉ tubeBox τ' b', Φ q = x) ∨
          ∃ p : planePart, plane hτ p = x ∧ far c k p ≤ β + 1) ∧
        (∀ p : planePart, plane hτ p ∈ Φ.target → β < far c k p) ∧
        (∀ p : planePart, ∀ q ∉ tubeBox τ' ε, Φ q = plane hτ p → β₂ < far c k p) ∧
        (∃ l : ℝ × ℝ → ℝ, (∀ x, 0 < l x) ∧ ∀ t a w, (t, τ' (a, w)) ∈ Φ.source →
          levelMap hτ χ τ' k (Φ (t, τ' (a, w))) =
            (c (l (t, ‖w‖) * t), τ' (a, l (t, ‖w‖) * w))) ∧
        ∃ m, ∀ q ∈ Φ.source, (q.2 ∉ range τ' ∨ m ≤ |q.1| ∨ ∃ a w, m ≤ ‖w‖ ∧ q.2 = τ' (a, w)) →
          levelMap hτ χ τ' k (Φ q) = (c q.1, q.2) := by
  obtain ⟨Λ, hΛ, hΛo, β₀, hβ₀⟩ := exists_line hτ hC h hχ hco hc hc'
  refine ⟨β₀, fun β hβ0 hβ β₂ ε hε => ?_⟩
  set l : ℝ := 1 + (|β₂| + (β + 1)) / ε
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hl0 : 0 < l := one_pos.trans_le hl
  have hlε : l * ε = ε + |β₂| + β + 1 := by
    simp only [l]
    field_simp
    ring
  have hl' (x : ℝ) : l * (x / l) = x := mul_div_cancel₀ _ hl0.ne'
  have hb' : (β + 1) / l < ε := by
    rw [div_lt_iff₀ hl0, mul_comm, hlε]
    linarith [abs_nonneg β₂]
  have hb : β / l < (β + 1) / l := div_lt_div_of_pos_right (lt_add_one β) hl0
  obtain ⟨δ, hδ, ⟨f, hf, hδτ⟩, ⟨m, hm⟩, hδo⟩ := exists_tubeDilation h.right hε.le hl
  have : Nonempty (ℝ × Y') := ⟨(0, τ' 1)⟩
  have hΛs (q : ℝ × Y') (hq : q ∉ tubeBox τ' (β / l)) : δ q ∉ tubeBox τ' β := by
    rwa [← hl' β, hδ _ (hb.le.trans hb'.le)]
  obtain ⟨Φ, hΦs, -, hΦ⟩ := exists_partialDiffeomorph_of_injOn (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (J := 𝓡 4) (n := ∞) (f := fun q => Λ (δ q)) (U := (tubeBox τ' (β / l))ᶜ)
    (fun q hq => (δ.isLocalDiffeomorph q).comp _ _
      (Λ.isLocalDiffeomorphAt _ _ _ ((hβ₀ β hβ0).1 _ (hΛs q hq))))
    (fun p hp q hq hpq => δ.injective (Λ.injOn ((hβ₀ β hβ0).1 _ (hΛs p hp))
      ((hβ₀ β hβ0).1 _ (hΛs q hq)) hpq))
    (h.right.isClosed_tubeBox _).isOpen_compl
  have hΦq (q : ℝ × Y') (hq : q ∉ tubeBox τ' (β / l)) :
      levelMap hτ χ τ' k (Φ q) = (c (δ q).1, (δ q).2) :=
    (congrArg _ (congrFun hΦ q)).trans (hΛ _ ((hβ₀ β hβ0).1 _ (hΛs q hq)))
  have hΦt (x : Circuit hτ) (hx : x ∈ Φ.target) : ∃ q ∉ tubeBox τ' (β / l), Φ q = x :=
    ⟨Φ.symm x, hΦs.le (Φ.map_target hx), Φ.right_inv hx⟩
  refine ⟨β / l, (β + 1) / l, Φ, div_pos hβ hl0, hb, hb', hΦs, fun q hq => ?_, fun x hx => ?_,
    fun x hx => ?_, fun p hp => ?_, fun p q hq hqp => ?_, ⟨f, hf, fun t a w hq => ?_⟩, m,
    fun q hq hqm => ?_⟩
  · have h1 := (hβ₀ β hβ0).1 _ (hΛs q (hΦs.le hq))
    exact hΦ ▸ ⟨(hΛo _ h1).1, Orientation.PreservesAt.comp (hΛo _ h1).2 (hδo _ q)
      ((Λ.isLocalDiffeomorphAt _ _ _ h1).contMDiffAt.mdifferentiableAt (by simp))
      (δ.contMDiff.mdifferentiableAt (by simp))⟩
  · obtain ⟨q, hq, rfl⟩ := hΦt x hx
    rw [← levelMap_fst hτ h, hΦq q hq]
    exact hc'.le (c.map_source (hc ▸ trivial))
  · refine ((hβ₀ (β + 1) (by linarith)).2.2 x hx).imp_left ?_
    rintro ⟨q, hq, rfl⟩
    refine ⟨δ.symm q, ?_, (congrFun hΦ _).trans (congrArg Λ (δ.apply_symm_apply q))⟩
    rwa [← hδ _ hb'.le, hl', δ.apply_symm_apply]
  · obtain ⟨q, hq, hqp⟩ := hΦt _ hp
    exact (hβ₀ β hβ0).2.1 _ (δ q) (hΛs q hq) ((congrFun hΦ q).symm.trans hqp)
  · have h1 : l * ε < far c k p := (hβ₀ (l * ε) (by linarith [abs_nonneg β₂])).2.1 _ (δ q)
      (by rwa [hδ ε le_rfl]) ((congrFun hΦ q).symm.trans hqp)
    linarith [le_abs_self β₂]
  · rw [hΦq _ (hΦs.le hq), hδτ]
  · rw [hΦq q (hΦs.le hq), hm q hqm]

/-- **The two sides of a thin circle.** The part of the closed manifold off one level is a sum along
the middle circle of latitude. -/
theorem exists_circleSum [T2Space Y'] (hP : ((-Kirby.ProjectivePlane.orientation).restrictOpens
      planePart).Preserves oC (plane hτ)) (hc : c.source = univ) (hc' : c.target = {-root k}ᶜ)
    {M : Type*} [TopologicalSpace M] {a : OpenPartialHomeomorph M (Circuit hτ)}
    (ha : a.source = univ) (ha' : a.target = {x | height hτ x ≠ -root k}) {ρ : Fin 3 → ℝ}
    (hρ₀ : 0 < ρ 0) (hρ₁ : ρ 0 < ρ 1) (hρ₂ : 2 * ρ 1 ≤ ρ 2) (hρ : ρ 2 < 1 / 16) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (J : PartialDiffeomorph (𝓡 4) (𝓡 4) ProjectivePlane (Circuit hτ) ∞)
      (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (ℝ × Y') (Circuit hτ) ∞)
      (S : CircleSum Y' ProjectivePlane M (latitudeMap (1 / 2)) Real.pi),
      S.tube = τ' ∧ S.radius = ρ ∧ S.size 2 = ε ∧
      S.inner = J.toOpenPartialHomeomorph.trans a.symm ∧ J.target ⊆ a.target ∧
      S.outer = Φ.toOpenPartialHomeomorph.trans a.symm ∧ Φ.target ⊆ a.target ∧
      IsLevelSum hτ χ k c a S ∧
      (∀ p ∈ J.source, (-Kirby.ProjectivePlane.orientation).PreservesAt oC J p) ∧
      ∀ q ∈ Φ.source, (Manifold3.realLine.prod o').PreservesAt oC Φ q := by
  obtain ⟨β₀, h1⟩ := exists_lineSide hτ hC h hχ hco hc hc'
  obtain ⟨β, hβ0, hβ, β₂, J, hJ, hJo, ⟨s, h2⟩, hJr, h3⟩ :=
    exists_planeSide hτ hP hc hc' hρ₀ hρ₁ hρ₂ hρ β₀
  obtain ⟨b, b', Φ, hb, hb', hbε, hΦ, hΦo, h4, h5, h6, h7, ⟨l, hl, h8⟩, m, h9⟩ :=
    h1 β hβ0 hβ β₂ ε hε
  have hJt (x : Circuit hτ) (hx : x ∈ J.target) :
      ∃ p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ ρ 0}, J p = x :=
    ⟨J.symm x, hJ.le (J.map_target hx), J.right_inv hx⟩
  have hJa : J.target ⊆ a.target := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hJt x hx
    obtain ⟨q, hq, hq', -⟩ := h2 p hp
    rw [ha', hq]
    exact hq'
  have hΦa : Φ.target ⊆ a.target := fun x hx => ha'.ge (h4 x hx)
  have hb1 (q) (hq : q ∉ tubeBox τ' b') : q ∈ Φ.source := hΦ.ge fun ⟨h1, p, h2, h3⟩ =>
    hq ⟨h1.trans hb'.le, p, h2.trans hb'.le, h3⟩
  have hb2 (q) (hq : q ∉ tubeBox τ' ε) : q ∈ Φ.source := hb1 q fun ⟨h1, p, h2, h3⟩ =>
    hq ⟨h1.trans hbε.le, p, h2.trans hbε.le, h3⟩
  have hρr (r : ℝ) (hr : ρ 0 ≤ r) (p) (hp : p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r}) :
      p ∈ J.source := hJ.ge fun ⟨v, hv, hv'⟩ => hp ⟨v, le_trans hv hr, hv'⟩
  have hJa' : J.source ⊆ J ⁻¹' a.target := fun p hp => hJa (J.map_source hp)
  have hΦa' : Φ.source ⊆ Φ ⁻¹' a.target := fun q hq => hΦa (Φ.map_source hq)
  let S : CircleSum Y' ProjectivePlane M (latitudeMap (1 / 2)) Real.pi :=
    { tube := τ'
      isTube := h.right
      outer := Φ.toOpenPartialHomeomorph.trans a.symm
      inner := J.toOpenPartialHomeomorph.trans a.symm
      size := ![b, b', ε]
      strictMono_size := Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 ⟨hb', hbε⟩)
      size_pos := hb
      radius := ρ
      strictMono_radius := Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2
        ⟨hρ₁, show ρ 1 < ρ 2 by linarith⟩)
      radius_pos := hρ₀
      source_outer := (inter_eq_left.2 hΦa').trans hΦ
      source_inner := (inter_eq_left.2 hJa').trans hJ
      exists_eq := fun x => by
        have hx := a.left_inv (ha.ge (mem_univ x))
        have hx' : height hτ (a x) ≠ -root k := ha'.le (a.map_source (ha.ge trivial))
        refine (h5 (a x) hx').imp ?_ ?_
        · rintro ⟨q, hq, hqx⟩
          exact ⟨q, hq, (congrArg a.symm hqx).trans hx⟩
        · rintro ⟨q, hqx, hq⟩
          rw [← hqx] at hx'
          obtain ⟨p, hp, hpq⟩ := h3 q hx' hq
          exact ⟨p, hp, (congrArg a.symm (hpq.trans hqx)).trans hx⟩
      outer_notMem := fun {q} hq hqJ => by
        have h10 : a (a.symm (Φ q)) ∈ J.target := hqJ.2
        rw [a.right_inv (hΦa' (hb2 q hq))] at h10
        obtain ⟨p, hp, hpq⟩ := hJt _ h10
        obtain ⟨q', hq', -, hqβ, -⟩ := h2 p hp
        exact (h7 q' q hq (hpq.symm.trans hq')).not_ge hqβ
      inner_notMem := fun {p} hp hpΦ => by
        have h10 := hρr _ (by linarith) p hp
        have h11 : a (a.symm (J p)) ∈ Φ.target := hpΦ.2
        obtain ⟨q, hq, -, -, hq', -⟩ := h2 p (hJ.le h10)
        rw [a.right_inv (hJa' h10), hq] at h11
        exact (h6 q h11).not_ge (hq' hp)
      exists_tube_eq := fun {v} hv hv' => by
        have hv8 : ‖v.2‖ < 1 / 8 := by linarith
        have hp : latitudeMap (1 / 2) v ∈ J.source := hJ.ge fun hp =>
          (pow_lt_pow_left₀ hv hρ₀.le two_ne_zero).not_ge ((norm_sq_eq_share hv8).trans_le
            ((latitudeMap_image_eq hρ₀.le (by linarith)).le hp))
        obtain ⟨p, hpv, -, -, -, hps⟩ := h2 _ (hJ.le hp)
        have h10 : height hτ (J (latitudeMap (1 / 2) v)) ≠ -root k := ha'.le (hJa' hp)
        obtain ⟨q, hq, hqv⟩ | ⟨q, hqv, hq⟩ := h5 _ h10
        · have h11 := congrArg (levelMap hτ χ τ' k) (hqv.trans hpv)
          rw [levelMap_plane] at h11
          have h12 : q.2 ∈ range τ' := by
            by_contra h12
            exact h12 ⟨_, congrArg Prod.snd (h11.symm.trans (h9 q (hb1 q hq) (Or.inl h12)))⟩
          obtain ⟨⟨e, w⟩, hew⟩ := h12
          obtain ⟨t, y⟩ := q
          obtain rfl : τ' (e, w) = y := hew
          have h14 := congrArg Prod.fst (h.right.injective
            (congrArg Prod.snd (h11.symm.trans (h8 t e w (hb1 _ hq)))))
          rw [hps, fst_tube_monomial, direction_pairing_latitudeMap (by norm_num) hv8] at h14
          refine ⟨w, ?_⟩
          show (Φ.symm (a (a.symm (J (latitudeMap (1 / 2) v))))).2 = _
          rw [a.right_inv (hJa' hp), ← hqv, mul_div_cancel_right₀ (2 : ℝ) Real.pi_ne_zero, h14]
          exact congrArg Prod.snd (Φ.left_inv (hb1 _ hq))
        · rw [← hqv] at h10
          obtain ⟨p', hp', hpq⟩ := h3 q h10 hq
          have h11 := J.injOn (hρr _ hρ₁.le p' hp') hp (hpq.trans hqv)
          exact absurd ⟨v, hv', h11.symm⟩ hp' }
  have hSi {p} (hp : p ∈ J.source) : a (S.inner p) = J p := a.right_inv (hJa' hp)
  have hSo {q} (hq : q ∈ Φ.source) : a (S.outer q) = Φ q := a.right_inv (hΦa' hq)
  refine ⟨J, Φ, S, rfl, rfl, rfl, rfl, hJa, rfl, hΦa, ⟨⟨s, fun p hp => ?_⟩,
    hJr.imp fun s hs p hp => ?_, fun hq => (hSo hq.1).symm ▸ (hΦo _ hq.1).1,
    ⟨l, hl, fun t z w hq => ?_⟩, m, fun q hq hqm => ?_⟩, fun p hp => hJo p (hJ.le hp),
    fun q hq => (hΦo q hq).2⟩
  · obtain ⟨q, hq, -, -, -, hqs⟩ := h2 p (hJ.le hp.1)
    exact ⟨q, (hSi hp.1).trans hq, hqs⟩
  · obtain ⟨q, hq, hqs⟩ := hs p hp
    exact ⟨q, (hSi (hρr _ (by linarith) p hp)).trans hq, hqs⟩
  · exact (congrArg _ (hSo hq.1)).trans (h8 t z w hq.1)
  · exact (congrArg _ (hSo hq.1)).trans (h9 q hq.1 hqm)

end FurtherProofs.InstantonKnot.Circuit
