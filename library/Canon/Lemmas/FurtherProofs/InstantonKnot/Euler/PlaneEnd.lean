/-
A metric on the plane with a cylindrical end.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeOnEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Tubes
import Canon.Surface.Torus

/-!
# The plane with a cylindrical end

The plane has a metric which is the cylinder over the circle far out.  The end is given in polar
coordinates, so that it fits the neck about a tube.

## Main definition

* `FurtherProofs.InstantonKnot.planeEnd`: the end of the plane.

## Main results

* `FurtherProofs.InstantonKnot.exists_isIdentification_cylinder`: a metric which is a cylinder on
  an end.
* `FurtherProofs.InstantonKnot.univBall_planeEnd`: the end inside a disc.
* `FurtherProofs.InstantonKnot.exists_metric_planeEnd`: the metric on the plane.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold J ∞ C] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {S : MetricFrame J C n} {j : OpenPartialHomeomorph (ℝ × C) M}

/-- **A metric which is a cylinder on an end.** -/
theorem exists_isIdentification_cylinder (hj : S.cylinder.IsPositive T j) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ p, -δ ≤ p.1 → p ∈ j.source) (hC : IsClosed (j '' {p | -δ ≤ p.1}))
    (hK : ∀ r, 0 ≤ r → IsCompact (j '' {p | r < p.1})ᶜ) :
    ∃ (T₁ : MetricFrame I M (n + 1)) (τ : M → ℝ), S.cylinder.IsIdentification T₁
      (j.restrOpen {p | 0 < p.1} (isOpen_lt continuous_const continuous_fst)) ∧
        ContMDiff I 𝓘(ℝ) ∞ τ ∧ (∀ R, IsCompact {x | τ x ≤ R}) ∧ (∀ p, 0 < p.1 → τ (j p) = p.1) ∧
          ∀ x, 0 < τ x → ∃ p, 0 < p.1 ∧ j p = x := by
  obtain ⟨T₁, F₁, s, hso, -, -, -, hCs, -, hid, -⟩ :=
    QuaternionBundle.exists_extension_of_agreesAlong (F := .trivial T) (F' := .trivial S.cylinder)
      ⟨hj, fun _ _ _ _ _ _ => contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])⟩ hC (by
        rintro _ ⟨p, hp, rfl⟩
        exact j.map_source (hs p hp))
  obtain ⟨τ, hτ, h1, h2⟩ := exists_timeOnEnds (κ := Unit) (ε := fun _ => 1) (j := fun _ => j) hδ
    (fun _ => hj.contMDiffOn_symm) (fun i j h => (h rfl).elim)
    (fun _ p hp => hs p (by simpa using hp)) fun _ => by simpa using hC
  simp only [one_mul] at h1 h2
  have h3 := (hid.restrOpen (isOpen_lt continuous_const continuous_fst :
    IsOpen {p : ℝ × C | 0 < p.1})).of_eqOnSource (i := j.restrOpen {p | 0 < p.1}
      (isOpen_lt continuous_const continuous_fst)) ⟨?_, fun x _ => rfl⟩
  · refine ⟨T₁, τ, h3.toIsIdentification, hτ, fun R => ?_, fun p hp => h1 () p hp.le,
      fun x hx => ?_⟩
    · refine (hK (max R 0) (le_max_right R 0)).of_isClosed_subset
        (isClosed_le hτ.continuous continuous_const) ?_
      rintro x hx ⟨p, hp, rfl⟩
      obtain ⟨hR, h0⟩ := max_lt_iff.1 (show max R 0 < p.1 from hp)
      exact ((h1 () p h0.le).symm.trans_le hx).not_gt hR
    · obtain ⟨-, p, hp, rfl⟩ := h2 x hx.le
      exact ⟨p, hx.trans_eq (h1 () p hp), rfl⟩
  · ext p
    refine ⟨fun hp => ⟨⟨hp.1, ?_⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
    have h4 := (hCs (mem_image_of_mem j (show -δ ≤ p.1 by linarith [show 0 < p.1 from hp.2]))).2
    exact Eq.subst (motive := (· ∈ s)) (j.left_inv hp.1) h4

end General

open OpenPartialHomeomorph (univBall univUnitBall)

/-- The end of the plane. -/
def planeEnd : OpenPartialHomeomorph (ℝ × Circle) ℂ :=
  ((((Homeomorph.mulLeft₀ (4 : ℝ) four_ne_zero).trans
    (Homeomorph.addLeft 1)).transOpenPartialHomeomorph Join.lateTime).prod (.refl Circle)).trans
      (Join.ringPolar.trans univUnitBall.symm)

/-- The distance from the centre in the unit disc. -/
private def endRadius (t : ℝ) : ℝ := Real.exp (2 * Real.pi * -(1 + (1 + 4 * t))⁻¹)

private theorem endRadius_le {c t : ℝ} (hc : 0 < 1 + 4 * c) (ht : 0 < 1 + 4 * t) :
    endRadius c ≤ endRadius t ↔ c ≤ t := by
  rw [endRadius, endRadius, Real.exp_le_exp, mul_le_mul_iff_right₀ Real.two_pi_pos, neg_le_neg_iff,
    inv_le_inv₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

private theorem endRadius_lt_one {t : ℝ} (ht : 0 < 1 + 4 * t) : endRadius t < 1 :=
  Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 (by positivity)))

private theorem norm_endRadius_mul (t : ℝ) (z : Circle) :
    ‖(endRadius t * z : ℂ)‖ = endRadius t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
  exact Real.norm_of_nonneg (Real.exp_pos _).le

theorem mem_source_planeEnd {p : ℝ × Circle} : p ∈ planeEnd.source ↔ 0 < 1 + 4 * p.1 := by
  refine ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, ?_, ?_⟩⟩
  · have h1 := Join.lateTime.map_source (x := 1 + 4 * p.1) h
    exact ⟨⟨h1.1, h1.2.trans one_pos⟩, trivial⟩
  · exact mem_ball_zero_iff.2 ((norm_endRadius_mul p.1 p.2).trans_lt (endRadius_lt_one h))

private theorem univUnitBall_planeEnd {p : ℝ × Circle} (h : 0 < 1 + 4 * p.1) :
    univUnitBall (planeEnd p) = endRadius p.1 * p.2 :=
  univUnitBall.right_inv (mem_source_planeEnd.2 h).2.2

/-- The end of the plane inside a smaller disc. -/
theorem univBall_planeEnd {t : ℝ} (h : 0 < t) (z : Circle) :
    univBall (0 : ℂ) (Real.exp (-Real.pi)) (planeEnd (t, z)) =
      Real.exp (2 * Real.pi * -(1 + (1 - (1 + t)⁻¹))⁻¹) * z := by
  have h1 (w : ℂ) : univBall (0 : ℂ) (Real.exp (-Real.pi)) w =
      (Real.exp (-Real.pi) : ℂ) * univUnitBall w := by
    rw [univBall, dif_pos (Real.exp_pos _)]
    exact (add_zero _).trans (Complex.real_smul ..)
  have h2 : 1 + (1 - (1 + t)⁻¹) = (1 + 2 * t) / (1 + t) := by
    field_simp
    ring
  rw [h1, univUnitBall_planeEnd (by linarith), endRadius, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, h2]
  congr 3
  field_simp
  ring

private theorem mem_target_planeEnd {c : ℝ} (hc : 0 < 1 + 4 * c) {z : ℂ}
    (hz : endRadius c ≤ ‖univUnitBall z‖) : z ∈ planeEnd.target := by
  have h1 : ‖univUnitBall z‖ < 1 := mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ z))
  have h2 : Real.exp (-(2 * Real.pi)) < ‖univUnitBall z‖ := by
    refine (Real.exp_lt_exp.2 ?_).trans_le hz
    have h3 : (1 + (1 + 4 * c))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    nlinarith [Real.two_pi_pos]
  have h0 := (Real.exp_pos _).trans h2
  refine ⟨⟨trivial, h2, h1.trans (Real.one_lt_exp_iff.2 Real.two_pi_pos)⟩, ⟨?_, ?_⟩, trivial⟩
  · refine (lt_div_iff₀ Real.two_pi_pos).2 ((Real.lt_log_iff_exp_lt h0).2 ?_)
    rwa [neg_one_mul]
  · exact div_neg_of_neg_of_pos (Real.log_neg h0 h1) Real.two_pi_pos

private theorem image_planeEnd {c : ℝ} (hc : 0 < 1 + 4 * c) :
    planeEnd '' {p | c ≤ p.1} = {z | endRadius c ≤ ‖univUnitBall z‖} := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp : c ≤ p.1 := hp
    have h0 : 0 < 1 + 4 * p.1 := by linarith
    rw [mem_ofPred_eq, univUnitBall_planeEnd h0, norm_endRadius_mul, endRadius_le hc h0]
    exact hp
  · intro hz
    have h1 := mem_target_planeEnd hc hz
    have h2 := mem_source_planeEnd.1 (planeEnd.map_target h1)
    refine ⟨_, ?_, planeEnd.right_inv h1⟩
    rw [← planeEnd.right_inv h1, mem_ofPred_eq, univUnitBall_planeEnd h2, norm_endRadius_mul,
      endRadius_le hc h2] at hz
    exact hz

private theorem contMDiffOn_planeEnd :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ planeEnd planeEnd.source := fun p hp => by
  have h0 := mem_source_planeEnd.1 hp
  have h1 : ContDiffAt ℝ ∞ endRadius p.1 := (contDiffAt_const.mul ((contDiffAt_const.add
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).inv (by positivity)).neg).exp
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => ((endRadius p.1 : ℝ) : ℂ) * p.2) p :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp p
      ((Complex.ofRealCLM.contMDiff.contMDiffAt.comp p (h1.contMDiffAt.comp p
        contMDiffAt_fst)).prodMk_space
          ((contMDiff_coe_sphere (E := ℂ) (n := 1) p.2).comp p contMDiffAt_snd))
  exact ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
    (Metric.isOpen_ball.mem_nhds hp.2.2)).contMDiffAt.comp p h2 |>.contMDiffWithinAt

private theorem contMDiffOn_planeEnd_symm :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ planeEnd.symm planeEnd.target := fun z hz => by
  have h0 : univUnitBall z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1.2.1)
  have hs : Real.log ‖univUnitBall z‖ / (2 * Real.pi) ≠ 0 := hz.2.1.2.ne
  have hB : ContDiffAt ℝ ∞ (univUnitBall : ℂ → ℂ) z :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => 4⁻¹ * (-1 +
      (-(Real.log ‖univUnitBall z‖ / (2 * Real.pi))⁻¹ - 1))) z :=
    contDiffAt_const.mul (contDiffAt_const.add (((((hB.norm ℝ h0).log
      (norm_ne_zero_iff.2 h0)).div_const _).inv hs).neg.sub contDiffAt_const))
  exact (h1.contMDiffAt.prodMk ((contMDiffAt_direction h0).comp z
    hB.contMDiffAt)).contMDiffWithinAt

/-- **The plane with a cylindrical end.** -/
theorem exists_metric_planeEnd : ∃ (S : MetricFrame (𝓡 1) Circle 1) (T : MetricFrame 𝓘(ℝ, ℂ) ℂ 2)
    (τ : ℂ → ℝ), S.IsOriented Surface.circleOrientation ∧ S.cylinder.IsIdentification T
      (planeEnd.restrOpen {p | 0 < p.1} (isOpen_lt continuous_const continuous_fst)) ∧
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ τ ∧ (∀ R, IsCompact {x | τ x ≤ R}) ∧
          (∀ p, 0 < p.1 → τ (planeEnd p) = p.1) ∧ ∀ x, 0 < τ x → ∃ p, 0 < p.1 ∧ planeEnd p = x := by
  obtain ⟨S, hS⟩ := MetricFrame.exists_isOriented Surface.circleOrientation
    finrank_euclideanSpace_fin one_pos
  obtain ⟨T, hT⟩ : ∃ T : MetricFrame 𝓘(ℝ, ℂ) ℂ 2, S.cylinder.IsPositive T planeEnd := by
    have h1 : planeEnd.source = {t | 0 < 1 + 4 * t} ×ˢ univ := Set.ext fun p =>
      mem_source_planeEnd.trans (and_iff_left trivial).symm
    have h2 : IsPreconnected planeEnd.source := h1 ▸ IsPreconnected.prod
      (Set.ordConnected_iff.2 fun a ha b _ _ t ht => by
        have := ht.1
        have ha : 0 < 1 + 4 * a := ha
        show 0 < 1 + 4 * t
        linarith).isPreconnected isPreconnected_univ
    have hj (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (h : ∀ x ∈ planeEnd.source,
        (Manifold3.realLine.prod Surface.circleOrientation).PreservesAt o planeEnd x) :
        ∃ T : MetricFrame 𝓘(ℝ, ℂ) ℂ 2, S.cylinder.IsPositive T planeEnd := by
      obtain ⟨T, hT⟩ := MetricFrame.exists_isOriented o Complex.finrank_real_complex two_pos
      exact ⟨T, hS.cylinder.isPositive hT contMDiffOn_planeEnd contMDiffOn_planeEnd_symm h⟩
    rcases (Manifold3.realLine.prod Surface.circleOrientation).forall_preservesAt_or_forall_neg
      (Orientation.ofModel (I := 𝓘(ℝ, ℂ)) (Module.finBasis ℝ ℂ).orientation) (n := ∞) (by simp)
        h2 fun x hx => isLocalDiffeomorphAt_of_symm_contMDiffOn planeEnd contMDiffOn_planeEnd
          contMDiffOn_planeEnd_symm hx with h | h
    exacts [hj _ h, hj _ h]
  have h3 := exists_isIdentification_cylinder hT (δ := 8⁻¹) (by norm_num)
    (fun p hp => mem_source_planeEnd.2 (by linarith)) ?_ fun r hr => ?_
  · obtain ⟨T₁, τ, h⟩ := h3
    exact ⟨S, T₁, τ, hS, h⟩
  · rw [image_planeEnd (by norm_num)]
    exact isClosed_le continuous_const (OpenPartialHomeomorph.contDiff_univUnitBall
      (n := 0)).continuous.norm
  · have h4 : 0 < 1 + 4 * r := by linarith
    have h5 : Metric.closedBall (0 : ℂ) (endRadius r) ⊆ univUnitBall.symm.source := fun z hz =>
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (endRadius_lt_one h4))
    refine ((isCompact_closedBall 0 (endRadius r)).image_of_continuousOn
      (univUnitBall.continuousOn_symm.mono h5)).of_isClosed_subset (isClosed_compl_iff.2
        (planeEnd.isOpen_image_of_subset_source (isOpen_lt continuous_const continuous_fst)
          fun p hp => mem_source_planeEnd.2 (by linarith [show r < p.1 from hp]))) fun x hx => ?_
    refine ⟨univUnitBall x, mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx ?_),
      univUnitBall.left_inv trivial⟩
    obtain ⟨p, hp, rfl⟩ := (image_planeEnd h4).ge h.le
    have hp : r ≤ p.1 := hp
    have h6 : 0 < 1 + 4 * p.1 := by linarith
    rw [univUnitBall_planeEnd h6, norm_endRadius_mul] at h
    exact ⟨p, not_le.1 fun h7 => h.not_ge ((endRadius_le h6 h4).2 h7), rfl⟩

end FurtherProofs.InstantonKnot
