/-
The tube and the two discs of a neck, inside closed models.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.Twist.Neck.Barrel
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams

/-!
# The models of a neck

In the unit ball the tube is the cylinder `x₁² + x₂² = 9/25`, `|x₀| ≤ 4/5` of the hyperplane
`x₃ = 0` and the two discs are the halves that face each other of two short barrels with centres
`±4/5`; both end in the circles of `Lasagna.FoldModel.neckLink` and carry the constant field.  A
long barrel and two short ones of half the size agree outside the ball of radius `1/2` and meet it
in these.

## Main definitions and results

* `Lasagna.TubeNeck.tubeSet`, `Lasagna.TubeNeck.discsSet`: the two models.
* `Lasagna.TubeNeck.exists_models`: they are diagrams without balls, and with one outer diagram
  they give the long barrel and the two short ones.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Module Filter Function

noncomputable section

namespace Lasagna.TubeNeck

open FoldModel (neckLink neckCircles fieldLength fieldLength_pos)

/-- The unit vector of the axis. -/
def axis : Space := EuclideanSpace.single 0 1

/-- The sign of a side. -/
def sideSign (b : Bool) : ℝ := if b then 1 else -1

/-- The cylinder of the neck. -/
def tubeSet : Set Space := barrel (4 / 5) ∩ {x | |x 0| ≤ 4 / 5}

/-- The short barrel on the side `b`. -/
def sideBarrel (b : Bool) : Set Space := (fun x => (sideSign b * (4 / 5)) • axis + x) '' barrel 0

/-- The two discs of the neck. -/
def discsSet : Set Space := {x | (∃ b, x ∈ sideBarrel b) ∧ |x 0| ≤ 4 / 5}

/-- The positive bases of the tube. -/
def tubeFrames : Set (TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) :=
  {q | q ∈ barrelFrames (4 / 5) 0 1 ∧ |q.1.proj 0| ≤ 4 / 5}

/-- The positive bases of the two discs. -/
def discsFrames : Set (TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) :=
  {q | (∃ b, q ∈ barrelFrames 0 ((sideSign b * (4 / 5)) • axis) 1) ∧ |q.1.proj 0| ≤ 4 / 5}

/-- The framing of both models. -/
def neckNormal (S : Set Space) : Set (TangentBundle (𝓡 4) Space) :=
  (fun x => (⟨x, fieldLength • EuclideanSpace.single 3 1⟩ : TangentBundle (𝓡 4) Space)) '' S

/-- A diagram without balls is the model tube. -/
def IsTubeModel (W : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink) : Prop :=
  W.surface.carrier = tubeSet ∧ W.surface.frames = tubeFrames ∧
    W.surface.normal = neckNormal tubeSet

/-- A diagram without balls is the model pair of discs. -/
def IsDiscsModel (W : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink) : Prop :=
  W.surface.carrier = discsSet ∧ W.surface.frames = discsFrames ∧
    W.surface.normal = neckNormal discsSet

/-- The ball of the neck in the closed models. -/
def neckBall : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 (1 / 2) (by norm_num)

theorem axis_apply : axis 0 = 1 ∧ axis 1 = 0 ∧ axis 2 = 0 ∧ axis 3 = 0 := by simp [axis]

theorem sideSign_cases (b : Bool) : sideSign b = 1 ∨ sideSign b = -1 := by
  cases b <;> simp [sideSign]

theorem neckBall_apply (p : Space) : neckBall.toFun p = (1 / 2 : ℝ) • p := zero_add _

theorem injective_neckBall : Injective neckBall.toFun := fun p q h => by
  rw [neckBall_apply, neckBall_apply] at h
  exact smul_right_injective Space (by norm_num : (1 / 2 : ℝ) ≠ 0) h

theorem tangentMap_neckBall (x v : Space) :
    tangentMap (𝓡 4) (𝓡 4) neckBall.toFun (⟨x, v⟩ : TangentBundle (𝓡 4) Space) =
      (⟨(1 / 2 : ℝ) • x, (1 / 2 : ℝ) • v⟩ : TangentBundle (𝓡 4) Space) := by
  refine Bundle.TotalSpace.ext (neckBall_apply x) (heq_of_eq ?_)
  show mfderiv (𝓡 4) (𝓡 4) (fun q : Space => (0 : Space) + (1 / 2 : ℝ) • q) x v = _
  rw [mfderiv_eq_fderiv]
  have h : HasFDerivAt (fun q : Space => (0 : Space) + (1 / 2 : ℝ) • q)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).const_add (0 : Space)
  exact congrArg (fun L : Space →L[ℝ] Space => L v) h.fderiv

theorem norm_sq_of_mem_barrel {l : ℝ} {x : Space} (hx : x ∈ barrel l) :
    ‖x‖ ^ 2 = x 0 ^ 2 + profile l (x 0) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, hx.1]
  linarith [hx.2]

theorem abs_le_of_mem_barrel {l : ℝ} (hl : 0 ≤ l) {x : Space} (hx : x ∈ barrel l) :
    |x 0| ≤ l + 1 / 2 :=
  abs_le_of_profile_nonneg hl (hx.2 ▸ by positivity)

/-- The long barrel meets the closed unit ball in the tube. -/
theorem norm_le_one_iff_barrel {x : Space} (hx : x ∈ barrel (4 / 5)) :
    (‖x‖ ≤ 1 ↔ |x 0| ≤ 4 / 5) ∧ (‖x‖ = 1 ↔ |x 0| = 4 / 5) := by
  have hn := norm_sq_of_mem_barrel hx
  rw [← sq_abs (x 0)] at hn
  rcases lt_trichotomy |x 0| (4 / 5) with h | h | h
  · rw [profile_of_abs_le (by norm_num) h.le] at hn
    have : ‖x‖ < 1 := by nlinarith [norm_nonneg x, abs_nonneg (x 0)]
    exact ⟨iff_of_true this.le h.le, iff_of_false this.ne h.ne⟩
  · rw [profile_of_abs_le (by norm_num) h.le, h] at hn
    have : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    exact ⟨iff_of_true this.le h.le, iff_of_true this h⟩
  · have h1 := one_lt_sq_add_profile h (by linarith [abs_le_of_mem_barrel (by norm_num) hx])
    rw [← sq_abs (x 0)] at h1
    have : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
    exact ⟨iff_of_false (not_le.2 this) (not_le.2 h), iff_of_false this.ne' h.ne'⟩

/-- The two kinds of barrels agree past the height `4/5`. -/
theorem profile_eq_side {b : Bool} {t : ℝ} (ht : 4 / 5 ≤ sideSign b * t) :
    profile (4 / 5) t = profile 0 (t - sideSign b * (4 / 5)) := by
  rcases sideSign_cases b with h | h <;> rw [h] at ht ⊢
  · rw [one_mul] at ht ⊢
    exact profile_shift ht
  · rw [neg_one_mul] at ht ⊢
    rw [← profile_neg, profile_shift ht, ← profile_neg 0 (t - _)]
    congr 1
    ring

theorem deriv_profile_eq_zero {l : ℝ} (hl : 0 ≤ l) {t : ℝ} (h : |t| ≤ l) :
    deriv (profile l) t = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [profile_of_abs_le hl h]; exact profile_le l s)

theorem deriv_profile_eq_side {b : Bool} {t : ℝ} (ht : 4 / 5 ≤ sideSign b * t) :
    deriv (profile (4 / 5)) t = deriv (profile 0) (t - sideSign b * (4 / 5)) := by
  rcases ht.lt_or_eq with h | h
  · rw [← deriv_comp_sub_const]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h]
      with s hs using profile_eq_side hs.le
  · have e : t = sideSign b * (4 / 5) := by
      rcases sideSign_cases b with hb | hb <;> rw [hb] at h ⊢ <;> linarith
    rw [e, sub_self, deriv_profile_eq_zero le_rfl (by simp),
      deriv_profile_eq_zero (by norm_num) (by
        rcases sideSign_cases b with hb | hb <;> rw [hb] <;> norm_num)]

/-- Past the height `4/5` the short barrels are the long one, with the same positive bases. -/
theorem side_iff {b : Bool} {x : Space} (ht : 4 / 5 ≤ sideSign b * x 0) :
    (x - (sideSign b * (4 / 5)) • axis ∈ barrel 0 ↔ x ∈ barrel (4 / 5)) ∧
      ∀ u v, IsBarrelBasis 0 (x - (sideSign b * (4 / 5)) • axis) u v ↔
        IsBarrelBasis (4 / 5) x u v := by
  obtain ⟨a0, a1, a2, a3⟩ := axis_apply
  have h0 : (x - (sideSign b * (4 / 5)) • axis) 0 = x 0 - sideSign b * (4 / 5) := by simp [a0]
  have he : outward 0 (x - (sideSign b * (4 / 5)) • axis) = outward (4 / 5) x := by
    rw [outward, h0, ← deriv_profile_eq_side ht]
    simp [outward, a1, a2]
  refine ⟨?_, fun u v => by rw [IsBarrelBasis, he]; rfl⟩
  simp only [barrel, mem_ofPred_eq, h0, ← profile_eq_side ht]
  simp [a1, a2, a3]

theorem mem_sideBarrel_iff {b : Bool} {x : Space} :
    x ∈ sideBarrel b ↔ x - (sideSign b * (4 / 5)) • axis ∈ barrel 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_left]
  · exact fun h => ⟨_, h, add_sub_cancel _ _⟩

/-- A short barrel is on its side. -/
theorem side_pos_of_mem {b : Bool} {x : Space} (hx : x ∈ sideBarrel b) :
    3 / 10 ≤ sideSign b * x 0 ∧ sideSign b * x 0 ≤ 13 / 10 := by
  have h := abs_le.1 (abs_le_of_mem_barrel le_rfl (mem_sideBarrel_iff.1 hx))
  simp [axis_apply.1] at h
  rcases sideSign_cases b with hb | hb <;> rw [hb] at h ⊢ <;> constructor <;> linarith

/-- The short barrels meet the closed unit ball in the two discs. -/
theorem norm_le_one_iff_side {b : Bool} {x : Space} (hx : x ∈ sideBarrel b) :
    (‖x‖ ≤ 1 ↔ |x 0| ≤ 4 / 5) ∧ (‖x‖ = 1 ↔ |x 0| = 4 / 5) := by
  have hside := side_pos_of_mem hx
  have habs : |x 0| = sideSign b * x 0 := by
    rcases sideSign_cases b with hb | hb <;> rw [hb] at hside ⊢
    · rw [one_mul] at hside ⊢; exact abs_of_nonneg (by linarith)
    · rw [neg_one_mul] at hside ⊢; exact abs_of_nonpos (by linarith)
  rcases le_or_gt (4 / 5) (sideSign b * x 0) with h | h
  · exact norm_le_one_iff_barrel ((side_iff h).1.1 (mem_sideBarrel_iff.1 hx))
  · obtain ⟨h3, hxy⟩ := mem_sideBarrel_iff.1 hx
    obtain ⟨-, a1, a2, a3⟩ := axis_apply
    simp [a1, a2, a3] at h3 hxy
    have hn : ‖x‖ ^ 2 = x 0 ^ 2 + profile 0 ((x - (sideSign b * (4 / 5)) • axis) 0) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, h3]
      simp
      linarith
    have h9 := profile_le 0 ((x - (sideSign b * (4 / 5)) • axis) 0)
    rw [← habs] at h
    have : ‖x‖ < 1 := by nlinarith [norm_nonneg x, abs_nonneg (x 0), sq_abs (x 0)]
    exact ⟨iff_of_true this.le h.le, iff_of_false this.ne h.ne⟩

/-- A point of the neck circles. -/
theorem neckPoint (i : Fin 2) (t : ℝ) :
    neckCircles.point i t ∈ barrel (4 / 5) ∧ |neckCircles.point i t 0| = 4 / 5 := by
  have h : |neckCircles.point i t 0| = 4 / 5 := by
    fin_cases i <;> norm_num [AxisCircles.point, neckCircles]
  refine ⟨⟨by simp [AxisCircles.point], ?_⟩, h⟩
  rw [profile_of_abs_le (by norm_num) h.le]
  show (3 / 5 * Real.cos (neckCircles.sense i * t)) ^ 2 +
    (3 / 5 * Real.sin (neckCircles.sense i * t)) ^ 2 = 9 / 25
  linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq (neckCircles.sense i * t)

theorem exists_point_of_height {x : Space} (hx : x ∈ barrel (4 / 5)) (h : |x 0| = 4 / 5) :
    ∃ i t, x = neckCircles.point i t := by
  have hr : x 1 ^ 2 + x 2 ^ 2 = (3 / 5 : ℝ) ^ 2 := by
    rw [hx.2, profile_of_abs_le (by norm_num) h.le]; norm_num
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 4 / 5)).1 h with h0 | h0
  · exact ⟨0, neckCircles.exists_point_eq 0 (by simpa [neckCircles] using h0) hx.1 hr⟩
  · exact ⟨1, neckCircles.exists_point_eq 1 (by simpa [neckCircles] using h0) hx.1 hr⟩

theorem isBarrelBasis_smul {l : ℝ} {x u v : Space} {a : ℝ} (ha : 0 < a) :
    IsBarrelBasis l x (a • u) (a • v) ↔ IsBarrelBasis l x u v := by
  have e : triple (outward l x) (a • u) (a • v) = a ^ 2 * triple (outward l x) u v := by
    simp [triple]; ring
  simp [IsBarrelBasis, inner_smul_right, ha.ne', e, pow_pos ha]

/-- A basis of the long barrel, pulled into the coordinates of the ball. -/
theorem tangentMap_mem_barrelFrames_iff {l : ℝ} {c : Space}
    {q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space} :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) neckBall.toFun) (tangentMap (𝓡 4) (𝓡 4) neckBall.toFun) q ∈
        barrelFrames l ((1 / 2 : ℝ) • c) (1 / 2) ↔ q ∈ barrelFrames l c 1 := by
  obtain ⟨⟨a, u⟩, ⟨a', v⟩⟩ := q
  rw [show Prod.map (tangentMap (𝓡 4) (𝓡 4) neckBall.toFun) (tangentMap (𝓡 4) (𝓡 4) neckBall.toFun)
    ((⟨a, u⟩ : TangentBundle (𝓡 4) Space), (⟨a', v⟩ : TangentBundle (𝓡 4) Space)) =
      ((⟨(1 / 2 : ℝ) • a, (1 / 2 : ℝ) • u⟩ : TangentBundle (𝓡 4) Space),
        (⟨(1 / 2 : ℝ) • a', (1 / 2 : ℝ) • v⟩ : TangentBundle (𝓡 4) Space)) from
    Prod.ext (tangentMap_neckBall a u) (tangentMap_neckBall a' v)]
  simp only [barrelFrames, mem_ofPred_eq, ← smul_add, one_smul,
    (smul_right_injective Space (by norm_num : (1 / 2 : ℝ) ≠ 0)).eq_iff]
  refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => and_congr_right
    fun _ => isBarrelBasis_smul (by norm_num)

/-- A surface that looks like the long barrel outside the open ball crosses it along the neck. -/
theorem crosses_neckBall {S : Surface (𝓡 4) Space}
    (hc : ∀ p : Space, ‖p‖ = 1 → ((1 / 2 : ℝ) • p ∈ S.carrier ↔ p ∈ barrel (4 / 5)))
    (hf : ∀ p u v : Space, p ∈ barrel (4 / 5) → ‖p‖ = 1 → IsBarrelBasis (4 / 5) p u v →
      ((⟨(1 / 2 : ℝ) • p, u⟩ : TangentBundle (𝓡 4) Space),
        (⟨(1 / 2 : ℝ) • p, v⟩ : TangentBundle (𝓡 4) Space)) ∈ S.frames)
    (hn : S.normal = (fun x => (⟨x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
      TangentBundle (𝓡 4) Space)) '' S.carrier) :
    S.Crosses neckBall neckLink := by
  have : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsm : ∀ p, neckBall.sphereMap p = (1 / 2 : ℝ) • (p : Space) := fun p => neckBall_apply _
  have hpt : ∀ i t, (neckCircles.curve i t : Space) = neckCircles.point i t := fun i t =>
    neckCircles.coe_sweep_zero i t
  have hptn : ∀ i t, ‖neckCircles.point i t‖ = 1 := fun i t => by
    rw [← hpt]; exact mem_sphere_zero_iff_norm.1 (neckCircles.curve i t).2
  have htan : ∀ v : TangentBundle (𝓡 3) (sphere (0 : Space) 1),
      tangentMap (𝓡 3) (𝓡 4) neckBall.sphereMap v = tangentMap (𝓡 4) (𝓡 4) neckBall.toFun
        (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) v) := fun v => by
    rw [show neckBall.sphereMap = neckBall.toFun ∘ Subtype.val from rfl]
    exact tangentMap_comp_at v
      (neckBall.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) v.proj)
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      have hp := (hc p (mem_sphere_zero_iff_norm.1 p.2)).1 (hsm p ▸ hx)
      obtain ⟨i, t, e⟩ := exists_point_of_height hp
        ((norm_le_one_iff_barrel hp).2.1 (mem_sphere_zero_iff_norm.1 p.2))
      obtain ⟨q, hq, hqe⟩ :=
        neckCircles.carrier_link.ge (show neckCircles.point i t ∈ _ from ⟨i, t, rfl⟩)
      exact ⟨q, hq, congrArg neckBall.sphereMap (Subtype.ext (hqe.trans e.symm))⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, e⟩ := neckCircles.carrier_link.le (mem_image_of_mem _ hp)
      refine ⟨hsm p ▸ (hc p (mem_sphere_zero_iff_norm.1 p.2)).2 ?_, p, rfl⟩
      rw [e]
      exact (neckPoint i t).1
  · rintro _ ⟨i, t, α, hα, rfl⟩
    refine ⟨(-neckCircles.sense i) • axis, ?_, ?_⟩
    · show 0 < ⟪_, (neckCircles.curve i t : Space)⟫
      rw [hpt]
      fin_cases i <;>
        norm_num [inner_smul_left, axis, EuclideanSpace.inner_single_left, AxisCircles.point,
          neckCircles]
    · have hX := neckPoint i t
      set X := neckCircles.point i t with hXdef
      have hV : neckCircles.velocity i t =
          neckCircles.sense i • (!₂[0, -X 2, X 1, 0] : Space) := by
        ext j
        fin_cases j <;> simp [hXdef, AxisCircles.velocity, AxisCircles.point] <;> ring
      have hbasis : IsBarrelBasis (4 / 5) X ((1 / 2 : ℝ) • (-neckCircles.sense i) • axis)
          ((1 / 2 : ℝ) • α • neckCircles.velocity i t) := by
        rw [isBarrelBasis_smul (by norm_num), hV]
        obtain ⟨a0, a1, a2, a3⟩ := axis_apply
        have hd := deriv_profile_eq_zero (show (0 : ℝ) ≤ 4 / 5 by norm_num) hX.2.le
        have hs : neckCircles.sense i * neckCircles.sense i = 1 := by
          rcases neckCircles.sense_eq' i with h | h <;> simp [h]
        have hr : 0 < X 1 ^ 2 + X 2 ^ 2 := by
          rw [hX.1.2, profile_of_abs_le (by norm_num) hX.2.le]; norm_num
        refine ⟨by simp [a3], by simp, ?_, ?_, ?_⟩
        · simp [outward, hd, PiLp.inner_apply, Fin.sum_univ_four, a1, a2, a3]
        · simp [outward, hd, PiLp.inner_apply, Fin.sum_univ_four]
          ring
        · refine lt_of_lt_of_eq
            (mul_pos (mul_pos (show (0 : ℝ) < 2 * α by linarith) (zero_lt_one' ℝ)) hr) ?_
          rw [← hs]
          simp [triple, outward, hd, a0, a1, a2]
          ring
      have hfr := hf X _ _ hX.1 (hptn i t) hbasis
      rw [htan]
      convert hfr using 1
      refine Prod.ext ?_ ?_
      · show (⟨neckBall.toFun (neckCircles.curve i t : Space), _⟩ : TangentBundle (𝓡 4) Space) = _
        exact (tangentMap_neckBall _ _).trans
          (Bundle.TotalSpace.ext (congrArg ((1 / 2 : ℝ) • ·) (hpt i t)) (heq_of_eq rfl))
      · show tangentMap (𝓡 4) (𝓡 4) neckBall.toFun _ = _
        have e : tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space)
            ⟨neckCircles.curve i t,
              α • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (neckCircles.curve i) t (1 : ℝ)⟩ =
              (⟨X, α • neckCircles.velocity i t⟩ : TangentBundle (𝓡 4) Space) :=
          Bundle.TotalSpace.ext (hpt i t) (heq_of_eq ((map_smul _ α _).trans
            (congrArg (α • ·) (neckCircles.mfderiv_coe_curve i t))))
        rw [e]
        exact tangentMap_neckBall _ _
  · rintro _ ⟨_, ⟨i, t, rfl⟩, rfl⟩
    rw [htan, neckCircles.tangentMap_coe_fieldVector]
    refine mem_of_eq_of_mem (tangentMap_neckBall _ _) ?_
    rw [hn]
    refine ⟨_, (hc _ (hptn i t)).2 (neckPoint i t).1, ?_⟩
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show _ = (1 / 2 : ℝ) • neckCircles.field i • EuclideanSpace.single 3 1
    rw [show neckCircles.field i = fieldLength from rfl]
    exact ((smul_smul (1 / 2 : ℝ) fieldLength (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).trans
      (congrArg (· • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (by ring))).symm

/-- A surface in the open unit ball without boundary is a diagram with empty output. -/
theorem exists_closedDiagram (S : Surface (𝓡 4) Space) (hS : S.carrier ⊆ Metric.ball 0 1)
    (hb : S.boundary = ∅) :
    ∃ D : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink, D.surface = S := by
  refine ⟨{
    ball := fun e => e.elim
    surface := S
    disjoint' := fun e => e.elim
    inter_image' := fun e => e.elim
    crosses' := fun e => e.elim
    image_subset' := fun e => e.elim
    carrier_subset' := hS.trans ball_subset_closedBall
    crosses_standard' := ⟨?_, fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
    boundary_eq' := by simp [hb, OrientedFramedLink.empty, OrientedFramedLink.carrier] }, rfl⟩
  rw [show emptySphereLink.carrier = ∅ by
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier], image_empty]
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨hx, q, rfl⟩
  have := mem_ball_zero_iff.1 (hS hx)
  rw [show ‖Ball.standard.sphereMap q‖ = 1 from mem_sphere_zero_iff_norm.1 q.2] at this
  exact lt_irrefl _ this

/-- The long barrel of half the size. -/
def capsuleSet : Set Space := (fun x => (1 / 2 : ℝ) • x) '' barrel (4 / 5)

/-- A short barrel of half the size. -/
def pairSphereSet (b : Bool) : Set Space :=
  (fun x => (sideSign b * (2 / 5)) • axis + (1 / 2 : ℝ) • x) '' barrel 0

theorem pairSphereSet_eq (b : Bool) :
    pairSphereSet b = (fun x => (1 / 2 : ℝ) • x) '' sideBarrel b := by
  rw [pairSphereSet, sideBarrel, image_image]
  exact image_congr fun x _ => by module

/-- **The models of the neck.** -/
theorem exists_models :
    ∃ (W S : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink)
      (C C' : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink)
      (O : Diagram (fun i : Option Empty => i.elim neckLink fun e : Empty => (e.elim : SphereLink))
        emptySphereLink),
      IsTubeModel W ∧ IsDiscsModel S ∧
      C.surface.carrier = capsuleSet ∧
      C.surface.frames = barrelFrames (4 / 5) 0 (1 / 2) ∧
      C.surface.normal = (fun x => (⟨x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
        TangentBundle (𝓡 4) Space)) '' C.surface.carrier ∧
      C'.surface.carrier = pairSphereSet true ∪ pairSphereSet false ∧
      C'.surface.frames = barrelFrames 0 ((sideSign true * (2 / 5)) • axis) (1 / 2) ∪
        barrelFrames 0 ((sideSign false * (2 / 5)) • axis) (1 / 2) ∧
      C'.surface.normal = (fun x => (⟨x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
        TangentBundle (𝓡 4) Space)) '' C'.surface.carrier ∧
      O.ball none = neckBall ∧
      IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) C.ball) C.surface ∧
      IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) C'.ball) C'.surface := by
  have hκ : fieldLength / 2 ≠ 0 := div_ne_zero fieldLength_pos.ne' two_ne_zero
  obtain ⟨S₁, h1c, h1b, h1n, h1f⟩ := exists_barrelSurface (l := 4 / 5) (by norm_num) 0
    (s := 1 / 2) (by norm_num) hκ
  obtain ⟨Sp, hpc, hpb, hpn, hpf⟩ := exists_barrelSurface (l := 0) le_rfl
    ((sideSign true * (2 / 5)) • axis) (s := 1 / 2) (by norm_num) hκ
  obtain ⟨Sm, hmc, hmb, hmn, hmf⟩ := exists_barrelSurface (l := 0) le_rfl
    ((sideSign false * (2 / 5)) • axis) (s := 1 / 2) (by norm_num) hκ
  simp only [zero_add] at h1c
  change Sp.carrier = pairSphereSet true at hpc
  change Sm.carrier = pairSphereSet false at hmc
  have hhalf : ∀ {p : Space} {A : Set Space},
      (1 / 2 : ℝ) • p ∈ (fun x => (1 / 2 : ℝ) • x) '' A ↔ p ∈ A := fun {p A} =>
    (smul_right_injective Space (by norm_num : (1 / 2 : ℝ) ≠ 0)).mem_set_image
  have hdisj : Disjoint Sp.carrier Sm.carrier := by
    rw [hpc, hmc, pairSphereSet_eq, pairSphereSet_eq]
    refine (disjoint_image_iff (smul_right_injective Space (by norm_num))).2
      (disjoint_left.2 fun x h h' => ?_)
    have e := (side_pos_of_mem h).1
    have e' := (side_pos_of_mem h').1
    simp [sideSign] at e e'
    linarith
  obtain ⟨S₂, h2c, h2b, h2f, h2n⟩ := Sp.exists_union Sm hdisj
  rw [hpc, hmc] at h2c
  rw [hpn, hmn, ← image_union, hpc, hmc, ← h2c] at h2n
  rw [hpb, hmb, union_empty] at h2b
  rw [hpf, hmf] at h2f
  -- inside the unit ball
  have hball : ∀ {x : Space}, ‖x‖ < 2 → (1 / 2 : ℝ) • x ∈ Metric.ball (0 : Space) 1 := fun {x} h => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hside2 : ∀ {b x}, x ∈ sideBarrel b → ‖x‖ < 2 := by
    intro b x hx
    rcases le_or_gt |x 0| (4 / 5) with h | h
    · linarith [(norm_le_one_iff_side hx).1.2 h]
    · have hp := side_pos_of_mem hx
      have h4 : 4 / 5 ≤ sideSign b * x 0 := by
        rcases sideSign_cases b with hb | hb <;> rw [hb] at hp ⊢
        · rw [one_mul] at hp ⊢; rw [abs_of_nonneg (by linarith)] at h; linarith
        · rw [neg_one_mul] at hp ⊢; rw [abs_of_nonpos (by linarith)] at h; linarith
      have hb' := (side_iff h4).1.1 (mem_sideBarrel_iff.1 hx)
      have hn := norm_sq_of_mem_barrel hb'
      have := abs_le_of_mem_barrel (by norm_num) hb'
      nlinarith [profile_le (4 / 5) (x 0), sq_abs (x 0), abs_nonneg (x 0), norm_nonneg x]
  obtain ⟨C, hC⟩ := exists_closedDiagram S₁ (by
    rw [h1c]
    rintro _ ⟨x, hx, rfl⟩
    refine hball ?_
    have hn := norm_sq_of_mem_barrel hx
    have := abs_le_of_mem_barrel (by norm_num) hx
    nlinarith [profile_le (4 / 5) (x 0), sq_abs (x 0), abs_nonneg (x 0), norm_nonneg x]) h1b
  obtain ⟨C', hC'⟩ := exists_closedDiagram S₂ (by
    rw [h2c, pairSphereSet_eq, pairSphereSet_eq]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hball (hside2 hx)) h2b
  -- both cross the ball of the neck
  have hmem₂ : ∀ {x : Space}, (1 / 2 : ℝ) • x ∈ C'.surface.carrier ↔ ∃ b, x ∈ sideBarrel b := by
    intro x
    rw [hC', h2c, pairSphereSet_eq, pairSphereSet_eq, mem_union, hhalf, hhalf, Bool.exists_bool,
      or_comm]
  have hcen : ∀ b, (sideSign b * (2 / 5)) • axis =
      (1 / 2 : ℝ) • ((sideSign b * (4 / 5)) • axis) := fun b => by
    rw [smul_smul]; ring_nf
  have hfr₂ : ∀ {q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space},
      q ∈ C'.surface.frames ↔ ∃ b, q ∈ barrelFrames 0 ((sideSign b * (2 / 5)) • axis) (1 / 2) := by
    intro q
    rw [hC', h2f, mem_union, Bool.exists_bool, or_comm]
  have hout : ∀ {x : Space}, 1 ≤ ‖x‖ →
      ((∃ b, x ∈ sideBarrel b) ↔ x ∈ barrel (4 / 5)) ∧
        ∀ b, x ∈ sideBarrel b → 4 / 5 ≤ sideSign b * x 0 := by
    intro x hx
    have hgt : ∀ b, x ∈ sideBarrel b → 4 / 5 ≤ sideSign b * x 0 := fun b hb => by
      obtain ⟨h1, h2⟩ := norm_le_one_iff_side hb
      have habs : 4 / 5 ≤ |x 0| := by
        by_contra h
        rcases hx.lt_or_eq with h' | h'
        · exact absurd (h1.2 (not_le.1 h).le) (not_le.2 h')
        · exact (not_le.1 h).ne (h2.1 h'.symm)
      have hp := (side_pos_of_mem hb).1
      rcases sideSign_cases b with e | e <;> rw [e] at hp ⊢
      · rw [one_mul] at hp ⊢; rwa [abs_of_nonneg (by linarith)] at habs
      · rw [neg_one_mul] at hp ⊢; rwa [abs_of_nonpos (by linarith)] at habs
    refine ⟨⟨fun ⟨b, hb⟩ => (side_iff (hgt b hb)).1.1 (mem_sideBarrel_iff.1 hb), fun h => ?_⟩, hgt⟩
    obtain ⟨h1, h2⟩ := norm_le_one_iff_barrel h
    have habs : 4 / 5 ≤ |x 0| := by
      by_contra h'
      rcases hx.lt_or_eq with h'' | h''
      · exact absurd (h1.2 (not_le.1 h').le) (not_le.2 h'')
      · exact (not_le.1 h').ne (h2.1 h''.symm)
    rcases le_total 0 (x 0) with h0 | h0
    · exact ⟨true, mem_sideBarrel_iff.2 ((side_iff (b := true)
        (by simpa [sideSign, abs_of_nonneg h0] using habs)).1.2 h)⟩
    · exact ⟨false, mem_sideBarrel_iff.2 ((side_iff (b := false)
        (by simpa [sideSign, abs_of_nonpos h0] using habs)).1.2 h)⟩
  have hf₁ : C.surface.frames = barrelFrames (4 / 5) 0 (1 / 2) := by rw [hC, h1f]
  have houtFr : ∀ q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space,
      q.1.proj ∉ neckBall.toFun '' Metric.ball 0 1 →
      (q ∈ C.surface.frames ↔ q ∈ C'.surface.frames) := by
    intro q hq
    have hge : ∀ x : Space, q.1.proj = (1 / 2 : ℝ) • x → 1 ≤ ‖x‖ := fun x e =>
      not_lt.1 fun h => hq ⟨x, mem_ball_zero_iff.2 h, by rw [neckBall_apply, e]⟩
    rw [hf₁, hfr₂]
    constructor
    · rintro ⟨h12, x, hx, hp, hB⟩
      rw [zero_add] at hp
      obtain ⟨b, hb⟩ := (hout (hge x hp)).1.2 hx
      have ht := (hout (hge x hp)).2 b hb
      refine ⟨b, h12, _, mem_sideBarrel_iff.1 hb, ?_, ((side_iff ht).2 _ _).2 hB⟩
      rw [hp, hcen, ← smul_add, add_sub_cancel]
    · rintro ⟨b, h12, y, hy, hp, hB⟩
      set x := (sideSign b * (4 / 5)) • axis + y
      have hxb : x ∈ sideBarrel b := ⟨y, hy, rfl⟩
      have hp' : q.1.proj = (1 / 2 : ℝ) • x := by rw [hp, hcen, smul_add]
      have ht := (hout (hge x hp')).2 b hxb
      refine ⟨h12, x, (hout (hge x hp')).1.1 ⟨b, hxb⟩, by rw [zero_add]; exact hp',
        ((side_iff ht).2 _ _).1 ?_⟩
      simpa [x] using hB
  have hout' : ∀ z : Space, z ∉ neckBall.toFun '' Metric.ball 0 1 →
      (z ∈ C.surface.carrier ↔ z ∈ C'.surface.carrier) := by
    intro z hz
    obtain ⟨x, rfl⟩ : ∃ x, (1 / 2 : ℝ) • x = z := ⟨(2 : ℝ) • z, by simp [smul_smul]⟩
    have hx : 1 ≤ ‖x‖ := not_lt.1 fun h => hz ⟨x, mem_ball_zero_iff.2 h, neckBall_apply x⟩
    rw [hmem₂, hC, h1c, hhalf, (hout hx).1]
  have hsubset : neckBall.image ⊆ Metric.ball 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [neckBall_apply]
    exact hball (by linarith [mem_closedBall_zero_iff.1 hp])
  have hn₁ : C.surface.normal = (fun x => (⟨x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
      TangentBundle (𝓡 4) Space)) '' C.surface.carrier := by rw [hC]; exact h1n
  have hn₂ : C'.surface.normal = (fun x => (⟨x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
      TangentBundle (𝓡 4) Space)) '' C'.surface.carrier := by rw [hC']; exact h2n
  have hx₁ : C.surface.Crosses neckBall neckLink := by
    refine crosses_neckBall (fun p _ => by rw [hC, h1c, hhalf]) (fun p u v hp _ hB => ?_) hn₁
    rw [hf₁]
    exact ⟨rfl, p, hp, (zero_add _).symm, hB⟩
  have hx₂ : C'.surface.Crosses neckBall neckLink := by
    refine crosses_neckBall (fun p hp => by rw [hmem₂, (hout hp.ge).1]) (fun p u v hp hn hB => ?_) hn₂
    refine (houtFr _ ?_).1 (hf₁.symm ▸ ⟨rfl, p, hp, (zero_add _).symm, hB⟩)
    rintro ⟨y, hy, e⟩
    rw [neckBall_apply] at e
    rw [smul_right_injective Space (by norm_num : (1 / 2 : ℝ) ≠ 0) e, mem_ball_zero_iff, hn] at hy
    exact lt_irrefl _ hy
  obtain ⟨W, O, hW, hOb, -, hOc, hOf, hOn, hWc, hWf, hWn⟩ :=
    C.exists_insertion_of_crosses_outer neckBall neckLink hsubset (fun e => e.elim) hx₁
  obtain ⟨S, O', hS, hOb', -, hOc', hOf', hOn', hSc, hSf, hSn⟩ :=
    C'.exists_insertion_of_crosses_outer neckBall neckLink hsubset (fun e => e.elim) hx₂
  have ec : O'.surface.carrier = O.surface.carrier := by
    rw [hOc, hOc']
    ext z
    exact ⟨fun h => ⟨(hout' z h.2).2 h.1, h.2⟩, fun h => ⟨(hout' z h.2).1 h.1, h.2⟩⟩
  have ef : O'.surface.frames = O.surface.frames := by
    rw [hOf, hOf']
    ext q
    exact ⟨fun h => ⟨(houtFr q h.2).2 h.1, h.2⟩, fun h => ⟨(houtFr q h.2).1 h.1, h.2⟩⟩
  have en : O'.surface.normal = O.surface.normal := by
    rw [hOn, hOn', hn₁, hn₂]
    ext v
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hv⟩
      exact ⟨⟨z, (hout' z hv).2 hz, rfl⟩, hv⟩
    · rintro ⟨⟨z, hz, rfl⟩, hv⟩
      exact ⟨⟨z, (hout' z hv).1 hz, rfl⟩, hv⟩
  have eb : O'.ball = O.ball := funext fun i => match i with
    | none => hOb'.trans hOb.symm
    | some e => e.elim
  have hS' : IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) C'.ball)
      C'.surface := by
    obtain ⟨h1, h2, hc, hf, hn⟩ := hS
    refine ⟨eb ▸ h1, eb ▸ h2, ?_, ?_, ?_⟩
    · rw [hc, ec, eb]
    · rw [hf, ef, eb]
    · rw [hn, en, eb]
  -- what is inside the ball
  have hin : ∀ {A : Set Space} {K : Set Space},
      neckBall.toFun '' K = (fun x => (1 / 2 : ℝ) • x) '' A ∩ neckBall.image →
        K = {x ∈ A | ‖x‖ ≤ 1} := by
    intro A K h
    refine injective_neckBall.image_injective (h.trans ?_)
    rw [show (fun x : Space => (1 / 2 : ℝ) • x) = neckBall.toFun from
      funext fun x => (neckBall_apply x).symm, Ball.image, ← image_inter injective_neckBall]
    congr 1
    ext x
    simp
  have hW' : W.surface.carrier = tubeSet := by
    rw [hC, h1c] at hWc
    rw [hin hWc]
    ext x
    exact and_congr_right fun hx => (norm_le_one_iff_barrel hx).1
  have hS'' : S.surface.carrier = discsSet := by
    rw [hC', h2c, pairSphereSet_eq, pairSphereSet_eq, ← image_union] at hSc
    rw [hin hSc]
    ext x
    constructor
    · rintro ⟨hx | hx, h⟩
      exacts [⟨⟨true, hx⟩, (norm_le_one_iff_side hx).1.1 h⟩,
        ⟨⟨false, hx⟩, (norm_le_one_iff_side hx).1.1 h⟩]
    · rintro ⟨⟨_ | _, hx⟩, h⟩
      exacts [⟨Or.inr hx, (norm_le_one_iff_side hx).1.2 h⟩,
        ⟨Or.inl hx, (norm_le_one_iff_side hx).1.2 h⟩]
  have hinjT : Injective (tangentMap (𝓡 4) (𝓡 4) neckBall.toFun) := by
    rintro ⟨x, u⟩ ⟨y, v⟩ h
    have h' := (tangentMap_neckBall x u).symm.trans (h.trans (tangentMap_neckBall y v))
    obtain rfl := smul_right_injective Space (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (congrArg Bundle.TotalSpace.proj h')
    obtain rfl := smul_right_injective Space (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (eq_of_heq (Bundle.TotalSpace.mk.inj h').2)
    rfl
  have himg : ∀ x : Space, neckBall.toFun x ∈ neckBall.image ↔ ‖x‖ ≤ 1 := fun x =>
    injective_neckBall.mem_set_image.trans mem_closedBall_zero_iff
  have hnorm : ∀ {D : Set (TangentBundle (𝓡 4) Space)} {K : Set Space} {A : Set Space},
      tangentMap (𝓡 4) (𝓡 4) neckBall.toFun '' D =
        {v | v ∈ (fun x => (⟨x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
          TangentBundle (𝓡 4) Space)) '' A ∧ v.proj ∈ neckBall.image} →
      neckBall.toFun '' K = A ∩ neckBall.image → D = neckNormal K := by
    intro D K A hD hK
    refine hinjT.image_injective (hD.trans ?_)
    rw [neckNormal, image_image]
    have e : ∀ x : Space, tangentMap (𝓡 4) (𝓡 4) neckBall.toFun
        (⟨x, fieldLength • EuclideanSpace.single 3 1⟩ : TangentBundle (𝓡 4) Space) =
          (⟨neckBall.toFun x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
            TangentBundle (𝓡 4) Space) := fun x =>
      (tangentMap_neckBall _ _).trans (Bundle.TotalSpace.ext (neckBall_apply x).symm
        (heq_of_eq ((smul_smul (1 / 2 : ℝ) fieldLength (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).trans
          (congrArg (· • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (by ring)))))
    simp_rw [e]
    rw [← image_image (fun x => (⟨x, (fieldLength / 2) • EuclideanSpace.single 3 1⟩ :
      TangentBundle (𝓡 4) Space)) neckBall.toFun, hK]
    ext v
    exact ⟨fun ⟨⟨z, hz, e⟩, h⟩ => ⟨z, ⟨hz, by subst e; exact h⟩, e⟩,
      fun ⟨z, ⟨hz, hz'⟩, e⟩ => ⟨⟨z, hz, e⟩, by subst e; exact hz'⟩⟩
  refine ⟨W, S, C, C', O, ⟨hW', ?_, ?_⟩, ⟨hS'', ?_, ?_⟩, ?_, hf₁, hn₁, ?_, ?_, hn₂, hOb, hW, hS'⟩
  · -- bases of the tube
    ext q
    rw [← (Injective.prodMap hinjT hinjT).mem_set_image, hWf]
    show _ ∧ neckBall.toFun q.1.proj ∈ neckBall.image ↔ _
    rw [hf₁, ← smul_zero (1 / 2 : ℝ), tangentMap_mem_barrelFrames_iff, himg]
    refine and_congr_right fun h => ?_
    obtain ⟨-, y, hy, hp, -⟩ := h
    rw [one_smul, zero_add] at hp
    rw [hp]
    exact (norm_le_one_iff_barrel hy).1
  · rw [hn₁] at hWn
    rw [← hW']
    exact hnorm hWn hWc
  · -- bases of the discs
    ext q
    rw [← (Injective.prodMap hinjT hinjT).mem_set_image, hSf]
    show _ ∧ neckBall.toFun q.1.proj ∈ neckBall.image ↔ _
    simp only [hfr₂, hcen, tangentMap_mem_barrelFrames_iff, himg]
    refine and_congr_right fun h => ?_
    obtain ⟨b, -, y, hy, hp, -⟩ := h
    rw [one_smul] at hp
    exact (norm_le_one_iff_side (b := b) (hp ▸ ⟨y, hy, rfl⟩)).1
  · rw [hn₂] at hSn
    rw [← hS'']
    exact hnorm hSn hSc
  · rw [hC, h1c]; rfl
  · rw [hC']; exact h2c
  · rw [hC']; exact h2f

end Lasagna.TubeNeck

end
