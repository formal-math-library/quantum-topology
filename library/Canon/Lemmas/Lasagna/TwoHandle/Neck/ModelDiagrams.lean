/-
The waist of the model of a fold and the split diagram that replaces it.
-/
import Canon.Lemmas.Lasagna.Cutting.Surface
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Circles
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelSurface

/-!
# The diagrams of the neck

The part of the model surface in the unit ball is a diagram without balls, an annulus, whose
output link consists of the two circles at heights `±4/5`.  Without its middle, the part inside
the ball of radius `waistRadius`, it is a split diagram with the same output link.

## Main definitions and results

* `Lasagna.FoldModel.neckLink`, `Lasagna.FoldModel.sideLink`: the links.
* `Lasagna.FoldModel.exists_waistDiagram`, `Lasagna.FoldModel.exists_splitDiagram`: the diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Function Filter

noncomputable section

namespace Lasagna.FoldModel

open FoldProfile

local instance : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The framing vectors of the surface. -/
def framing (x : Space) : TangentBundle (𝓡 4) Space :=
  ⟨x, fieldLength • EuclideanSpace.single 3 1⟩

/-- The positive bases of the surface. -/
def orientedFrames : Set (TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) :=
  Prod.map (tangentMap (𝓡 4) (𝓡 4) discMap) (tangentMap (𝓡 4) (𝓡 4) discMap) ''
    FlatDisc.discFrames

/-- The circles in which the surface meets the unit sphere. -/
def neckCircles : AxisCircles 2 where
  height := ![4 / 5, -(4 / 5)]
  radius _ := 3 / 5
  sense := ![-1, 1]
  field _ := fieldLength
  radius_pos' _ := by norm_num
  sense_eq' i := by fin_cases i <;> simp
  field_ne' _ := fieldLength_pos.ne'
  sq_add_sq' i := by fin_cases i <;> norm_num
  height_injective' i j h := by fin_cases i <;> fin_cases j <;> norm_num at h <;> rfl

/-- The circle of the side `b` in the coordinates of its split ball. -/
def sideCircle (b : Bool) : AxisCircles 1 where
  height _ := if b then √5 / 5 else -(√5 / 5)
  radius _ := 2 * √5 / 5
  sense _ := if b then -1 else 1
  field _ := 4 * fieldLength
  radius_pos' _ := by positivity
  sense_eq' _ := by cases b <;> simp
  field_ne' _ := mul_ne_zero (by norm_num) fieldLength_pos.ne'
  sq_add_sq' _ := by
    have := sq_sqrt_five
    cases b <;> simp <;> linear_combination (1 / 5 : ℝ) * this
  height_injective' i j _ := Subsingleton.elim i j

/-- The link in which the surface meets the unit sphere. -/
def neckLink : SphereLink := neckCircles.link

/-- The link in which the surface meets the sphere of the split ball `b`. -/
def sideLink (b : Bool) : SphereLink := (sideCircle b).link

theorem exists_foldSurface' : ∃ S : Surface (𝓡 4) Space,
    S.carrier = {x | x ∈ surface ∧ -12 / 5 ≤ x 0} ∧ S.boundary ⊆ {x | x 0 = -12 / 5} ∧
      S.normal = framing '' S.carrier ∧ S.frames = orientedFrames :=
  exists_foldSurface

/-- The side of a point of a band. -/
private theorem side_band {x : Space} (b : Bool) {h : ℝ} (h1 : 29 / 50 < h) (h2 : h < 43 / 50)
    (hx : x 0 = if b then h else -h) :
    (if b then x 0 else -x 0) ∈ Ioo (29 / 50 : ℝ) (43 / 50) := by
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hx ⊢ <;> rw [hx]
  · rw [neg_neg]; exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

/-- A point of a band is in front of the centre of its side. -/
private theorem inner_sub_splitCentre_pos {x : Space} (b : Bool)
    (hb : (if b then x 0 else -x 0) ∈ Ioo (29 / 50 : ℝ) (43 / 50)) :
    0 < inner ℝ (x - splitCentre b) x := by
  obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply b
  simp [PiLp.inner_apply, Fin.sum_univ_four, c0, c1, c2, c3]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;>
    nlinarith [hb.1, hb.2, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- Crossing of a sphere about a point of the axis by a piece of the surface, along circles of
bands. -/
theorem crosses_affine {n : ℕ} (C : AxisCircles n) (S : Surface (𝓡 4) Space)
    (hfr : ∀ q ∈ orientedFrames, q.1.proj ∈ S.carrier → q ∈ S.frames)
    (hn : S.normal = framing '' S.carrier) {c : Space} {r : ℝ} (hr : 0 < r)
    (hc : c 1 = 0 ∧ c 2 = 0) (side : Fin n → Bool)
    (hS : S.carrier ⊆ surface)
    (hband : ∀ i t, (if side i then (c + r • C.point i t) 0 else -(c + r • C.point i t) 0) ∈
      Ioo (29 / 50 : ℝ) (43 / 50))
    (hsense : ∀ i, C.sense i = if side i then -1 else 1)
    (hfield : ∀ i, r * C.field i = fieldLength)
    (hout : ∀ i t, 0 < inner ℝ ((c + r • C.point i t) - splitCentre (side i)) (C.point i t))
    (hmeet : S.carrier ∩ sphere c r = {x | ∃ i t, x = c + r • C.point i t}) :
    S.Crosses (Ball.affine c r hr) C.link := by
  have hrange : range (Ball.affine c r hr).sphereMap = sphere c r := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      simp [Ball.sphereMap, Ball.affine, norm_smul, abs_of_pos hr, norm_eq_of_mem_sphere p]
    · intro hx
      refine ⟨⟨r⁻¹ • (x - c), ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          mem_sphere_iff_norm.1 hx, inv_mul_cancel₀ hr.ne']
      · simp [Ball.sphereMap, Ball.affine, smul_smul, mul_inv_cancel₀ hr.ne']
  have hd : ∀ (p : Space) (v : Space),
      mfderiv (𝓡 4) (𝓡 4) (Ball.affine c r hr).toFun p v = r • v := fun p v => by
    show mfderiv (𝓡 4) (𝓡 4) (fun q : Space => c + r • q) p v = _
    have h : HasFDerivAt (fun q : Space => c + r • q) (r • ContinuousLinearMap.id ℝ Space) p :=
      ((hasFDerivAt_id p).const_smul r).const_add c
    rw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  have hsm : ∀ v : TangentBundle (𝓡 3) (sphere (0 : Space) 1),
      tangentMap (𝓡 3) (𝓡 4) (Ball.affine c r hr).sphereMap v =
        ⟨c + r • (v.proj : Space), r • (tangentMap (𝓡 3) (𝓡 4)
          ((↑) : sphere (0 : Space) 1 → Space) v).2⟩ := fun v => by
    rw [show (Ball.affine c r hr).sphereMap = (Ball.affine c r hr).toFun ∘ Subtype.val from rfl,
      tangentMap_comp_at v
        ((Ball.affine c r hr).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
        (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) v.proj)]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (hd _ _))
  have hpt : ∀ i t, c + r • C.point i t ∈ S.carrier := fun i t =>
    (hmeet.ge ⟨i, t, rfl⟩).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hrange, hmeet]
    ext x
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain ⟨p, hp, e⟩ := C.carrier_link.ge (show C.point i t ∈ _ from ⟨i, t, rfl⟩)
      exact ⟨p, hp, by rw [← e]; rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, e⟩ := C.carrier_link.le (mem_image_of_mem _ hp)
      exact ⟨i, t, by rw [← e]; rfl⟩
  · rintro _ ⟨i, t, α, hα, rfl⟩
    set X := c + r • C.point i t with hX
    refine ⟨X - splitCentre (side i), ?_, hfr _ ?_ ?_⟩
    · show 0 < inner ℝ (X - splitCentre (side i)) (C.curve i t : Space)
      rw [show (C.curve i t : Space) = C.point i t from C.coe_sweep_zero i t]
      exact hout i t
    · have hmem := mem_bandFrames (hS (hpt i t)) (side i) (hband i t) hr
        (u := α * C.sense i) (by
          cases h : side i <;> simp [hsense i, h, hα])
      unfold orientedFrames
      convert hmem using 1
      refine Prod.ext ?_ ?_
      · exact Bundle.TotalSpace.ext (show c + r • (C.curve i t : Space) = X by
          rw [show (C.curve i t : Space) = C.point i t from C.coe_sweep_zero i t])
          (heq_of_eq (hd _ _))
      · rw [hsm]
        refine Bundle.TotalSpace.ext (show c + r • (C.curve i t : Space) = X by
          rw [show (C.curve i t : Space) = C.point i t from C.coe_sweep_zero i t]) (heq_of_eq ?_)
        show r • mfderiv (𝓡 3) (𝓡 4) _ (C.curve i t) (α • _) = _
        refine (congrArg (r • ·) ((map_smul _ α _).trans
          (congrArg (α • ·) (C.mfderiv_coe_curve i t)))).trans ?_
        have hV : r • C.velocity i t = C.sense i • (!₂[0, -X 2, X 1, 0] : Space) := by
          ext j
          fin_cases j <;> simp [hX, AxisCircles.velocity, AxisCircles.point, hc.1, hc.2] <;> ring
        exact (smul_comm r α (C.velocity i t)).trans ((congrArg (α • ·) hV).trans (smul_smul _ _ _))
    · show c + r • (C.curve i t : Space) ∈ S.carrier
      rw [show (C.curve i t : Space) = C.point i t from C.coe_sweep_zero i t]
      exact hpt i t
  · rintro _ ⟨_, ⟨i, t, rfl⟩, rfl⟩
    rw [hsm, C.tangentMap_coe_fieldVector, hn, C.proj_fieldVector,
      show (C.curve i t : Space) = C.point i t from C.coe_sweep_zero i t]
    refine ⟨_, hpt i t, ?_⟩
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) =
      r • C.field i • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
    rw [smul_smul, hfield i]

/-- Where the surface meets a sphere about the origin in a band, the ball is cut out regularly. -/
private theorem isCutAt_norm (S : Surface (𝓡 4) Space) (hS : S.carrier ⊆ surface)
    (hfr : S.frames = orientedFrames) {x : Space} (hx : x ∈ S.carrier) (hbd : x ∉ S.boundary)
    (b : Bool) (hb : (if b then x 0 else -x 0) ∈ Ioo (29 / 50 : ℝ) (43 / 50)) {ρ : ℝ}
    (hρ : ‖x‖ = ρ) {s : ℝ} (hs : s = 1 ∨ s = -1) {c : Set Space}
    (hc : ∀ᶠ y in 𝓝 x, y ∈ S.carrier → (y ∈ c ↔ 0 ≤ s * (ρ ^ 2 - ‖y‖ ^ 2))) :
    S.IsCutAt c x := by
  obtain ⟨O, hO, hOc⟩ := hc.exists_mem
  have hm := mem_bandFrames (hS hx) b hb one_pos (u := if b then -1 else 1) (by cases b <;> simp)
  refine ⟨hbd, fun y => s * (ρ ^ 2 - ‖y‖ ^ 2), O, hO,
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).contMDiff.contMDiffOn,
    by simp [hρ], fun y hy => hOc y hy.2 hy.1, _, hfr.ge hm, rfl, Or.inl ?_⟩
  show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y : Space => s * (ρ ^ 2 - ‖y‖ ^ 2)) x
    ((1 : ℝ) • (x - splitCentre b)) ≠ 0
  have hd : HasFDerivAt (fun y : Space => s * (ρ ^ 2 - ‖y‖ ^ 2))
      (s • (-((2 : ℕ) • innerSL ℝ x) : Space →L[ℝ] ℝ)) x :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub _).const_mul s
  rw [mfderiv_eq_fderiv, hd.fderiv, one_smul]
  have hp := inner_sub_splitCentre_pos b hb
  rw [real_inner_comm] at hp
  show s * -(2 • inner ℝ x (x - splitCentre b)) ≠ 0
  rcases hs with rfl | rfl <;> simp [hp.ne']

/-- The two heights of the circles in the unit sphere. -/
private theorem exists_side {x : Space} {h : ℝ} (hx : |x 0| = h) :
    ∃ b : Bool, x 0 = if b then h else -h := by
  rcases abs_cases (x 0) with ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨true, by simp; linarith⟩
  · exact ⟨false, by simp; linarith⟩

/-- The circles in the unit sphere. -/
private theorem meet_unit (S : Surface (𝓡 4) Space) (hS : S.carrier ⊆ surface)
    (hin : ∀ x ∈ surface, |x 0| = 4 / 5 → x ∈ S.carrier) :
    S.carrier ∩ sphere 0 1 = {x | ∃ i t, x = (0 : Space) + (1 : ℝ) • neckCircles.point i t} := by
  simp only [zero_add, one_smul]
  ext x
  constructor
  · rintro ⟨hx, hx1⟩
    have h := (norm_eq_one_iff (hS hx)).1 (mem_sphere_zero_iff_norm.1 hx1)
    obtain ⟨b, hb⟩ := exists_side h
    refine ⟨if b then 0 else 1, neckCircles.exists_point_eq _ ?_ (hS hx).1 ?_⟩
    · cases b <;> simpa [neckCircles] using hb
    · rw [(hS hx).2, radiusSq_straight (by rw [h]; norm_num) (by rw [h]; norm_num), h]
      simp [neckCircles]
      norm_num
  · rintro ⟨i, t, rfl⟩
    have hn : ‖neckCircles.point i t‖ = 1 := by
      nlinarith [neckCircles.norm_sq_point i t, norm_nonneg (neckCircles.point i t)]
    have hmem : neckCircles.point i t ∈ surface ∧ |(neckCircles.point i t) 0| = 4 / 5 := by
      have h0 : (neckCircles.point i t) 0 = neckCircles.height i := by simp [AxisCircles.point]
      have ha : |neckCircles.height i| = 4 / 5 := by fin_cases i <;> norm_num [neckCircles]
      refine ⟨⟨by simp [AxisCircles.point], ?_⟩, h0 ▸ ha⟩
      rw [h0, radiusSq_straight (by rw [ha]; norm_num) (by rw [ha]; norm_num), ha]
      simp [AxisCircles.point, neckCircles]
      linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq
        (![(-1 : ℝ), 1] i * t)
    exact ⟨hin _ hmem.1 hmem.2, mem_sphere_zero_iff_norm.2 hn⟩

/-- A piece of the surface crosses the unit sphere along `neckLink`. -/
private theorem crosses_unit (S : Surface (𝓡 4) Space) (hS : S.carrier ⊆ surface)
    (hin : ∀ x ∈ surface, |x 0| = 4 / 5 → x ∈ S.carrier)
    (hfr : ∀ q ∈ orientedFrames, q.1.proj ∈ S.carrier → q ∈ S.frames)
    (hn : S.normal = framing '' S.carrier) : S.Crosses Ball.standard neckLink := by
  have h0 : ∀ i t, (0 + (1 : ℝ) • neckCircles.point i t : Space) = neckCircles.point i t := by
    simp
  have key := crosses_affine neckCircles S hfr hn one_pos (c := 0) ⟨rfl, rfl⟩ ![true, false] hS
    (fun i t => by
      rw [h0]
      fin_cases i <;> norm_num [AxisCircles.point, neckCircles])
    (fun i => by fin_cases i <;> simp [neckCircles])
    (fun i => by simp [neckCircles])
    (fun i t => by
      rw [h0]
      refine inner_sub_splitCentre_pos _ ?_
      fin_cases i <;> norm_num [AxisCircles.point, neckCircles])
    (meet_unit S hS hin)
  have e : (Ball.affine (0 : Space) 1 one_pos).toFun = Ball.standard.toFun :=
    funext fun p => by simp [Ball.affine, Ball.standard]
  unfold Surface.Crosses Ball.sphereMap at key ⊢
  rw [e] at key
  exact key

/-- **The waist**: the diagram without balls cut out by the unit ball. -/
theorem exists_waistDiagram : ∃ D : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink,
    D.surface.carrier = {x | x ∈ surface ∧ ‖x‖ ≤ 1} ∧
      D.surface.frames = {q | q ∈ orientedFrames ∧ q.1.proj ∈ closedBall (0 : Space) 1} ∧
      D.surface.normal = framing '' D.surface.carrier := by
  obtain ⟨S, hSc, hSb, hSn, hSf⟩ := exists_foldSurface'
  have hS : S.carrier ⊆ surface := fun x hx => (hSc.le hx).1
  have hall : ∀ x ∈ surface, ‖x‖ ≤ 1 → x ∈ S.carrier := fun x hx h =>
    hSc.ge ⟨hx, by linarith [neg_abs_le (x 0), (norm_le_one_iff hx).1 h]⟩
  have hnb : ∀ x : Space, ‖x‖ ≤ 1 → x ∉ S.boundary := fun x hx hb => by
    have h0 : x 0 = -12 / 5 := hSb hb
    have := (PiLp.norm_apply_le x (0 : Fin 4)).trans hx
    rw [h0] at this
    norm_num at this
  have hcut : ∀ x ∈ S.carrier, ‖x‖ = 1 → S.IsCutAt (closedBall 0 1) x := fun x hx h => by
    obtain ⟨b, hb⟩ := exists_side ((norm_eq_one_iff (hS hx)).1 h)
    refine isCutAt_norm S hS hSf hx (hnb x h.le) b
      (side_band b (by norm_num) (by norm_num) hb) h (Or.inl rfl) (Eventually.of_forall fun y _ => ?_)
    rw [mem_closedBall_zero_iff, one_mul, one_pow, sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]
  have hlies : ∀ x ∈ S.carrier, ‖x‖ < 1 → S.LiesInAt (closedBall 0 1) x := fun x _ h =>
    ⟨_, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h), fun y hy => ball_subset_closedBall hy.2⟩
  obtain ⟨T, hTc, hTb, hTf, hTn⟩ := S.exists_cut isClosed_closedBall fun x hx =>
    (mem_closedBall_zero_iff.1 hx.2).lt_or_eq.imp (hlies x hx.1) (hcut x hx.1)
  have hTcar : T.carrier = {x | x ∈ surface ∧ ‖x‖ ≤ 1} := by
    rw [hTc]
    ext x
    exact ⟨fun h => ⟨hS h.1, mem_closedBall_zero_iff.1 h.2⟩,
      fun h => ⟨hall x h.1 h.2, mem_closedBall_zero_iff.2 h.2⟩⟩
  have hTnor : T.normal = framing '' T.carrier := by
    rw [hTn, hSn, hTc]
    ext v
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  have hK : T.Crosses Ball.standard neckLink := crosses_unit T (fun x hx => (hTcar.le hx).1)
    (fun x hx h => hTcar.ge ⟨hx, ((norm_eq_one_iff hx).2 h).le⟩)
    (fun q hq hqx => hTf.ge ⟨hSf.ge hq, (hTc.le hqx).2⟩) hTnor
  refine ⟨{
    ball := fun e => e.elim
    surface := T
    disjoint' := fun e => e.elim
    inter_image' := fun e => e.elim
    crosses' := fun e => e.elim
    image_subset' := fun e => e.elim
    carrier_subset' := hTc.le.trans inter_subset_right
    crosses_standard' := hK
    boundary_eq' := ?_ }, hTcar, by rw [hTf, hSf], hTnor⟩
  rw [hTb, ← hK.1, hTc]
  simp only [iUnion_of_empty, union_empty]
  rw [show Ball.standard.sphereMap = Subtype.val from rfl, Subtype.range_coe]
  ext x
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h, hl⟩)
    · exact absurd h1 (hnb x (mem_closedBall_zero_iff.1 h2))
    · refine ⟨h, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 h.2).eq_or_lt.resolve_right
        fun hlt => hl (hlies x h.1 hlt))⟩
  · rintro ⟨h, hs⟩
    exact Or.inr ⟨h, (hcut x h.1 (mem_sphere_zero_iff_norm.1 hs)).not_liesInAt⟩

/-- The shell between the sphere of radius `waistRadius` and the unit sphere. -/
def shell : Set Space := {x | waistRadius ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- In the shell the heights lie between the seam and `4/5`. -/
theorem mem_shell_iff {x : Space} (h : x ∈ surface) :
    x ∈ shell ↔ seam ≤ |x 0| ∧ |x 0| ≤ 4 / 5 := by
  obtain ⟨s1, s2⟩ := seam_bounds
  refine and_congr ⟨fun e => ?_, fun e => ?_⟩ (norm_le_one_iff h)
  · by_contra hc
    have := (norm_le_waistRadius_iff h).2 (not_le.1 hc).le
    have he : ‖x‖ = waistRadius := le_antisymm this e
    have hn := norm_sq_of_mem_surface h
    rcases le_or_gt |x 0| (29 / 50) with h' | h'
    · have := radiusSq_waist (x := x 0) (by linarith)
      rw [he, waistRadius_sq, ← sq_abs (x 0)] at hn
      nlinarith [abs_nonneg (x 0)]
    · rw [he, waistRadius_sq, radiusSq_straight h'.le (by linarith), ← sq_abs (x 0)] at hn
      nlinarith [not_le.1 hc]
  · by_contra hc
    have := (norm_le_waistRadius_iff h).1 (not_le.1 hc).le
    have hx : |x 0| = seam := le_antisymm this e
    have hn := norm_sq_of_mem_surface h
    rw [radiusSq_straight (by rw [hx]; linarith) (by rw [hx]; linarith), ← sq_abs (x 0), hx,
      ← waistRadius_sq] at hn
    exact (not_le.1 hc).ne ((sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hn)

/-- The circles of the side `b` in the surface of the shell. -/
private theorem meet_side (S : Surface (𝓡 4) Space) (hSc : S.carrier = surface ∩ shell) (b : Bool) :
    S.carrier ∩ closedBall (splitCentre b) (1 / 4) =
      {x | ∃ i t, x = splitCentre b + (1 / 4 : ℝ) • (sideCircle b).point i t} ∧
    S.carrier ∩ sphere (splitCentre b) (1 / 4) =
      {x | ∃ i t, x = splitCentre b + (1 / 4 : ℝ) • (sideCircle b).point i t} := by
  obtain ⟨s1, s2⟩ := seam_bounds
  obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply b
  have hs5 := sq_sqrt_five
  have h1 : ∀ x, x ∈ S.carrier ∩ closedBall (splitCentre b) (1 / 4) →
      ∃ i t, x = splitCentre b + (1 / 4 : ℝ) • (sideCircle b).point i t := by
    rintro x ⟨hx, hxB⟩
    rw [hSc] at hx
    have h := (dist_splitCentre_le_iff hx.1 ((mem_shell_iff hx.1).1 hx.2).1 b).1
      (mem_closedBall_iff_norm.1 hxB)
    have habs : |x 0| = seam := by
      cases b <;> simp at h <;> rw [h]
      · rw [abs_neg, abs_of_pos (by linarith)]
      · exact abs_of_pos (by linarith)
    obtain ⟨t, ht⟩ := (sideCircle b).exists_point_eq 0 (x := (4 : ℝ) • (x - splitCentre b))
      (by cases b <;> simp [sideCircle, c0] at h ⊢ <;> rw [h, seam] <;> ring)
      (by simp [c3, hx.1.1])
      (by
        have hr := hx.1.2
        rw [radiusSq_straight (by rw [habs]; linarith) (by rw [habs]; linarith), habs, seam] at hr
        simp [sideCircle, c1, c2]
        linear_combination 16 * hr)
    exact ⟨0, t, by rw [← ht, smul_smul]; norm_num⟩
  have h2 : ∀ i t, splitCentre b + (1 / 4 : ℝ) • (sideCircle b).point i t ∈
      S.carrier ∩ sphere (splitCentre b) (1 / 4) := fun i t => by
    set x := splitCentre b + (1 / 4 : ℝ) • (sideCircle b).point i t with hx
    have hn : ‖(sideCircle b).point i t‖ = 1 := by
      nlinarith [(sideCircle b).norm_sq_point i t, norm_nonneg ((sideCircle b).point i t)]
    have h0 : x 0 = if b then seam else -seam := by
      cases b <;> simp [hx, c0, AxisCircles.point, sideCircle, seam] <;> ring
    have habs : |x 0| = seam := by
      rw [h0]; cases b <;> simp [abs_of_pos (by linarith : 0 < seam)]
    have hsur : x ∈ surface := by
      refine ⟨by simp [hx, c3, AxisCircles.point], ?_⟩
      rw [radiusSq_straight (by rw [habs]; linarith) (by rw [habs]; linarith), habs, seam]
      simp [hx, c1, c2, AxisCircles.point, sideCircle]
      cases b <;> simp <;> linear_combination (√5 ^ 2 / 100) * Real.cos_sq_add_sin_sq t
    refine ⟨hSc.ge ⟨hsur, (mem_shell_iff hsur).2 ⟨habs.ge, by linarith⟩⟩, ?_⟩
    simp [hx, norm_smul, hn]
  exact ⟨Subset.antisymm h1 fun x ⟨i, t, e⟩ =>
      e ▸ ⟨(h2 i t).1, sphere_subset_closedBall (h2 i t).2⟩,
    Subset.antisymm (fun x hx => h1 x ⟨hx.1, sphere_subset_closedBall hx.2⟩)
      fun x ⟨i, t, e⟩ => e ▸ h2 i t⟩

/-- **The split diagram**: the surface in the shell, with the two split balls. -/
theorem exists_splitDiagram : ∃ E : Diagram sideLink neckLink, E.IsSplit ∧
    (∀ b, E.ball b = Ball.affine (splitCentre b) (1 / 4) (by norm_num)) ∧
    E.surface.carrier = surface ∩ shell ∧
    E.surface.frames = {q | q ∈ orientedFrames ∧ q.1.proj ∈ shell} ∧
    E.surface.normal = framing '' E.surface.carrier := by
  obtain ⟨S, hSc, hSb, hSn, hSf⟩ := exists_foldSurface'
  obtain ⟨s1, s2⟩ := seam_bounds
  obtain ⟨w1, w2⟩ := waistRadius_bounds
  have hS : S.carrier ⊆ surface := fun x hx => (hSc.le hx).1
  have hall : ∀ x ∈ surface, x ∈ shell → x ∈ S.carrier := fun x hx h =>
    hSc.ge ⟨hx, by linarith [neg_abs_le (x 0), ((mem_shell_iff hx).1 h).2]⟩
  have hnb : ∀ x : Space, ‖x‖ ≤ 1 → x ∉ S.boundary := fun x hx hb => by
    have h0 : x 0 = -12 / 5 := hSb hb
    have := (PiLp.norm_apply_le x (0 : Fin 4)).trans hx
    rw [h0] at this
    norm_num at this
  have hcl : IsClosed shell :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hw : ∀ x ∈ S.carrier, ‖x‖ = waistRadius → |x 0| = seam := fun x hx h =>
    le_antisymm ((norm_le_waistRadius_iff (hS hx)).1 h.le)
      ((mem_shell_iff (hS hx)).1 ⟨h.ge, by linarith⟩).1
  have hcut : ∀ x ∈ S.carrier, x ∈ shell → (‖x‖ = 1 ∨ ‖x‖ = waistRadius) →
      S.IsCutAt shell x := fun x hx hxs h => by
    rcases h with h | h
    · obtain ⟨b, hb⟩ := exists_side ((norm_eq_one_iff (hS hx)).1 h)
      refine isCutAt_norm S hS hSf hx (hnb x h.le) b (side_band b (by norm_num) (by norm_num) hb)
        h (Or.inl rfl) ?_
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt
        (show waistRadius < ‖x‖ by linarith)] with y hy _
      rw [one_mul, one_pow, sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]
      exact ⟨fun e => e.2, fun e => ⟨hy.le, e⟩⟩
    · obtain ⟨b, hb⟩ := exists_side (hw x hx h)
      refine isCutAt_norm S hS hSf hx (hnb x hxs.2) b
        (side_band b (by linarith) (by linarith) hb) h (Or.inr rfl) ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖x‖ < 1 by linarith)] with y hy _
      rw [neg_one_mul, neg_sub, sub_nonneg, sq_le_sq₀ (by linarith) (norm_nonneg _)]
      exact ⟨fun e => e.1, fun e => ⟨e, hy.le⟩⟩
  have hlies : ∀ x, waistRadius < ‖x‖ → ‖x‖ < 1 → S.LiesInAt shell x := fun x h1 h2 =>
    ⟨{y | waistRadius < ‖y‖ ∧ ‖y‖ < 1},
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h1, h2⟩,
      fun y hy => ⟨hy.2.1.le, hy.2.2.le⟩⟩
  have hcases : ∀ x ∈ shell,
      (waistRadius < ‖x‖ ∧ ‖x‖ < 1) ∨ ‖x‖ = 1 ∨ ‖x‖ = waistRadius := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · exact Or.inr (Or.inr h.symm)
    rcases hx.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl ⟨h, h'⟩
  obtain ⟨T, hTc, hTb, hTf, hTn⟩ := S.exists_cut hcl fun x hx =>
    (hcases x hx.2).imp (fun h => hlies x h.1 h.2) (hcut x hx.1 hx.2)
  have hTcar : T.carrier = surface ∩ shell := by
    rw [hTc]
    ext x
    exact ⟨fun h => ⟨hS h.1, h.2⟩, fun h => ⟨hall x h.1 h.2, h.2⟩⟩
  have hTnor : T.normal = framing '' T.carrier := by
    rw [hTn, hSn, hTc]
    ext v
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  have hTfr : ∀ q ∈ orientedFrames, q.1.proj ∈ T.carrier → q ∈ T.frames := fun q hq hqx =>
    hTf.ge ⟨hSf.ge hq, (hTc.le hqx).2⟩
  have hK : T.Crosses Ball.standard neckLink := crosses_unit T
    (fun x hx => (hTcar.le hx).1)
    (fun x hx h => hTcar.ge ⟨hx, (mem_shell_iff hx).2 ⟨by linarith, h.le⟩⟩) hTfr hTnor
  have hside : ∀ b, T.Crosses (Ball.affine (splitCentre b) (1 / 4) (by norm_num)) (sideLink b) :=
    fun b => by
    obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply b
    have h0 : ∀ i t, (splitCentre b + (1 / 4 : ℝ) • (sideCircle b).point i t) 0 =
        if b then seam else -seam := fun i t => by
      cases b <;> simp [c0, AxisCircles.point, sideCircle, seam] <;> ring
    refine crosses_affine (sideCircle b) T hTfr hTnor _ ⟨c1, c2⟩ (fun _ => b)
      (fun x hx => (hTcar.le hx).1) (fun i t => side_band b (by linarith) (by linarith) (h0 i t))
      (fun i => rfl) (fun i => by simp [sideCircle]) (fun i t => ?_)
      (meet_side T hTcar b).2
    rw [add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq,
      (sideCircle b).norm_sq_point]
    norm_num
  have himg : ∀ b, (Ball.affine (splitCentre b) (1 / 4) (by norm_num)).image =
      closedBall (splitCentre b) (1 / 4) := fun b => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have := mem_closedBall_zero_iff.1 hp
      simp [Ball.affine, norm_smul]
      linarith
    · intro hx
      have := mem_closedBall_iff_norm.1 hx
      refine ⟨(4 : ℝ) • (x - splitCentre b), mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_smul]; norm_num; linarith
      · simp [Ball.affine, smul_smul]
  have hsub : ∀ b, closedBall (splitCentre b) (1 / 4) ⊆ ball (0 : Space) 1 := fun b => by
    refine closedBall_subset_ball' ?_
    simp [splitCentre]
    cases b <;> norm_num
  let E : Diagram sideLink neckLink :=
    { ball := fun b => Ball.affine (splitCentre b) (1 / 4) (by norm_num)
      surface := T
      disjoint' := fun b b' h => by
        show Disjoint (Ball.affine _ _ _).image (Ball.affine _ _ _).image
        rw [himg, himg]
        refine closedBall_disjoint_closedBall ?_
        rw [dist_eq_norm]
        have hn := norm_sq (splitCentre b - splitCentre b')
        have h0 := norm_nonneg (splitCentre b - splitCentre b')
        generalize ‖splitCentre b - splitCentre b'‖ = d at hn h0 ⊢
        cases b <;> cases b' <;> first | exact absurd rfl h |
          (simp [splitCentre] at hn; norm_num at hn ⊢; rcases hn with e | e <;> linarith)
      inter_image' := fun b => by
        rw [himg, (meet_side T hTcar b).1, ← (meet_side T hTcar b).2, ← (hside b).1]
        congr 1
        ext x
        constructor
        · intro hx
          refine ⟨⟨(4 : ℝ) • (x - splitCentre b), ?_⟩, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_iff_norm.1 hx]
            norm_num
          · simp [Ball.sphereMap, Ball.affine, smul_smul]
        · rintro ⟨p, rfl⟩
          simp [Ball.sphereMap, Ball.affine, norm_smul, norm_eq_of_mem_sphere p]
      crosses' := hside
      image_subset' := fun b => (himg b).le.trans (hsub b)
      carrier_subset' := fun x hx => mem_closedBall_zero_iff.2 (hTcar.le hx).2.2
      crosses_standard' := hK
      boundary_eq' := by
        rw [hTb, ← hK.1, show Ball.standard.sphereMap = Subtype.val from rfl, Subtype.range_coe]
        have hmid : ⋃ b, (Ball.affine (splitCentre b) (1 / 4) (by norm_num)).sphereMap ''
            (sideLink b).carrier = {x | x ∈ T.carrier ∧ |x 0| = seam} := by
          ext x
          simp only [mem_iUnion]
          constructor
          · rintro ⟨b, hx⟩
            rw [← (hside b).1] at hx
            obtain ⟨hxT, p, rfl⟩ := hx
            refine ⟨hxT, ?_⟩
            have hh := (hTcar.le hxT)
            have h := (dist_splitCentre_le_iff hh.1 ((mem_shell_iff hh.1).1 hh.2).1 b).1 (by
              simp [Ball.sphereMap, Ball.affine, norm_smul, norm_eq_of_mem_sphere p])
            rw [h]
            cases b <;> simp [abs_of_pos (show 0 < seam by linarith)]
          · rintro ⟨hxT, hx⟩
            obtain ⟨b, hb⟩ := exists_side hx
            refine ⟨b, (hside b).1.le ⟨hxT, ⟨⟨(4 : ℝ) • (x - splitCentre b), ?_⟩, ?_⟩⟩⟩
            · have hh := hTcar.le hxT
              have hd := norm_sub_splitCentre_of_straight hh.1 b (by
                cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;>
                  rw [hb] <;> constructor <;> linarith)
              have hd' : ‖x - splitCentre b‖ = 1 / 4 := by
                rw [hd, show (if b then x 0 else -x 0) = seam by cases b <;> simp [hb], seam]
                linear_combination (1 / 20 : ℝ) * sq_sqrt_five
              rw [mem_sphere_zero_iff_norm, norm_smul, hd']
              norm_num
            · simp [Ball.sphereMap, Ball.affine, smul_smul]
        rw [hmid]
        ext x
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h, hl⟩)
          · exact absurd h1 (hnb x h2.2)
          · rcases hcases x h.2 with h' | h' | h'
            · exact absurd (hlies x h'.1 h'.2) hl
            · exact Or.inl ⟨hTc.ge h, mem_sphere_zero_iff_norm.2 h'⟩
            · exact Or.inr ⟨hTc.ge h, hw x h.1 h'⟩
        · rintro (⟨h, hs⟩ | ⟨h, hs⟩) <;> have h' := hTc.le h
          · exact Or.inr ⟨h', (hcut x h'.1 h'.2
              (Or.inl (mem_sphere_zero_iff_norm.1 hs))).not_liesInAt⟩
          · have hsur := hS h'.1
            exact Or.inr ⟨h', (hcut x h'.1 h'.2 (Or.inr (le_antisymm
              ((norm_le_waistRadius_iff hsur).2 hs.le) h'.2.1))).not_liesInAt⟩ }
  refine ⟨E, ⟨fun b p _ => rfl, fun b p hp => ?_, ?_⟩, fun b => rfl, hTcar, by rw [← hSf]; exact hTf,
    hTnor⟩
  · obtain ⟨i, t, e⟩ := (sideCircle b).carrier_link.le (mem_image_of_mem _ hp)
    show 0 < inner ℝ (splitCentre b) (p : Space)
    rw [e]
    have h5 : 0 < √5 := by positivity
    cases b <;> simp [splitCentre, AxisCircles.point, sideCircle, PiLp.inner_apply]
  · show T.carrier = _
    rw [hTcar]
    have h5 := sq_sqrt_five
    have h5p : 0 < √5 := by positivity
    ext x
    constructor
    · rintro ⟨hx, hxs⟩
      obtain ⟨ha, hb'⟩ := (mem_shell_iff hx).1 hxs
      obtain ⟨b, hb⟩ := exists_side (x := x) rfl
      set u := |x 0| with hu
      have hd := norm_sub_splitCentre_of_straight hx b (by
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;>
          rw [hb] <;> constructor <;> linarith)
      have hu' : (if b then x 0 else -x 0) = u := by cases b <;> simp [hb]
      rw [hu'] at hd
      set s := √5 * (u - 1 / 2) with hs
      have hs0 : 1 / 4 ≤ s := by
        have : √5 * (seam - 1 / 2) = 1 / 4 := by
          rw [seam]; linear_combination (1 / 20 : ℝ) * h5
        nlinarith
      have hr := hx.2
      rw [radiusSq_straight (by linarith) (by linarith), ← hu] at hr
      obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply b
      have hinv : s⁻¹ * (u - 1 / 2) = √5 / 5 := by
        have hu0 : u - 1 / 2 ≠ 0 := by linarith
        rw [hs, mul_inv, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
        field_simp
        linarith
      obtain ⟨t, ht⟩ := (sideCircle b).exists_point_eq 0 (x := s⁻¹ • (x - splitCentre b))
        (by
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb c0 <;>
            simp [sideCircle, c0, hb] <;> first | linear_combination hinv | linear_combination -hinv)
        (by simp [c3, hx.1])
        (by
          simp [sideCircle, c1, c2]
          linear_combination s⁻¹ ^ 2 * hr + 4 * (s⁻¹ * (u - 1 / 2) + √5 / 5) * hinv)
      obtain ⟨p, hp, hpe⟩ := (sideCircle b).carrier_link.ge
        (show (sideCircle b).point 0 t ∈ _ from ⟨0, t, rfl⟩)
      refine ⟨b, p, hp, hxs.2, s, hs0, ?_⟩
      rw [hpe, ← ht, smul_smul, mul_inv_cancel₀ (by linarith), one_smul, add_sub_cancel]
    · rintro ⟨b, p, hp, hx1, τ, hτ, rfl⟩
      obtain ⟨i, t, e⟩ := (sideCircle b).carrier_link.le (mem_image_of_mem _ hp)
      rw [e] at hx1 ⊢
      obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply b
      set x := splitCentre b + τ • (sideCircle b).point i t with hx
      have h0 : x 0 = if b then 1 / 2 + τ * √5 / 5 else -(1 / 2 + τ * √5 / 5) := by
        cases b <;> simp [hx, c0, AxisCircles.point, sideCircle] <;> ring
      have habs : |x 0| = 1 / 2 + τ * √5 / 5 := by
        have hp0 : 0 < 1 / 2 + τ * √5 / 5 := by positivity
        rw [h0]; cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
        · rw [abs_neg, abs_of_pos hp0]
        · exact abs_of_pos hp0
      have hsum : x 1 ^ 2 + x 2 ^ 2 = (2 * |x 0| - 1) ^ 2 := by
        rw [habs]
        simp [hx, c1, c2, AxisCircles.point, sideCircle]
        cases b <;> simp <;>
          linear_combination (τ ^ 2 * √5 ^ 2 * 4 / 25) * Real.cos_sq_add_sin_sq t
      have hle : |x 0| ≤ 4 / 5 := by
        have hn := norm_sq x
        rw [show x 3 = 0 by simp [hx, c3, AxisCircles.point], add_assoc (x 0 ^ 2), hsum,
          ← sq_abs (x 0)] at hn
        nlinarith [norm_nonneg x, abs_nonneg (x 0)]
      have hge : seam ≤ |x 0| := by rw [habs, seam]; nlinarith
      have hsur : x ∈ surface := ⟨by simp [hx, c3, AxisCircles.point],
        by rw [hsum, radiusSq_straight (by linarith) (by linarith)]⟩
      exact ⟨hsur, (mem_shell_iff hsur).2 ⟨hge, hle⟩⟩

end Lasagna.FoldModel

end
