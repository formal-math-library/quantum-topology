/-
Braids of the discs in the cables of the great circle.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Powers
import Canon.Lemmas.Manifold.PlaneBraidMotion
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.BallFree
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.BraidDots
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscCollar

/-!
# Braids of discs

A motion of the unit ball carries the discs of the strands to discs that move along a braid on the
way to the sphere.

## Main results

* `FurtherNotions.exists_discBraid`: the motion.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open Lasagna Lasagna.TubeNeck
open Knot.SphereTube (tube)

noncomputable section

namespace FurtherNotions

variable {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- The time at which a braid runs, as a function of the radius. -/
def braidClock (r : ℝ) : ℝ := (1 + Real.smoothTransition (4 * r - 5 / 2)) / 2

theorem contDiff_braidClock : ContDiff ℝ ∞ braidClock :=
  (contDiff_const.add (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _

theorem braidClock_mem (r : ℝ) : braidClock r ∈ Icc (1 / 2 : ℝ) 1 := by
  have h := Real.smoothTransition.nonneg (4 * r - 5 / 2)
  have h' := Real.smoothTransition.le_one (4 * r - 5 / 2)
  unfold braidClock
  constructor <;> linarith

theorem braidClock_of_le {r : ℝ} (h : r ≤ 5 / 8) : braidClock r = 1 / 2 := by
  rw [braidClock, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

theorem braidClock_of_ge {r : ℝ} (h : 7 / 8 ≤ r) : braidClock r = 1 := by
  rw [braidClock, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- **The motion of the discs along a braid.** -/
theorem exists_discBraid (b : CableBraid c) :
    ∃ (Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (δ : ℝ), 0 < δ ∧
      Manifold.IsSupportedFamily (Metric.ball 0 1) Θ ∧
      ∀ (a : Strand c) (z w : ℂ), ‖w - (b.perm.onStrands a).point‖ < δ →
        Θ 1 (discMap (z, w)) =
          discMap (z, w + (b.path a (braidClock ‖z‖) - (b.perm.onStrands a).point)) := by
  obtain ⟨hs, hends, hmem, hinj⟩ := b.isBraidPath
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t) / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun t ht => by
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨Φ, δ, hδ, hΦ, h⟩ := Manifold.exists_isSupportedFamily_braid (U := Metric.ball (0 : ℂ) 1)
    isOpen_ball (γ := fun (a : Strand c) t => b.path a ((1 + t) / 2))
    (fun a => (hs a).comp ((contDiff_const.add contDiff_id).div_const _))
    (fun a t ht => mem_ball_zero_iff.2 (hmem a _ (hI t ht)))
    fun t ht a a' e => hinj a a' _ (hI t ht) (Subsingleton.elim _ _) e
  obtain ⟨Θ, hΘ, hΘd⟩ := exists_discMotion hΦ (c := fun r => Real.smoothTransition (4 * r - 5 / 2))
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    (fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith))
    fun r hr => Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨Θ, δ, hδ, hΘ, fun a z w hw => ?_⟩
  have h0 : b.path a ((1 + 0) / 2) = a.point := by rw [add_zero, (hends a).1]
  have h1 : b.path a ((1 + 1) / 2) = (b.perm.onStrands a).point := by norm_num [(hends a).2]
  have hw' : ‖w - ((b.perm.onStrands a).point - a.point) - b.path a ((1 + 0) / 2)‖ < δ := by
    rw [h0]
    convert hw using 2
    ring
  have e1 := h a 1 ⟨zero_le_one, le_rfl⟩ _ hw'
  have e2 := h a (Real.smoothTransition (4 * ‖z‖ - 5 / 2))
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _ hw'
  rw [h1, h0, sub_add_cancel] at e1
  have e := hΘd z (w - ((b.perm.onStrands a).point - a.point))
  rw [e1, e2, h0] at e
  rw [e, braidClock]
  congr 2
  ring

/-- Maps which move the discs near one of them carry the framing. -/
theorem tangentMap_discField {f : Space → Space} {z w s : ℂ}
    (hf : DifferentiableAt ℝ f (discMap (z, w)))
    (h : ∀ᶠ w' in 𝓝 w, f (discMap (z, w')) = discMap (z, w' + s)) :
    tangentMap (𝓡 4) (𝓡 4) f (discField (z, w)) = discField (z, w + s) := by
  rw [tangentMap_euclidean_apply]
  refine Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq ?_)
  have h0 : ∀ v : ℂ, HasDerivAt (fun t : ℝ => v + t * Complex.I) Complex.I 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add v
  have hd : ∀ v : ℂ, HasDerivAt (fun t : ℝ => discMap (z, v + t * Complex.I))
      (fderiv ℝ discMap (z, v) (0, Complex.I)) 0 := fun v =>
    (contDiff_discMap.differentiable (by simp) (z, v)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) z).prodMk (h0 v)) (by simp)
  have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hd w) (by simp)
  refine h1.unique ((hd (w + s)).congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => w + t * Complex.I) (𝓝 0) (𝓝 w) := by
    simpa using (h0 w).continuousAt.tendsto
  filter_upwards [ht.eventually h] with t ht
  rw [Function.comp_apply, ht, add_right_comm]

/-- The discs of strands that move with the radius. -/
def movingDiscs (γ : Strand c → ℝ → ℂ) : Set Space :=
  {x | ∃ a : Strand c, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ x = discMap (z, γ a ‖z‖)}

/-- The framing of moving discs. -/
def movingNormal (γ : Strand c → ℝ → ℂ) : Set (TangentBundle (𝓡 4) Space) :=
  {v | ∃ a : Strand c, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ v = discField (z, γ a ‖z‖)}

variable {γ : Strand c → ℝ → ℂ}

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖(r * Complex.exp (t * Complex.I) : ℂ)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Moving discs outside radius `1/2`** are moving strands. -/
theorem mem_movingDiscs_iff (hγ : ∀ a, ∀ r ∈ Icc (0 : ℝ) 1, ‖γ a r‖ < 1) {x : Space}
    (hx : 1 / 2 ≤ ‖x‖) : x ∈ movingDiscs γ ↔ x ∈ strandCylinders (tube 0) γ := by
  constructor
  · rintro ⟨a, z, hz, rfl⟩
    have hw := hγ a _ ⟨norm_nonneg z, hz⟩
    have hz2 : 1 / 2 ≤ ‖z‖ := by
      by_contra h
      exact hx.not_gt (norm_discMap_lt_half (q := (z, _)) hw.le (not_le.1 h))
    exact ⟨a, z.arg, ‖z‖, ⟨hz2, hz⟩, (congrArg (fun y => discMap (y, γ a ‖z‖))
      (Complex.norm_mul_exp_arg_mul_I z).symm).trans (discMap_polar hw.le hz2 _)⟩
  · rintro ⟨a, t, r, hr, rfl⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    refine ⟨a, r * Complex.exp (t * Complex.I), (norm_polar hr0 t).trans_le hr.2, ?_⟩
    rw [norm_polar hr0]
    exact (discMap_polar (hγ a r ⟨hr0, hr.2⟩).le hr.1 t).symm

theorem mem_movingNormal_iff (hγ : ∀ a, ∀ r ∈ Icc (0 : ℝ) 1, ‖γ a r‖ < 1)
    {v : TangentBundle (𝓡 4) Space} (hv : 1 / 2 ≤ ‖v.proj‖) :
    v ∈ movingNormal γ ↔ v ∈ strandCylinderField (tube 0) γ := by
  constructor
  · rintro ⟨a, z, hz, rfl⟩
    have hw := hγ a _ ⟨norm_nonneg z, hz⟩
    have hz2 : 1 / 2 ≤ ‖z‖ := by
      by_contra h
      exact hv.not_gt (norm_discMap_lt_half (q := (z, _)) hw.le (not_le.1 h))
    refine ⟨a, z.arg, ‖z‖, ⟨hz2, hz⟩, (congrArg (fun y => discField (y, γ a ‖z‖))
      (Complex.norm_mul_exp_arg_mul_I z).symm).trans ?_⟩
    rw [radialField_eq]
    exact discField_polar hw hz2 a.1 _
  · rintro ⟨a, t, r, hr, rfl⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    refine ⟨a, r * Complex.exp (t * Complex.I), (norm_polar hr0 t).trans_le hr.2, ?_⟩
    rw [norm_polar hr0, radialField_eq]
    exact (discField_polar (hγ a r ⟨hr0, hr.2⟩) hr.1 a.1 t).symm

/-- Inside radius `1/2` the coordinate in the plane is at most `1/2`. -/
theorem norm_le_half {z w : ℂ} (hw : ‖w‖ ≤ 1) : ‖discMap (z, w)‖ ≤ 1 / 2 ↔ ‖z‖ ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra h'
    rw [norm_discMap hw (not_le.1 h').le] at h
    exact h' h
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (norm_discMap_lt_half (q := (z, w)) hw h).le
    · exact ((norm_discMap (q := (z, w)) hw h.ge).trans h).le

variable {γ' : Strand c → ℝ → ℂ}

/-- Inside radius `1/2` only the places of the strands there matter. -/
theorem mem_movingDiscs_of_eq (hγ : ∀ a, ∀ r ∈ Icc (0 : ℝ) 1, ‖γ a r‖ < 1)
    (h : ∀ a, ∀ r ≤ 1 / 2, γ a r = γ' a r) {x : Space} (hx : ‖x‖ ≤ 1 / 2) (hm : x ∈ movingDiscs γ) :
    x ∈ movingDiscs γ' := by
  obtain ⟨a, z, hz, rfl⟩ := hm
  exact ⟨a, z, hz, by rw [h a _ ((norm_le_half (hγ a _ ⟨norm_nonneg z, hz⟩).le).1 hx)]⟩

theorem mem_movingNormal_of_eq (hγ : ∀ a, ∀ r ∈ Icc (0 : ℝ) 1, ‖γ a r‖ < 1)
    (h : ∀ a, ∀ r ≤ 1 / 2, γ a r = γ' a r) {v : TangentBundle (𝓡 4) Space} (hv : ‖v.proj‖ ≤ 1 / 2)
    (hm : v ∈ movingNormal γ) : v ∈ movingNormal γ' := by
  obtain ⟨a, z, hz, rfl⟩ := hm
  exact ⟨a, z, hz, by rw [h a _ ((norm_le_half (hγ a _ ⟨norm_nonneg z, hz⟩).le).1 hv)]⟩

/-- The vector of `ℝ⁴` of a velocity on the sphere. -/
theorem sphereVec_of_curve {g : ℝ → sphere (0 : Space) 1} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g t) {u : Space}
    (h : HasDerivAt (fun s => (g s : Space)) u t) (r : ℝ) :
    sphereVec ⟨g t, r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ)⟩ = r • u :=
  congrArg (fun w : TangentBundle (𝓡 4) Space => (w.2 : Space))
    (tangentMap_sphereMap_of_curve Ball.standard hg h r)

/-- Maps which carry one curve on small spheres to another carry the bases of the collars. -/
theorem map_collarFrame {f : Space → Space} {g g' : ℝ → sphere (0 : Space) 1} {t ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) (5 / 8)) (hf : DifferentiableAt ℝ f (ρ • (g' t : Space)))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g t) (hg' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g' t)
    (h : ∀ r ∈ Icc (1 / 2 : ℝ) (5 / 8), ∀ s, f (r • (g' s : Space)) = r • (g s : Space)) (c : ℝ) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f)
      ((⟨ρ • (g' t : Space), (g' t : Space)⟩ : TangentBundle (𝓡 4) Space),
        (⟨ρ • (g' t : Space), ρ • sphereVec ⟨g' t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g' t (1 : ℝ)⟩⟩ :
          TangentBundle (𝓡 4) Space)) =
      ((⟨ρ • (g t : Space), (g t : Space)⟩ : TangentBundle (𝓡 4) Space),
        (⟨ρ • (g t : Space), ρ • sphereVec ⟨g t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ)⟩⟩ :
          TangentBundle (𝓡 4) Space)) := by
  have : Fact (Module.finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : ∀ {g : ℝ → sphere (0 : Space) 1}, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g t →
      HasDerivAt (fun s => (g s : Space)) (deriv (fun s => (g s : Space)) t) t := fun hg => by
    have h := ((contMDiff_coe_sphere (m := ∞) (E := Space) (n := 3)).mdifferentiableAt
      (by simp)).comp t hg
    exact h.differentiableAt.hasDerivAt
  have hpt := h ρ ⟨hρ.1.le, hρ.2.le⟩ t
  have hr : ∀ x : Space, HasDerivAt (fun r : ℝ => r • x) x ρ := fun x => by
    simpa using (hasDerivAt_id ρ).smul_const x
  have h1 := (hf.hasFDerivAt.comp_hasDerivAt_of_eq ρ (hr _) rfl).unique
    ((hr (g t)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr using h r ⟨hr.1.le, hr.2.le⟩ t))
  have h2 := (hf.hasFDerivAt.comp_hasDerivAt_of_eq t ((hd hg').const_smul ρ) rfl).unique
    (((hd hg).const_smul ρ).congr_of_eventuallyEq
      (Eventually.of_forall fun s => h ρ ⟨hρ.1.le, hρ.2.le⟩ s))
  rw [sphereVec_of_curve hg (hd hg), sphereVec_of_curve hg' (hd hg'), Prod.map_apply,
    tangentMap_euclidean_apply, tangentMap_euclidean_apply]
  refine Prod.ext (Bundle.TotalSpace.ext hpt (heq_of_eq h1))
    (Bundle.TotalSpace.ext hpt (heq_of_eq ?_))
  rw [smul_comm ρ c, smul_comm ρ c, ← h2]
  exact map_smul _ _ _

/-- The collar of the discs carries the orientation of the cable. -/
theorem mem_frames_of_carrier_eq {V : Diagram (fun e : Empty => e.elim) (cable (tube 0) c)}
    {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h1 : r₀ < r₁)
    (hc : ∀ p ∈ (cable (tube 0) c).carrier, ∀ t ∈ Icc r₀ r₁, t • (p : Space) ∈ V.surface.carrier)
    {v : TangentBundle (𝓡 3) (sphere (0 : Space) 1)} (hv : v ∈ (cable (tube 0) c).tangents) {ρ : ℝ}
    (hρ : ρ ∈ Icc r₀ r₁)
    (h : ((⟨ρ • (v.proj : Space), (v.proj : Space)⟩ : TangentBundle (𝓡 4) Space),
      (⟨ρ • (v.proj : Space), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) Space)) ∈ V.surface.frames) :
    ((⟨r₀ • (v.proj : Space), (v.proj : Space)⟩ : TangentBundle (𝓡 4) Space),
      (⟨r₀ • (v.proj : Space), r₀ • sphereVec v⟩ : TangentBundle (𝓡 4) Space)) ∈
        V.surface.frames :=
  V.surface.cone_mem_frames h0 h1 hc hv hρ (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num) h r₀ ⟨le_rfl, h1.le⟩

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)

/-- **Braids fix the class of the discs.** -/
theorem totalMap_discs {W : Diagram (fun e : Empty => e.elim) (cable (tube 0) c)}
    (hW : W.surface.carrier = discSet c) (hWn : W.surface.normal = discNormal c) {b : CableBraid c}
    {E : Diagram (fun _ : Unit => cable (tube 0) c) (cable (tube 0) c)}
    (hE : E.IsBraid (tube 0) b) :
    A.totalMap E (ballFreeClass A W) = ballFreeClass A W := by
  obtain ⟨Θ, δ, hδ, hΘ, hΘd⟩ := exists_discBraid b
  obtain ⟨W', hW'c, hW'f, hW'n, hW'⟩ := exists_movedDiagram A W hΘ
  let μ : Strand c → ℝ → ℂ := fun a r => b.path a (braidClock r)
  let κ : Strand c → ℝ → ℂ := fun a _ => a.point
  have hμ : ∀ a, ∀ r ∈ Icc (0 : ℝ) 1, ‖μ a r‖ < 1 := fun a r _ =>
    b.isBraidPath.2.2.1 a _ (braidClock_mem r)
  have hκ : ∀ a, ∀ r ∈ Icc (0 : ℝ) 1, ‖κ a r‖ < 1 := fun a _ _ => norm_point_lt_one a
  have hWκ : W.surface.carrier = movingDiscs κ := hW
  have hWκn : W.surface.normal = movingNormal κ := hWn
  have hself : ∀ a, ‖(b.perm.onStrands a).point - (b.perm.onStrands a).point‖ < δ := fun a => by
    rwa [sub_self, norm_zero]
  have hΘz : ∀ (a : Strand c) (z : ℂ),
      Θ 1 (discMap (z, (b.perm.onStrands a).point)) = discMap (z, μ a ‖z‖) := fun a z => by
    rw [hΘd a z _ (hself a), add_sub_cancel]
  have hΘn : ∀ (a : Strand c) (z : ℂ), tangentMap (𝓡 4) (𝓡 4) (Θ 1)
      (discField (z, (b.perm.onStrands a).point)) = discField (z, μ a ‖z‖) := fun a z => by
    rw [tangentMap_discField (s := μ a ‖z‖ - (b.perm.onStrands a).point)
      ((hΘ.contDiff 1).differentiable (by simp) _), add_sub_cancel]
    filter_upwards [Metric.ball_mem_nhds _ hδ] with w hw
    exact hΘd a z w (by rwa [mem_ball_iff_norm] at hw)
  have hW'μ : W'.surface.carrier = movingDiscs μ := by
    rw [hW'c, hW]
    ext x
    constructor
    · rintro ⟨_, ⟨a', z, hz, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := b.perm.onStrands.surjective a'
      exact ⟨a, z, hz, hΘz a z⟩
    · rintro ⟨a, z, hz, rfl⟩
      exact ⟨_, ⟨b.perm.onStrands a, z, hz, rfl⟩, hΘz a z⟩
  have hW'μn : W'.surface.normal = movingNormal μ := by
    rw [hW'n, hWn]
    ext x
    constructor
    · rintro ⟨_, ⟨a', z, hz, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := b.perm.onStrands.surjective a'
      exact ⟨a, z, hz, hΘn a z⟩
    · rintro ⟨a, z, hz, rfl⟩
      exact ⟨_, ⟨b.perm.onStrands a, z, hz, rfl⟩, hΘn a z⟩
  have hends := b.isBraidPath.2.1
  have hμb : IsBraidPath b.perm μ := by
    refine ⟨fun a => (b.isBraidPath.1 a).comp contDiff_braidClock, fun a => ⟨?_, ?_⟩,
      fun a r hr => hμ a r ⟨by linarith [hr.1], hr.2⟩,
      fun a a' r _ hi => b.isBraidPath.2.2.2 a a' _ (braidClock_mem r) hi⟩
    · exact (congrArg (b.path a) (braidClock_of_le (by norm_num))).trans (hends a).1
    · exact (congrArg (b.path a) (braidClock_of_ge (by norm_num))).trans (hends a).2
  have hμ0 : ∀ a, ∀ r ≤ 5 / 8, μ a r = a.point := fun a r hr =>
    (congrArg (b.path a) (braidClock_of_le hr)).trans (hends a).1
  have hκμ : ∀ a, ∀ r ≤ 1 / 2, κ a r = μ a r := fun a r hr => (hμ0 a r (by linarith)).symm
  have hcurve : ∀ (a : Strand c) (t : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve (tube 0) a) t := fun a t =>
    (Knot.Tube.contMDiff_comp_curve (c₁ := fun t => a.direction * t) ((tube 0).contMDiff _)
      (contDiff_const.mul contDiff_id) contDiff_const).mdifferentiableAt (by simp)
  have hpolar : ∀ (a : Strand c) (s : ℝ), ∀ r ∈ Icc (1 / 2 : ℝ) (5 / 8),
      r • (strandCurve (tube 0) a s : Space) =
        discMap (r * Complex.exp ((a.direction * s : ℝ) * Complex.I), a.point) := fun a s r hr =>
    (discMap_polar (norm_point_lt_one a).le hr.1 _).symm
  have hWf : ∀ v ∈ (cable (tube 0) c).tangents, ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      ((⟨t • (v.proj : Space), (v.proj : Space)⟩ : TangentBundle (𝓡 4) Space),
        (⟨t • (v.proj : Space), t • sphereVec v⟩ : TangentBundle (𝓡 4) Space)) ∈
          W.surface.frames := fun v hv t ht => by
    obtain ⟨u, hu, hfr⟩ := (W.crosses_standard'.exists_centred one_pos fun p _ =>
      (one_smul ℝ p).symm).1 v hv
    exact W.surface.cone_mem_frames (by norm_num) (by norm_num)
      (fun p hp t ht => hW ▸ (smul_mem_discSet_iff ht).2 hp) hv ⟨by norm_num, le_rfl⟩ hu hfr t ht
  obtain ⟨V, hVc, hVn, hV⟩ := exists_innerPart A (b := ⟨1, κ, TwistModel.isBraidPath_const⟩) W
    (fun x hx => hWκ ▸ mem_movingDiscs_iff hκ hx) (fun v hv => hWκn ▸ mem_movingNormal_iff hκ hv)
    fun v hv => hWf v hv _ ⟨le_rfl, by norm_num⟩
  obtain ⟨V', hV'c, hV'n, hV'⟩ := exists_innerPart A (b := ⟨b.perm, μ, hμb⟩) W'
    (fun x hx => hW'μ ▸ mem_movingDiscs_iff hμ hx) (fun v hv => hW'μn ▸ mem_movingNormal_iff hμ hv)
    fun v hv => by
      refine mem_frames_of_carrier_eq (r₁ := 5 / 8) (ρ := 9 / 16) (by norm_num) (by norm_num)
        (fun p hp t ht => ?_) hv ⟨by norm_num, by norm_num⟩ ?_
      · obtain ⟨a, s, rfl⟩ := (mem_cable_carrier_iff _ _).1 hp
        rw [hW'μ, hpolar a s t ht]
        have hn := norm_polar (by linarith [ht.1] : 0 ≤ t) (a.direction * s)
        exact ⟨a, _, hn.trans_le (by linarith [ht.2]), by rw [hn, hμ0 a t ht.2]⟩
      · obtain ⟨a, t, r, hr, rfl⟩ := hv
        rw [hW'f]
        refine (map_collarFrame (g := strandCurve (tube 0) a)
          (g' := strandCurve (tube 0) (b.perm.onStrands a)) (ρ := 9 / 16)
          ⟨by norm_num, by norm_num⟩ ((hΘ.contDiff 1).differentiable (by simp) _) (hcurve a t)
          (hcurve _ t) ?_ r) ▸
          mem_image_of_mem _ (hWf _ ⟨b.perm.onStrands a, t, r, hr, rfl⟩ (9 / 16)
            ⟨by norm_num, by norm_num⟩)
        intro ρ hρ s
        rw [hpolar a s ρ hρ, hpolar _ s ρ hρ, hΘz, CablePerm.direction_onStrands,
          norm_polar (by linarith [hρ.1]), hμ0 a ρ hρ.2]
  have hhalf : ∀ x : Space, ‖x‖ ≤ 1 → ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hVV' : ballFreeClass A V = ballFreeClass A V' := by
    refine ballFreeClass_eq A (Set.ext fun x => ?_) (Set.ext fun v => ?_) fun x hx => ?_
    · rw [hVc, hV'c, hWκ, hW'μ]
      exact and_congr_right fun hx => ⟨mem_movingDiscs_of_eq hκ hκμ (hhalf x hx),
        mem_movingDiscs_of_eq hμ (fun a r hr => (hκμ a r hr).symm) (hhalf x hx)⟩
    · rw [hVn, hV'n, hWκn, hW'μn]
      exact and_congr_right fun hx => ⟨mem_movingNormal_of_eq hκ hκμ (hhalf _ hx),
        mem_movingNormal_of_eq hμ (fun a r hr => (hκμ a r hr).symm) (hhalf _ hx)⟩
    · obtain ⟨hx1, hx⟩ := (hVc x).1 hx
      rw [hW] at hx
      obtain ⟨a, z, hz, e⟩ := hx
      have hp := (norm_point_lt_one a).le
      have hz2 : ‖z‖ ≤ 1 / 2 := (norm_le_half hp).1 (e ▸ hhalf x hx1)
      refine ⟨(fun w => (2 : ℝ) • discMap (w, a.point)) '' closedBall 0 (1 / 2), ?_,
        (convex_closedBall _ _).isPreconnected.image _ (Continuous.continuousOn ?_),
        ⟨z, mem_closedBall_zero_iff.2 hz2, ?_⟩, tube 0 a.1 (0, a.point),
        (mem_cable_carrier_iff _ _).2 ⟨a, 0, by rw [strandCurve, mul_zero]⟩,
        (1 / 2 : ℝ) * Complex.exp ((0 : ℝ) * Complex.I), ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        have hw2 := (norm_le_half hp).2 (mem_closedBall_zero_iff.1 hw)
        refine (hVc _).2 ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          linarith
        · rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, hW]
          exact ⟨a, w, (mem_closedBall_zero_iff.1 hw).trans (by norm_num), rfl⟩
      · exact (contDiff_discMap.continuous.comp
          (continuous_id.prodMk continuous_const)).const_smul (2 : ℝ)
      · show (2 : ℝ) • discMap (z, a.point) = x
        rw [← e, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      · exact mem_closedBall_zero_iff.2 (norm_polar (by norm_num) 0).le
      · show (2 : ℝ) • discMap _ = _
        rw [discMap_polar hp le_rfl, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
        rfl
  have h1 : ballFreeClass A W = ballFreeClass A V := by
    obtain ⟨I, hIb, hIS⟩ := Shape.exists_strandDiagram (tube 0) (r := 1 / 2)
      ⟨by norm_num, by norm_num⟩ (Shape.constPath c) (fun _ => contDiff_const) (Equiv.refl _)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl)
      fun _ _ _ _ hi h => Strand.point_injective hi h
    rw [hV I (Shape.isBraid_of_hasShape (tube 0) ⟨1, κ, TwistModel.isBraidPath_const⟩ hIb hIS),
      A.totalMap_eq_id ⟨by norm_num, by norm_num⟩ I hIb hIS, LinearMap.id_apply]
  have hval : A.SameBraidValue (tube 0) b.path μ := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (1 / 2 : ℝ) 1,
        (1 - s) * r + s * braidClock r ∈ Icc (1 / 2 : ℝ) 1 := fun s hs r hr =>
      (convex_Icc _ _) hr (braidClock_mem r) (by linarith [hs.2]) hs.1 (by ring)
    refine Theory.sameBraidValue_of_homotopy b.isBraidPath hμb
      (fun s r a => b.path a ((1 - s) * r + s * braidClock r))
      (continuous_pi fun a => (b.isBraidPath.1 a).continuous.comp
        (((continuous_const.sub continuous_fst).mul continuous_snd).add
          (continuous_fst.mul (contDiff_braidClock.continuous.comp continuous_snd))))
      (fun s hs r hr => b.isBraidPath.mem_strandConfigurations (hseg s hs r hr))
      (fun s _ a => ⟨?_, ?_⟩) (fun r _ a => by simp) fun r _ a => by simp [μ]
    · rw [braidClock_of_le (by norm_num), ← add_mul, sub_add_cancel, one_mul, (hends a).1]
    · rw [braidClock_of_ge (by norm_num), ← add_mul, sub_add_cancel, one_mul, (hends a).2]
  obtain ⟨E', hE'⟩ := hμb.exists_isBraidDiagram (tube 0)
  rw [Theory.totalMap_eq_of_sameBraidValue (b' := ⟨b.perm, μ, hμb⟩) hval hE
    (IsBraidDiagram.isBraid (b := ⟨b.perm, μ, hμb⟩) hE')]
  conv_lhs => rw [h1, hVV']
  exact (hV' E' (IsBraidDiagram.isBraid (b := ⟨b.perm, μ, hμb⟩) hE')).symm.trans hW'

end FurtherNotions

end
