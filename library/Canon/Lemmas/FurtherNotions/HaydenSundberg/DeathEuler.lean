/-
The Euler characteristic of the death of a circle.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.Movie
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Canon.Lemmas.SingularHomology.EulerParts

/-!
# A death has Euler characteristic one

The surface of a death is the cylinder over the link that remains and the circles that shrink.  On
a smooth surface they shrink to a point, so they form a disc.

## Main definitions

* `FurtherNotions.HaydenSundberg.IsDying`: the only change in a cobordism is the death of a circle.

## Main results

* `FurtherNotions.HaydenSundberg.IsDying.nonempty_homeomorph_piece`: the circles form a disc.
* `FurtherNotions.HaydenSundberg.eulerCharacteristic_of_isDeathStep`.
-/

open AlgebraicTopology Diagram Filter Knot Metric Set Topology
open Knot.SeifertAlgorithm (lift vertProj_lift lift_apply_two lift_vertProj)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

variable {n m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {E : LinkCobordism L M} {c : EuclideanSpace ℝ (Fin 2)} {r h τ : ℝ} {ρ : ℝ → ℝ}

/-- The levels of the cobordism `E` are its last link and, up to the time `τ`, the circle of
squared radius `ρ t` about `c` at the height `h`, inside the cylinder over a disc. -/
structure IsDying (E : LinkCobordism L M) (c : EuclideanSpace ℝ (Fin 2)) (r h τ : ℝ)
    (ρ : ℝ → ℝ) : Prop where
  /-- The disc is not a point. -/
  radius_pos : 0 < r
  /-- The circle dies at a time within the slab. -/
  time_mem : τ ∈ Ioo (0 : ℝ) 1
  /-- The last link misses the cylinder over the disc. -/
  missed : ∀ x ∈ M.carrier, x ∉ vertCylinder (closedBall c r)
  /-- The levels of the surface. -/
  level : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔
    x ∈ M.carrier ∨ x ∈ vertCylinder (closedBall c r) ∧ x 2 = h ∧ ‖vertProj x - c‖ ^ 2 = ρ t
  /-- The circle lies inside the disc before its death. -/
  before : ∀ t ∈ Icc (0 : ℝ) 1, t < τ → 0 < ρ t ∧ ρ t < r ^ 2
  /-- No circle is left afterwards. -/
  after : ∀ t ∈ Icc (0 : ℝ) 1, τ < t → ρ t < 0

/-- The cobordism of a death step has this form. -/
theorem exists_isDying {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (hs : IsDeathStep F G E s) :
    ∃ c r h τ ρ, IsDying E c r h τ ρ := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hs
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1 : ∀ x, (x, 1) ∈ E.carrier ↔ x ∈ G.link.carrier := fun x => by
    obtain ⟨ε, hε, h⟩ := E.top'
    exact (h 1 (by linarith)).1 x
  have hd : ∀ x ∈ G.link.carrier, x ∉ vertCylinder (closedBall c r) := fun x hx hc => by
    have := ((hin 1 i1 x hc).1 ((h1 x).2 hx)).2
    linarith [sq_nonneg ‖vertProj x - c‖, (hρ 1 i1).2 hτ1]
  refine ⟨c, r, h, τ, ρ, hr, ⟨hτ0, hτ1⟩, hd, fun t ht x => ?_, fun t ht => (hρ t ht).1,
    fun t ht => (hρ t ht).2⟩
  by_cases hx : x ∈ vertCylinder (closedBall c r)
  · rw [hin t ht x hx, or_iff_right fun hG => hd x hG hx, and_iff_right hx]
  · rw [hout t ht x hx, or_iff_left fun hc => hx hc.1, ← h1, hout 1 i1 x hx]

namespace IsDying

/-- The piece of the surface over the disc. -/
def piece (E : LinkCobordism L M) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p ∈ E.surface | p.1 ∈ vertCylinder (closedBall c r)}

/-- The piece of the surface over a closed disc is compact. -/
theorem isCompact_piece (E : LinkCobordism L M) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsCompact (piece E c r) :=
  E.isCompact'.inter_right
    (isClosed_closedBall.preimage (vertProjL.continuous.comp continuous_fst))

/-- The point of the unit disc that corresponds to the point `p` of the piece: its direction from
the centre, at a distance from `0` that measures the time left. -/
def polar (c : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((τ - p.2) / τ / ‖vertProj p.1 - c‖) • (vertProj p.1 - c)

variable (hE : IsDying E c r h τ ρ)
include hE

/-- The piece over the disc consists of the points at the height `h` whose squared distance from the
axis over `c` is the value of `ρ` at their time. -/
theorem mem_piece_iff {p : EuclideanSpace ℝ (Fin 3) × ℝ} : p ∈ piece E c r ↔
    p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ vertCylinder (closedBall c r) ∧ p.1 2 = h ∧
      ‖vertProj p.1 - c‖ ^ 2 = ρ p.2 := by
  constructor
  · rintro ⟨⟨hp, ht⟩, hc⟩
    exact ⟨ht, ((hE.level p.2 ht p.1).1 hp).resolve_left fun hM => hE.missed _ hM hc⟩
  · rintro ⟨ht, hp⟩
    exact ⟨⟨(hE.level p.2 ht p.1).2 (.inr hp), ht⟩, hp.1⟩

/-- No point of the piece over the disc is later than the time `τ`. -/
theorem snd_le {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ piece E c r) : p.2 ≤ τ := by
  obtain ⟨ht, -, -, h⟩ := hE.mem_piece_iff.1 hp
  by_contra hlt
  linarith [hE.after _ ht (not_le.1 hlt), sq_nonneg ‖vertProj p.1 - c‖]

/-- A point at the right distance from the centre lies on the piece. -/
theorem lift_mem_piece {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : ρ t ≤ r ^ 2)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ^ 2 = ρ t) : (lift (c + v) h, t) ∈ piece E c r := by
  refine hE.mem_piece_iff.2 ⟨ht, ?_, lift_apply_two _ _, by
    rw [vertProj_lift, add_sub_cancel_left, hv]⟩
  show vertProj (lift (c + v) h) ∈ closedBall c r
  rw [vertProj_lift, mem_closedBall_iff_norm, add_sub_cancel_left,
    ← sq_le_sq₀ (norm_nonneg _) hE.radius_pos.le, hv]
  exact hr

/-- The circle reaches the time of its death. -/
theorem exists_mem_piece : ∃ p ∈ piece E c r, p.2 = τ := by
  have hcl : IsClosed (Prod.snd '' piece E c r) :=
    ((isCompact_piece E c r).image continuous_snd).isClosed
  have hsub : Ico 0 τ ⊆ Prod.snd '' piece E c r := fun t ht => by
    have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hE.time_mem.2.le⟩
    obtain ⟨h0, hr⟩ := hE.before t hI ht.2
    exact ⟨_, hE.lift_mem_piece hI hr.le (v := EuclideanSpace.single 0 (Real.sqrt (ρ t))) (by
      rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0.le]), rfl⟩
  have hmem : τ ∈ closure (Ico 0 τ) := by
    rw [closure_Ico hE.time_mem.1.ne]
    exact ⟨hE.time_mem.1.le, le_rfl⟩
  obtain ⟨p, hp, h⟩ := hcl.closure_subset_iff.2 hsub hmem
  exact ⟨p, hp, h⟩

/-- At the time of its death the circle is a point.  For the time has a maximum there; if the
distance from the centre were positive, then along a radius the time would take one value at two
distances. -/
theorem rho_time : ρ τ = 0 := by
  obtain ⟨p, hp, hpt⟩ := hE.exists_mem_piece
  obtain ⟨-, hc, -, hn⟩ := hE.mem_piece_iff.1 hp
  by_contra hne
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := E.exists_chart' p hp.1.1
  rw [hpt] at hn
  have hsm : ContDiffAt ℝ ∞ φ q := (hφ.2.1 q hq).contDiffAt (hφ.1.mem_nhds hq)
  -- near `q` the parametrization has its values in the piece
  have hnear : ∀ᶠ q' in 𝓝 q, φ q' ∈ piece E c r := by
    obtain ⟨U, hU, he⟩ := hφ.2.2.2.1 V subset_rfl hφ.1
    have h2 : ∀ᶠ q' in 𝓝 q, (φ q').1 ∉ M.carrier :=
      (continuous_fst.continuousAt.comp hsm.continuousAt).eventually
        (M.isCompact_carrier.isClosed.isOpen_compl.mem_nhds fun hM => hE.missed _ hM hc)
    have h3 : ∀ᶠ q' in 𝓝 q, (φ q').2 ∈ Icc (0 : ℝ) 1 :=
      (continuous_snd.continuousAt.comp hsm.continuousAt).eventually (by
        show Icc (0 : ℝ) 1 ∈ 𝓝 (φ q).2
        rw [hpt]
        exact Icc_mem_nhds hE.time_mem.1 hE.time_mem.2)
    filter_upwards [hφ.1.mem_nhds hq, h2, h3] with q' h1 h2 h3
    have h4 : φ q' ∈ E.carrier ∩ U := he ▸ mem_image_of_mem φ h1
    exact hE.mem_piece_iff.2 ⟨h3, ((hE.level _ h3 _).1 h4.1).resolve_left h2⟩
  -- the tangent plane is horizontal
  set D := fderiv ℝ φ q with hD
  have hD' : HasFDerivAt φ D q := (hsm.differentiableAt (by simp)).hasFDerivAt
  have ht0 : ∀ v, (D v).2 = 0 := fun v => by
    have h1 : HasFDerivAt (fun q' => (φ q').2) ((ContinuousLinearMap.snd ℝ _ ℝ).comp D) q :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q hD'
    have h2 : IsLocalMax (fun q' => (φ q').2) q :=
      hnear.mono fun q' h => (hE.snd_le h).trans_eq hpt.symm
    exact DFunLike.congr_fun (h2.hasFDerivAt_eq_zero h1) v
  have hh0 : ∀ v, (D v).1 2 = 0 := fun v => by
    have h1 : HasFDerivAt (fun q' => (φ q').1 2)
        (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ _ ℝ)).comp D) q :=
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt.comp q hD'
    have h2 : (fun q' => (φ q').1 2) =ᶠ[𝓝 q] fun _ => h :=
      hnear.mono fun q' h => (hE.mem_piece_iff.1 h).2.2.1
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const h q).congr_of_eventuallyEq h2)) v
  let A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v => ((D v).1 0, (D v).1 1)
      map_add' := fun v w => by simp
      map_smul' := fun a v => by simp }
  have hA : Function.Surjective A := by
    refine LinearMap.surjective_of_injective ((injective_iff_map_eq_zero A).2 fun v hv => ?_)
    refine (injective_iff_map_eq_zero D).1 (hφ.injective_fderiv hq) v (Prod.ext ?_ (ht0 v))
    ext i
    fin_cases i
    · exact congrArg Prod.fst hv
    · exact congrArg Prod.snd hv
    · exact hh0 v
  -- a line in the plane along which the distance from the centre grows
  obtain ⟨v, hv⟩ := hA ((φ q).1 0 - c 0, (φ q).1 1 - c 1)
  have hline : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hl0 : q + (0 : ℝ) • v = q := by simp
  have hφl : HasDerivAt (fun s : ℝ => φ (q + s • v)) (D v) 0 :=
    (hl0.symm ▸ hD' : HasFDerivAt φ D (q + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
  have hcoord : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (φ (q + s • v)).1 i) ((D v).1 i) 0 := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp_hasDerivAt 0 hφl
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖vertProj x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [vertProj]
  let U : ℝ → ℝ := fun s => ‖vertProj (φ (q + s • v)).1 - c‖ ^ 2
  have hU : HasDerivAt U (2 * ρ τ) 0 := by
    have h1 := (((hcoord 0).sub_const (c 0)).pow 2).add (((hcoord 1).sub_const (c 1)).pow 2)
    have h2 : (D v).1 0 = (φ q).1 0 - c 0 := congrArg Prod.fst hv
    have h3 : (D v).1 1 = (φ q).1 1 - c 1 := congrArg Prod.snd hv
    rw [h2, h3, hl0] at h1
    refine (h1.congr_of_eventuallyEq (.of_forall fun s => hsq _)).congr_deriv ?_
    rw [← hn, hsq]
    push_cast
    ring
  have hU0 : U 0 = ρ τ := by simp only [U, hl0, hn]
  have hpos : 0 < ρ τ := (hn ▸ sq_nonneg _).lt_of_ne' hne
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), q + s • v ∈ V ∧ φ (q + s • v) ∈ piece E c r ∧
      (s ≠ 0 → 0 < slope U 0 s) := by
    have hlim : Tendsto (fun s : ℝ => q + s • v) (𝓝 0) (𝓝 q) := by
      simpa using hline.continuousAt.tendsto
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < slope U 0 s :=
      (hasDerivAt_iff_tendsto_slope.1 hU).eventually (eventually_gt_nhds (by linarith))
    filter_upwards [hlim.eventually (hφ.1.mem_nhds hq), hlim.eventually hnear,
      eventually_nhdsWithin_iff.1 h1] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hin : ∀ s ∈ Icc (-(e / 2)) (e / 2), q + s • v ∈ V ∧ φ (q + s • v) ∈ piece E c r ∧
      (s ≠ 0 → 0 < slope U 0 s) := fun s hs => hball s (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  -- the time along this line takes a value on either side of `0`
  let T : ℝ → ℝ := fun s => (φ (q + s • v)).2
  have hT : ContinuousOn T (Icc (-(e / 2)) (e / 2)) := continuous_snd.comp_continuousOn
    (hφ.2.1.continuousOn.comp (by fun_prop) fun s hs => (hin s hs).1)
  have hT0 : T 0 = τ := by simp only [T, hl0, hpt]
  have hTU : ∀ s ∈ Icc (-(e / 2)) (e / 2), ρ (T s) = U s := fun s hs =>
    (hE.mem_piece_iff.1 (hin s hs).2.1).2.2.2.symm
  have hlt : ∀ s ∈ Icc (-(e / 2)) (e / 2), s ≠ 0 → T s < τ := fun s hs h0 => by
    refine (hE.snd_le (hin s hs).2.1).lt_of_ne fun hs' => ?_
    have h1 := (hin s hs).2.2 h0
    have h2 : U s = U 0 := by rw [← hTU s hs, hU0]; exact congrArg ρ hs'
    rw [slope_def_field, h2, sub_self, zero_div] at h1
    exact lt_irrefl _ h1
  have hm : max (T (e / 2)) (T (-(e / 2))) < τ :=
    max_lt (hlt (e / 2) ⟨by linarith, le_rfl⟩ (by linarith))
      (hlt (-(e / 2)) ⟨le_rfl, by linarith⟩ (by linarith))
  obtain ⟨s, hs, hsm⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ e / 2)
    (hT.mono (Icc_subset_Icc_left (by linarith)))
    ⟨le_max_left _ (T (-(e / 2))), hT0.symm ▸ hm.le⟩
  obtain ⟨u, hu, hum⟩ := intermediate_value_Icc (by linarith : -(e / 2) ≤ (0 : ℝ))
    (hT.mono (Icc_subset_Icc_right (by linarith)))
    ⟨le_max_right (T (e / 2)) _, hT0.symm ▸ hm.le⟩
  have hs' : s ∈ Icc (-(e / 2)) (e / 2) := ⟨by linarith [hs.1], hs.2⟩
  have hu' : u ∈ Icc (-(e / 2)) (e / 2) := ⟨hu.1, by linarith [hu.2]⟩
  have hs0 : s ≠ 0 := fun h0 => hm.ne (by rw [← hsm, h0, hT0])
  have hu0 : u ≠ 0 := fun h0 => hm.ne (by rw [← hum, h0, hT0])
  have h1 := (hin s hs').2.2 hs0
  have h2 := (hin u hu').2.2 hu0
  have h3 : U s = U u := by rw [← hTU s hs', ← hTU u hu', hsm, hum]
  rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right (hs.1.lt_of_ne' hs0)] at h1
  rw [slope_def_field, sub_zero, div_pos_iff] at h2
  rcases h2 with h2 | h2
  · linarith [hu.2, h2.2]
  · linarith [h2.1]

/-- A point of the piece lies over the centre of the disc exactly at the time `τ`. -/
theorem vertProj_eq_iff_snd_eq {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ piece E c r) :
    vertProj p.1 = c ↔ p.2 = τ := by
  obtain ⟨ht, -, -, hn⟩ := hE.mem_piece_iff.1 hp
  constructor
  · intro h0
    rw [h0, sub_self, norm_zero, zero_pow two_ne_zero] at hn
    by_contra hne
    exact (hE.before _ ht ((hE.snd_le hp).lt_of_ne hne)).1.ne hn
  · intro h0
    rw [h0, hE.rho_time, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hn
    exact hn

/-- The image of a point of the piece under `polar` has the norm `(τ - t) / τ`, where `t` is its
time. -/
theorem norm_polar {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ piece E c r) :
    ‖polar c τ p‖ = (τ - p.2) / τ := by
  have h0 : 0 ≤ (τ - p.2) / τ := div_nonneg (sub_nonneg.2 (hE.snd_le hp)) hE.time_mem.1.le
  by_cases hc : vertProj p.1 = c
  · simp [polar, hc, (hE.vertProj_eq_iff_snd_eq hp).1 hc]
  · have h1 : ‖vertProj p.1 - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hc)
    rw [polar, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h1, Real.norm_of_nonneg h0]

/-- The map `polar` is continuous on the piece. -/
theorem continuous_polar : Continuous fun p : piece E c r => polar c τ p := by
  have h2 : Continuous fun p : piece E c r => (τ - p.1.2) / τ := by fun_prop
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hc : vertProj p.1.1 = c
  · have h0 : polar c τ p = 0 := by simp [polar, hc]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    refine (h2.tendsto' p 0 ?_).congr fun p => (hE.norm_polar p.2).symm
    rw [(hE.vertProj_eq_iff_snd_eq p.2).1 hc, sub_self, zero_div]
  · have h1 : Continuous fun p : piece E c r => vertProj p.1.1 - c :=
      (vertProjL.continuous.comp (continuous_fst.comp continuous_subtype_val)).sub continuous_const
    exact (h2.continuousAt.div h1.norm.continuousAt
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hc))).smul h1.continuousAt

/-- The map `polar` is injective on the piece. -/
theorem injOn_polar : InjOn (polar c τ) (piece E c r) := by
  intro p hp p' hp' he
  have hτ := hE.time_mem.1
  have ht : p.2 = p'.2 := by
    have h1 := congrArg norm he
    rw [hE.norm_polar hp, hE.norm_polar hp', div_left_inj' hτ.ne'] at h1
    linarith
  obtain ⟨hI, -, h2, hn⟩ := hE.mem_piece_iff.1 hp
  obtain ⟨-, -, h2', hn'⟩ := hE.mem_piece_iff.1 hp'
  have hv : vertProj p.1 = vertProj p'.1 := by
    by_cases hc : vertProj p.1 = c
    · rw [hc, (hE.vertProj_eq_iff_snd_eq hp').2 (ht ▸ (hE.vertProj_eq_iff_snd_eq hp).1 hc)]
    · have h1 : ‖vertProj p.1 - c‖ = ‖vertProj p'.1 - c‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hn, hn', ht]
      have h3 : ‖vertProj p.1 - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hc)
      have h4 : τ - p.2 ≠ 0 := fun h4 => hc ((hE.vertProj_eq_iff_snd_eq hp).2 (by linarith))
      rw [polar, polar, ← h1, ← ht] at he
      exact sub_left_injective (smul_right_injective _ (div_ne_zero (div_ne_zero h4 hτ.ne') h3) he)
  refine Prod.ext ?_ ht
  rw [← lift_vertProj p.1, ← lift_vertProj p'.1, hv, h2, h2']

/-- The map `polar` takes every value in the closed unit disc on the piece. -/
theorem surjOn_polar : SurjOn (polar c τ) (piece E c r) (closedBall 0 1) := by
  intro w hw
  have hτ := hE.time_mem.1
  rw [mem_closedBall_zero_iff] at hw
  have h0 := norm_nonneg w
  have hI : τ * (1 - ‖w‖) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith [hE.time_mem.2]⟩
  rcases h0.eq_or_lt with hw0 | hw0
  · have hp : (lift (c + 0) h, τ) ∈ piece E c r :=
      hE.lift_mem_piece ⟨hτ.le, hE.time_mem.2.le⟩ (hE.rho_time.trans_le (sq_nonneg r)) (by
        rw [norm_zero, zero_pow two_ne_zero, hE.rho_time])
    refine ⟨_, hp, (norm_eq_zero.1 ?_).trans (norm_eq_zero.1 hw0.symm).symm⟩
    rw [hE.norm_polar hp, sub_self, zero_div]
  · obtain ⟨hρ, hr⟩ := hE.before _ hI (by nlinarith)
    set a := Real.sqrt (ρ (τ * (1 - ‖w‖))) / ‖w‖ with ha
    have ha0 : 0 < a := div_pos (Real.sqrt_pos.2 hρ) hw0
    refine ⟨_, hE.lift_mem_piece hI hr.le (v := a • w) ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ha0.le, ha, div_mul_cancel₀ _ hw0.ne', Real.sq_sqrt hρ.le]
    · rw [polar, vertProj_lift, add_sub_cancel_left, smul_smul, norm_smul,
        Real.norm_of_nonneg ha0.le]
      convert one_smul ℝ w using 2
      field_simp
      ring

/-- **The circles form a disc.** -/
theorem nonempty_homeomorph_piece :
    Nonempty (piece E c r ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hmem : MapsTo (polar c τ) (piece E c r) (closedBall 0 1) := fun p hp => by
    rw [mem_closedBall_zero_iff, hE.norm_polar hp, div_le_one hE.time_mem.1]
    linarith [(hE.mem_piece_iff.1 hp).1.1]
  have := isCompact_iff_compactSpace.1 (isCompact_piece E c r)
  exact ⟨(hE.continuous_polar.subtype_mk fun p => hmem p.2).homeoOfEquivCompactToT2
    (f := (BijOn.mk hmem hE.injOn_polar hE.surjOn_polar).equiv _)⟩

/-- A cobordism whose only change is the death of a circle has Euler characteristic `1`. -/
theorem eulerCharacteristic_surface : eulerCharacteristic E.surface = 1 := by
  let W : Bool → Set E.surface := fun b =>
    cond b {z | z.1.1 ∈ vertCylinder (closedBall c r)} {z | z.1.1 ∈ M.carrier}
  have hclosed : ∀ b, IsClosed (W b) := by
    rintro (_ | _)
    · exact M.isCompact_carrier.isClosed.preimage (continuous_fst.comp continuous_subtype_val)
    · exact isClosed_closedBall.preimage
        (vertProjL.continuous.comp (continuous_fst.comp continuous_subtype_val))
  have hcompl : ∀ b, W b = (W !b)ᶜ := by
    have h1 : ∀ z : E.surface, z ∈ W true ↔ z ∉ W false := fun z =>
      ⟨fun h1 h2 => hE.missed _ h2 h1, fun h1 =>
        (((hE.level _ z.2.2 _).1 z.2.1).resolve_left h1).1⟩
    rintro (_ | _)
    · ext z
      rw [mem_compl_iff, Bool.not_false, h1, not_not]
    · ext z
      exact h1 z
  let eP : W true ≃ₜ piece E c r :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eC : W false ≃ₜ (LinkCobordism.cylinder M).surface :=
    { toFun := fun z => ⟨z.1.1, z.2, z.1.2.2⟩
      invFun := fun p => ⟨⟨p.1, (hE.level _ p.2.2 _).2 (.inl p.2.1), p.2.2⟩, p.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨eD⟩ := hE.nonempty_homeomorph_piece
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (W true) := (eP.trans eD).contractibleSpace
  obtain ⟨N, hN⟩ := (LinkCobordism.cylinder M).exists_isHomologyFinite_surface
  have hfin : ∀ b, IsHomologyFinite (W b) (N + 1) := by
    rintro (_ | _)
    · exact (hN.of_homeomorph eC.symm).mono (by omega)
    · exact isHomologyFinite_of_contractibleSpace.mono (by omega)
  rw [eulerCharacteristic_eq_sum_of_parts W (fun b => hcompl b ▸ (hclosed _).isOpen_compl)
    (fun b b' hb => by
      rw [Function.onFun, hcompl b, Bool.eq_not_of_ne hb, Bool.not_not]
      exact disjoint_compl_left)
    (eq_univ_of_forall fun z => mem_iUnion.2 <| by
      by_cases hz : z ∈ W true
      · exact ⟨true, hz⟩
      · exact ⟨false, by rw [hcompl]; exact hz⟩) hfin]
  rw [Fintype.sum_bool, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (W true),
    eulerCharacteristic_eq_of_homeomorph eC,
    (LinkCobordism.cylinder M).eulerCharacteristic_of_traced (fun _ => M)
      (fun i => (M.contDiff i).comp contDiff_snd) fun t _ x => Iff.rfl, add_zero]

end IsDying

/-- **The death of a circle has Euler characteristic `1`.** -/
theorem eulerCharacteristic_of_isDeathStep {X Y : Σ P : PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
    (hs : IsDeathStep F G E s) : eulerCharacteristic E.surface = 1 := by
  obtain ⟨c, r, h, τ, ρ, hE⟩ := exists_isDying hs
  exact hE.eulerCharacteristic_surface

end FurtherNotions.HaydenSundberg

end
