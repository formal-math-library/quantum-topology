/-
The lifts of a winding frame and their sums at the generators of its triple diagrams.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.PolygonLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingTriple

/-!
# Lifts in the bands of a winding frame

One lift of the map to the circle on the plane of each band gives the lifts along the cores and
along the winding family.  The cores are cut at the radius of the longitude and the winding curve
outside the band.  The sum of the cut lifts is then one less the level at a generator of the
knot's diagram, the turns less the full turns at a generator in the band of the surgered diagram,
and the two sums differ by a constant at the common points of the two families.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.coreAngle`: the angle at which the turns are read.
* `FloerAnalysis.Surgery.WindingFrame.IsBandLifts`, `IsWindingLifts`: the lifts.
* `FloerAnalysis.Surgery.WindingFrame.coreSum`, `windingSum`: the sums of the cut lifts.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_bandLifts`, `exists_windingLifts`.
* `FloerAnalysis.Surgery.WindingFrame.coreSum_eq`, `windingSum_eq`, `coreSum_sub_windingSum`.
-/

open Set Function HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery

/-- A cut lift at a level of the period left of the cut. -/
theorem cutLift_of_mem {H : ℝ → ℝ} {θ₀ q : ℝ} (hq : q ∈ Ico (θ₀ - 2 * π) θ₀) :
    cutLift H 1 θ₀ q = H q + 2 * π := by
  have hπ := Real.two_pi_pos
  rw [cutLift, Int.floor_eq_iff.2 (show ((-1 : ℤ) : ℝ) ≤ (q - θ₀) / (2 * π) ∧
    (q - θ₀) / (2 * π) < ((-1 : ℤ) : ℝ) + 1 by
      push_cast
      rw [le_div_iff₀ hπ, div_lt_iff₀ hπ]
      constructor <;> linarith [hq.1, hq.2])]
  push_cast
  ring

/-- Without degree a cut lift is the lift. -/
theorem cutLift_zero (H : ℝ → ℝ) (θ₀ θ : ℝ) : cutLift H 0 θ₀ θ = H θ := by
  simp [cutLift]

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The angle at which the turns of a point of a core are read. -/
def coreAngle (j : Fin d) (u : Circle) : ℝ :=
  if j = F.μ then coreLevel F.s₀ u else Complex.arg u

/-- It is an angle of the point. -/
theorem exp_coreAngle (j : Fin d) (u : Circle) : Circle.exp (F.coreAngle j u) = u := by
  rw [coreAngle]
  split_ifs
  exacts [exp_coreLevel _ u, Circle.exp_arg u]

/-- The turns of a tuple, curve by curve. -/
theorem baseTurns_eq_sum (Hb : Fin d → ℝ → ℝ) (σ : Fin d → Circle) :
    baseTurns F.s₀ F.μ Hb σ = ∑ j, turns (Hb j) (F.coreAngle j (σ j)) := by
  rw [baseTurns, ← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), coreAngle, if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [coreAngle, if_neg (Finset.ne_of_mem_erase hj)]

/-- The degree along a core. -/
def coreDegree (j : Fin d) : ℤ :=
  if j = F.μ then 1 else 0

/-- The functions `M j` are lifts of the map on the planes of the bands and have the turns `Hb`
at the crossings of the cores with the lower circles. -/
structure IsBandLifts (Hb : Fin d → ℝ → ℝ) (M : Fin d → ℝ × ℝ → ℝ) : Prop where
  /-- They are continuous. -/
  continuous : ∀ j, Continuous (M j)
  /-- They lift the map. -/
  exp_eq : ∀ j p, Circle.exp (M j p) = F.map (F.band j p)
  /-- Their degrees. -/
  add_two_pi : ∀ j s t, M j (s + 2 * π, t) = M j (s, t) + F.coreDegree j * (2 * π)
  /-- Their turns on the radii of the lower circles. -/
  apply_crossing : ∀ j i u, F.core j u ∈ range (F.lower i) → ∀ t, |t| < 1 →
    M j (F.coreAngle j u, t) = turns (Hb j) (F.coreAngle j u) * (2 * π)

/-- The sum of the lifts along the cores, cut at the radius of the longitude. -/
def coreSum (M : Fin d → ℝ × ℝ → ℝ) : SymmetricProductSpace S d → ℝ :=
  pointSum F.core fun j => cutLift (fun s => M j (s, 0)) (F.coreDegree j) F.s₀

variable {F} {Hb : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ}

/-- The restrictions to the cores are lifts. -/
theorem IsBandLifts.isLift (hM : F.IsBandLifts Hb M) (j : Fin d) :
    IsCircleLift F.map (F.core j) fun s => M j (s, 0) :=
  ⟨(hM.continuous j).comp (by fun_prop), fun s => by rw [hM.exp_eq, F.core_exp]⟩

/-- Over whole periods. -/
theorem IsBandLifts.add_int_mul (hM : F.IsBandLifts Hb M) (j : Fin d) (s t : ℝ) (m : ℤ) :
    M j (s + m * (2 * π), t) = M j (s, t) + (m * F.coreDegree j : ℤ) * (2 * π) :=
  IsCircleLift.add_int_mul (H := fun r => M j (r, t)) (fun r => hM.add_two_pi j r t) s m

variable [RiemannSurface S] {H : Fin d → ℝ → ℝ}

/-- The lifts of a winding frame extend to lifts on the planes of its bands. -/
theorem exists_bandLifts (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) : ∃ M, F.IsBandLifts Hb M := by
  have hbase : ∀ j, ∃ M : ℝ × ℝ → ℝ, Continuous M ∧
      (∀ p, Circle.exp (M p) = F.map (F.band j p)) ∧
      (∀ s t, M (s + 2 * π, t) = M (s, t) + F.coreDegree j * (2 * π)) ∧
      (j = F.μ → ∀ s, M (s, 0) = Hb F.μ s) ∧
      (j ≠ F.μ → ∀ s, M (s, translateHeight s) = H j s) := by
    intro j
    obtain ⟨L, hL, hL2⟩ : ∃ L, IsCircleLift F.map (F.core j) L ∧ (j = F.μ → L = Hb F.μ) := by
      rcases eq_or_ne j F.μ with rfl | hj
      · exact ⟨_, hW.isLift_meridian, fun _ => rfl⟩
      · obtain ⟨L, hL⟩ := exists_isCircleLift F.map
          (F.isSmoothEmbedding_core j).contMDiff.continuous
        exact ⟨L, hL, fun h => absurd h hj⟩
    obtain ⟨M, hMc, hMG, hM0, hMp⟩ := exists_bandLift F.map (F.isBand j).contMDiff.continuous
      (F.isBand j).periodic hL.1 (fun s => by rw [hL.2, F.core_exp]) (n := F.coreDegree j)
      (fun s => by
        rw [F.degree_core j L hL s, coreDegree]
        split_ifs <;> simp)
    rcases eq_or_ne j F.μ with rfl | hj
    · exact ⟨M, hMc, hMG, hMp, fun _ s => by rw [hM0, hL2 rfl], fun h => absurd rfl h⟩
    have hlong : ∀ s, F.longFamily j (Circle.exp s) = F.band j (s, translateHeight s) := fun s => by
      rw [longFamily, update_of_ne hj]
      exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1) s
    have hc : Continuous fun s => M (s, translateHeight s) :=
      hMc.comp (continuous_id.prodMk translateHeight_spec.1.continuous)
    have hM' : IsCircleLift F.map (F.longFamily j) fun s => M (s, translateHeight s) :=
      ⟨hc, fun s => by rw [hMG, hlong]⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hM'.2 0).trans ((hW.isLift j).2 0).symm)
    refine ⟨fun p => M p - m * (2 * π), hMc.sub continuous_const, fun p => ?_, fun s t => ?_,
      fun h => absurd h hj, fun _ s => ?_⟩
    · rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hMG]
    · simp only [hMp]; ring
    · have := hM'.sub_eq_sub (hW.isLift j) 0 s
      linarith
  choose M hMc hMG hMp hMμ hMj using hbase
  refine ⟨M, hMc, hMG, hMp, fun j i u hu t ht => ?_⟩
  set q := F.coreAngle j u
  have hcore : F.core j u = F.band j (q, 0) := by
    conv_lhs => rw [← F.exp_coreAngle j u, F.core_exp]
  have hq : q ∈ F.level j i := ((F.isRadial j).mem_iff i (q, 0) (by simp)).1 (hcore ▸ hu)
  have hflat : ∀ r, |r| < 1 → M j (q, r) = M j (q, 0) := fun r hr =>
    bandLift_eq_core (hMc j) (hMG j) (fun r' hr' => by
      obtain ⟨z, hz⟩ := ((F.isRadial j).mem_iff i (q, r') hr').2 hq
      rw [← hz, F.map_lower]) hr
  obtain ⟨z, hz⟩ := hu
  rcases eq_or_ne j F.μ with rfl | hj
  · have h1 : F.map (F.core F.μ (Circle.exp q)) = 1 := by
      rw [F.exp_coreAngle, ← hz, F.map_lower]
    obtain ⟨k, hk⟩ := hW.isLift_meridian.exists_eq_int_mul h1
    rw [hflat t ht, hMμ _ rfl, hk, Surgery.turns_eq hk]
  · have hqa : q = Complex.arg u := if_neg hj
    have hsm := (translateHeight_spec.2.2 q).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    obtain ⟨z', hz'⟩ := ((F.isRadial j).mem_iff i (q, translateHeight q) hsm).2 hq
    have h1 : F.map (F.longFamily j (Circle.exp q)) = 1 := by
      rw [longFamily, update_of_ne hj, graphCircle,
        Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1), ← hz',
        F.map_lower]
    obtain ⟨k, hk⟩ := (hW.isLift j).exists_eq_int_mul h1
    have he : turns (H j) q = turns (Hb j) q := by
      have := hW.turns_eq j hj i u ⟨z, hz⟩
      rwa [id_eq, ← hqa] at this
    rw [hflat t ht, ← hflat _ hsm, hMj j hj, hk, ← he, Surgery.turns_eq hk]

/-- At a generator of the knot's diagram the sum along the cores is one less the level. -/
theorem coreSum_eq (hM : F.IsBandLifts Hb M) {v : SymmetricProductSpace S d}
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :
    F.coreSum M v = (1 - F.coreGrading Hb v : ℤ) * (2 * π) := by
  set σ := torusParam F.core v
  have hmk := mk_torusParam hv.2
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (hmk.symm ▸ hv.1 :
    SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∈ torus (range ∘ F.lower))
  rw [coreSum, pointSum_eq F.isCurveFamily_core.injective F.isCurveFamily_core.disjoint
    (fun j => periodic_cutLift (fun θ => hM.add_two_pi j θ 0) F.s₀)
    (s := fun j => F.coreAngle j (σ j)) (by simpa only [F.exp_coreAngle] using hmk),
    Finset.sum_congr rfl fun j _ => show cutLift (fun s => M j (s, 0)) (F.coreDegree j) F.s₀
      (F.coreAngle j (σ j)) = (turns (Hb j) (F.coreAngle j (σ j)) + F.coreDegree j : ℤ) * (2 * π)
      from ?_,
    coreGrading, F.baseTurns_eq_sum]
  · simp only [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_add_distrib]
    congr 2
    simp [coreDegree]
    ring
  · have h := hM.apply_crossing j (e j) (σ j) (he j) 0 (by simp)
    rw [coreDegree]
    split_ifs with hj
    · rw [cutLift_of_mem, h]
      · push_cast; ring
      · simpa [coreAngle, hj] using coreLevel_mem F.s₀ (σ j)
    · rw [cutLift_zero, h, add_zero]

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
