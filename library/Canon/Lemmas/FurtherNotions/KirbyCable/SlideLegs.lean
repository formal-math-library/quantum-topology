/-
The legs of the tube of a handle slide.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideArcs
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideWidth
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideZones

/-!
# The legs of the tube of a handle slide

The places at which the parallels of the core of the tube cross the spheres near the cut are the
places of the ends of the arcs between the coupons.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.legPlaces_eq`: the places.
-/

open Set Filter Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide}

/-- The tube at a fixed place is a parallel of the circle over which the other strand slides. -/
theorem tube_eq_parallel (y σ : ℝ) (n : ℤ) (q : ℝ × ℝ) :
    S.tube (q.2, y, σ * q.1 - n) = S.parallel (3 / 4 - y) σ 0 q := by
  have h : Function.Periodic (fun s => slideTube (s, 3 / 4 - y)) 1 :=
    fun s => slideTube_add_one s _
  exact congrArg (fun z => S.piece (z, q.2)) (by simpa using h.sub_int_mul_eq n (x := σ * q.1))

/-- The parallels of the core are rays near a crossing. -/
theorem IsCrossing.eventually_parallel {φ : AttachingMap} {f : Bool} {p w l u : ℝ}
    {R : ℝ × ℝ × ℝ → ℝ} (h : S.IsCrossing φ f p w l u R) (e : Bool) {y σ r : ℝ} {n : ℤ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hr : σ * r - n ∈ Icc l u) : ∀ᶠ q in 𝓝 (r, (0 : ℝ)),
    ‖rayMap e (V.legSide φ) (radiusAt f R e) (placeAt f p w e y) y σ n q‖ < 2 ∧
      φ e (rayMap e (V.legSide φ) (radiusAt f R e) (placeAt f p w e y) y σ n q) ∈
        V.region.trace {S.parallel (3 / 4 - y) σ 0 q} := by
  have h1 : Continuous fun q : ℝ × ℝ => (q.2, y, σ * q.1 - n) := by fun_prop
  filter_upwards [(h1.tendsto (r, 0)).eventually (h.eventually_foot e hy hr)] with q ⟨_, h2, h3⟩
  rw [tube_eq_parallel y σ n] at h3
  exact ⟨by rw [rayMap, norm_mirror_boxDirection _ _ (by linarith [h2.1])]; exact h2.2, h3⟩

namespace Crossings

/-- The parallels of the core cross the spheres near the cut once at every crossing. -/
theorem legPlaces_parallel (C : S.Crossings) : ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e,
    ∀ R ∈ Ico (cutRadius (fun _ => S.radius) φ e) (cutRadius (fun _ => S.radius) φ e + δ),
      ∀ y ∈ Icc (0 : ℝ) 1, ∀ d,
      V.legPlaces (S.parallel (3 / 4 - y) (outward d)) φ e (V.legSide φ) R =
        {z | ∃ i, C.handle i = φ ∧ z = (placeAt (C.foot i) (C.place i) (C.width i) e y,
          xor (!d) (xor (xor e (C.foot i)) (V.legSide φ)))} := by
  obtain ⟨δ, hδ, h1⟩ := C.exists_eq_mirror
  choose η hη h2 using fun i e => (C.isCrossing i).exists_eq_radius e
  have hle : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ a := fun h =>
    (eventually_le_nhds h).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hδε, hηε⟩, hε⟩ := (((hle hδ).and (eventually_all.2 fun i =>
    eventually_all.2 fun e => hle (hη i e))).and self_mem_nhdsWithin).exists
  have hout : ∀ d e f L : Bool, outward (xor (!d) (xor (xor e f) L)) * outward L =
      outward d * if e = f then 1 else -1 := by
    intro d e f L
    cases d <;> cases e <;> cases f <;> cases L <;> simp [outward]
  refine ⟨ε, hε, fun φ hφ e R hR y hy d => Subset.antisymm ?_ ?_⟩
  · rintro ⟨z, b⟩ ⟨k, hk, ν, j, r, g, hg, hg', hv, hτ, -⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hR' : 0 < R := by
      linarith [(cutRadius_mem (c := fun _ => S.radius) (φ := φ) S.radius_mem e).1, hR.1]
    have h3 := hg'.self_of_nhds
    rw [hv, ← tube_eq_parallel y _ ⌊outward d * r⌋] at h3
    obtain ⟨i, hi, rfl, h4⟩ := h1 y hy _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ φ hφ e _
      (by rw [norm_mirror_boxDirection _ _ hR']; exact ⟨hR.1, by linarith [hR.2]⟩) h3
    have hi' := Ioo_subset_Icc_self hi
    have h5 := ((C.isCrossing i).eventually_foot e hy hi').self_of_nhds
    obtain rfl : z = placeAt (C.foot i) (C.place i) (C.width i) e y :=
      (Prod.mk.inj (eq_of_smul_boxDirection_eq hR' (mirror_injective e h4))).2
    have h6 := (C.isCrossing i).eventually_parallel (r := r) (n := ⌊outward d * r⌋) e hy hi'
    have h7 := contDiffAt_rayMap (e := e) (top := V.legSide (C.handle i)) (s₀ := r)
      (n := ⌊outward d * r⌋) rfl h5.1 (placeAt (C.foot i) (C.place i) (C.width i) e y)
    rw [(Region.eventuallyEq_of_ball_lift hφ h7.continuousAt hg.continuousAt h6.self_of_nhds.1
      (by rw [hv, h4, rayMap_apply rfl]; rfl) (h6.mono fun q hq => hq.2) hg').fderiv_eq,
      fderiv_rayMap rfl h5.1] at hτ
    have h8 := smul_left_injective ℝ (boxDirection_ne_zero _ _) (mirror_injective e hτ)
    have h9 := (C.isCrossing i).deriv_radiusAt e hy hi'
    have h10 := hout d e (C.foot i) (V.legSide (C.handle i))
    refine ⟨i, rfl, Prod.ext rfl ?_⟩
    dsimp only [Int.fract] at h8 h9 ⊢
    generalize fderiv ℝ (radiusAt _ _ e) _ _ = D at h8 h9
    generalize xor (!d) _ = c at h10 ⊢
    generalize (if e = C.foot i then (1 : ℝ) else -1) = a at h9 h10
    have h11 : k * (outward b * outward c) = a * D := by
      linear_combination -(k * outward b * outward c) * outward_mul_self (V.legSide (C.handle i)) -
        outward c * outward (V.legSide (C.handle i)) * h8 + outward d * D * h10 +
        a * D * outward_mul_self d
    rw [← h11] at h9
    cases b <;> cases c <;> simp [outward] at h9 ⊢ <;> linarith
  · rintro _ ⟨i, rfl, rfl⟩
    obtain ⟨x, hx, h3⟩ := h2 i e y hy R ⟨hR.1, by linarith [hR.2, hηε i e]⟩
    have h4 : outward d * (outward d * x) - ((0 : ℤ) : ℝ) = x := by
      rw [← mul_assoc, outward_mul_self, one_mul, Int.cast_zero, sub_zero]
    have h5 := ((C.isCrossing i).eventually_foot e hy hx).self_of_nhds.1
    refine ⟨_, (C.isCrossing i).deriv_radiusAt e hy hx, _, 0, outward d * x, _,
      contDiffAt_rayMap h4 h5 _, ((C.isCrossing i).eventually_parallel e hy
        (h4.symm ▸ hx)).mono fun q hq => hq.2, ?_, ?_, rfl⟩
    · rw [rayMap_apply h4, h3]
    · rw [fderiv_rayMap h4 h5, hout]
      congr 2
      split_ifs <;> ring

/-- **The places at which the parallels of the core cross the spheres near the cut.** -/
theorem legPlaces_eq (C : S.Crossings) (hup : ∀ φ ∈ V.region.feet, IsUpright φ) :
    ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e, ∀ R ∈ Ico (cutRadius (fun _ => S.radius) φ e)
      (cutRadius (fun _ => S.radius) φ e + δ), ∀ y ∈ Icc (0 : ℝ) 1, ∀ d,
      V.legPlaces (S.parallel (3 / 4 - y) (outward d)) φ e (V.legSide φ) R =
        {z | ∃ x, C.side x = .inl (φ, e) ∧
          z = (C.endPlace x + outward (xor x.2 (V.legSide φ)) * (C.endWidth x * (y - 3 / 4)),
            xor (!d) (xor x.2 (V.legSide φ)))} := by
  obtain ⟨δ, hδ, h1⟩ := C.legPlaces_parallel
  have h2 : ∀ i, |C.width i| = outward (V.legSide (C.handle i)) * C.width i := fun i => by
    have h3 := (C.isCrossing i).width_pos hup
    rw [← abs_of_pos h3, abs_mul]
    cases V.legSide (C.handle i) <;> simp [outward]
  have h3 : ∀ i y, placeAt (C.foot i) (C.place i) (C.width i) (C.foot i) y =
      C.place i + outward (V.legSide (C.handle i)) * (|C.width i| * (y - 3 / 4)) := by
    intro i y
    rw [placeAt, if_pos rfl, h2]
    linear_combination -(C.width i * (y - 3 / 4)) * outward_mul_self (V.legSide (C.handle i))
  have h4 : ∀ i y, placeAt (C.foot i) (C.place i) (C.width i) (!C.foot i) y =
      1 - C.place i + outward (!V.legSide (C.handle i)) * (|C.width i| * (y - 3 / 4)) := by
    intro i y
    rw [placeAt, if_neg (Bool.not_ne_self _), h2]
    cases V.legSide (C.handle i) <;> simp [outward] <;> ring
  refine ⟨δ, hδ, fun φ hφ e R hR y hy d => (h1 φ hφ e R hR y hy d).trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨i, rfl, rfl⟩
    rcases eq_or_ne e (C.foot i) with rfl | he
    · exact ⟨(i.succ, false), rfl, Prod.ext ((h3 i y).trans (by simp [endPlace, endWidth]))
        (by simp)⟩
    · obtain rfl := Bool.eq_not_of_ne he
      exact ⟨(i.castSucc, true), by simp [side], Prod.ext ((h4 i y).trans
        (by simp [endPlace, endWidth])) (by simp)⟩
  · rintro _ ⟨⟨k, _ | _⟩, hx, rfl⟩
    · cases k using Fin.cases with
      | zero => cases hx
      | succ i =>
        cases hx
        exact ⟨i, rfl, Prod.ext (by simp [h3, endPlace, endWidth]) (by simp)⟩
    · cases k using Fin.lastCases with
      | last => simp [side] at hx
      | cast i =>
        simp only [side, Fin.lastCases_castSucc] at hx
        cases hx
        exact ⟨i, rfl, Prod.ext (by simp [h4, endPlace, endWidth]) (by simp)⟩

end Crossings

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
