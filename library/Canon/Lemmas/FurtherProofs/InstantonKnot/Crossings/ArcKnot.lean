/-
Arcs that close up to a knot on which a map to the circle has degree zero.
-/
import Canon.Knot.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.KeptArc

/-!
# Arcs of knots of degree zero

An arc with ends in a path-connected open set `G` closes up there to a knot.  If a map to the circle
has degree one on a loop in `G` then the knot may be chosen so that the map has an angle along it.

## Main results

* `InstantonKnot.isPathConnected_angleCover`: the points of `G` with an angle are path-connected.
* `InstantonKnot.exists_knot_of_arc`: the knot.
-/

open Set Filter Topology Complex Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] {η : Y → ℂ} {G : Set Y} {γ : Circle → Y}

/-- Along a path a map to the circle has an angle. -/
theorem exists_angle_path (hη : Continuous η) (hη1 : ∀ y, ‖η y‖ = 1) {y y' : Y} (ζ : Path y y')
    {θ : ℝ} (hθ : η y = exp (θ * I)) :
    ∃ (a : ℝ) (ξ : Path (y, θ) (y', a)), ∀ s, (ξ s).1 = ζ s ∧ η (ζ s) = exp ((ξ s).2 * I) := by
  obtain ⟨h, hh, e⟩ := SameClassOn.of_continuous (X := unitInterval) (Y := unitInterval)
    (F := fun x s => η (ζ (x * s))) (by fun_prop) (fun _ _ => hη1 _) 0 1
  have hh' : Continuous h := continuousOn_univ.1 hh
  have h1 (s : unitInterval) : η (ζ s) = exp ((θ + h s : ℝ) * I) := by
    have h2 := e s (mem_univ s)
    beta_reduce at h2
    rw [one_mul, zero_mul, ζ.source, hθ, ← exp_add, ← add_mul] at h2
    rw [h2]
    push_cast
    rfl
  have h2 : exp ((h 0 : ℝ) * I) = 1 := by
    have h3 := h1 0
    rw [ζ.source, hθ, ofReal_add, add_mul, exp_add] at h3
    exact (mul_eq_left₀ (exp_ne_zero _)).1 h3.symm
  refine ⟨θ + h 1 - h 0, ⟨⟨fun s => (ζ s, θ + h s - h 0), by fun_prop⟩, by simp, by simp⟩,
    fun s => ⟨rfl, ?_⟩⟩
  rw [h1 s]
  change _ = exp ((θ + h s - h 0 : ℝ) * I)
  rw [ofReal_sub, sub_mul, exp_sub, h2, div_one]

/-- The points of `G` with an angle of the map `η` to the circle. -/
def angleCover (η : Y → ℂ) (G : Set Y) : Set (Y × ℝ) :=
  {p | p.1 ∈ G ∧ η p.1 = exp (p.2 * I)}

/-- If the map to the circle has degree one on a loop then its angles at two points are joined. -/
theorem isPathConnected_angleCover (hGc : IsPathConnected G) (hη : Continuous η)
    (hη1 : ∀ y, ‖η y‖ = 1) (hγ : Continuous γ) (hγG : ∀ z, γ z ∈ G)
    (hγη : SameClassOn univ (fun z : Circle => (z : ℂ)) fun z => η (γ z)) :
    IsPathConnected (angleCover η G) := by
  obtain ⟨f, hf, e⟩ := hγη
  have hf' : Continuous f := continuousOn_univ.1 hf
  have h0 : η (γ 1) = exp (f 1 * I) := by simpa using e 1 (mem_univ 1)
  have h1 (k : ℤ) : JoinedIn (angleCover η G) (γ 1, f 1) (γ 1, f 1 + k * (2 * Real.pi)) := by
    refine ⟨⟨⟨fun s => (γ (Circle.exp (k * (2 * Real.pi) * s)),
      f (Circle.exp (k * (2 * Real.pi) * s)) + k * (2 * Real.pi) * s), by fun_prop⟩, by simp,
      by simp⟩, fun s => ⟨hγG _, (e _ (mem_univ _)).trans ?_⟩⟩
    beta_reduce
    rw [Circle.coe_exp, ← exp_add, ← add_mul, ← ofReal_add, add_comm]
    rfl
  refine ⟨(γ 1, f 1), ⟨hγG 1, h0⟩, fun {p} hp => ?_⟩
  obtain ⟨ζ, hζ⟩ := hGc.joinedIn p.1 hp.1 (γ 1) (hγG 1)
  obtain ⟨a, ξ, hξ⟩ := exists_angle_path hη hη1 ζ hp.2
  have h2 := (hξ 1).2
  rw [ζ.target, ξ.target, h0] at h2
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
  have h3 : a = f 1 + k * (2 * Real.pi) := by
    have h4 := congrArg im hk
    simpa using h4
  refine (h3 ▸ h1 k).trans (JoinedIn.symm ⟨ξ, fun s => ⟨?_, ?_⟩⟩)
  · rw [(hξ s).1]
    exact hζ s
  · rw [(hξ s).1]
    exact (hξ s).2

/-- An arc and a path between its ends make a loop. -/
private theorem exists_closed_arc {X : Type*} [TopologicalSpace X] (α : C(ℝ, X)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (ζ : Path (α ρ) (α (-ρ))) :
    ∃ d : C(Circle, X), (∀ s ∈ Icc (-ρ) ρ, d (Circle.exp (2 * Real.pi * s)) = α s) ∧
      ∀ s ∈ Icc ρ (1 - ρ), d (Circle.exp (2 * Real.pi * s)) ∈ range ζ := by
  let k (s : ℝ) : X := if s ≤ ρ then α s else ζ.extend ((s - ρ) / (1 - 2 * ρ))
  have hk : Continuous k := Continuous.if_le (by fun_prop)
    (ζ.continuous_extend.comp (by fun_prop)) continuous_id continuous_const fun s hs => by
      rw [hs, sub_self, zero_div, ζ.extend_zero]
  have h1 : k (-ρ) = k (-ρ + 1) := by
    simp only [k, if_pos (show -ρ ≤ ρ by linarith), if_neg (show ¬ -ρ + 1 ≤ ρ by linarith)]
    rw [show -ρ + 1 - ρ = 1 - 2 * ρ by ring, div_self (by linarith), ζ.extend_one]
  obtain ⟨d, hd⟩ := Skein.Homotopy.exists_loop_of_periodic
    (k := fun s => k (-ρ + Int.fract (s + ρ)))
    ((ContinuousOn.comp_fract'' (f := fun u => k (-ρ + u)) (by fun_prop) (by simpa using h1)).comp
      (continuous_id.add continuous_const)) fun t => by
      rw [add_right_comm, Int.fract_add_one]
  have h2 {s : ℝ} (hs : s ∈ Icc (-ρ) (1 - ρ)) : d (Circle.exp (2 * Real.pi * s)) = k s := by
    rw [hd]
    rcases hs.2.eq_or_lt with h | h
    · rw [h, sub_add_cancel, Int.fract_one, add_zero, h1, neg_add_eq_sub]
    · rw [Int.fract_eq_self.2 ⟨by linarith [hs.1], by linarith⟩, add_comm s, neg_add_cancel_left]
  refine ⟨d, fun s hs => ?_, fun s hs => ?_⟩
  · rw [h2 ⟨hs.1, by linarith [hs.2]⟩]
    exact if_pos hs.2
  · rw [h2 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, show k ρ = α ρ from if_pos le_rfl]
      exact ⟨0, ζ.source⟩
    · rw [show k s = _ from if_neg h.not_ge, ← ζ.extend_range]
      exact mem_range_self _

/-- **An arc with ends in `G` closes up there to a loop along which the map to the circle has an
angle.** -/
theorem exists_loop_of_arc (hc : IsPathConnected (angleCover η G)) (hη : Continuous η)
    (hη1 : ∀ y, ‖η y‖ = 1) (α : C(ℝ, Y)) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hα : α ρ ∈ G) (hα' : α (-ρ) ∈ G) :
    ∃ (d : C(Circle, Y)) (g : C(Circle, ℝ)), (∀ z, η (d z) = exp (g z * I)) ∧
      (∀ s ∈ Icc (-ρ) ρ, d (Circle.exp (2 * Real.pi * s)) = α s) ∧
      ∀ s ∈ Icc ρ (1 - ρ), d (Circle.exp (2 * Real.pi * s)) ∈ G := by
  obtain ⟨h, hh, e⟩ := SameClassOn.of_continuous (X := unitInterval) (Y := Icc (-ρ) ρ)
    (F := fun x s => η (α (x * s))) (by fun_prop) (fun _ _ => hη1 _) 0 1
  have hh' : Continuous h := continuousOn_univ.1 hh
  have hρ0 : -ρ ≤ ρ := by linarith
  let a : C(ℝ, Y × ℝ) := ⟨fun s => (α s, arg (η (α 0)) + h (projIcc (-ρ) ρ hρ0 s)), by fun_prop⟩
  have ha (s : ℝ) (hs : s ∈ Icc (-ρ) ρ) : η (a s).1 = exp ((a s).2 * I) := by
    have h1 := e ⟨s, hs⟩ (mem_univ _)
    have h2 := norm_mul_exp_arg_mul_I (η (α 0))
    simp only [Icc.coe_zero, Icc.coe_one, zero_mul, one_mul] at h1
    change η (α s) = exp ((arg (η (α 0)) + h (projIcc (-ρ) ρ hρ0 s) : ℝ) * I)
    rw [hη1, ofReal_one, one_mul] at h2
    rw [h1, projIcc_of_mem hρ0 hs, ofReal_add, add_mul, exp_add, h2]
  have hmem : ρ ∈ Icc (-ρ) ρ := ⟨hρ0, le_rfl⟩
  have hmem' : -ρ ∈ Icc (-ρ) ρ := ⟨le_rfl, hρ0⟩
  have hj := hc.joinedIn (a ρ) ⟨hα, ha ρ hmem⟩ (a (-ρ)) ⟨hα', ha _ hmem'⟩
  obtain ⟨d, hda, hdζ⟩ := exists_closed_arc a hρ hρ' hj.somePath
  have h3 (s : ℝ) (hs : s ∈ Icc ρ (1 - ρ)) : d (Circle.exp (2 * Real.pi * s)) ∈ angleCover η G := by
    obtain ⟨u, hu⟩ := hdζ s hs
    exact hu ▸ hj.somePath_mem u
  refine ⟨⟨fun z => (d z).1, by fun_prop⟩, ⟨fun z => (d z).2, by fun_prop⟩, fun z => ?_,
    fun s hs => congrArg Prod.fst (hda s hs), fun s hs => (h3 s hs).1⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (-ρ) (1 - ρ), Circle.exp (2 * Real.pi * s) = z := by
    obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
    refine ⟨t + (-⌊t + ρ⌋ : ℤ), ?_, Skein.Homotopy.exp_two_pi_mul_add_intCast t _⟩
    push_cast
    constructor <;> linarith [Int.floor_le (t + ρ), Int.lt_floor_add_one (t + ρ)]
  change η (d (Circle.exp (2 * Real.pi * s))).1 = exp ((d (Circle.exp (2 * Real.pi * s))).2 * I)
  rcases le_total s ρ with h | h
  · rw [hda s ⟨hs.1, h⟩]
    exact ha s ⟨hs.1, h⟩
  · exact (h3 s ⟨h, hs.2⟩).2

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Disjoint embedded closed curves of period one are a link. -/
theorem exists_link_of_isCoreSystem {n : ℕ} {c : Fin n → ℝ → M}
    (hc : Skein.Fibred.IsCoreSystem (𝓡 3) c) :
    ∃ K : Knot.Link (𝓡 3) M n, ∀ i t, K i t = c i (t / (2 * Real.pi)) := by
  obtain ⟨hsm, hper, himm, hinj, -⟩ := hc
  have hpi := Real.two_pi_pos.ne'
  have h2 (t : ℝ) : HasFDerivAt (fun t : ℝ => t / (2 * Real.pi))
      ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ) t := by
    simpa only [div_eq_inv_mul, id] using (hasFDerivAt_id t).const_mul (2 * Real.pi)⁻¹
  refine ⟨{ toFun := fun i t => c i (t / (2 * Real.pi)),
            contMDiff' := fun i => (hsm i).comp (contDiff_id.div_const _).contMDiff
            periodic' := fun i t => ?_
            mfderiv_ne_zero' := fun i t h => ?_
            injective' := fun i j s t h => ?_ }, fun i t => rfl⟩
  · change c i ((t + 2 * Real.pi) / (2 * Real.pi)) = _
    rw [add_div, div_self hpi]
    exact hper i _
  · have h3 := (((hsm i).mdifferentiable (by simp) _).hasMFDerivAt.comp t
      (h2 t).hasMFDerivAt).mfderiv
    have h4 := DFunLike.congr_fun (h3.symm.trans h) (1 : ℝ)
    have h5 : (2 * Real.pi)⁻¹ * 1 = 0 := himm i (t / (2 * Real.pi)) (h4.trans (map_zero _).symm)
    exact inv_ne_zero hpi (by rwa [mul_one] at h5)
  · obtain ⟨rfl, m, hm⟩ := hinj i j _ _ h
    refine ⟨rfl, -m, ?_⟩
    field_simp at hm
    push_cast
    linarith

/-- **An arc whose points off the middle are in `G` closes up there to a knot** of degree zero that
misses finitely many curves. -/
theorem exists_knot_of_arc {η : M → ℂ} {G : Set M} (hG : IsOpen G)
    (hc : IsPathConnected (angleCover η G)) (hη : Continuous η) (hη1 : ∀ y, ‖η y‖ = 1) (α : C(ℝ, M))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hsm : ∀ s ∈ Ioo (-ρ) ρ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ α s)
    (himm : ∀ s ∈ Ioo (-ρ) ρ, Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α s))
    (hinj : InjOn α (Ioo (-ρ) ρ)) (hαG : ∀ s, s ≠ 0 → |s| ≤ ρ → α s ∈ G) {n : ℕ} (f : Fin n → ℝ → M)
    (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f j)) (hαf : ∀ j, ∀ s ∈ Ioo (-ρ) ρ, ∀ t, α s ≠ f j t) :
    ∃ K : Knot.Link (𝓡 3) M 1, (∀ t, |t| ≤ Real.pi * ρ → K 0 t = α (t / (2 * Real.pi))) ∧
      (∀ t, t ≠ 0 → |t| ≤ Real.pi → K 0 t ∈ G) ∧ (∀ j s t, K 0 t ≠ f j s) ∧
        ∃ g : ℝ → ℝ, Continuous g ∧ g.Periodic (2 * Real.pi) ∧ ∀ t, η (K 0 t) = exp (g t * I) := by
  obtain ⟨d, g, hdg, hdα, hdG⟩ := exists_loop_of_arc hc hη hη1 α hρ hρ'
    (hαG ρ hρ.ne' (abs_of_pos hρ).le) (hαG (-ρ) (neg_ne_zero.2 hρ.ne') (by simp [abs_of_pos hρ]))
  have hone (s : ℝ) : Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s) := by
    simpa using Skein.Homotopy.exp_two_pi_mul_add_intCast s 1
  -- the part of the loop to be kept in `G`
  let C : Set Circle := (fun s : ℝ => Circle.exp (2 * Real.pi * s)) '' Icc (ρ / 2) (1 - ρ / 2)
  have hC : IsCompact C := isCompact_Icc.image (by fun_prop)
  have hdC : MapsTo d C G := by
    rintro _ ⟨s, hs, rfl⟩
    beta_reduce
    rcases le_or_gt s ρ with h | h
    · rw [hdα s ⟨by linarith [hs.1], h⟩]
      exact hαG s (by linarith [hs.1]) (abs_le.2 ⟨by linarith [hs.1], h⟩)
    rcases le_or_gt s (1 - ρ) with h' | h'
    · exact hdG s ⟨h.le, h'⟩
    · rw [← sub_add_cancel s 1, hone, hdα _ ⟨by linarith, by linarith [hs.2]⟩]
      exact hαG _ (by linarith [hs.2]) (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩)
  let e : C(M, ℂ) := ⟨η, hη⟩
  have hN : IsOpen {κ : C(Circle, M) | dist (e.comp κ) (e.comp d) < 1} :=
    isOpen_lt ((ContinuousMap.continuous_postcomp e).dist continuous_const) continuous_const
  have hdev (s : ℝ) (hs : s ∈ Ioo (-ρ) ρ) : (fun t => d (Circle.exp (2 * Real.pi * t))) =ᶠ[𝓝 s] α :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu => hdα u ⟨hu.1.le, hu.2.le⟩
  obtain ⟨κ, ⟨hκC, hκ⟩, hκs, hκα, hκf⟩ := exists_isCoreSystem_eqOn d
    ((ContinuousMap.isOpen_setOfPred_mapsTo hC hG).inter hN) ⟨hdC, by simp⟩
    (U := (fun s : ℝ => Circle.exp (2 * Real.pi * s)) '' Ioo (-ρ) ρ)
    (C := (fun s : ℝ => Circle.exp (2 * Real.pi * s)) '' Icc (-(ρ / 2)) (ρ / 2))
    (isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap _ isOpen_Ioo)
    (isCompact_Icc.image (by fun_prop)).isClosed
    (image_mono (Icc_subset_Ioo (by linarith) (by linarith))) f hf
    (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨s, rfl, (hsm s hs).congr_of_eventuallyEq (hdev s hs), ?_⟩
      rw [(hdev s hs).mfderiv_eq]
      exact himm s hs)
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
      rw [hinj hs ht (((hdev s hs).self_of_nhds.symm.trans h).trans (hdev t ht).self_of_nhds)])
    (by
      rintro _ ⟨s, hs, rfl⟩ j t
      exact fun h => hαf j s hs t ((hdev s hs).self_of_nhds.symm.trans h))
  obtain ⟨K, hK⟩ := exists_link_of_isCoreSystem hκs
  have hs {t r : ℝ} (ht : |t| ≤ Real.pi * r) : |t / (2 * Real.pi)| ≤ r / 2 := by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
    linarith
  have h1 (s : ℝ) (hs : |s| ≤ ρ / 2) : κ (Circle.exp (2 * Real.pi * s)) = α s :=
    (hκα ⟨s, abs_le.1 hs, rfl⟩).trans (hdα s (abs_le.1 (hs.trans (by linarith))))
  refine ⟨K, fun t ht => (hK 0 t).trans (h1 _ (hs ht)), fun t ht0 ht => ?_, fun j s t => ?_, ?_⟩
  · rw [hK]
    have h2 : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht0 Real.two_pi_pos.ne'
    have h3 : |t / (2 * Real.pi)| ≤ 1 / 2 := hs (by rwa [mul_one])
    generalize t / (2 * Real.pi) = s at h2 h3 ⊢
    by_cases h : |s| ≤ ρ / 2
    · rw [h1 s h]
      exact hαG s h2 (by linarith)
    rw [not_le, lt_abs] at h
    rcases h with h | h
    · exact hκC ⟨s, ⟨h.le, by linarith [(abs_le.1 h3).2]⟩, rfl⟩
    · rw [← hone]
      exact hκC ⟨s + 1, ⟨by linarith [(abs_le.1 h3).1], by linarith⟩, rfl⟩
  · rw [hK]
    exact hκf j s _
  · have h2 (z : Circle) : 0 < (η (κ z) * (starRingEnd ℂ) (η (d z))).re := by
      have h3 : ‖η (κ z) - η (d z)‖ < 1 := by
        rw [← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist z).trans_lt hκ
      have h4 : (η (κ z) - η (d z)) * (starRingEnd ℂ) (η (d z)) =
          η (κ z) * (starRingEnd ℂ) (η (d z)) - 1 := by
        rw [sub_mul, mul_conj, normSq_eq_norm_sq, hη1]
        simp
      have h5 := (abs_re_le_norm _).trans_lt (show ‖(η (κ z) - η (d z)) *
        (starRingEnd ℂ) (η (d z))‖ < 1 by rwa [norm_mul, RCLike.norm_conj, hη1, mul_one])
      rw [h4, sub_re, one_re] at h5
      linarith [(abs_lt.1 h5).1]
    refine ⟨fun t => g (Circle.exp t) +
      arg (η (κ (Circle.exp t)) * (starRingEnd ℂ) (η (d (Circle.exp t)))),
      Continuous.add (by fun_prop) (continuous_iff_continuousAt.2 fun t =>
        (continuousAt_arg (Or.inl (h2 _))).comp (f := fun t => η (κ (Circle.exp t)) *
          (starRingEnd ℂ) (η (d (Circle.exp t)))) (Continuous.continuousAt (by fun_prop))),
      fun t => by simp only [Circle.exp_add_two_pi], fun t => ?_⟩
    have h3 : K 0 t = κ (Circle.exp t) := by
      rw [hK]
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    rw [h3]
    beta_reduce
    generalize Circle.exp t = z
    have h4 := norm_mul_exp_arg_mul_I (η (κ z) * (starRingEnd ℂ) (η (d z)))
    rw [norm_mul, RCLike.norm_conj, hη1, hη1, mul_one, ofReal_one, one_mul] at h4
    rw [ofReal_add, add_mul, exp_add, ← hdg, h4, mul_left_comm, mul_conj, normSq_eq_norm_sq, hη1]
    simp

end FurtherProofs.InstantonKnot

end
