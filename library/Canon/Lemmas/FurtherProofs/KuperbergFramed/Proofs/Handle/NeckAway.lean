/-
The pushed fan away from the neck of a handle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanLocal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckPush

/-!
# The fan away from the neck

Away from the neck of a new handle the fan of the handlebody and its surface do not change, and so
the conditions on the fan are the old ones.

## Main definitions

* `ArrivesAt G h Θ x`: the condition on the arrival of a fan of the side `h ≤ 0` at a point of the
  boundary plane.

## Main results

* `IsNeckChart.arrivesAt_comp`: the arrival away from the neck.
* `IsNeckChart.isFanNear_comp`: the condition at the old base points.
-/

open Set Filter Kuperberg
open IsPresentedFraming (fanVelocity planeVelocity IsFan IsFanNear)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h h' : M → ℝ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
  {Θ Θ' : EuclideanSpace ℝ (Fin 3) → M} {s : ℝ}
  {J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {G G' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The fan `Θ` of the side `h ≤ 0` arrives at the image of the point `x` of the boundary plane in
the way which `Kuperberg.IsPresentedFraming.IsFan` asks for. -/
def ArrivesAt (G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 3) → M) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ ν : EuclideanSpace ℝ (Fin 3),
    Tendsto (fun v => ‖fanVelocity G Θ v‖⁻¹ • fanVelocity G Θ v) (𝓝[{v | 0 < -1 * v 2}] x) (𝓝 ν) ∧
    -1 * ν 0 < 1 ∧
    (∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c →
      (∀ t, c t ∈ {p | 0 ≤ -1 * h p} ∩ {p | -1 * h p ≤ 0}) → c 0 = Θ x →
        inner ℝ ν ((G (Θ x)).symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ))) = 0) ∧
    (Θ x ∉ {p | -1 * h p ≤ 0} →
      ContMDiffAt (𝓡 2) (𝓡 3) 1 (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0])
        !₂[x 0, x 1] ∧
      ∀ (w : EuclideanSpace ℝ (Fin 2)) (r : ℝ), planeVelocity G Θ x w = r • ν → w = 0)

section Lower

variable {g : ℕ} {γ : Fin g → Circle → M} {e : EuclideanSpace ℝ (Fin 3) → M}
  (hΘ : IsFan G {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} γ (-1) e Θ)
include hΘ

/-- A fan of the side `h ≤ 0` is continuous on the lower half space. -/
theorem continuousOn_of_isFan : ContinuousOn Θ {v | v 2 ≤ 0} :=
  hΘ.1.mono fun v (hv : v 2 ≤ 0) => by
    show 0 ≤ -1 * v 2
    linarith

/-- The open half space goes to the inside. -/
theorem neg_of_isFan {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 < 0) : h (Θ v) < 0 := by
  obtain ⟨-, -, -, -, ⟨d, -, -, hop, -⟩, -⟩ := hΘ
  have h1 : ¬ -1 * h (Θ v) ≤ 0 := (hop ▸ mem_image_of_mem Θ (show 0 < -1 * v 2 by linarith)).1.2
  linarith

/-- The closed half space goes to this side. -/
theorem nonpos_of_isFan {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≤ 0) : h (Θ v) ≤ 0 := by
  rcases hv.lt_or_eq with hv | hv
  · exact (neg_of_isFan hΘ hv).le
  · obtain ⟨-, -, -, -, ⟨d, hd, -, -, hpl⟩, -⟩ := hΘ
    have h1 : 0 ≤ -1 * h (Θ v) := by
      rcases hpl (mem_image_of_mem Θ hv) with h1 | h1
      · exact h1.1
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
        exact (hd j).2.1 hj
    linarith

end Lower

/-- The velocity of a fan depends on the fan near the point only. -/
theorem fanVelocity_congr {v : EuclideanSpace ℝ (Fin 3)} (he : Θ' =ᶠ[𝓝 v] Θ) :
    fanVelocity G Θ' v = fanVelocity G Θ v := by
  have key : ∀ p, p = Θ v → ∀ w : EuclideanSpace ℝ (Fin 3),
      (G p).symm w = (G (Θ v)).symm w := by
    rintro _ rfl w
    rfl
  refine (key _ he.eq_of_nhds _).trans (congrArg (G (Θ v)).symm ?_)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    L (EuclideanSpace.single 2 1)) he.mfderiv_eq

/-- The velocities of a fan in the plane depend on the fan near the point only. -/
theorem planeVelocity_congr {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0)
    (he : ∀ᶠ v in 𝓝 x, v 2 = 0 → Θ' v = Θ v) (w : EuclideanSpace ℝ (Fin 2)) :
    (fun p : EuclideanSpace ℝ (Fin 2) => Θ' !₂[p 0, p 1, 0]) =ᶠ[𝓝 !₂[x 0, x 1]]
        (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0]) ∧
      planeVelocity G Θ' x w = planeVelocity G Θ x w := by
  have hj : Continuous fun p : EuclideanSpace ℝ (Fin 2) =>
      (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · exact continuous_const
  have hjx : (fun p : EuclideanSpace ℝ (Fin 2) => (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)))
      !₂[x 0, x 1] = x := by
    ext i
    fin_cases i <;> simp [hx]
  have h1 : (fun p : EuclideanSpace ℝ (Fin 2) => Θ' !₂[p 0, p 1, 0]) =ᶠ[𝓝 !₂[x 0, x 1]]
      (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0]) := by
    have h2 := (hj.tendsto !₂[x 0, x 1]).mono_right (congrArg 𝓝 hjx).le
    filter_upwards [h2.eventually he] with p hp using hp rfl
  refine ⟨h1, ?_⟩
  have key : ∀ p, p = Θ x → ∀ w : EuclideanSpace ℝ (Fin 3),
      (G p).symm w = (G (Θ x)).symm w := by
    rintro _ rfl w
    rfl
  refine (key _ (he.self_of_nhds hx) _).trans (congrArg (G (Θ x)).symm ?_)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w)
    h1.mfderiv_eq

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The sides of two functions of the same sign. -/
theorem mem_sides_iff {p : M} (hp : SignType.sign (h' p) = SignType.sign (h p)) :
    (p ∈ {p | 0 ≤ -1 * h' p} ↔ p ∈ {p | 0 ≤ -1 * h p}) ∧
      (p ∈ {p | -1 * h' p ≤ 0} ↔ p ∈ {p | -1 * h p ≤ 0}) := by
  have h5 : h' p ≤ 0 ↔ h p ≤ 0 := by rw [← sign_nonpos_iff, hp, sign_nonpos_iff]
  have h6 : 0 ≤ h' p ↔ 0 ≤ h p := by rw [← sign_nonneg_iff, hp, sign_nonneg_iff]
  simp only [mem_ofPred_eq, neg_one_mul, Left.nonneg_neg_iff, Left.neg_nonpos_iff, h5, h6, and_self]

/-- **The arrival of a fan is a local condition.** -/
theorem ArrivesAt.congr {x : EuclideanSpace ℝ (Fin 3)} (hΘ : ArrivesAt G h Θ x) (hx : x 2 = 0)
    (he : ∀ᶠ v in 𝓝 x, v 2 ≤ 0 → Θ' v = Θ v)
    (hsign : ∀ᶠ p in 𝓝 (Θ x), SignType.sign (h' p) = SignType.sign (h p)) :
    ArrivesAt G h' Θ' x := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := hΘ
  have hx' := he.self_of_nhds hx.le
  have hplane := planeVelocity_congr (G := G) hx (he.mono fun v h5 h6 => h5 (le_of_eq h6))
  refine ⟨ν, h1.congr' ?_, h2, fun c hc hcS hc0 => ?_, fun hxS => ?_⟩
  · have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < -1 * v 2} := isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he.eventually_nhds]
      with v hv hv'
    have h5 : Θ' =ᶠ[𝓝 v] Θ := by
      filter_upwards [hv', hopen.mem_nhds hv] with v' h6 h7
      exact h6 (by linarith [show 0 < -1 * v' 2 from h7])
    rw [fanVelocity_congr h5]
  · rw [hx'] at hc0
    obtain ⟨η, hη, h5, h6, h7⟩ := exists_slowCurve hc (hc0.symm ▸ hsign)
    have h8 := h3 _ h5 (fun t =>
      ⟨(mem_sides_iff (h6 t)).1.1 (hcS _).1, (mem_sides_iff (h6 t)).2.1 (hcS _).2⟩)
      (by simpa using hc0)
    have key : ∀ p p', p = p' → ∀ u : EuclideanSpace ℝ (Fin 3),
        ((G p).symm u : EuclideanSpace ℝ (Fin 3)) = (G p').symm u := by
      rintro p _ rfl u
      rfl
    rw [h7] at h8
    have h9 : η * inner ℝ ν ((G (Θ x)).symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ))) = 0 := by
      rw [← real_inner_smul_right]
      refine Eq.trans ?_ h8
      exact congrArg (inner ℝ ν) (map_smul (G (Θ x)).symm _ _).symm
    refine Eq.trans ?_ ((mul_eq_zero.1 h9).resolve_left hη.ne')
    exact congrArg (inner ℝ ν) (key _ _ hx' _)
  · have h5 : Θ x ∉ {p | -1 * h p ≤ 0} := fun h6 => hxS (by
      rw [hx']
      exact (mem_sides_iff hsign.self_of_nhds).2.2 h6)
    obtain ⟨h6, h7⟩ := h4 h5
    exact ⟨h6.congr_of_eventuallyEq (hplane 0).1, fun w r hw => h7 w r ((hplane w).2.symm.trans hw)⟩

/-- **The arrival of a fan for another framing**, which is the same along the fan near the point. -/
theorem ArrivesAt.congr_frame {x : EuclideanSpace ℝ (Fin 3)} (hΘ : ArrivesAt G h Θ x) (hx : x 2 = 0)
    (he : ∀ᶠ v in 𝓝 x, v 2 ≤ 0 → G' (Θ v) = G (Θ v)) : ArrivesAt G' h Θ x := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := hΘ
  have hx' := he.self_of_nhds hx.le
  refine ⟨ν, h1.congr' ?_, h2, fun c hc hcS hc0 => hx' ▸ h3 c hc hcS hc0, fun hS => ⟨(h4 hS).1,
    fun w r hw => (h4 hS).2 w r (by rwa [planeVelocity, ← hx'])⟩⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with v hv hv'
  rw [fanVelocity, fanVelocity, hv' (by linarith [show 0 < -1 * v 2 from hv])]

/-- **The condition near a base point for another framing**, which is the same on one side. -/
theorem isFanNear_congr_frame {B S : Set M} {p : M} (hΘ : IsFanNear G B S (-1) Θ p)
    (hc : ContinuousOn Θ {v | v 2 ≤ 0}) (hB : ∀ v, v 2 ≤ 0 → Θ v ∈ B)
    (he : ∀ᶠ q in 𝓝 p, q ∈ B → G' q = G q) : IsFanNear G' B S (-1) Θ p := by
  obtain ⟨f, hf, hf', h1, h2⟩ := hΘ
  refine ⟨f, hf, hf', h1, fun x hx hxp => ?_⟩
  have h3 : ∀ᶠ v in 𝓝[{v | 0 < -1 * v 2}] x, Θ v ∈ B → G' (Θ v) = G (Θ v) :=
    ((hc x hx.le).mono_left (nhdsWithin_mono x fun v (hv : 0 < -1 * v 2) => by
      show v 2 ≤ 0
      linarith)).eventually (hxp ▸ he)
  filter_upwards [h2 x hx hxp, h3, self_mem_nhdsWithin] with v h4 h5 h6
  have h7 := h5 (hB v (by linarith [show 0 < -1 * v 2 from h6]))
  have h8 : ∀ f : M → ℝ, frameGradient G' f (Θ v) = frameGradient G f (Θ v) := fun f => by
    funext i
    rw [frameGradient, frameGradient, h7]
  rw [fanVelocity, h7, h8]
  exact h4

namespace IsNeckChart

variable [T2Space M]

/-- Off the core the surface does not change. -/
theorem eventually_sign_eq (hφ : IsNeckChart h h' φ) (hs : 0 < s) {p : M}
    (hp : p ∉ φ.symm '' neckCore s) :
    ∀ᶠ p' in 𝓝 p, p' ∉ φ.symm '' neckCore s ∧ SignType.sign (h' p') = SignType.sign (h p') := by
  have h1 := (hφ.isCompact_image (isClosed_neckCore s) (neckCore_subset s)).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds hp] with p' hp' using ⟨hp', hφ.sign_eq hs hp'⟩

/-- Off the core the fan does not change. -/
theorem eventually_comp_eq (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J)
    (hc : ContinuousOn Θ {v | v 2 ≤ 0}) (hn : ∀ v, v 2 ≤ 0 → h (Θ v) ≤ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≤ 0) (hvc : Θ v ∉ φ.symm '' neckCore s) :
    ∀ᶠ v' in 𝓝 v, v' 2 ≤ 0 → (neckPush φ J ∘ Θ) v' = Θ v' := by
  filter_upwards [eventually_nhdsWithin_iff.1 ((hc v hv).eventually
    (hφ.eventually_neckPush_eq hJ hvc))] with v' h2 h3 using h2 h3 (hn v' h3)

omit [T2Space M] in
/-- A point which goes to a point off the core stays. -/
theorem apply_notMem (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s) {p : M}
    (hp : h p ≤ 0) (hpc : neckPush φ J p ∉ φ.symm '' neckCore s) : p ∉ φ.symm '' neckCore s :=
  ((hφ.neckPush_eq_or_mem hJ hs hp).resolve_right hpc) ▸ hpc

/-- **The pushed fan at a point of the plane off the core.** -/
theorem arrivesAt_comp (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s)
    (hc : ContinuousOn Θ {v | v 2 ≤ 0}) (hn : ∀ v, v 2 ≤ 0 → h (Θ v) ≤ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) (hxc : Θ x ∉ φ.symm '' neckCore s)
    (hΘ : ArrivesAt G h Θ x) : ArrivesAt G h' (neckPush φ J ∘ Θ) x :=
  hΘ.congr hx (hφ.eventually_comp_eq hJ hc hn hx.le hxc)
    ((hφ.eventually_sign_eq hs hxc).mono fun _ => And.right)

/-- **The pushed fan near an old base point.** -/
theorem isFanNear_comp (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s)
    (hc : ContinuousOn Θ {v | v 2 ≤ 0}) (hn : ∀ v, v 2 ≤ 0 → h (Θ v) ≤ 0) {p : M}
    (hp : p ∉ φ.symm '' neckCore s)
    (hΘ : IsFanNear G {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} (-1) Θ p) :
    IsFanNear G {p | 0 ≤ -1 * h' p} {p | -1 * h' p ≤ 0} (-1) (neckPush φ J ∘ Θ) p := by
  have hneg : ∀ {v : EuclideanSpace ℝ (Fin 3)}, 0 < -1 * v 2 → v 2 ≤ 0 := fun hv => by linarith
  obtain ⟨f, hf, hf', h1, h2⟩ := hΘ
  refine ⟨f, hf, hf', ?_, fun x hx hxp => ?_⟩
  · filter_upwards [h1, hφ.eventually_sign_eq hs hp] with q h3 h4 hB hq
    refine h3 ⟨(mem_sides_iff h4.2).1.1 hB.1, fun h5 => hB.2 ((mem_sides_iff h4.2).2.2 h5)⟩ ?_
    rintro ⟨v, hv, rfl⟩
    exact hq ⟨v, hv, hφ.neckPush_eq_self hJ (hn v (hneg hv)) h4.1⟩
  · have hxc : Θ x ∉ φ.symm '' neckCore s :=
      hφ.apply_notMem hJ hs (hn x hx.le) (by rwa [show neckPush φ J (Θ x) = p from hxp])
    have he := hφ.eventually_comp_eq hJ hc hn hx.le hxc
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < -1 * v 2} := isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    filter_upwards [h2 x hx ((he.self_of_nhds hx.le).symm.trans hxp), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds he.eventually_nhds] with v h3 h4 h5
    have h6 : neckPush φ J ∘ Θ =ᶠ[𝓝 v] Θ := by
      filter_upwards [h5, hopen.mem_nhds h4] with v' h6 h7 using h6 (hneg h7)
    rw [fanVelocity_congr h6, h6.eq_of_nhds]
    exact h3

end IsNeckChart

end FurtherProofs.KuperbergFramed

end
