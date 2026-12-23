/-
The transition between the boxes at the two ends of a connection.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Orbits

/-!
# The transition of a connection

Near a connection from the direction `1` of one box to the direction `1` of another, following the
orbits gives mutually inverse transitions between the coordinates of orbits near the two axes: the
angle of the one coordinate and the other one scaled by its norm.

## Main definitions

* `HandleCalculus.Cerf.sideCoord`, `axisCoord`: the coordinates of an orbit near the two axes.

## Main results

* `HandleCalculus.Cerf.exists_boxTransition`: a box read in another along a time;
* `HandleCalculus.Cerf.IsOrderedFamily.exists_transition`: the transitions.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

/-- The coordinates of the orbit of a point near the first axis. -/
def sideCoord (q : ℂ × ℂ) : ℝ × ℂ := (q.1.arg, ‖q.1‖ • q.2)

/-- The coordinates of the orbit of a point near the second axis. -/
def axisCoord (q : ℂ × ℂ) : ℝ × ℂ := (q.2.arg, ‖q.2‖ • q.1)

/-- The angle is smooth off the negative real axis. -/
theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  rw [show Complex.arg = fun z => (Complex.log z).im from
    funext fun z => (Complex.log_im z).symm]
  exact Complex.imCLM.contDiff.contDiffAt.comp z
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

/-- The side coordinates are smooth where the first angle is continuous. -/
theorem contDiffAt_sideCoord {q : ℂ × ℂ} (h : q.1 ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ sideCoord q :=
  ((contDiffAt_arg h).comp q contDiffAt_fst).prodMk
    ((contDiffAt_fst.norm ℝ (Complex.slitPlane_ne_zero h)).smul contDiffAt_snd)

/-- The axis coordinates are smooth where the second angle is continuous. -/
theorem contDiffAt_axisCoord {q : ℂ × ℂ} (h : q.2 ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ axisCoord q :=
  ((contDiffAt_arg h).comp q contDiffAt_snd).prodMk
    ((contDiffAt_snd.norm ℝ (Complex.slitPlane_ne_zero h)).smul contDiffAt_fst)

/-- The direction has the angle. -/
theorem circleExp_arg_eq_smul {z : ℂ} (hz : z ≠ 0) :
    ((Circle.exp z.arg : Circle) : ℂ) = ‖z‖⁻¹ • z := by
  rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Complex.norm_mul_exp_arg_mul_I]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A box read in another along a fixed time, near a point. -/
theorem exists_boxTransition {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin 4)}
    (hφ : IsFlowOf φ X) {d d' : ℂ × ℂ → M} (hd : IsFlowBox φ d) (hd' : IsFlowBox φ d') {t : ℝ}
    {p₀ q₀ : ℂ × ℂ} (hp : p₀ ∈ boxDomain) (hq : q₀ ∈ boxDomain) (h : φ t (d p₀) = d' q₀) :
    ∃ Γ : ℂ × ℂ → ℂ × ℂ, Γ p₀ = q₀ ∧
      ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ Γ p ∧ Γ p ∈ boxDomain ∧ φ t (d p) = d' (Γ p) := by
  have hl := hd'.isLocalDiffeomorphAt q₀ hq
  set e := hl.localInverse
  have h1 : ∀ p ∈ boxDomain, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (fun p => φ t (d p)) p :=
    fun p hp => (hφ.contMDiff_time t).contMDiffAt.comp p
      (hd.isLocalDiffeomorphAt p hp).contMDiffAt
  have h0 : φ t (d p₀) ∈ e.source := h ▸ hl.localInverse_mem_source
  have he : e (φ t (d p₀)) = q₀ := by
    rw [h]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hsrc : ∀ᶠ p in 𝓝 p₀, φ t (d p) ∈ e.source :=
    (h1 p₀ hp).continuousAt.eventually (e.open_source.mem_nhds h0)
  have hcont : ContinuousAt (fun p => e (φ t (d p))) p₀ :=
    ((hl.contmdiffOn_localInverse.contMDiffAt (e.open_source.mem_nhds h0)).comp p₀
      (h1 p₀ hp)).continuousAt
  refine ⟨fun p => e (φ t (d p)), he, ?_⟩
  filter_upwards [hsrc, isOpen_boxDomain.mem_nhds hp,
    hcont.eventually (isOpen_boxDomain.mem_nhds
      (show e (φ t (d p₀)) ∈ boxDomain by rw [he]; exact hq))] with p hp1 hp2 hp3
  exact ⟨((hl.contmdiffOn_localInverse.contMDiffAt (e.open_source.mem_nhds hp1)).comp p
    (h1 p hp2)).contDiffAt, hp3, (hl.localInverse_right_inv hp1).symm⟩

namespace IsOrderedFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M} {c : Fin m → ℂ × ℂ → M}
  (F : IsOrderedFamily g a b W ψ c) [T2Space M] [CompactSpace M]
include F

/-- The transitions of a connection between the directions `1`. -/
theorem exists_transition {u : P} {l k : Fin m} {t : ℝ} (h : ψ u t (c l (0, 1)) = c k (1, 0)) :
    ∃ G H : ℝ × ℂ → ℝ × ℂ, G 0 = 0 ∧ H 0 = 0 ∧
      (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ G q ∧ ContDiffAt ℝ ∞ H q ∧ H (G q) = q ∧
        ∃ s, ψ u s (c k ((Circle.exp q.1 : ℂ), q.2)) = c l ((G q).2, (Circle.exp (G q).1 : ℂ))) ∧
      ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ p ∈ (boxDomain : Set (ℂ × ℂ)),
        ψ u t (c l (0, (Circle.exp θ : ℂ))) = c k p ∧ H (θ, 0) = sideCoord p := by
  have hφ := F.isFlow u
  have hl : ((0 : ℂ), (1 : ℂ)) ∈ boxDomain := ⟨by simp, by simp⟩
  have hk : ((1 : ℂ), (0 : ℂ)) ∈ boxDomain := ⟨by simp, by simp⟩
  have h' : ψ u (-t) (c k (1, 0)) = c l (0, 1) := by rw [← h, hφ.neg_apply]
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_boxTransition hφ (F.isFlowBox u k) (F.isFlowBox u l) hk hl h'
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_boxTransition hφ (F.isFlowBox u l) (F.isFlowBox u k) hl hk h
  set side : ℝ × ℂ → ℂ × ℂ := fun q => ((Circle.exp q.1 : ℂ), q.2)
  set axis : ℝ × ℂ → ℂ × ℂ := fun q => (q.2, (Circle.exp q.1 : ℂ))
  have hside : ContDiff ℝ ∞ side :=
    (contDiff_circleExp.comp contDiff_fst).prodMk contDiff_snd
  have haxis : ContDiff ℝ ∞ axis :=
    contDiff_snd.prodMk (contDiff_circleExp.comp contDiff_fst)
  have hs0 : side 0 = (1, 0) := by simp [side]
  have ha0 : axis 0 = (0, 1) := by simp [axis]
  set G := fun q => axisCoord (Γ (side q))
  set H := fun q => sideCoord (Δ (axis q))
  have hG0 : G 0 = 0 := by simp [G, hs0, hΓ0, axisCoord]
  have hH0 : H 0 = 0 := by simp [H, ha0, hΔ0, sideCoord]
  have hslit : ∀ᶠ z : ℂ in 𝓝 1, z ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have hS : Tendsto side (𝓝 0) (𝓝 (1, 0)) := hs0 ▸ hside.continuous.tendsto 0
  have hA : Tendsto axis (𝓝 0) (𝓝 (0, 1)) := ha0 ▸ haxis.continuous.tendsto 0
  have hΓc : Tendsto (fun q => Γ (side q)) (𝓝 0) (𝓝 (0, 1)) :=
    (hΓ0 ▸ hΓ.self_of_nhds.1.continuousAt.tendsto :
      Tendsto Γ (𝓝 (1, 0)) (𝓝 (0, 1))).comp hS
  have hΔc : Tendsto (fun q => Δ (axis q)) (𝓝 0) (𝓝 (1, 0)) :=
    (hΔ0 ▸ hΔ.self_of_nhds.1.continuousAt.tendsto :
      Tendsto Δ (𝓝 (0, 1)) (𝓝 (1, 0))).comp hA
  have hGev : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ G q ∧
      ∃ s, ψ u s (c k (side q)) = c l (axis (G q)) := by
    filter_upwards [hS.eventually hΓ, (continuous_snd.tendsto _).comp hΓc |>.eventually hslit,
      ((continuous_fst.norm.mul continuous_snd.norm).tendsto _).comp hΓc |>.eventually
        (eventually_lt_nhds (show ‖(0 : ℂ)‖ * ‖(1 : ℂ)‖ < 2 by simp))]
      with q ⟨hq1, hq2, hq3⟩ hq4 hq5
    simp only [Function.comp_apply, Pi.mul_apply] at hq4 hq5
    refine ⟨ContDiffAt.comp (g := axisCoord) (f := fun q => Γ (side q)) q
      (contDiffAt_axisCoord hq4) (hq1.comp q hside.contDiffAt), ?_⟩
    obtain ⟨s, hs, es⟩ := exists_boxFlow_snd_unit (Complex.slitPlane_ne_zero hq4) hq5
    refine ⟨s + -t, ?_⟩
    rw [hφ.map_add, hq3, (F.isFlowBox u l).flow_eq _ hq2 s hs, es]
    simp only [axis, G, axisCoord, circleExp_arg_eq_smul (Complex.slitPlane_ne_zero hq4)]
  have hHev : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ H q ∧ axis q ∈ boxDomain ∧ Δ (axis q) ∈ boxDomain ∧
      ψ u t (c l (axis q)) = c k (Δ (axis q)) := by
    filter_upwards [hA.eventually hΔ, (continuous_fst.tendsto _).comp hΔc |>.eventually hslit,
      hA.eventually (isOpen_boxDomain.mem_nhds hl)] with q ⟨hq1, hq2, hq3⟩ hq4 hq5
    exact ⟨ContDiffAt.comp (g := sideCoord) (f := fun q => Δ (axis q)) q
      (contDiffAt_sideCoord hq4) (hq1.comp q haxis.contDiffAt), hq5, hq2, hq3⟩
  obtain ⟨r, hr, horb⟩ := F.exists_radius_orbit k
  have hGc : Tendsto G (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt G 0 := hGev.self_of_nhds.1.continuousAt
    simpa only [ContinuousAt, hG0] using h
  refine ⟨G, H, hG0, hH0, ?_, ?_⟩
  · have hsm : ∀ᶠ q : ℝ × ℂ in 𝓝 0, |q.1| < 1 ∧ ‖q.2‖ < min r 2 := by
      refine ((continuous_fst.abs.tendsto 0).eventually (eventually_lt_nhds ?_)).and
        ((continuous_snd.norm.tendsto 0).eventually (eventually_lt_nhds ?_))
      · simp
      · simp [hr]
    have hΔG : Tendsto (fun q => Δ (axis (G q))) (𝓝 0) (𝓝 (1, 0)) := hΔc.comp hGc
    filter_upwards [hGev, hHev, hGc.eventually hHev, hsm,
      (continuous_fst.tendsto _).comp hΔG |>.eventually hslit,
      ((continuous_fst.norm.mul continuous_snd.norm).tendsto _).comp hΔG |>.eventually
        (eventually_lt_nhds (show ‖(1 : ℂ)‖ * ‖(0 : ℂ)‖ < r by simp [hr]))]
      with q ⟨hq1, s, hs⟩ hq2 ⟨_, _, hΔd, hq3⟩ ⟨hq4, hq5⟩ hq6 hq7
    simp only [Function.comp_apply, Pi.mul_apply] at hq6 hq7
    refine ⟨hq1, hq2.1, ?_, s, hs⟩
    have hd : side q ∈ boxDomain :=
      ⟨(Circle.norm_coe _).trans_lt one_lt_two, hq5.trans_le (min_le_right _ _)⟩
    have e : ψ u (t + s) (c k (side q)) = c k (Δ (axis (G q))) := by
      rw [hφ.map_add, hs, hq3]
    obtain ⟨e1, e2⟩ := horb u _ hd _ hΔd (Circle.coe_ne_zero _) (Complex.slitPlane_ne_zero hq6)
      (by simpa [side] using hq5.trans_le (min_le_left r 2)) hq7 _ e
    simp only [side, Circle.norm_coe, one_smul, inv_one] at e1 e2
    refine Prod.ext ?_ e1.symm
    show (Δ (axis (G q))).1.arg = q.1
    rw [← Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 (Complex.slitPlane_ne_zero hq6))),
      ← Complex.real_smul, ← e2, Circle.coe_exp, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.2]
    constructor <;> linarith [abs_lt.1 hq4, Real.two_le_pi]
  · have hT : Tendsto (fun θ : ℝ => ((θ, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [hT.eventually hHev] with θ ⟨_, _, hd, he⟩
    exact ⟨_, hd, he, rfl⟩

end IsOrderedFamily

end HandleCalculus.Cerf

end
