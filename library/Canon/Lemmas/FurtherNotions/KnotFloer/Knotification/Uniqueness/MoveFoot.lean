/-
Feet of handles moved along a link.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.KirbySlide.ImplantedIsotopy
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.CarriesPair
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.AxisGerm
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.Foot

/-!
# Feet moved along a link

Any two feet on one component of a link correspond under a diffeomorphism that carries the link to
itself and moves points near this component only.

## Main definitions

* `FurtherNotions.KnotFloer.KeepsLink`: such diffeomorphisms.

## Main results

* `FurtherNotions.KnotFloer.IsFoot.exists_move`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] {l : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M l} {O : Set M}

/-- A diffeomorphism of an oriented three-manifold carries the link `L` to itself and moves the
points of a closed subset of `O` only. -/
structure KeepsLink (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M l) (O : Set M)
    (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) : Prop extends CarriesPair o L o L Ψ where
  exists_isClosed : ∃ C, IsClosed C ∧ C ⊆ O ∧ ∀ x ∉ C, Ψ x = x

namespace KeepsLink

variable {Ψ Ψ' : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}

theorem trans (h : KeepsLink o L O Ψ) (h' : KeepsLink o L O Ψ') :
    KeepsLink o L O (Ψ.trans Ψ') := by
  obtain ⟨C, hC, hCO, hΨ⟩ := h.exists_isClosed
  obtain ⟨C', hC', hCO', hΨ'⟩ := h'.exists_isClosed
  refine ⟨h.toCarriesPair.trans h'.toCarriesPair, C ∪ C', hC.union hC', union_subset hCO hCO',
    fun x hx => ?_⟩
  rw [Diffeomorph.coe_trans, comp_apply, hΨ x fun h => hx (.inl h), hΨ' x fun h => hx (.inr h)]

theorem symm (h : KeepsLink o L O Ψ) : KeepsLink o L O Ψ.symm := by
  obtain ⟨C, hC, hCO, hΨ⟩ := h.exists_isClosed
  exact ⟨h.toCarriesPair.symm, C, hC, hCO, fun x hx => Ψ.toEquiv.symm_apply_eq.2 (hΨ x hx).symm⟩

end KeepsLink

/-- A germ of a diffeomorphism of space that keeps the first axis, read in a foot, is the germ of a
diffeomorphism that keeps the link. -/
private theorem IsFoot.exists_implant {b : V3 → M} (h : IsFoot o L b) (hO : IsOpen O)
    (hbO : b 0 ∈ O) : ∀ᶠ z in 𝓝 (0 : V3), ∀ B : V3 → V3, B 0 = z →
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ B y) →
      (∀ᶠ y in 𝓝 0, y 1 = 0 ∧ y 2 = 0 → B y 1 = 0 ∧ B y 2 = 0) →
      0 < fderiv ℝ B 0 (EuclideanSpace.single 0 1) 0 → 0 < (fderiv ℝ B 0).det →
        ∃ Ψ, KeepsLink o L O Ψ ∧ ∀ᶠ y in 𝓝 0, Ψ (b y) = b (B y) := by
  have := L.t2Space
  obtain ⟨Φ, h0Φ, hΦ⟩ := h.isLocalDiffeomorphAt
  have hΦ0 : ∀ᶠ y in 𝓝 (0 : V3), y ∈ Φ.source := Φ.open_source.mem_nhds h0Φ
  obtain ⟨r, hr, hW⟩ := eventually_nhds_iff_ball.1 (hΦ0.and (h.mem_carrier_iff.and
    (h.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually_mem (hO.mem_nhds hbO))))
  have hloc : ∀ y ∈ ball (0 : V3) r, IsLocalDiffeomorphAt 𝓘(ℝ, V3) (𝓡 3) ∞ b y := fun y hy =>
    ⟨Φ, (hW y hy).1, hΦ⟩
  have hinj : InjOn b (ball 0 r) := fun y hy y' hy' e =>
    Φ.injOn (hW y hy).1 (hW y' hy').1 ((hΦ (hW y hy).1).symm.trans (e.trans (hΦ (hW y' hy').1)))
  filter_upwards [ball_mem_nhds 0 hr] with z hz B hB0 hBs hBA hP hd
  obtain ⟨Θ, hΘ, hΘA, hΘB⟩ := exists_isSupportedFamily_keeping_axis ⟨rfl, rfl⟩ hBs hBA hP hd
    (isOpen_ball (x := (0 : V3)) (ε := r))
    ((convex_ball _ _).segment_subset (mem_ball_self hr) (hB0 ▸ hz))
  obtain ⟨ψ, hψ, hψo, hψb⟩ := exists_isCompactlySupportedIsotopy hΘ isOpen_ball hloc hinj
  obtain ⟨-, -, -, C, hC, hCr, hΘC⟩ := id hΘ
  have hL : ∀ t x, ψ t x ∈ L.carrier ↔ x ∈ L.carrier := fun t x => by
    by_cases hx : x ∈ b '' ball 0 r
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [hψb t y hy, (hW _ (hΘ.mapsTo t hy)).2.1, hΘA, (hW y hy).2.1]
    · rw [hψo t x hx]
  refine ⟨ψ 1, ⟨⟨o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1, hL 1, fun c s =>
    L.runsAlong_of_isotopy hψ.1 (fun x => by rw [hψ.2.1]; rfl) (fun t x => (hL t x).2) 1 c s⟩,
    b '' C, ?_, ?_, fun x hx => ?_⟩, ?_⟩
  · exact (hC.image_of_continuousOn fun y hy =>
      (hloc y (hCr hy)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  · rintro _ ⟨y, hy, rfl⟩
    exact (hW y (hCr hy)).2.2
  · by_cases hx' : x ∈ b '' ball 0 r
    · obtain ⟨y, hy, rfl⟩ := hx'
      rw [hψb 1 y hy, hΘC 1 y fun h => hx ⟨y, h, rfl⟩]
    · exact hψo 1 x hx'
  · filter_upwards [hΘB, ball_mem_nhds 0 hr] with y hy hy'
    rw [hψb 1 y hy', hy]

/-- Two feet about one point correspond. -/
private theorem IsFoot.exists_eventuallyEq {b b' : V3 → M} (h : IsFoot o L b) (h' : IsFoot o L b')
    (e : b 0 = b' 0) (hO : IsOpen O) (hbO : b 0 ∈ O) :
    ∃ Ψ, KeepsLink o L O Ψ ∧ ∀ᶠ y in 𝓝 0, Ψ (b y) = b' y := by
  obtain ⟨Φ, h0Φ, hΦ⟩ := h.isLocalDiffeomorphAt
  obtain ⟨Φ', h0Φ', hΦ'⟩ := h'.isLocalDiffeomorphAt
  have hc := h'.isLocalDiffeomorphAt.contMDiffAt.continuousAt
  let B : V3 → V3 := Φ.symm ∘ b'
  have h0 : b' 0 ∈ Φ.target := by
    rw [← e, hΦ h0Φ]
    exact Φ.map_source h0Φ
  have hev : ∀ᶠ y in 𝓝 (0 : V3), b' y ∈ Φ.target := hc.eventually_mem (Φ.open_target.mem_nhds h0)
  have hB0 : B 0 = 0 := by
    change Φ.symm (b' 0) = 0
    rw [← e, hΦ h0Φ]
    exact Φ.left_inv h0Φ
  have hBs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ B y := by
    filter_upwards [hev, Φ'.open_source.mem_nhds h0Φ'] with y hy hy'
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b' y := ⟨Φ', hy', hΦ'⟩
    exact ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)).comp y
      h1.contMDiffAt).contDiffAt
  have hbB : ∀ᶠ y in 𝓝 0, b (B y) = b' y := by
    filter_upwards [hev] with y hy
    exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
  have hBt : Tendsto B (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hB0] using hBs.self_of_nhds.continuousAt
  have hBA : ∀ᶠ y in 𝓝 0, y 1 = 0 ∧ y 2 = 0 → B y 1 = 0 ∧ B y 2 = 0 := by
    filter_upwards [hbB, h'.mem_carrier_iff, hBt.eventually h.mem_carrier_iff] with y h₁ h₂ h₃ hy
    rwa [← h₃, h₁, h₂]
  have hBd : HasFDerivAt B (fderiv ℝ B 0) 0 :=
    (hBs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hax : Tendsto (axis true) (𝓝 0) (𝓝 0) :=
    (contMDiff_axis true).continuous.tendsto' _ _ (axis_zero true)
  have hP : 0 < fderiv ℝ B 0 (EuclideanSpace.single 0 1) 0 := by
    obtain ⟨a, φ, hφ, hbφ⟩ := h.runsAlong
    let u : ℝ → ℝ := fun t => B (axis true t) 0
    have hu : HasDerivAt u (fderiv ℝ B 0 (EuclideanSpace.single 0 1) 0) 0 := by
      have h₁ : axis true = fun t => t • (EuclideanSpace.single 0 1 : V3) :=
        funext fun t => PiLp.ext fun m => by simp [axis]
      have h₂ : HasDerivAt (axis true) (EuclideanSpace.single 0 1) 0 := by
        rw [h₁]
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 1 : V3)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        (HasFDerivAt.comp_hasDerivAt 0 (by rwa [axis_zero]) h₂)
    have hu0 : u 0 = 0 := by simp [u, axis_zero, hB0]
    have hφ' : HasDerivAt φ (deriv φ 0) (u 0) := by
      rw [hu0]
      exact (differentiableAt_of_deriv_ne_zero hφ.ne').hasDerivAt
    have hcomp := hφ'.comp 0 hu
    have hrun := (L.runsAlong_iff (a := a) (φ := φ ∘ u) hcomp.differentiableAt (by
      have hut : Tendsto u (𝓝 0) (𝓝 0) := by
        simpa only [ContinuousAt, hu0] using hu.continuousAt
      filter_upwards [hut.eventually hbφ, hax.eventually hbB, hax.eventually hBA] with t h₁ h₂ h₃
      rw [comp_apply, ← h₁, ← h₂]
      exact congrArg b (eq_axis_iff.2 (h₃ (by simp [axis]))))).1 h'.runsAlong
    rw [hcomp.deriv] at hrun
    exact (pos_iff_pos_of_mul_pos hrun).1 hφ
  have hd : 0 < (fderiv ℝ B 0).det := by
    rw [← Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos]
    refine Manifold.Orientation.PreservesAt.of_comp_left (o' := Manifold.Orientation.euclidean 3)
      (g := b) (hB0.symm ▸ h.preservesAt)
      (h'.preservesAt.congr_of_eventuallyEq (hbB.mono fun y hy => hy.symm))
      (hB0.symm ▸ h.isLocalDiffeomorphAt.mdifferentiableAt (by simp))
      hBd.differentiableAt.mdifferentiableAt
  obtain ⟨Ψ, hΨ, hΨB⟩ := (h.exists_implant hO hbO).self_of_nhds B hB0 hBs hBA hP hd
  exact ⟨Ψ, hΨ, by filter_upwards [hΨB, hbB] with y h₁ h₂ using h₁.trans h₂⟩

/-- A point of a link is moved along its component. -/
private theorem exists_keepsLink_apply_eq (o : Manifold.Orientation (𝓡 3) M)
    (L : Knot.Link (𝓡 3) M l) {c : Fin l} (hO : IsOpen O) (hL : range (L c) ⊆ O) (s t : ℝ) :
    ∃ Ψ, KeepsLink o L O Ψ ∧ Ψ (L c s) = L c t := by
  refine (isPreconnected_univ (α := ℝ)).induction₂
    (fun s t => ∃ Ψ, KeepsLink o L O Ψ ∧ Ψ (L c s) = L c t) (fun s _ => ?_)
    (fun _ _ _ _ _ _ ⟨Ψ, h, e⟩ ⟨Ψ', h', e'⟩ => ⟨_, h.trans h', (congrArg Ψ' e).trans e'⟩)
    (fun _ _ _ _ ⟨Ψ, h, e⟩ => ⟨_, h.symm, Ψ.toEquiv.symm_apply_eq.2 e.symm⟩)
    (mem_univ s) (mem_univ t)
  obtain ⟨b, hb, hbs⟩ := exists_isFoot o L c s
  obtain ⟨Φ, h0Φ, hΦ⟩ := hb.isLocalDiffeomorphAt
  have h0 : L c s ∈ Φ.target := by
    rw [← hbs, hΦ h0Φ]
    exact Φ.map_source h0Φ
  have hz : Tendsto (fun t => Φ.symm (L c t)) (𝓝 s) (𝓝 0) := by
    have h1 : ContinuousAt (Φ.symm ∘ L c) s :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h0)).continuousAt.comp
        (L.contMDiff c).continuous.continuousAt
    have h2 : Φ.symm (L c s) = 0 := by
      rw [← hbs, hΦ h0Φ]
      exact Φ.left_inv h0Φ
    rw [← h2]
    exact h1
  refine nhdsWithin_le_nhds ?_
  filter_upwards [hz.eventually (hb.exists_implant hO (hL ⟨s, hbs.symm⟩)),
    hz.eventually hb.mem_carrier_iff,
    (L.contMDiff c).continuous.continuousAt.eventually_mem (Φ.open_target.mem_nhds h0)]
    with t h₁ h₂ h₃
  have h₄ : b (Φ.symm (L c t)) = L c t := (hΦ (Φ.map_target h₃)).trans (Φ.right_inv h₃)
  have h₅ := h₂.1 (by rw [h₄]; exact mem_iUnion.2 ⟨c, t, rfl⟩)
  obtain ⟨Ψ, hΨ, hΨb⟩ := h₁ (fun y => y + Φ.symm (L c t)) (zero_add _)
    (.of_forall fun y => by fun_prop) (.of_forall fun y hy => by
      simp only [PiLp.add_apply, hy, zero_add]
      exact h₅) (by simp) (by simp [ContinuousLinearMap.det])
  refine ⟨Ψ, hΨ, ?_⟩
  have h₆ := hΨb.self_of_nhds
  rwa [hbs, zero_add, h₄] at h₆

/-- Feet are carried to feet. -/
theorem IsFoot.map {N : Type*} [TopologicalSpace N] [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N]
    {l' : ℕ} {o' : Manifold.Orientation (𝓡 3) N} {L' : Knot.Link (𝓡 3) N l'} {b : V3 → M}
    (h : IsFoot o L b) {Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} (hΨ : CarriesPair o L o' L' Ψ) :
    IsFoot o' L' (Ψ ∘ b) where
  isLocalDiffeomorphAt := h.isLocalDiffeomorphAt.comp _ _ (Ψ.isLocalDiffeomorph _)
  preservesAt := (hΨ.preserves _).comp h.preservesAt (Ψ.contMDiff.mdifferentiable (by simp) _)
    (h.isLocalDiffeomorphAt.mdifferentiableAt (by simp))
  mem_carrier_iff := h.mem_carrier_iff.mono fun y hy => (hΨ.mem_carrier_iff _).trans hy
  runsAlong := h.runsAlong.comp fun c u _ => hΨ.runsAlong c u

/-- **Feet are moved along the components**: any two feet on one component of a link correspond
under a diffeomorphism that keeps the link and moves points near this component only. -/
theorem IsFoot.exists_move {b b' : V3 → M} (h : IsFoot o L b) (h' : IsFoot o L b') {c : Fin l}
    (hb : b 0 ∈ range (L c)) (hb' : b' 0 ∈ range (L c)) (hO : IsOpen O) (hL : range (L c) ⊆ O) :
    ∃ Ψ, KeepsLink o L O Ψ ∧ ∀ᶠ y in 𝓝 0, Ψ (b y) = b' y := by
  obtain ⟨s, hs⟩ := hb
  obtain ⟨t, ht⟩ := hb'
  obtain ⟨Ψ, hΨ, e⟩ := exists_keepsLink_apply_eq o L hO hL s t
  rw [hs, ht] at e
  obtain ⟨Ψ', hΨ', e'⟩ := (h.map hΨ.toCarriesPair).exists_eventuallyEq h' e hO
    (by rw [comp_apply, e, ← ht]; exact hL ⟨t, rfl⟩)
  exact ⟨_, hΨ.trans hΨ', e'⟩

end FurtherNotions.KnotFloer
