import Canon.Lemmas.Links3.Proofs.Knot.SurfaceInFourSpace
import Canon.Other.Proofs.Knot.Cobordism.Supported
import Canon.Published3.Knot.CobordismOverDisc
import Canon.Published3.Knot.CollaredCobordism

/-!
# Collared cobordisms and cobordisms over a disc

Some proofs say of a cobordism in the slab `ℝ³ × [0, 1]` that it has product collars, or that it is
a product outside a disc of the plane, and compare two of them by isotopies that rest outside the
disc. The official notions say this of surfaces in four-space. Every cobordism in the slab is such a
surface (`Published3.Links.SurfaceInFourSpace.exists_isSame`), and on it the notions agree.

## Main results

* `Published3.Links.SurfaceInFourSpace.IsSame.isCollared_iff`
* `Published3.Links.SurfaceInFourSpace.IsSame.isSupportedOver_iff`
* `Published3.Links.SurfaceInFourSpace.IsSame.isIsotopicOver_iff`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Canon (SpaceTime tangentSpan shadowPoint openRoundDisc)

namespace Published3.Links.SurfaceInFourSpace

/-- Being outside an open round disc of the plane, in coordinates and with the distance. -/
theorem shadowPoint_notMem_iff {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (p : SpaceTime) :
    shadowPoint p ∉ openRoundDisc c r ↔ r ≤ dist (Diagram.vertProj p.1) !₂[c.1, c.2] := by
  have h : dist (Diagram.vertProj p.1) !₂[c.1, c.2] ^ 2 = (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Diagram.vertProj, Fin.sum_univ_two, Real.dist_eq]
  refine (not_congr ?_).trans not_lt
  rw [← sq_lt_sq₀ dist_nonneg hr.le, h]
  rfl

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {T T' : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne} {S S' : Knot.SurfaceInFourSpace L₀ L₁}

/-- **Collars.**  A cobordism in the slab has product collars exactly when it has as a surface in
four-space. -/
theorem IsSame.isCollared_iff (h : IsSame T S) : T.IsCollared ↔ IsCollared S := by
  simp only [Canon.LinkCobordism.IsCollared, IsCollared, h.surface_eq, L₀.image_toPeriodOne,
    L₁.image_toPeriodOne]
  exact exists_congr fun ε => and_congr_right fun _ =>
    ⟨fun H => ⟨fun t ht x => (H x t).1 ht, fun t ht x => (H x t).2 ht⟩,
      fun H x t => ⟨fun ht => H.1 t ht x, fun ht => H.2 t ht x⟩⟩

/-- **Support over a disc.** A cobordism in the slab is supported over a disc exactly when it is as
a surface in four-space. -/
theorem IsSame.isSupportedOver_iff (h : IsSame T S) (c : ℝ × ℝ) (r : ℝ) :
    T.IsSupportedOver c r ↔ IsSupportedOver S !₂[c.1, c.2] r := by
  constructor
  · rintro ⟨s, hs, H⟩
    refine ⟨s, hs.1, hs.2, fun x hx t ht => ?_⟩
    rw [h.surface_eq, H (x, t) ((shadowPoint_notMem_iff hs.1 _).2 hx), L₀.image_toPeriodOne]
    exact and_iff_right ht
  · rintro ⟨s, hs, hsr, H⟩
    refine ⟨s, ⟨hs, hsr⟩, fun p hp => ?_⟩
    rw [L₀.image_toPeriodOne, ← h.surface_eq]
    refine ⟨fun hpS => ?_, fun hpS => (H p.1 ((shadowPoint_notMem_iff hs _).1 hp) p.2 hpS.1).2 hpS.2⟩
    have hp2 := S.subset_slab hpS
    exact ⟨hp2, (H p.1 ((shadowPoint_notMem_iff hs _).1 hp) p.2 hp2).1 hpS⟩

/-- A tangent frame is positive for a cobordism in the slab exactly when the forms of the same
surface in four-space are positive on it, taken in the other order. -/
theorem IsSame.isPositiveFrame_iff (h : IsSame T S) {p u v : SpaceTime} (hp : p ∈ T.carrier)
    (hu : u ∈ tangentSpan T.carrier p) (hv : v ∈ tangentSpan T.carrier p) :
    T.IsPositiveFrame p v u ↔ 0 < Knot.wedge (S.coframe p) u v := by
  refine ⟨h.wedge_pos p u v, fun hpos => ?_⟩
  have hli : LinearIndependent ℝ ![v, u] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : Knot.wedge (S.coframe p) u (a • v + b • u) = a * Knot.wedge (S.coframe p) u v := by
      simp only [Knot.wedge, map_add, map_smul, smul_eq_mul]
      ring
    have h2 : Knot.wedge (S.coframe p) (a • v + b • u) v = b * Knot.wedge (S.coframe p) u v := by
      simp only [Knot.wedge, map_add, map_smul, smul_eq_mul]
      ring
    rw [hab] at h1 h2
    simp only [Knot.wedge, map_zero, mul_zero, zero_mul, sub_zero] at h1 h2
    exact ⟨(mul_eq_zero.1 h1.symm).resolve_right hpos.ne',
      (mul_eq_zero.1 h2.symm).resolve_right hpos.ne'⟩
  refine (T.isPositiveFrame_or_swap hp hv hu hli).resolve_right fun h1 => ?_
  have := h.wedge_pos p v u h1
  simp only [Knot.wedge] at this hpos
  linarith

/-- The frames of a parametrization by a piece of the half plane, taken in the other order, are
positive for the cobordism in the slab. -/
theorem IsSame.isPositiveFrame_fderiv (h : IsSame T S) {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (hφ : Knot.IsHalfPlaneChart S.surface S.coframe U φ) {q : ℝ × ℝ} (hq : q ∈ U) (h0 : 0 ≤ q.2) :
    T.IsPositiveFrame (φ q) (fderiv ℝ φ q (0, 1)) (fderiv ℝ φ q (1, 0)) := by
  refine (h.isPositiveFrame_iff ?_ ?_ ?_).2 (hφ.2.2.2.2 q hq h0).1
  · exact h.surface_eq ▸ mem_of_isHalfPlaneChart hφ hq h0
  · exact h.surface_eq ▸ fderiv_mem_tangentSpan_of_isHalfPlaneChart hφ hq h0 _
  · exact h.surface_eq ▸ fderiv_mem_tangentSpan_of_isHalfPlaneChart hφ hq h0 _

/-- A bijection that fixes both ends of the slab moves no other point into them. -/
theorem height_apply_iff {e : SpaceTime ≃ SpaceTime} (he : ∀ x, e (x, 0) = (x, 0) ∧ e (x, 1) = (x, 1))
    (p : SpaceTime) : (e p).2 = 0 ∨ (e p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hfix : ∀ p : SpaceTime, p.2 = 0 ∨ p.2 = 1 → e p = p := by
    rintro ⟨x, t⟩ (rfl | rfl)
    exacts [(he x).1, (he x).2]
  refine ⟨fun h => ?_, fun h => by rwa [hfix p h]⟩
  rwa [e.injective (hfix _ h)] at h

/-- A diffeomorphism that fixes both ends of the slab and carries the positive frames of one
cobordism to those of another carries parametrizations to parametrizations. -/
theorem IsSame.isHalfPlaneChart_comp (h : IsSame T S) (h' : IsSame T' S') {e : SpaceTime ≃ SpaceTime}
    (hs : ContDiff ℝ ∞ e) (hs' : ContDiff ℝ ∞ e.symm)
    (he : ∀ x, e (x, 0) = (x, 0) ∧ e (x, 1) = (x, 1)) (himg : e '' T.carrier = T'.carrier)
    (hpos : ∀ p u v, T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v)) {U : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → SpaceTime} (hφ : Knot.IsHalfPlaneChart S.surface S.coframe U φ) :
    Knot.IsHalfPlaneChart S'.surface S'.coframe U (e ∘ φ) := by
  refine ⟨hφ.1, hs.comp_contDiffOn hφ.2.1, e.injective.comp_injOn hφ.2.2.1, fun U' hU' hU'o => ?_,
    fun q hq h0 => ⟨?_, (height_apply_iff he _).trans (hφ.2.2.2.2 q hq h0).2⟩⟩
  · obtain ⟨W, hW, hWe⟩ := hφ.2.2.2.1 U' hU' hU'o
    refine ⟨e.symm ⁻¹' W, hW.preimage hs'.continuous, ?_⟩
    rw [image_comp, hWe, image_inter e.injective, h.surface_eq, himg, h'.surface_eq,
      e.image_eq_preimage_symm]
  · have hd := ((hs.differentiable (by simp)) (φ q)).hasFDerivAt.comp q
      ((hφ.2.1.differentiableOn (by simp)).differentiableAt (hφ.1.mem_nhds hq)).hasFDerivAt
    rw [hd.fderiv]
    exact h'.wedge_pos _ _ _ (hpos _ _ _ (h.isPositiveFrame_fderiv hφ hq h0))

/-- A diffeomorphism that carries parametrizations to parametrizations carries positive frames to
positive frames. -/
theorem IsSame.isPositiveFrame_apply (h : IsSame T S) (h' : IsSame T' S') {e : SpaceTime → SpaceTime}
    (hs : ContDiff ℝ ∞ e) (he : ∀ U φ, Knot.IsHalfPlaneChart S.surface S.coframe U φ →
      Knot.IsHalfPlaneChart S'.surface S'.coframe U (e ∘ φ)) {p u v : SpaceTime}
    (hpos : T.IsPositiveFrame p u v) :
    T'.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v) := by
  obtain ⟨U, φ, hφ, q, hq, h0, rfl⟩ := S.exists_chart p
    (h.surface_eq ▸ Canon.LinkCobordism.mem_carrier_of_isPositiveFrame T hpos)
  have h1 := h.isPositiveFrame_fderiv hφ hq h0
  have h2 := h'.isPositiveFrame_fderiv (he U φ hφ) hq h0
  have hd := ((hs.differentiable (by simp)) (φ q)).hasFDerivAt.comp q
    ((hφ.2.1.differentiableOn (by simp)).differentiableAt (hφ.1.mem_nhds hq)).hasFDerivAt
  rw [hd.fderiv] at h2
  obtain ⟨hu, hv⟩ := Canon.LinkCobordism.mem_tangentSpan_of_isPositiveFrame T hpos
  rw [← T.span_pair_eq_tangentSpan h1, Submodule.mem_span_pair] at hu hv
  obtain ⟨a, b, rfl⟩ := hu
  obtain ⟨c, d, rfl⟩ := hv
  simp only [map_add, map_smul]
  exact (isPositiveFrame_comb_iff h2 a b c d).2 ((isPositiveFrame_comb_iff h1 a b c d).1 hpos)

/-- A continuous family of bijections from the identity that fixes both ends of the slab keeps the
slab. -/
theorem mem_slab_iff_of_family {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : Continuous fun q : ℝ × SpaceTime => F q.1 q.2) (h0 : ∀ p, F 0 p = p)
    (he : ∀ u x, F u (x, 0) = (x, 0) ∧ F u (x, 1) = (x, 1)) (u : ℝ) (p : SpaceTime) :
    (F u p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := by
  by_cases hp : p.2 = 0 ∨ p.2 = 1
  · have : F u p = p := by
      obtain ⟨x, t⟩ := p
      rcases hp with rfl | rfl
      exacts [(he u x).1, (he u x).2]
    rw [this]
  have hc : Continuous fun v => (F v p).2 := (hF.comp (by fun_prop : Continuous fun v => (v, p))).snd
  have hne : ∀ a : ℝ, a = 0 ∨ a = 1 → a ∉ range fun v => (F v p).2 := by
    rintro a ha ⟨v, rfl⟩
    exact hp ((height_apply_iff (he v) p).1 ha)
  have hlt : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ v w, (F v p).2 ≤ a → (F w p).2 ≤ a := fun a ha v w hv => by
    by_contra hw
    exact hne a ha (mem_range_of_exists_le_of_exists_ge hc ⟨v, hv⟩ ⟨w, (not_le.1 hw).le⟩)
  have hgt : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ v w, a ≤ (F v p).2 → a ≤ (F w p).2 := fun a ha v w hv => by
    by_contra hw
    exact hne a ha (mem_range_of_exists_le_of_exists_ge hc ⟨w, (not_le.1 hw).le⟩ ⟨v, hv⟩)
  have hi : ∀ v w, (F v p).2 ∈ Icc (0 : ℝ) 1 → (F w p).2 ∈ Icc (0 : ℝ) 1 := fun v w hv =>
    ⟨hgt 0 (Or.inl rfl) v w hv.1, hlt 1 (Or.inr rfl) v w hv.2⟩
  exact ⟨fun hv => by simpa only [h0] using hi u 0 hv, fun hv => hi 0 u (by simpa only [h0] using hv)⟩

/-- **Isotopy over a disc.** Two cobordisms in the slab are isotopic over a disc exactly when they
are as surfaces in four-space. -/
theorem IsSame.isIsotopicOver_iff (h : IsSame T S) (h' : IsSame T' S') (c : ℝ × ℝ) (r : ℝ) :
    T.IsIsotopicOver T' c r ↔ IsIsotopicOver S S' !₂[c.1, c.2] r := by
  constructor
  · rintro ⟨s, hs, F, h₁, h₂, h₃, h₄, -, h₆, h₇, h₈⟩
    have hF : ∀ u, ContDiff ℝ ∞ (F u) := fun u => h₁.comp (contDiff_const.prodMk contDiff_id)
    have hF' : ∀ u, ContDiff ℝ ∞ (F u).symm := fun u => h₂.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨fun u => ⟨F u, (hF u).contMDiff, (hF' u).contMDiff⟩, h₁, fun p => ?_, h₄,
      ⟨s, hs.1, hs.2, fun u x t hx => h₆ u (x, t) ((shadowPoint_notMem_iff hs.1 _).2 hx)⟩, ?_,
      fun U φ hφ => h.isHalfPlaneChart_comp h' (hF 1) (hF' 1) (h₄ 1) h₇ h₈ hφ⟩
    · exact congrArg (fun e : SpaceTime ≃ SpaceTime => e p) h₃
    · rw [h.surface_eq, h'.surface_eq]
      exact h₇
  · rintro ⟨ψ, h₁, h₂, h₃, ⟨s, hs, hsr, h₄⟩, h₅, h₆⟩
    refine ⟨s, ⟨hs, hsr⟩, fun u => (ψ u).toEquiv, h₁, Knot.contDiff_symm_family ψ h₁, Equiv.ext h₂, h₃,
      mem_slab_iff_of_family h₁.continuous h₂ h₃,
      fun u p hp => h₄ u p.1 p.2 ((shadowPoint_notMem_iff hs _).1 hp), ?_,
      fun p u v hpos => h.isPositiveFrame_apply h' (ψ 1).contMDiff.contDiff h₆ hpos⟩
    rw [← h.surface_eq, ← h'.surface_eq]
    exact h₅

end Published3.Links.SurfaceInFourSpace
