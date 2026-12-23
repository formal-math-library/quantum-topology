/-
The page turn of an open book that contains a screw.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ScrewCurve
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TurningFlow

/-!
# Turning the pages of a screw

After a half twist an open book contains a screw: coordinates `Ψ (τ, z)` in which the binding is
`z = ± 1` and the angle is that of `e ^ (i τ) (z ^ 2 - 1)`.  We choose the page turn so that in the
screw it follows a mean of the screw field and the rotation about the strands.  If the screw is
longer than one turn, then a point of it that returns to nearly the same height after a whole turn
of the pages is close to one of the two strands, and it returns not lower.

## Main definitions

* `FurtherProofs.ContactClass.IsScrewBox`: the coordinates of a screw.

## Main results

* `FurtherProofs.ContactClass.IsScrewBox.exists_pageTurn`: the page turn of a screw.
-/

open Set Function Filter Metric FarFloer.Contact
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {Ψ : ℝ × ℂ → M}
  {k a b : ℝ}

/-- The points of the coordinate space of a screw at the times between `a` and `b` at which
`z ^ 2 - 1` is less than `r`. -/
def screwRegion (a b r : ℝ) : Set (ℝ × ℂ) := Ioo a b ×ˢ {z | ‖z ^ 2 - 1‖ < r}

/-- `Ψ` are *screw coordinates* of the book with angle `ρ` and tubes `T` at the times between `a`
and `b`; the tubes are at latitudes above `k`. -/
structure IsScrewBox (ρ : M → ℂ) (T : Knot.Tube L) (Ψ : ℝ × ℂ → M) (k a b : ℝ) : Prop where
  /-- The coordinates are smooth with smooth inverses. -/
  isLocalDiffeomorphAt : ∀ q ∈ screwRegion a b 3,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ q
  /-- Different coordinates belong to different points. -/
  injOn : InjOn Ψ (screwRegion a b 3)
  /-- The two strands lie in the binding. -/
  mem_binding : ∀ q ∈ screwRegion a b 3, q.2 ^ 2 = 1 → Ψ q ∈ ⋃ i, range (L i)
  /-- Off the strands the angle grows with the time. -/
  angle_eq : ∀ q ∈ screwRegion a b 3, ∀ u : ℝ, (q.1 + u, q.2) ∈ screwRegion a b 3 →
    q.2 ^ 2 ≠ 1 → ρ (Ψ (q.1 + u, q.2)) = Circle.exp u * ρ (Ψ q)
  /-- The tubes are close to the strands. -/
  lt_latitude : ∀ i p, ‖p.2‖ ≤ 2 → ∀ q ∈ screwRegion a b 3, T i p = Ψ q → k < |latitude q.2|
  /-- The rotation of the tubes is the rotation about the strands. -/
  turningVelocity_eq : ∀ i p, ‖p.2‖ ≤ 2 → ∀ q ∈ screwRegion a b 3, T i p = Ψ q →
    turningVelocity T i p = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q (strandRotation q.2)

/-- The region of a screw is open. -/
theorem isOpen_screwRegion (a b r : ℝ) : IsOpen (screwRegion a b r) :=
  isOpen_Ioo.prod (isOpen_lt (by fun_prop) continuous_const)

/-- The points of a screw at bounded times and distances form a compact set. -/
theorem isCompact_screwRegion (c d r : ℝ) :
    IsCompact (Icc c d ×ˢ {z : ℂ | ‖z ^ 2 - 1‖ ≤ r}) := by
  refine isCompact_Icc.prod (isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const) ?_)
  refine (isBounded_iff_forall_norm_le (E := ℂ)).2 ⟨r + 2, fun z hz => ?_⟩
  have h1 : ‖z ^ 2‖ ≤ r + 1 := by
    have := norm_le_norm_sub_add (z ^ 2) 1
    rw [norm_one] at this
    exact this.trans (add_le_add (show ‖z ^ 2 - 1‖ ≤ r from hz) (by norm_num))
  rw [norm_pow] at h1
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

variable [IsManifold (𝓡 3) ∞ M]

/-- A local diffeomorphism carries a constant field to a smooth field. -/
private theorem exists_local_image (Ψ : ℝ × ℂ → M) {q : ℝ × ℂ} {N : Set (ℝ × ℂ)} (hN : N ∈ 𝓝 q)
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ q) (ξ : ℝ × ℂ) :
    ∃ U ∈ 𝓝 (Ψ q), ∃ g : M → ℝ × ℂ, (∀ y ∈ U, g y ∈ N ∧ Ψ (g y) = y) ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ
        (g y) ξ : EuclideanSpace ℝ (Fin 3))⟩ : TangentBundle (𝓡 3) M)) U := by
  have hgc : ContinuousAt h.localInverse (Ψ q) := h.localInverse_contMDiffAt.continuousAt
  have hgq : h.localInverse (Ψ q) = q := h.localInverse_left_inv h.localInverse_mem_target
  obtain ⟨Φ, hΦ, hΨΦ⟩ := id h
  have hN' : N ∩ Φ.source ∈ 𝓝 (h.localInverse (Ψ q)) := by
    rw [hgq]
    exact inter_mem hN (Φ.open_source.mem_nhds hΦ)
  refine ⟨h.localInverse.source ∩ h.localInverse ⁻¹' (N ∩ Φ.source),
    inter_mem (h.localInverse.open_source.mem_nhds h.localInverse_mem_source) (hgc hN'),
    h.localInverse, fun y hy => ⟨hy.2.1, h.localInverse_right_inv hy.1⟩, ?_⟩
  have hΨs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ Φ.source :=
    Φ.contMDiffOn.congr hΨΦ
  have h1 := hΨs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) Φ.open_source.uniqueMDiffOn
  have hsec : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).tangent ∞
      fun q : ℝ × ℂ => (⟨q, ξ⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ)) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : ℝ × ℂ => (⟨q.1, ξ.1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := ξ.1))).comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
        fun q : ℝ × ℂ => (⟨q.2, ξ.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
      (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := ξ.2))).comp contMDiff_snd
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℂ))
      (M' := ℂ) (n := ∞)).comp (h1.prodMk h2)
  have h2 := (h1.comp (s := Φ.source) hsec.contMDiffOn fun q hq => hq).comp
    (s := h.localInverse.source ∩ h.localInverse ⁻¹' (N ∩ Φ.source))
    (h.localInverse_contMDiffOn.mono inter_subset_left) fun y hy => hy.2.2
  refine h2.congr fun y hy => ?_
  have hy' := h.localInverse_right_inv hy.1
  simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen Φ.open_source hy.2.2]
  exact Bundle.TotalSpace.ext hy'.symm (heq_of_eq rfl)


/-- **A turning field for a screw.**  There is a turning field that is the rotation in the tubes and
in the screw coordinates a mean of the screw field and the rotation about the strands, with the
screw field alone at the latitudes between `-k` and `k`. -/
theorem IsScrewBox.exists_turningField [T2Space M] [CompactSpace M] (hΨ : IsScrewBox ρ T Ψ k a b)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) :
    ∃ v : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i p, ‖p.2‖ ≤ 1 → v (T i p) = turningVelocity T i p) ∧
      (∀ x ∉ ⋃ i, range (L i),
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (v x)) = Complex.I * ρ x) ∧
      ∀ q ∈ screwRegion a' b' 2, ∃ c ∈ Icc (0 : ℝ) 1,
        v (Ψ q) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q ((c, 0) + (1 - c) • strandRotation q.2) ∧
        (|latitude q.2| ≤ k → c = 1) := by
  set B := ⋃ i, range (L i) with hB
  set K : Set (ℝ × ℂ) := Icc a' b' ×ˢ {z | ‖z ^ 2 - 1‖ ≤ 2} with hKdef
  have hKs : K ⊆ screwRegion a b 3 := fun q hq =>
    ⟨⟨ha.trans_le hq.1.1, hq.1.2.trans_lt hb⟩, (show ‖_‖ ≤ _ from hq.2).trans_lt (by norm_num)⟩
  have hKi : IsClosed (Ψ '' K) := ((isCompact_screwRegion a' b' 2).image_of_continuousOn fun q hq =>
    (hΨ.isLocalDiffeomorphAt q (hKs hq)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  -- a turning field for thicker tubes
  have hT2 : ∀ i (p : ℝ × ℂ), turningVelocity (T.scale 2 two_ne_zero) i p =
      turningVelocity T i (p.1, 2 * p.2) := fun i p => by
    have : turningCurve (T.scale 2 two_ne_zero) i p = turningCurve T i (p.1, 2 * p.2) := by
      funext u
      rw [turningCurve, turningCurve, T.scale_apply]
      push_cast
      rw [mul_left_comm]
    rw [turningVelocity, this, turningVelocity]
  obtain ⟨v₀, hv₀, hv₀T, hv₀ρ⟩ := FarFloer.Contact.exists_turningField
    (T := T.scale 2 two_ne_zero) hsm fun i t w hw => by
      rw [T.scale_apply, hρ i t _ (mul_ne_zero (by norm_num) hw), norm_mul]
      rw [Complex.norm_real, Real.norm_two]
      push_cast
      rw [mul_div_mul_left _ _ (by norm_num)]
  have hv₀T' : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → v₀ (T i p) = turningVelocity T i p := fun i p hp => by
    have h1 := hv₀T i (p.1, 2⁻¹ * p.2) (by
      rw [norm_mul, norm_inv, Complex.norm_two]
      linarith)
    have h2 : (2 : ℂ) * (2⁻¹ * p.2) = p.2 := by ring
    rw [hT2, T.scale_apply] at h1
    push_cast at h1
    rw [h2] at h1
    exact h1
  -- the angle grows along the screw field
  have hdρ : ∀ q ∈ screwRegion a b 3, Ψ q ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (Ψ q)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q ((1 : ℝ), (0 : ℂ)))) =
        Complex.I * ρ (Ψ q) := by
    intro q hq hqB
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun u : ℝ => (q.1 + u, q.2)) 0
        ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℂ))) :=
      ((hasDerivAt_id (0 : ℝ)).const_add q.1).hasFDerivAt.hasMFDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) q.2).hasFDerivAt.hasMFDerivAt
    have hq0 : (q.1 + (0 : ℝ), q.2) = q := by simp
    have hΨd : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (q.1 + (0 : ℝ), q.2)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q) := by
      rw [hq0]
      exact ((hΨ.isLocalDiffeomorphAt q hq).mdifferentiableAt (by simp)).hasMFDerivAt
    have hρd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) ρ (Ψ (q.1 + (0 : ℝ), q.2))
        (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (Ψ q)) := by
      rw [hq0]
      exact ((hsm _ hqB).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasDerivAt (fun u : ℝ => ρ (Ψ (q.1 + u, q.2))) (show ℂ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (Ψ q) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q
          ((1 : ℝ) • (1 : ℝ), (1 : ℝ) • (0 : ℂ)))) 0 :=
      HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ)
        (hasMFDerivAt_iff_hasFDerivAt.1 (hρd.comp (0 : ℝ) (hΨd.comp (0 : ℝ) hc)))
    have hq1 : q.2 ^ 2 ≠ 1 := fun h => hqB (hΨ.mem_binding q hq h)
    have h2 : (fun u : ℝ => ρ (Ψ (q.1 + u, q.2))) =ᶠ[𝓝 0] fun u => Circle.exp u * ρ (Ψ q) := by
      have h3 : ∀ᶠ u : ℝ in 𝓝 0, (q.1 + u, q.2) ∈ screwRegion a b 3 :=
        (Continuous.continuousAt (by fun_prop)).eventually
          ((isOpen_screwRegion a b 3).mem_nhds (by rwa [hq0]))
      filter_upwards [h3] with u hu using hΨ.angle_eq q hq u hu hq1
    have h4 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * ρ (Ψ q)) (Complex.I * ρ (Ψ q)) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        Complex.I).cexp.mul_const (ρ (Ψ q))
      simpa [Circle.coe_exp] using this
    have h5 := h1.unique (h4.congr_of_eventuallyEq h2)
    rw [one_smul, smul_zero] at h5
    exact h5
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {u | (∀ i p, T i p = x → ‖p.2‖ ≤ 1 → u = turningVelocity T i p) ∧
      (x ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x u) = Complex.I * ρ x) ∧
      ∀ q ∈ K, Ψ q = x → ∃ c ∈ Icc (0 : ℝ) 1,
        u = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q ((c, 0) + (1 - c) • strandRotation q.2) ∧
        (|latitude q.2| ≤ k → c = 1)})
    (fun x => ?_) (fun x₀ => ?_)).elim fun v hv =>
      ⟨v, v.contMDiff, fun i p hp => (hv _).1 i p rfl hp, fun x hx => (hv x).2.1 hx,
        fun q hq => (hv _).2.2 q ⟨Ioo_subset_Icc_self hq.1, (show ‖_‖ < _ from hq.2).le⟩ rfl⟩
  · rintro u ⟨hu₁, hu₂, hu₃⟩ u' ⟨hu₁', hu₂', hu₃'⟩ r r' hr hr' hrr
    refine ⟨fun i p hp hp' => ?_, fun hx => ?_, fun q hq hqx => ?_⟩
    · rw [hu₁ i p hp hp', hu₁' i p hp hp']
      exact Convex.combo_self hrr (turningVelocity T i p)
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (r • u + r' • u') = _
      rw [map_add, map_smul, map_smul]
      show r • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x u) +
        r' • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x u') = _
      rw [hu₂ hx, hu₂' hx, ← add_smul, hrr, one_smul]
    · obtain ⟨c, hc, hcu, hc1⟩ := hu₃ q hq hqx
      obtain ⟨c', hc', hcu', hc1'⟩ := hu₃' q hq hqx
      refine ⟨r * c + r' * c', convex_Icc (0 : ℝ) 1 hc hc' hr hr' hrr, ?_, fun h => by
        rw [hc1 h, hc1' h, mul_one, mul_one, hrr]⟩
      let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q
      have hmean : ∀ R : ℝ × ℂ, r • ((c, (0 : ℂ)) + (1 - c) • R) + r' • ((c', 0) + (1 - c') • R) =
          (r * c + r' * c', 0) + (1 - (r * c + r' * c')) • R := fun R => by
        rw [show r' = 1 - r by linarith]
        refine Prod.ext ?_ ?_ <;> simp <;> ring
      rw [hcu, hcu']
      exact ((map_add D _ _).trans (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))).symm.trans
        (congrArg D (hmean _))
  · by_cases hx₀ : x₀ ∈ Ψ '' K ∧ x₀ ∉ T.closedTube
    · obtain ⟨⟨q, hq, rfl⟩, hqT⟩ := hx₀
      obtain ⟨U, hU, g, hg, hgs⟩ := exists_local_image Ψ
        ((isOpen_screwRegion a b 3).mem_nhds (hKs hq)) (hΨ.isLocalDiffeomorphAt q (hKs hq))
        ((1 : ℝ), (0 : ℂ))
      refine ⟨U ∩ T.closedTubeᶜ, inter_mem hU
        (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hqT), _, hgs.mono inter_subset_left,
        fun y hy => ⟨fun i p hp hp1 => ?_, fun hyB => ?_, fun q' hq' hqy => ?_⟩⟩
      · refine absurd (mem_iUnion.2 ⟨i, ?_⟩) hy.2
        rw [← hp]
        exact ⟨p, ⟨mem_univ _, by simpa using hp1⟩, rfl⟩
      · have key : ∀ z, z = y → z ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ z
              (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (g y) ((1 : ℝ), (0 : ℂ)) :
                EuclideanSpace ℝ (Fin 3))) = Complex.I * ρ z →
            (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ y
              (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (g y) ((1 : ℝ), (0 : ℂ)) :
                EuclideanSpace ℝ (Fin 3))) = Complex.I * ρ y := by
          rintro z rfl - h
          exact h
        have hgB : Ψ (g y) ∉ B := by rwa [(hg y hy.1).2]
        exact key _ (hg y hy.1).2 hgB (hdρ _ (hg y hy.1).1 hgB)
      · have hgy : q' = g y := hΨ.injOn (hKs hq') (hg y hy.1).1 (hqy.trans (hg y hy.1).2.symm)
        refine ⟨1, right_mem_Icc.2 zero_le_one, ?_, fun _ => rfl⟩
        have h1 : ∀ R : ℝ × ℂ, ((1 : ℝ), (0 : ℂ)) = (1, 0) + (1 - 1 : ℝ) • R := fun R => by simp
        rw [hgy]
        exact congrArg (fun ξ : ℝ × ℂ => (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (g y) ξ :
          EuclideanSpace ℝ (Fin 3))) (h1 _)
    · refine ⟨(Ψ '' K)ᶜ ∪ (T.scale 2 two_ne_zero).openTube, ?_, v₀, hv₀.contMDiffOn,
        fun y hy => ⟨fun i p hp hp1 => ?_, fun hyB => hv₀ρ y hyB, fun q hq hqy => ?_⟩⟩
      · refine (hKi.isOpen_compl.union (T.scale 2 two_ne_zero).isOpen_openTube).mem_nhds ?_
        by_cases h : x₀ ∈ Ψ '' K
        · right
          obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_not.1 fun h' => hx₀ ⟨h, h'⟩)
          refine mem_iUnion.2 ⟨i, (t, 2⁻¹ * w), ⟨mem_univ _, ?_⟩, ?_⟩
          · rw [mem_closedBall_zero_iff] at hw
            rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_two]
            linarith
          · rw [T.scale_apply]
            push_cast
            rw [mul_inv_cancel_left₀ two_ne_zero]
        · exact Or.inl h
      · rw [← hp]
        exact hv₀T' i p (hp1.trans one_le_two)
      · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hwy⟩ := mem_iUnion.1 (hy.resolve_left fun h => h ⟨q, hq, hqy⟩)
        rw [mem_ball_zero_iff] at hw
        have hw2 : ‖(t, (2 : ℂ) * w).2‖ ≤ 2 := by
          show ‖(2 : ℂ) * w‖ ≤ 2
          rw [norm_mul, Complex.norm_two]
          exact mul_le_of_le_one_right zero_le_two hw.le
        have hTy : T i (t, 2 * w) = Ψ q := by
          rw [hqy, ← hwy, T.scale_apply]
          push_cast
          rfl
        refine ⟨0, left_mem_Icc.2 zero_le_one, ?_, fun h => ?_⟩
        · have h1 : ∀ R : ℝ × ℂ, R = ((0 : ℝ), (0 : ℂ)) + (1 - 0 : ℝ) • R := fun R => by simp
          rw [← hqy, ← hTy, hv₀T' i _ hw2, hΨ.turningVelocity_eq i _ hw2 q (hKs hq) hTy]
          exact congrArg (fun ξ : ℝ × ℂ => (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q ξ :
            EuclideanSpace ℝ (Fin 3))) (h1 _)
        · exact absurd h (not_le.2 (hΨ.lt_latitude i _ hw2 q (hKs hq) hTy))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates of an integral curve follow the field in the coordinates. -/
theorem IsScrewBox.hasDerivAt_coord (hΨ : IsScrewBox ρ T Ψ k a b)
    {v : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {u : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ u)))) {q : ℝ × ℂ}
    (hq : q ∈ screwRegion a b 3) (hu : γ u = Ψ q) {ξ : ℝ × ℂ}
    (hξ : v (Ψ q) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q ξ) :
    HasDerivAt (fun u => invFunOn Ψ (screwRegion a b 3) (γ u)) ξ u := by
  have h := hΨ.isLocalDiffeomorphAt q hq
  have hgq : h.localInverse (Ψ q) = q := h.localInverse_left_inv h.localInverse_mem_target
  have he : ∀ᶠ y in 𝓝 (γ u), invFunOn Ψ (screwRegion a b 3) y = h.localInverse y := by
    rw [hu]
    have h1 : ∀ᶠ y in 𝓝 (Ψ q), h.localInverse y ∈ screwRegion a b 3 :=
      h.localInverse_contMDiffAt.continuousAt.eventually
        ((isOpen_screwRegion a b 3).mem_nhds (by rwa [hgq]))
    filter_upwards [h1, h.localInverse_eventuallyEq_right] with y hy hy'
    have := hΨ.injOn.leftInvOn_invFunOn hy
    rwa [show Ψ (h.localInverse y) = y from hy'] at this
  have hg : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) h.localInverse (γ u)
      (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) h.localInverse (Ψ q)) := by
    rw [hu]
    exact (h.localInverse_mdifferentiableAt (by simp)).hasMFDerivAt
  have hvu : (v (γ u) : EuclideanSpace ℝ (Fin 3)) = v (Ψ q) := by rw [hu]
  have hgξ : mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) h.localInverse (Ψ q)
      ((1 : ℝ) • (v (γ u) : EuclideanSpace ℝ (Fin 3))) = ξ := by
    have h1 := mfderiv_comp_apply q (h.localInverse_mdifferentiableAt (by simp))
      (h.mdifferentiableAt (by simp)) ξ
    rw [h.localInverse_eventuallyEq_left.mfderiv_eq, mfderiv_id] at h1
    rw [one_smul, hvu, hξ]
    exact h1.symm
  have h2 := hg.comp u hγ
  have h3 := (hasMFDerivAt_fst (h.localInverse (γ u))).comp u h2
  have h4 := (hasMFDerivAt_snd (h.localInverse (γ u))).comp u h2
  have h5 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) (hasMFDerivAt_iff_hasFDerivAt.1 h3)
  have h6 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ) (hasMFDerivAt_iff_hasFDerivAt.1 h4)
  have h7 : HasDerivAt (fun u => (h.localInverse (γ u)).1) ξ.1 u :=
    h5.congr_deriv (congrArg Prod.fst hgξ)
  have h8 : HasDerivAt (fun u => (h.localInverse (γ u)).2) ξ.2 u :=
    h6.congr_deriv (congrArg Prod.snd hgξ)
  exact (h7.prodMk h8).congr_of_eventuallyEq (hγ.continuousAt.eventually he)

section Return

variable {a' b' : ℝ} {v : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- In the coordinates an integral curve is a screw curve. -/
theorem IsScrewBox.isScrewCurve (hΨ : IsScrewBox ρ T Ψ k a b) (ha : a ≤ a') (hb : b' ≤ b)
    (hv : ∀ q ∈ screwRegion a' b' 2, ∃ c ∈ Icc (0 : ℝ) 1,
      v (Ψ q) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q ((c, 0) + (1 - c) • strandRotation q.2) ∧
      (|latitude q.2| ≤ k → c = 1)) (hγ : IsMIntegralCurve γ v) {S : Set ℝ}
    (hS : ∀ u ∈ S, γ u ∈ Ψ '' screwRegion a' b' 2) :
    IsScrewCurve k (fun u => invFunOn Ψ (screwRegion a b 3) (γ u)) S := by
  intro u hu
  obtain ⟨q, hq, hqu⟩ := hS u hu
  have hq' : q ∈ screwRegion a b 3 :=
    ⟨⟨ha.trans_lt hq.1.1, hq.1.2.trans_le hb⟩, (show ‖_‖ < _ from hq.2).trans (by norm_num)⟩
  have hinv : invFunOn Ψ (screwRegion a b 3) (γ u) = q := by
    rw [← hqu]
    exact hΨ.injOn.leftInvOn_invFunOn hq'
  obtain ⟨c, hc, hcv, hc1⟩ := hv q hq
  refine ⟨c, hc, ?_, ?_⟩
  · simp only [hinv]
    exact hΨ.hasDerivAt_coord (hγ u) hq' hqu.symm hcv
  · simpa only [hinv] using hc1

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of the region of a screw is open. -/
theorem IsScrewBox.isOpen_image (hΨ : IsScrewBox ρ T Ψ k a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsOpen (Ψ '' screwRegion a' b' 2) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  have h := hΨ.isLocalDiffeomorphAt q
    ⟨⟨ha.trans_lt hq.1.1, hq.1.2.trans_le hb⟩, (show ‖_‖ < _ from hq.2).trans (by norm_num)⟩
  have h1 : ∀ᶠ y in 𝓝 (Ψ q), h.localInverse y ∈ screwRegion a' b' 2 :=
    h.localInverse_contMDiffAt.continuousAt.eventually ((isOpen_screwRegion a' b' 2).mem_nhds (by
      rwa [h.localInverse_left_inv h.localInverse_mem_target]))
  filter_upwards [h1, h.localInverse_eventuallyEq_right] with y hy hy'
  exact ⟨_, hy, hy'⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The return to a screw.**  A point of the screw that returns after a whole turn of the pages,
at nearly the same height, is close to a strand and does not return lower. -/
theorem IsScrewBox.of_return [T2Space M] (hΨ : IsScrewBox ρ T Ψ k a b) (hk : 15 / 17 ≤ k)
    (ha : a ≤ a') (hb : b' ≤ b)
    (hv : ∀ q ∈ screwRegion a' b' 2, ∃ c ∈ Icc (0 : ℝ) 1,
      v (Ψ q) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ q ((c, 0) + (1 - c) • strandRotation q.2) ∧
      (|latitude q.2| ≤ k → c = 1)) (hγ : IsMIntegralCurve γ v) {q₀ q₁ : ℝ × ℂ}
    (h₀ : q₀ ∈ screwRegion a' b' 2) (h₁ : q₁ ∈ screwRegion a' b' 2) (hγ₀ : γ 0 = Ψ q₀)
    (hγ₁ : γ (2 * π) = Ψ q₁) (hlow : a' + π * √(1 - k) < strandHeight k q₀)
    (hupp : strandHeight k q₁ < b' - π * √(1 - k))
    (hlen : strandHeight k q₀ - strandHeight k q₁ + 2 * π + 2 * (π * √(1 - k)) < b' - a')
    (hlt : q₁.1 - q₀.1 < 2 * π) :
    latitude q₁.2 = latitude q₀.2 ∧ k < |latitude q₀.2| ∧
      strandHeight k q₀ ≤ strandHeight k q₁ := by
  have hπ := Real.pi_pos
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  set ε := π * √(1 - k) with hε
  have hsub : screwRegion a' b' 2 ⊆ screwRegion a b 3 := fun q hq =>
    ⟨⟨ha.trans_lt hq.1.1, hq.1.2.trans_le hb⟩, (show ‖_‖ < _ from hq.2).trans (by norm_num)⟩
  set q : ℝ → ℝ × ℂ := fun u => invFunOn Ψ (screwRegion a b 3) (γ u) with hq
  have hinv : ∀ {u p}, p ∈ screwRegion a' b' 2 → γ u = Ψ p → q u = p := fun hp h => by
    rw [hq]
    simp only [h]
    exact hΨ.injOn.leftInvOn_invFunOn (hsub hp)
  have hq₀ : q 0 = q₀ := hinv h₀ hγ₀
  have hq₁ : q (2 * π) = q₁ := hinv h₁ hγ₁
  have hΨq : ∀ {u}, γ u ∈ Ψ '' screwRegion a' b' 2 → Ψ (q u) = γ u := by
    rintro u ⟨p, hp, h⟩
    rw [hinv hp h.symm, h]
  have hcurve : ∀ S : Set ℝ, (∀ u ∈ S, γ u ∈ Ψ '' screwRegion a' b' 2) → IsScrewCurve k q S :=
    fun S hS => hΨ.isScrewCurve ha hb hv hγ hS
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun u => (hγ u).continuousAt
  have hheight : ∀ u, |strandHeight k (q u) - (q u).1| ≤ ε := fun u =>
    abs_strandHeight_sub_le hk0 (q u)
  -- a limit of points in a compact part of the screw is in the screw
  have hlim : ∀ (D : Set ℝ) (w c d r : ℝ), w ∈ closure D → a' < c → d < b' → r < 2 →
      (∀ s ∈ D, γ s ∈ Ψ '' screwRegion a' b' 2 ∧ (q s).1 ∈ Icc c d ∧ ‖(q s).2 ^ 2 - 1‖ ≤ r) →
      γ w ∈ Ψ '' screwRegion a' b' 2 := by
    intro D w c d r hw hc hd hr hD
    have hK : Icc c d ×ˢ {z : ℂ | ‖z ^ 2 - 1‖ ≤ r} ⊆ screwRegion a' b' 2 := fun p hp =>
      ⟨⟨hc.trans_le hp.1.1, hp.1.2.trans_lt hd⟩, (show ‖_‖ ≤ _ from hp.2).trans_lt hr⟩
    have hcl : IsClosed (Ψ '' (Icc c d ×ˢ {z : ℂ | ‖z ^ 2 - 1‖ ≤ r})) :=
      ((isCompact_screwRegion c d r).image_of_continuousOn fun p hp =>
        (hΨ.isLocalDiffeomorphAt p
          (hsub (hK hp))).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    refine image_mono hK (hcl.preimage hγc |>.closure_subset_iff.2 (fun s hs => ?_) hw)
    obtain ⟨h1, h2, h3⟩ := hD s hs
    exact ⟨q s, ⟨h2, h3⟩, hΨq h1⟩
  have hmax : ∀ p ∈ screwRegion a' b' 2, max ‖p.2 ^ 2 - 1‖ (16 / 9) < 2 := fun p hp =>
    max_lt hp.2 (by norm_num)
  -- the whole curve is in the screw
  have hE : ∀ u ∈ Icc 0 (2 * π), γ u ∈ Ψ '' screwRegion a' b' 2 := by
    by_contra! hne
    set Z := Icc 0 (2 * π) ∩ γ ⁻¹' (Ψ '' screwRegion a' b' 2)ᶜ with hZ
    have hZc : IsCompact Z :=
      isCompact_Icc.inter_right ((hΨ.isOpen_image ha hb).isClosed_compl.preimage hγc)
    have hZne : Z.Nonempty := hne
    have hinf := hZc.sInf_mem hZne
    have hsup := hZc.sSup_mem hZne
    have hle : sInf Z ≤ sSup Z := csInf_le hZc.bddBelow hsup
    have hpos : 0 < sInf Z := hinf.1.1.lt_of_ne fun h => hinf.2 (by
      rw [← h, hγ₀]
      exact mem_image_of_mem _ h₀)
    have hlt2 : sSup Z < 2 * π := hsup.1.2.lt_of_ne fun h => hsup.2 (by
      rw [h, hγ₁]
      exact mem_image_of_mem _ h₁)
    have htop : b' ≤ strandHeight k q₀ + sInf Z + ε := by
      by_contra! hb1
      refine hinf.2 (hlim (Ico 0 (sInf Z)) _ (strandHeight k q₀ - ε) _ _ ?_
          (lt_sub_iff_add_lt.2 hlow) hb1
        (hmax _ h₀) fun s hs => ?_)
      · rw [closure_Ico hpos.ne]
        exact right_mem_Icc.2 hpos.le
      · have hs' : ∀ u ∈ Icc 0 s, γ u ∈ Ψ '' screwRegion a' b' 2 := fun u hu => by
          by_contra h
          exact notMem_of_lt_csInf (hu.2.trans_lt hs.2) hZc.bddBelow
            ⟨⟨hu.1, (hu.2.trans hs.2.le).trans hinf.1.2⟩, h⟩
        have hc := hcurve _ hs'
        have h1 := hc.strandHeight_sub_mem hk0 (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1
        have h2 := hc.norm_sq_sub_one_le hk (right_mem_Icc.2 hs.1) (left_mem_Icc.2 hs.1)
        have h3 := abs_le.1 (hheight s)
        rw [hq₀] at h1 h2
        exact ⟨hs' s (right_mem_Icc.2 hs.1),
          ⟨by linarith [h1.1, h3.2], by linarith [h1.2, hs.2, h3.1]⟩, h2⟩
    have hbot : strandHeight k q₁ - (2 * π - sSup Z) - ε ≤ a' := by
      by_contra! hb1
      refine hsup.2 (hlim (Ioc (sSup Z) (2 * π)) _ _ (strandHeight k q₁ + ε) _ ?_ hb1
          (lt_sub_iff_add_lt.1 hupp)
        (hmax _ h₁) fun s hs => ?_)
      · rw [closure_Ioc hlt2.ne]
        exact left_mem_Icc.2 hlt2.le
      · have hs' : ∀ u ∈ Icc s (2 * π), γ u ∈ Ψ '' screwRegion a' b' 2 := fun u hu => by
          by_contra h
          exact notMem_of_csSup_lt (hs.1.trans_le hu.1) hZc.bddAbove
            ⟨⟨(hsup.1.1.trans hs.1.le).trans hu.1, hu.2⟩, h⟩
        have hc := hcurve _ hs'
        have h1 := hc.strandHeight_sub_mem hk0 (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2) hs.2
        have h2 := hc.norm_sq_sub_one_le hk (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2)
        have h3 := abs_le.1 (hheight s)
        rw [hq₁] at h1 h2
        exact ⟨hs' s (left_mem_Icc.2 hs.2),
          ⟨by linarith [h1.2, hs.1, h3.2], by linarith [h1.1, h3.1]⟩, h2⟩
    linarith
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hc := hcurve _ hE
  have h1 := hc.strandHeight_sub_mem hk0 (left_mem_Icc.2 h2π) (right_mem_Icc.2 h2π) h2π
  have h2 := hc.latitude_eq (right_mem_Icc.2 h2π)
  have h3 : k < |latitude (q 0).2| := by
    by_contra! h3
    have h4 := congrArg Prod.fst (hc.eq_add_of_abs_latitude_le h3 (right_mem_Icc.2 h2π))
    rw [hq₀, hq₁] at h4
    simp only at h4
    exact hlt.not_ge (sub_nonpos.1 (sub_le_comm.1 (le_sub_iff_add_le'.2 h4.ge)))
  rw [hq₀] at h1 h2 h3
  rw [hq₁] at h1 h2
  exact ⟨h2, h3, sub_nonneg.1 h1.1⟩

end Return

/-- **The page turn of a screw.**  A book with a screw has a smooth page turn, the rotation in the
tubes, for which a point of the screw that returns after a whole turn, at nearly the same height, is
close to a strand and does not return lower. -/
theorem IsScrewBox.exists_pageTurn [T2Space M] [CompactSpace M] (hΨ : IsScrewBox ρ T Ψ k a b)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) (hk : 15 / 17 ≤ k) {a' b' : ℝ}
    (ha : a < a') (hb : b' < b) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      HeegaardFloer.IsContactDiagram.IsPageTurn L ρ (fun t => (H t).toHomeomorph) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
        H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) ∧
      ∀ q₀ ∈ screwRegion a' b' 2, ∀ q₁ ∈ screwRegion a' b' 2, H (2 * π) (Ψ q₀) = Ψ q₁ →
        a' + π * √(1 - k) < strandHeight k q₀ → strandHeight k q₁ < b' - π * √(1 - k) →
        strandHeight k q₀ - strandHeight k q₁ + 2 * π + 2 * (π * √(1 - k)) < b' - a' →
        q₁.1 - q₀.1 < 2 * π →
          latitude q₁.2 = latitude q₀.2 ∧ k < |latitude q₀.2| ∧
            strandHeight k q₀ ≤ strandHeight k q₁ := by
  obtain ⟨v, hv, hvT, hvρ, hvΨ⟩ := hΨ.exists_turningField hsm hρ ha hb
  obtain ⟨H, hH, hadd, hturn, htube, hint⟩ := exists_turningFlow hv hvT
    (fun x hx => (hsm x hx).1.mdifferentiableAt (by simp)) hvρ
  exact ⟨H, hH, hadd, hturn, htube, fun q₀ h₀ q₁ h₁ h =>
    hΨ.of_return hk ha.le hb.le hvΨ (hint (Ψ q₀)) h₀ h₁ (hturn.2.1 _) h⟩

end FurtherProofs.ContactClass
