import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Knot.SurfaceInFourSpace
import Canon.Lemmas.Links3.Knot.SurfaceImage
import Canon.Lemmas.Links3.Proofs.Knot.LinkCobordism

/-!
# Cobordisms in the slab and surfaces in four-space

Some proofs take a link cobordism to be an oriented surface in the slab `ℝ³ × [0, 1]` that is
transverse to the two ends, and give its orientation by the positive frames of tangent vectors.  The
official surfaces in four-space are covered by parametrizations by pieces of a half plane, and their
orientation is given by a pair of forms; they may be tangent to the two ends.  Every surface of the
first kind is one of the second kind, and those of the second kind that are nowhere tangent to the
ends are of the first kind.

## Main definition

* `Published3.Links.SurfaceInFourSpace.IsSame T S`: the cobordism `T` in the slab and the official
  surface `S` are the same oriented surface.

## Main results

* `Published3.Links.SurfaceInFourSpace.exists_isSame`: every cobordism in the slab is an official
  surface.
* `Published3.Links.SurfaceInFourSpace.exists_isSame_iff`: an official surface is a cobordism in the
  slab if and only if it is nowhere tangent to the two ends.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Canon (SpaceTime tangentSpan)

namespace Published3.Links.SurfaceInFourSpace

section Chart

variable {Φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4))}

/-- Coordinates that turn the slab into a half space turn its two ends into the boundary. -/
theorem height_eq_iff (hslab : ∀ x ∈ Φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ Φ x 0)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Φ.target) (h0 : 0 ≤ y 0) :
    (Φ.symm y).2 = 0 ∨ (Φ.symm y).2 = 1 ↔ y 0 = 0 := by
  have hs : ∀ z ∈ Φ.target, (Φ.symm z).2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ z 0 := fun z hz => by
    rw [hslab _ (Φ.map_target hz), Φ.right_inv hz]
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < y 0 := lt_of_le_of_ne h0 (Ne.symm hne)
    have hc : ContinuousAt (fun t : ℝ => ((Φ.symm y).1, t)) (Φ.symm y).2 := by fun_prop
    have hΦ : ContinuousAt (fun x => Φ x 0) (Φ.symm y) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.comp
        (Φ.continuousAt (Φ.map_target hy))
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 (Φ.symm y).2 := by
      filter_upwards [hc.eventually (Φ.open_source.mem_nhds (Φ.map_target hy)),
        hc.eventually (hΦ.eventually (lt_mem_nhds (by simpa [Φ.right_inv hy] using hpos)))]
        with t ht ht0
      exact (hslab _ ht).2 ht0.le
    have := mem_interior_iff_mem_nhds.2 hmem
    rw [interior_Icc] at this
    rcases h with h | h <;> rw [h] at this <;> simp at this
  · intro h
    by_contra hne
    rw [not_or] at hne
    have hI := (hs y hy).2 h0
    have hint : (Φ.symm y).2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hI.1 (Ne.symm hne.1), lt_of_le_of_ne hI.2 hne.2⟩
    have hc : ContinuousAt (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 := by
      fun_prop
    have hmem : Ici (0 : ℝ) ∈ 𝓝 (0 : ℝ) := by
      filter_upwards [hc.eventually (Φ.open_target.mem_nhds (by simpa using hy)),
        hc.eventually (((continuous_snd.continuousAt.comp
          (Φ.symm.continuousAt (by simpa using hy)))).eventually
            (isOpen_Ioo.mem_nhds (by simpa using hint)))] with t ht ht0
      have := (hs _ ht).1 (Ioo_subset_Icc_self ht0)
      simpa [h] using this
    have := mem_interior_iff_mem_nhds.2 hmem
    rw [interior_Ici] at this
    simp at this

end Chart

/-- The derivatives of a map that sends a piece of the half plane into a set are tangent to it. -/
theorem fderiv_mem_tangentSpan {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → SpaceTime}
    {X : Set SpaceTime} (hφ : ∀ x ∈ U, 0 ≤ x.2 → φ x ∈ X) {q : ℝ × ℝ} (hd : DifferentiableAt ℝ φ q)
    (hq : q ∈ U) (h0 : 0 ≤ q.2) (w : ℝ × ℝ) : fderiv ℝ φ q w ∈ tangentSpan X (φ q) := by
  have key : ∀ w : ℝ × ℝ, 0 ≤ w.2 → fderiv ℝ φ q w ∈ tangentSpan X (φ q) := fun w hw => by
    have hl : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1
      (hl.continuousAt.eventually (hU.mem_nhds (by simpa using hq)))
    have := Canon.mem_tangentSpan_of_hasDerivWithinAt (S := X) (A := Icc 0 (ε / 2))
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).hasDerivWithinAt
      ((uniqueDiffOn_Icc (half_pos hε) 0 ⟨le_rfl, (half_pos hε).le⟩).accPt) fun t ht => hφ _
        (hsub (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]))
        (add_nonneg h0 (mul_nonneg ht.1 hw))
    simpa [tangentSpan] using this
  rcases le_total 0 w.2 with hw | hw
  · exact key w hw
  · have := key (-w) (by simpa using hw)
    rwa [map_neg, Submodule.neg_mem_iff] at this

section Param

variable {M₀ M₁ : Canon.Link} (T : Canon.LinkCobordism M₀ M₁)

variable {T} in
/-- Which frames are positive is told by the determinant in a positive frame. -/
theorem isPositiveFrame_comb_iff {p u v : SpaceTime} (h : T.IsPositiveFrame p u v) (a b c d : ℝ) :
    T.IsPositiveFrame p (a • u + b • v) (c • u + d • v) ↔ 0 < a * d - b * c := by
  obtain ⟨form, -, halt, -, hiff⟩ := T.exists_form
  obtain ⟨hp, hu, hv, hpos⟩ := (hiff p u v).1 h
  have hvu : form p v u = -form p u v := by
    have := halt p hp (u + v)
    simp only [map_add, add_apply, halt p hp u, halt p hp v] at this
    linarith
  have e : form p (a • u + b • v) (c • u + d • v) = (a * d - b * c) * form p u v := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, halt p hp u, halt p hp v, hvu]
    ring
  rw [hiff, e, mul_pos_iff_of_pos_right hpos]
  have hmem : ∀ x y : ℝ, x • u + y • v ∈ tangentSpan T.carrier p := fun x y =>
    add_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)
  exact ⟨fun h => h.2.2.2, fun h => ⟨hp, hmem a b, hmem c d, h⟩⟩

/-- Each point of an oriented surface in the slab lies in a piece parametrized by a piece of the
half plane, and the parametrization is positive for every pair of forms that is positive on the
positive frames taken in the other order. -/
theorem exists_isHalfPlaneChart {p : SpaceTime} (hp : p ∈ T.carrier)
    {c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)}
    (hc : ∀ p u v, T.IsPositiveFrame p v u → 0 < Knot.wedge (c p) u v) :
    ∃ U φ, Knot.IsHalfPlaneChart T.carrier c U φ ∧ ∃ q ∈ U, 0 ≤ q.2 ∧ φ q = p := by
  obtain ⟨Φ, hpΦ, hs, hs', hslab, hmem⟩ := T.exists_chart p hp
  obtain ⟨hz0, hz2, hz3⟩ := (hmem p hpΦ).1 hp
  -- the parametrizations, one for each sign of the first parameter
  let j' : ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun σ =>
    (σ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let b : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 (Φ p 1)
  let j : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun σ q => b + j' σ q
  have hj : ∀ σ, ContDiff ℝ ∞ (j σ) := fun σ => contDiff_const.add (j' σ).contDiff
  have hjd : ∀ σ q, HasFDerivAt (j σ) (j' σ) q := fun σ q => (j' σ).hasFDerivAt.const_add b
  have hjc : ∀ σ q, j σ q 0 = q.2 ∧ j σ q 1 = Φ p 1 + σ * q.1 ∧ j σ q 2 = 0 ∧ j σ q 3 = 0 :=
    fun σ q => by simp [j, j', b]
  set q₀ : ℝ × ℝ := (0, Φ p 0) with hq₀
  have hj0 : ∀ σ, j σ q₀ = Φ p := fun σ => by
    ext i
    fin_cases i
    · simpa [q₀] using (hjc σ q₀).1
    · simpa [q₀] using (hjc σ q₀).2.1
    · simpa [hz2] using (hjc σ q₀).2.2.1
    · simpa [hz3] using (hjc σ q₀).2.2.2
  set v₀ : SpaceTime := fderiv ℝ Φ.symm (Φ p) (EuclideanSpace.single 0 1) with hv₀
  set v₁ : SpaceTime := fderiv ℝ Φ.symm (Φ p) (EuclideanSpace.single 1 1) with hv₁
  have main : ∀ σ : ℝ, σ ≠ 0 → (v₀ ∈ tangentSpan T.carrier p ∧ σ • v₁ ∈ tangentSpan T.carrier p ∧
      LinearIndependent ℝ ![v₀, σ • v₁]) ∧ (T.IsPositiveFrame p v₀ (σ • v₁) →
        ∃ U φ, Knot.IsHalfPlaneChart T.carrier c U φ ∧ ∃ q ∈ U, 0 ≤ q.2 ∧ φ q = p) := by
    intro σ hσ
    have hj'inj : Function.Injective (j' σ) := fun a b h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
      simp [j', hσ] at h0 h1
      exact Prod.ext h1 h0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Φ.open_target.preimage (hj σ).continuous) q₀ (by
      rw [mem_preimage, hj0]
      exact Φ.map_source hpΦ)
    set U : Set (ℝ × ℝ) := Metric.ball q₀ r with hU
    set φ : ℝ × ℝ → SpaceTime := fun q => Φ.symm (j σ q) with hφ
    have hUo : IsOpen U := Metric.isOpen_ball
    have hq₀U : q₀ ∈ U := Metric.mem_ball_self hr
    have hφ0 : φ q₀ = p := by simp only [hφ, hj0, Φ.left_inv hpΦ]
    have hsrc : ∀ q ∈ U, φ q ∈ Φ.source := fun q hq => Φ.map_target (hball hq)
    have hΦφ : ∀ q ∈ U, Φ (φ q) = j σ q := fun q hq => Φ.right_inv (hball hq)
    have hcar : ∀ q ∈ U, 0 ≤ q.2 → φ q ∈ T.carrier := fun q hq h0 => by
      rw [hmem _ (hsrc q hq), hΦφ q hq, (hjc σ q).1]
      exact ⟨h0, (hjc σ q).2.2⟩
    have hφs : ContDiffOn ℝ ∞ φ U := hs'.comp (hj σ).contDiffOn fun q hq => hball hq
    have hφd : ∀ q ∈ U, HasFDerivAt φ (fderiv ℝ φ q) q := fun q hq =>
      ((hφs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hq)).hasFDerivAt
    have hinj : InjOn φ U := fun a ha b hb h => by
      have h' : j σ a = j σ b := by rw [← hΦφ a ha, ← hΦφ b hb, h]
      exact hj'inj (add_left_cancel h')
    have hdinj : ∀ q ∈ U, Function.Injective (fderiv ℝ φ q) := fun q hq => by
      have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (φ q)) (φ q) := ((hs.differentiableOn (by simp)
        ).differentiableAt (Φ.open_source.mem_nhds (hsrc q hq))).hasFDerivAt
      have h1 : (fderiv ℝ Φ (φ q)).comp (fderiv ℝ φ q) = j' σ :=
        ((hΦd.comp q (hφd q hq)).congr_of_eventuallyEq (eventually_of_mem (hUo.mem_nhds hq)
          fun x hx => (hΦφ x hx).symm)).unique (hjd σ q)
      intro a b h
      exact hj'inj (by rw [← h1]; exact congrArg (fderiv ℝ Φ (φ q)) h)
    have hspan : ∀ q ∈ U, 0 ≤ q.2 → ∀ w, fderiv ℝ φ q w ∈ tangentSpan T.carrier (φ q) :=
      fun q hq h0 => fderiv_mem_tangentSpan hUo hcar (hφd q hq).differentiableAt hq h0
    have hli : ∀ q ∈ U, LinearIndependent ℝ ![fderiv ℝ φ q (0, 1), fderiv ℝ φ q (1, 0)] := by
      intro q hq
      rw [LinearIndependent.pair_iff]
      intro a b hab
      rw [← map_smul, ← map_smul, ← map_add] at hab
      have := hdinj q hq (hab.trans (map_zero _).symm)
      simpa [and_comm] using this
    have hfd : ContinuousOn (fderiv ℝ φ) U := hφs.continuousOn_fderiv_of_isOpen hUo (by simp)
    have hd : fderiv ℝ φ q₀ (0, 1) = v₀ ∧ fderiv ℝ φ q₀ (1, 0) = σ • v₁ := by
      have hE : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (Φ p)) (j σ q₀) := by
        rw [hj0]
        exact ((hs'.differentiableOn (by simp)).differentiableAt
          (Φ.open_target.mem_nhds (Φ.map_source hpΦ))).hasFDerivAt
      rw [show fderiv ℝ φ q₀ = (fderiv ℝ Φ.symm (Φ p)).comp (j' σ) from
        (hE.comp q₀ (hjd σ q₀)).fderiv]
      simp [j', hv₀, hv₁]
    have h₀ := hspan q₀ hq₀U hz0 (0, 1)
    have h₁ := hspan q₀ hq₀U hz0 (1, 0)
    have h₂ := hli q₀ hq₀U
    rw [hφ0, hd.1] at h₀
    rw [hφ0, hd.2] at h₁
    rw [hd.1, hd.2] at h₂
    refine ⟨⟨h₀, h₁, h₂⟩, fun hpos => ?_⟩
    have hpos₀ : T.IsPositiveFrame (φ q₀) (fderiv ℝ φ q₀ (0, 1)) (fderiv ℝ φ q₀ (1, 0)) := by
      rwa [hφ0, hd.1, hd.2]
    have hpath : ∀ q ∈ U, 0 ≤ q.2 →
        T.IsPositiveFrame (φ q) (fderiv ℝ φ q (0, 1)) (fderiv ℝ φ q (1, 0)) := fun q hq h0 => by
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap q₀ q t ∈ U ∧
          0 ≤ (AffineMap.lineMap q₀ q t : ℝ × ℝ).2 := fun t ht =>
        ⟨(convex_ball q₀ r).lineMap_mem hq₀U hq ht, by
          have := (convex_Ici (0 : ℝ)).lineMap_mem (x := q₀.2) (y := q.2) hz0 h0 ht
          simpa [AffineMap.lineMap_apply] using this⟩
      have hsc : ContinuousOn (fun t : ℝ => (AffineMap.lineMap q₀ q t : ℝ × ℝ)) (Icc 0 1) :=
        AffineMap.lineMap_continuous.continuousOn
      have := T.isPositiveFrame_iff_of_path (γ := fun t => φ (AffineMap.lineMap q₀ q t))
        (U := fun t => fderiv ℝ φ (AffineMap.lineMap q₀ q t) (0, 1))
        (V := fun t => fderiv ℝ φ (AffineMap.lineMap q₀ q t) (1, 0))
        zero_le_one (hφs.continuousOn.comp hsc fun t ht => (hseg t ht).1)
        ((hfd.comp hsc fun t ht => (hseg t ht).1).clm_apply continuousOn_const)
        ((hfd.comp hsc fun t ht => (hseg t ht).1).clm_apply continuousOn_const)
        fun t ht => ⟨hcar _ (hseg t ht).1 (hseg t ht).2,
          hspan _ (hseg t ht).1 (hseg t ht).2 _, hspan _ (hseg t ht).1 (hseg t ht).2 _,
          hli _ (hseg t ht).1⟩
      simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at this
      exact this.1 hpos₀
    refine ⟨U, φ, ⟨hUo, hφs, hinj.mono inter_subset_left, fun U' hU' hU'o => ?_, fun q hq h0 =>
      ⟨hc _ _ _ (hpath q hq h0), ?_⟩⟩, q₀, hq₀U, hz0, hφ0⟩
    · let π : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ := fun y => (σ⁻¹ * (y 1 - Φ p 1), y 0)
      have hπ : Continuous π := by fun_prop
      have hπj : ∀ q, π (j σ q) = q := fun q => by
        simp [π, (hjc σ q).1, (hjc σ q).2.1, hσ]
      refine ⟨Φ.source ∩ Φ ⁻¹' (π ⁻¹' U'), Φ.isOpen_inter_preimage (hU'o.preimage hπ), ?_⟩
      ext x
      constructor
      · rintro ⟨q, ⟨hq, h0⟩, rfl⟩
        refine ⟨hcar q (hU' hq) h0, hsrc q (hU' hq), ?_⟩
        rw [mem_preimage, mem_preimage, hΦφ q (hU' hq), hπj]
        exact hq
      · rintro ⟨hx, hxs, hxU⟩
        obtain ⟨h0, h2, h3⟩ := (hmem x hxs).1 hx
        refine ⟨π (Φ x), ⟨hxU, h0⟩, ?_⟩
        have e : j σ (π (Φ x)) = Φ x := by
          ext i
          fin_cases i
          · simp [(hjc σ _).1, π]
          · simp [(hjc σ _).2.1, π, hσ]
          · simp [(hjc σ _).2.2.1, h2]
          · simp [(hjc σ _).2.2.2, h3]
        simp only [hφ, e, Φ.left_inv hxs]
    · have := height_eq_iff hslab (hball hq) (by rwa [(hjc σ q).1])
      rwa [(hjc σ q).1] at this
  obtain ⟨⟨h₀, h₁, h₂⟩, h₃⟩ := main 1 one_ne_zero
  rcases T.isPositiveFrame_or_swap hp h₀ h₁ h₂ with h | h
  · exact h₃ h
  · refine (main (-1) (by norm_num)).2 ?_
    have := (isPositiveFrame_comb_iff h 0 1 (-1) 0).2 (by norm_num)
    simpa using this

end Param

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The cobordism `T` in the slab and the official surface `S` in four-space are the same oriented
surface: they have the same points, and the positive frames of `T`, taken in the other order, are
positive for `S`. -/
structure IsSame {M₀ M₁ : Canon.Link} (T : Canon.LinkCobordism M₀ M₁)
    (S : Knot.SurfaceInFourSpace L₀ L₁) : Prop where
  surface_eq : S.surface = T.carrier
  wedge_pos : ∀ p u v, T.IsPositiveFrame p v u → 0 < Knot.wedge (S.coframe p) u v

/-- In a parametrization by a piece of the half plane, at a point of the edge, the derivative along
the edge is horizontal and the other one does not point out of the slab. -/
theorem edge_derivatives {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime} {X : Set SpaceTime}
    {c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)}
    (h : Knot.IsHalfPlaneChart X c U φ) (hX : ∀ p ∈ X, p.2 ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ U)
    (hq0 : q.2 = 0) :
    (fderiv ℝ φ q (1, 0)).2 = 0 ∧ ((φ q).2 = 0 → 0 ≤ (fderiv ℝ φ q (0, 1)).2) ∧
      ((φ q).2 = 1 → (fderiv ℝ φ q (0, 1)).2 ≤ 0) := by
  set H : Set (ℝ × ℝ) := {x | 0 ≤ x.2} with hH
  have hd : HasFDerivWithinAt (fun x => (φ x).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ q)) H q :=
    (hasFDerivAt_snd.comp q ((h.2.1.differentiableOn (by simp)).differentiableAt
      (h.1.mem_nhds hq)).hasFDerivAt).hasFDerivWithinAt
  have hcone : ∀ y : ℝ × ℝ, 0 ≤ y.2 → y ∈ posTangentConeAt H q := fun y hy =>
    mem_posTangentConeAt_of_segment_subset
      (((convex_Ici (0 : ℝ)).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩ :
        Convex ℝ (Prod.snd ⁻¹' Ici (0 : ℝ) : Set (ℝ × ℝ))).segment_subset hq0.ge
          (by simpa [hq0] using hy))
  have hX' : ∀ x ∈ U ∩ H, (φ x).2 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨W, -, hW⟩ := h.2.2.2.1 U subset_rfl h.1
    exact hX _ (hW.subset ⟨x, hx, rfl⟩).1
  have hev : ∀ᶠ x in 𝓝[H] q, x ∈ U ∩ H :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (h.1.mem_nhds hq)) self_mem_nhdsWithin
  have hmin : (φ q).2 = 0 → IsLocalMinOn (fun x => (φ x).2) H q := fun h0 =>
    hev.mono fun x hx => h0.trans_le (hX' x hx).1
  have hmax : (φ q).2 = 1 → IsLocalMaxOn (fun x => (φ x).2) H q := fun h1 =>
    hev.mono fun x hx => (hX' x hx).2.trans_eq h1.symm
  have hneg : fderiv ℝ φ q (-1, 0) = -fderiv ℝ φ q (1, 0) := by
    rw [← map_neg, Prod.neg_mk, neg_zero]
  refine ⟨?_, fun h0 => (hmin h0).hasFDerivWithinAt_nonneg hd (hcone (0, 1) zero_le_one),
    fun h1 => (hmax h1).hasFDerivWithinAt_nonpos hd (hcone (0, 1) zero_le_one)⟩
  rcases (h.2.2.2.2 q hq hq0.ge).2.2 hq0 with h0 | h1
  · have h2 := (hmin h0).hasFDerivWithinAt_nonneg hd (hcone (1, 0) le_rfl)
    have h3 := (hmin h0).hasFDerivWithinAt_nonneg hd (hcone (-1, 0) le_rfl)
    simp only [ContinuousLinearMap.comp_apply, hneg, ContinuousLinearMap.coe_snd', Prod.snd_neg]
      at h2 h3
    linarith
  · have h2 := (hmax h1).hasFDerivWithinAt_nonpos hd (hcone (1, 0) le_rfl)
    have h3 := (hmax h1).hasFDerivWithinAt_nonpos hd (hcone (-1, 0) le_rfl)
    simp only [ContinuousLinearMap.comp_apply, hneg, ContinuousLinearMap.coe_snd', Prod.snd_neg]
      at h2 h3
    linarith

/-- A parametrization by a piece of the half plane maps into its surface. -/
theorem mem_of_isHalfPlaneChart {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime} {X : Set SpaceTime}
    {c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)}
    (h : Knot.IsHalfPlaneChart X c U φ) {q : ℝ × ℝ} (hq : q ∈ U) (h0 : 0 ≤ q.2) : φ q ∈ X := by
  obtain ⟨W, -, hW⟩ := h.2.2.2.1 U subset_rfl h.1
  exact (hW.subset ⟨q, ⟨hq, h0⟩, rfl⟩).1

/-- The derivatives of a parametrization by a piece of the half plane are tangent to its surface. -/
theorem fderiv_mem_tangentSpan_of_isHalfPlaneChart {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    {X : Set SpaceTime} {c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)}
    (h : Knot.IsHalfPlaneChart X c U φ) {q : ℝ × ℝ} (hq : q ∈ U) (h0 : 0 ≤ q.2) (w : ℝ × ℝ) :
    fderiv ℝ φ q w ∈ tangentSpan X (φ q) :=
  fderiv_mem_tangentSpan h.1 (fun _ hx hx0 => mem_of_isHalfPlaneChart h hx hx0)
    ((h.2.1.differentiableOn (by simp)).differentiableAt (h.1.mem_nhds hq)) hq h0 w

/-- At an end of the slab, the direction of the edge of a parametrization is told by any positive
frame of a rising and a horizontal vector: it is the horizontal vector at the height `0` and its
opposite at the height `1`, up to a positive factor. -/
theorem edge_direction {M₀ M₁ : Canon.Link} {T : Canon.LinkCobordism M₀ M₁}
    {c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)}
    (hc : ∀ p u v, T.IsPositiveFrame p v u → 0 < Knot.wedge (c p) u v) {U : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → SpaceTime} (h : Knot.IsHalfPlaneChart T.carrier c U φ) {q : ℝ × ℝ} (hq : q ∈ U)
    (hq0 : q.2 = 0) {w : SpaceTime} {v : EuclideanSpace ℝ (Fin 3)} (hw : 0 < w.2)
    (hpos : T.IsPositiveFrame (φ q) w (v, 0)) :
    ∃ β : ℝ, (fderiv ℝ φ q (1, 0)).1 = β • v ∧ ((φ q).2 = 0 → 0 < β) ∧ ((φ q).2 = 1 → β < 0) := by
  have ha := fderiv_mem_tangentSpan_of_isHalfPlaneChart h hq hq0.ge (1, 0)
  have hb := fderiv_mem_tangentSpan_of_isHalfPlaneChart h hq hq0.ge (0, 1)
  obtain ⟨ha2, hb0, hb1⟩ := edge_derivatives h T.mem_slab hq hq0
  have hab := (h.2.2.2.2 q hq hq0.ge).1
  rw [← T.span_pair_eq_tangentSpan hpos, Submodule.mem_span_pair] at ha hb
  obtain ⟨α, β, ha⟩ := ha
  obtain ⟨γ, δ, hb⟩ := hb
  rw [← ha] at ha2 hab
  rw [← hb] at hb0 hb1 hab
  obtain rfl : α = 0 := by simpa [hw.ne'] using ha2
  have hwv := hc _ _ _ hpos
  have e : Knot.wedge (c (φ q)) ((0 : ℝ) • w + β • ((v, 0) : SpaceTime))
      (γ • w + δ • ((v, 0) : SpaceTime)) = (β * γ) * Knot.wedge (c (φ q)) (v, 0) w := by
    simp only [Knot.wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [e, mul_pos_iff_of_pos_right hwv] at hab
  refine ⟨β, by rw [← ha]; simp, fun h0 => ?_, fun h1 => ?_⟩
  · have : 0 ≤ γ := nonneg_of_mul_nonneg_left (by simpa using hb0 h0) hw
    exact pos_of_mul_pos_left hab this
  · have : γ ≤ 0 := by
      have := hb1 h1
      by_contra hγ
      push Not at hγ
      simp at this
      nlinarith [mul_pos hγ hw]
    by_contra hβ
    push Not at hβ
    nlinarith [mul_nonneg hβ (neg_nonneg.2 this)]

/-- Where an oriented surface is cut in a link run with period one, it has at each point a rising
tangent vector that makes a positive frame with the velocity of the link of period `2π`, scaled by
`2π`. -/
theorem exists_rising {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {X : Set SpaceTime}
    {pos : SpaceTime → SpaceTime → SpaceTime → Prop} {t : ℝ}
    (h : Canon.IsOrientedSlice X pos t L.toPeriodOne) (i : Fin n) (s : ℝ) :
    ∃ w : SpaceTime, 0 < w.2 ∧ pos (L i s, t) w ((2 * Real.pi) • deriv (L i) s, 0) := by
  obtain ⟨w, hw, hp⟩ := h.2 i (s / (2 * Real.pi))
  have e : 2 * Real.pi * (s / (2 * Real.pi)) = s := mul_div_cancel₀ s (by positivity)
  have e₁ : L.toPeriodOne.curve i (s / (2 * Real.pi)) = L i s := congrArg (L i) e
  have e₂ : deriv (L.toPeriodOne.curve i) (s / (2 * Real.pi)) = (2 * Real.pi) • deriv (L i) s :=
    (Knot.Link.deriv_curve_comp_const_mul (L i) _ _).trans (by rw [e])
  exact ⟨w, hw, by rwa [e₁, e₂] at hp⟩

/-- **Cobordisms in the slab are surfaces in four-space.** -/
theorem exists_isSame (T : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne) :
    ∃ S : Knot.SurfaceInFourSpace L₀ L₁, IsSame T S := by
  obtain ⟨k, hk⟩ := LinkCobordism.exists_coframe T
  refine ⟨⟨T.carrier, k, T.isCompact, T.mem_slab, fun p hp => exists_isHalfPlaneChart T hp hk,
    ?_, ?_, ?_, ?_⟩, rfl, hk⟩
  · intro x
    rw [← L₀.image_toPeriodOne, ← T.slice_zero.1]
    rfl
  · intro x
    rw [← L₁.image_toPeriodOne, ← T.slice_one.1]
    rfl
  · intro U φ h q hq hq0 i s hφ
    obtain ⟨w, hw, hp⟩ := exists_rising T.slice_zero i s
    obtain ⟨β, hβ, h0, -⟩ := edge_direction hk h hq hq0 hw (by rwa [hφ])
    have := h0 (by rw [hφ])
    rw [hβ, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (L₀.deriv_ne_zero i s)
    simp only [conj_trivial]
    positivity
  · intro U φ h q hq hq0 i s hφ
    obtain ⟨w, hw, hp⟩ := exists_rising T.slice_one i s
    obtain ⟨β, hβ, -, h1⟩ := edge_direction hk h hq hq0 hw (by rwa [hφ])
    have := h1 (by rw [hφ])
    rw [hβ, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (L₁.deriv_ne_zero i s)
    simp only [conj_trivial]
    exact mul_neg_of_neg_of_pos (by assumption) (by positivity)

/-! ### Surfaces that are nowhere tangent to the ends of the slab -/

open Knot.LinkCobordism (wedge_fderiv form_fderiv coordEquiv finrank_spaceTime)

section Straighten

variable {X : Set SpaceTime} {c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)}
  {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime} {q : ℝ × ℝ}

/-- The derivative of a parametrization by a piece of the half plane is injective. -/
theorem injective_fderiv (h : Knot.IsHalfPlaneChart X c U φ) (hq : q ∈ U) (h0 : 0 ≤ q.2) :
    Function.Injective (fderiv ℝ φ q) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hw := (h.2.2.2.2 q hq h0).1.ne'
  have h1 := wedge_fderiv (φ := φ) (q := q) (c (φ q)) z (0, 1)
  have h2 := wedge_fderiv (φ := φ) (q := q) (c (φ q)) (1, 0) z
  rw [hz] at h1 h2
  simp only [Knot.wedge, map_zero, mul_zero, zero_mul, sub_zero, mul_one, one_mul] at h1 h2 hw
  exact Prod.ext ((mul_eq_zero.1 h1.symm).resolve_right hw)
    ((mul_eq_zero.1 h2.symm).resolve_right hw)

/-- Coordinates of space-time near a point of a parametrized piece of a surface, in which the
surface is a half plane: the first pair of them are the parameters, and the second pair measures
the distance from the surface in two given directions. -/
theorem exists_straightening (h : Knot.IsHalfPlaneChart X c U φ) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOU : O ⊆ U) (hq : q ∈ O) (h0 : 0 ≤ q.2) {e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] SpaceTime}
    {B : ℝ × ℝ →L[ℝ] SpaceTime} (he : ∀ z w, e (z, w) = fderiv ℝ φ q z + B w) :
    ∃ Γ : OpenPartialHomeomorph SpaceTime ((ℝ × ℝ) × (ℝ × ℝ)), φ q ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
      ∀ x ∈ Γ.source, (Γ x).1 ∈ O ∧ φ (Γ x).1 + B (Γ x).2 = x ∧
        (x ∈ X ↔ 0 ≤ (Γ x).1.2 ∧ (Γ x).2 = 0) := by
  let G : (ℝ × ℝ) × (ℝ × ℝ) → SpaceTime := fun y => φ y.1 + B y.2
  have hG : ContDiffOn ℝ ∞ G (O ×ˢ univ) :=
    ((h.2.1.mono hOU).comp contDiff_fst.contDiffOn fun y hy => hy.1).add
      (B.contDiff.comp contDiff_snd).contDiffOn
  have hd : HasFDerivAt G (e : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] SpaceTime) (q, 0) := by
    have h₁ : HasFDerivAt (fun y : (ℝ × ℝ) × (ℝ × ℝ) => φ y.1)
        ((fderiv ℝ φ q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) (q, (0 : ℝ × ℝ)) :=
      ((h.2.1.differentiableOn (by simp)).differentiableAt
        (h.1.mem_nhds (hOU hq))).hasFDerivAt.comp (q, (0 : ℝ × ℝ)) hasFDerivAt_fst
    refine (h₁.add (B.hasFDerivAt.comp (q, (0 : ℝ × ℝ)) hasFDerivAt_snd)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => ?_
    rw [ContinuousLinearEquiv.coe_coe, ← Prod.mk.eta (p := y), he]
    rfl
  obtain ⟨Γ, hqs, hsub, hΓ, hs, hs'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (hO.prod isOpen_univ) (show (q, (0 : ℝ × ℝ)) ∈ O ×ˢ univ from ⟨hq, trivial⟩) hG hd
  let N : Set (ℝ × ℝ) := {z | (z, (0 : ℝ × ℝ)) ∈ Γ.source}
  have hNO : N ⊆ O := fun z hz => (hsub hz).1
  obtain ⟨W, hW, hNW⟩ := h.2.2.2.1 N (hNO.trans hOU)
    (Γ.open_source.preimage (continuous_id.prodMk continuous_const))
  have hz0 : ∀ z, Γ (z, 0) = φ z := fun z => by simp [hΓ, G]
  refine ⟨Γ.symm.restrOpen W hW, ⟨hz0 q ▸ Γ.map_source hqs, (hNW.subset ⟨q, ⟨hqs, h0⟩, rfl⟩).2⟩,
    hs'.mono fun x hx => hx.1, hs.mono fun x hx => hx.1, fun x hx =>
    ⟨(hsub (Γ.map_target hx.1)).1, (hΓ _).symm.trans (Γ.right_inv hx.1), fun hxX => ?_,
      fun hx0 => ?_⟩⟩
  · obtain ⟨z, ⟨hz, hz2⟩, rfl⟩ := hNW.symm.subset ⟨hxX, hx.2⟩
    have e1 : Γ.symm (φ z) = (z, 0) := by rw [← hz0, Γ.left_inv hz]
    exact ⟨by simpa [e1] using hz2, by simp [e1]⟩
  · have hz : Γ.symm x = ((Γ.symm x).1, 0) := Prod.ext rfl hx0.2
    have hzN : (Γ.symm x).1 ∈ N := by
      change ((Γ.symm x).1, (0 : ℝ × ℝ)) ∈ Γ.source
      exact hz ▸ Γ.map_target hx.1
    have hxe : φ (Γ.symm x).1 = x := by rw [← hz0, ← hz, Γ.right_inv hx.1]
    exact (hNW.subset ⟨_, ⟨hzN, hx0.1⟩, hxe⟩).1

/-- The tangent plane of a surface at a point of a parametrized piece. -/
theorem tangentSpan_eq_range (h : Knot.IsHalfPlaneChart X c U φ) (hq : q ∈ U) (h0 : 0 ≤ q.2) :
    tangentSpan X (φ q) = LinearMap.range (fderiv ℝ φ q : ℝ × ℝ →ₗ[ℝ] SpaceTime) := by
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) ?_
  · obtain ⟨e, B, he⟩ := Knot.IsPositiveChart.exists_extend_injective finrank_spaceTime
      (injective_fderiv h hq h0)
    obtain ⟨Γ, hqs, hs, -, hΓ⟩ := exists_straightening h h.1 subset_rfl hq h0 he
    have hX := mem_of_isHalfPlaneChart h hq h0
    obtain ⟨hU, hG, hmem⟩ := hΓ _ hqs
    have hΓ2 := (hmem.1 hX).2
    have hΓ1 : (Γ (φ q)).1 = q := h.2.2.1 ⟨hU, (hmem.1 hX).1⟩ ⟨hq, h0⟩ (by simpa [hΓ2] using hG)
    have hn : Γ.source ∈ 𝓝 (φ q) := Γ.open_source.mem_nhds hqs
    have hd : HasFDerivAt Γ (fderiv ℝ Γ (φ q)) (φ q) :=
      ((hs.differentiableOn (by simp)).differentiableAt hn).hasFDerivAt
    have hφ : HasFDerivAt φ (fderiv ℝ φ q) (Γ (φ q)).1 := by
      rw [hΓ1]
      exact ((h.2.1.differentiableOn (by simp)).differentiableAt (h.1.mem_nhds hq)).hasFDerivAt
    have hker : (fderiv ℝ Γ (φ q) v).2 = 0 := by
      have h1 : HasFDerivWithinAt (fun x => (Γ x).2) (0 : SpaceTime →L[ℝ] ℝ × ℝ) X (φ q) :=
        (hasFDerivWithinAt_const (0 : ℝ × ℝ) (φ q) X).congr_of_eventuallyEq
          (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with x hx hxs
            exact ((hΓ x hxs).2.2.1 hx).2) hΓ2
      simpa using (hasFDerivAt_snd.comp (φ q) hd).hasFDerivWithinAt.unique_on h1 hv
    have hid : HasFDerivAt (fun x => φ (Γ x).1 + B (Γ x).2) (ContinuousLinearMap.id ℝ SpaceTime)
        (φ q) := (hasFDerivAt_id (φ q)).congr_of_eventuallyEq (by
      filter_upwards [hn] with x hx
      exact (hΓ x hx).2.1)
    have := DFunLike.congr_fun (((hφ.comp (φ q) (hasFDerivAt_fst.comp (φ q) hd)).add
      (B.hasFDerivAt.comp (φ q) (hasFDerivAt_snd.comp (φ q) hd))).unique hid) v
    refine ⟨(fderiv ℝ Γ (φ q) v).1, ?_⟩
    simpa [hker] using this
  · rintro _ ⟨w, rfl⟩
    exact fderiv_mem_tangentSpan_of_isHalfPlaneChart h hq h0 w

/-- A plane in space-time that is not horizontal has a horizontal complement. -/
theorem exists_extend_horizontal {A : ℝ × ℝ →L[ℝ] SpaceTime} (hA : Function.Injective A)
    (hA2 : (A (0, 1)).2 ≠ 0) :
    ∃ (e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] SpaceTime) (B : ℝ × ℝ →L[ℝ] SpaceTime),
      (∀ z w, e (z, w) = A z + B w) ∧ ∀ w, (B w).2 = 0 := by
  obtain ⟨e, B, he⟩ := Knot.IsPositiveChart.exists_extend_injective finrank_spaceTime hA
  let f : ℝ × ℝ →L[ℝ] ℝ × ℝ := -(((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
    B).smulRight ((0 : ℝ), ((A (0, 1)).2)⁻¹))
  have hf : ∀ w, A (f w) = -(((B w).2 * ((A (0, 1)).2)⁻¹) • A (0, 1)) := fun w => by
    rw [← map_smul, ← map_neg]
    simp [f]
  refine ⟨(ContinuousLinearEquiv.prodComm ℝ _ _).trans
    (((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).skewProd (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      f).trans ((ContinuousLinearEquiv.prodComm ℝ _ _).trans e)), B + A.comp f, fun z w => ?_,
    fun w => ?_⟩
  · change e (z + f w, w) = _
    rw [he, map_add]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    abel
  · simp only [add_apply, ContinuousLinearMap.comp_apply, hf]
    simp [hA2]

/-- Near a point of the edge at which it leaves the end of the slab, a parametrization is in the
slab only on the half plane. -/
theorem exists_nhds_edge (h : Knot.IsHalfPlaneChart X c U φ) (hX : ∀ p ∈ X, p.2 ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ U) (hq0 : q.2 = 0) (hne : (fderiv ℝ φ q (0, 1)).2 ≠ 0) :
    ∃ O ⊆ U, IsOpen O ∧ q ∈ O ∧ ∀ z ∈ O, (φ z).2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ z.2 := by
  obtain ⟨-, hb0, hb1⟩ := edge_derivatives h hX hq hq0
  have hend := (h.2.2.2.2 q hq hq0.ge).2.2 hq0
  -- the sign with which the surface leaves the end
  obtain ⟨σ, hσ, hσd, hσs⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ 0 < σ * (fderiv ℝ φ q (0, 1)).2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (t - (φ q).2) := by
    rcases hend with h0 | h1
    · exact ⟨1, one_ne_zero, by simpa using lt_of_le_of_ne (hb0 h0) hne.symm,
        fun t ht => by simpa [h0] using ht.1⟩
    · exact ⟨-1, by norm_num, by simpa using lt_of_le_of_ne (hb1 h1) hne,
        fun t ht => by simpa [h1] using ht.2⟩
  have hφc : ContinuousOn φ U := h.2.1.continuousOn
  have hfd : ContinuousOn (fderiv ℝ φ) U := h.2.1.continuousOn_fderiv_of_isOpen h.1 (by simp)
  have hc1 : ContinuousAt (fun z => σ * (fderiv ℝ φ z (0, 1)).2) q :=
    continuousAt_const.mul (continuous_snd.continuousAt.comp
      ((hfd.continuousAt (h.1.mem_nhds hq)).clm_apply continuousAt_const))
  have hc2 : ContinuousAt (fun z => |(φ z).2 - (φ q).2|) q :=
    ((continuous_snd.continuousAt.comp (hφc.continuousAt (h.1.mem_nhds hq))).sub
      continuousAt_const).abs
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h.1.eventually_mem hq).and
    ((hc1.eventually (lt_mem_nhds hσd)).and (hc2.eventually (gt_mem_nhds (by simp : _ < (1 : ℝ))))))
  refine ⟨Metric.ball q r, fun z hz => (hball z hz).1, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun z hz => ⟨fun hs => ?_, fun hz0 => hX _ (mem_of_isHalfPlaneChart h (hball z hz).1 hz0)⟩⟩
  by_contra hneg
  rw [not_le] at hneg
  have hseg : ∀ t ∈ Icc z.2 0, (z.1, t) ∈ Metric.ball q r := fun t ht => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz ⊢
    refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
    rw [Real.dist_eq, Real.dist_eq, hq0, sub_zero, sub_zero, abs_of_nonpos ht.2,
      abs_of_neg hneg]
    exact neg_le_neg ht.1
  have hderiv : ∀ t ∈ Icc z.2 0, HasDerivAt (fun t => σ * (φ (z.1, t)).2)
      (σ * (fderiv ℝ φ (z.1, t) (0, 1)).2) t := fun t ht => by
    have h1 : HasDerivAt (fun t => φ (z.1, t)) (fderiv ℝ φ (z.1, t) (0, 1)) t :=
      ((h.2.1.differentiableOn (by simp)).differentiableAt
        (h.1.mem_nhds (hball _ (hseg t ht)).1)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t z.1).prodMk (hasDerivAt_id t))
    exact (hasFDerivAt_snd.comp_hasDerivAt t h1).const_mul σ
  have hmono : StrictMonoOn (fun t => σ * (φ (z.1, t)).2) (Icc z.2 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        exact (hball _ (hseg t ht')).2.1
  have hlt := hmono ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
  have hz0 := hball _ (hseg 0 ⟨hneg.le, le_rfl⟩)
  have hedge : (φ (z.1, 0)).2 = (φ q).2 := by
    have h1 := (h.2.2.2.2 (z.1, 0) hz0.1 le_rfl).2.2 rfl
    have h2 := hz0.2.2
    rcases h1 with h1 | h1 <;> rcases hend with h3 | h3 <;> simp_all
  have := hσs _ hs
  simp only [hedge] at hlt
  linarith [mul_sub σ (φ z).2 (φ q).2]

end Straighten

section Converse

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : Knot.SurfaceInFourSpace L₀ L₁}

/-- Where a surface is not tangent to the end of the slab, a parametrization leaves the end. -/
theorem inward_ne_zero {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (h : Knot.IsHalfPlaneChart S.surface S.coframe U φ) {q : ℝ × ℝ} (hq : q ∈ U) (hq0 : q.2 = 0)
    (hv : ∃ v ∈ tangentSpan S.surface (φ q), v.2 ≠ 0) : (fderiv ℝ φ q (0, 1)).2 ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := hv
  rw [tangentSpan_eq_range h hq hq0.ge] at hv
  obtain ⟨⟨a, b⟩, rfl⟩ := hv
  have ha := (edge_derivatives h S.subset_slab hq hq0).1
  intro hb
  refine hv0 ?_
  rw [ContinuousLinearMap.coe_coe, Knot.continuousLinearMap_apply_prodMk]
  simp [ha, hb]

/-- Coordinates of space-time adapted to the slab and to a surface that is nowhere tangent to the
ends of the slab. -/
theorem exists_slabChart
    (hS : ∀ p ∈ S.surface, p.2 = 0 ∨ p.2 = 1 → ∃ v ∈ tangentSpan S.surface p, v.2 ≠ 0)
    {p : SpaceTime} (hp : p ∈ S.surface) :
    ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ S.surface ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  obtain ⟨U, φ, h, q, hq, h0, rfl⟩ := S.exists_chart p hp
  obtain ⟨Γ, hqs, hs, hs', hslab, hmem⟩ :
      ∃ Γ : OpenPartialHomeomorph SpaceTime ((ℝ × ℝ) × (ℝ × ℝ)), φ q ∈ Γ.source ∧
        ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
        (∀ x ∈ Γ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ (Γ x).1.2) ∧
        ∀ x ∈ Γ.source, x ∈ S.surface ↔ 0 ≤ (Γ x).1.2 ∧ (Γ x).2 = 0 := by
    have hend := (h.2.2.2.2 q hq h0).2
    rcases h0.eq_or_lt with hq0 | hq0
    · have hb := inward_ne_zero h hq hq0.symm (hS _ hp (hend.2 hq0.symm))
      obtain ⟨O, hOU, hO, hqO, hOs⟩ := exists_nhds_edge h S.subset_slab hq hq0.symm hb
      obtain ⟨e, B, he, hB⟩ := exists_extend_horizontal (injective_fderiv h hq h0) hb
      obtain ⟨Γ, hqs, hs, hs', hΓ⟩ := exists_straightening h hO hOU hqO h0 he
      refine ⟨Γ, hqs, hs, hs', fun x hx => ?_, fun x hx => (hΓ x hx).2.2⟩
      have hx2 := congrArg Prod.snd (hΓ x hx).2.1
      rw [Prod.snd_add, hB, add_zero] at hx2
      rw [← hx2, hOs _ (hΓ x hx).1]
    · obtain ⟨e, B, he⟩ := Knot.IsPositiveChart.exists_extend_injective finrank_spaceTime
        (injective_fderiv h hq h0)
      obtain ⟨Γ, hqs, hs, hs', hΓ⟩ := exists_straightening h
        (h.1.inter (isOpen_lt continuous_const continuous_snd)) inter_subset_left ⟨hq, hq0⟩ h0 he
      have hI : (φ q).2 ∈ Ioo (0 : ℝ) 1 := by
        have h1 := not_or.1 (mt hend.1 hq0.ne')
        have h2 := S.subset_slab hp
        exact ⟨lt_of_le_of_ne h2.1 (Ne.symm h1.1), lt_of_le_of_ne h2.2 h1.2⟩
      exact ⟨Γ.restrOpen _ (isOpen_Ioo.preimage continuous_snd), ⟨hqs, hI⟩,
        hs.mono fun x hx => hx.1, hs'.mono fun x hx => hx.1, fun x hx =>
          iff_of_true (Ioo_subset_Icc_self hx.2) (hΓ x hx.1).1.2.le, fun x hx => (hΓ x hx.1).2.2⟩
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (.refl ℝ (ℝ × ℝ))).trans coordEquiv
  have he : ∀ x, e (Γ x) 0 = (Γ x).1.2 ∧ (e (Γ x) 2 = 0 ∧ e (Γ x) 3 = 0 ↔ (Γ x).2 = 0) := fun x =>
    ⟨rfl, (Prod.ext_iff (x := (Γ x).2) (y := 0)).symm⟩
  refine ⟨Γ.transHomeomorph e.toHomeomorph, hqs, e.contDiff.comp_contDiffOn hs,
    hs'.comp e.symm.contDiff.contDiffOn fun y hy => hy, fun x hx => ?_, fun x hx => ?_⟩
  · exact (hslab x hx).trans (by rw [← (he x).1]; rfl)
  · exact (hmem x hx).trans (by rw [← (he x).2, ← (he x).1]; rfl)

/-- A surface in four-space has a continuous form that tells the orientation of its tangent
frames. -/
theorem exists_surfaceForm (S : Knot.SurfaceInFourSpace L₀ L₁) :
    ∃ form : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ, Continuous form ∧
      (∀ p u, form p u u = 0) ∧ ∀ p ∈ S.surface, ∀ u ∈ tangentSpan S.surface p,
        ∀ v ∈ tangentSpan S.surface p, 0 < Knot.wedge (S.coframe p) v u → 0 < form p u v := by
  have : ContinuousAdd (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) :=
    ⟨(inferInstance : IsTopologicalAddGroup
      (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ)).continuous_add⟩
  let t : SpaceTime → Set (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) := fun p =>
    {B | (∀ u, B u u = 0) ∧ (p ∈ S.surface → ∀ u ∈ tangentSpan S.surface p,
      ∀ v ∈ tangentSpan S.surface p, 0 < Knot.wedge (S.coframe p) v u → 0 < B u v)}
  have hconv : ∀ p, Convex ℝ (t p) := by
    rintro p B ⟨hB, hB'⟩ C ⟨hC, hC'⟩ a b ha hb hab
    refine ⟨fun u => by simp [hB, hC], fun hp u hu v hv h => ?_⟩
    have h1 := hB' hp u hu v hv h
    have h2 := hC' hp u hu v hv h
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · have := mul_pos ha h1
      have := mul_nonneg hb h2.le
      linarith
  have hloc : ∀ p, ∃ B, ∀ᶠ y in 𝓝 p, B ∈ t y := by
    intro p
    by_cases hp : p ∈ S.surface
    · obtain ⟨U, φ, h, q, hq, h0, rfl⟩ := S.exists_chart p hp
      obtain ⟨P, hP⟩ := (fderiv ℝ φ q).toLinearMap.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 (injective_fderiv h hq h0))
      let P' : SpaceTime →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap P
      let d : (ℝ × ℝ) → ℝ := fun z => (P' (fderiv ℝ φ z (1, 0))).1 * (P' (fderiv ℝ φ z (0, 1))).2 -
        (P' (fderiv ℝ φ z (1, 0))).2 * (P' (fderiv ℝ φ z (0, 1))).1
      have hfd : ContinuousOn (fderiv ℝ φ) U := h.2.1.continuousOn_fderiv_of_isOpen h.1 (by simp)
      have hd : ContinuousOn d U := by fun_prop
      have hPq : ∀ w, P' (fderiv ℝ φ q w) = w := fun w => LinearMap.congr_fun hP w
      have hdq : d q = 1 := by simp [d, hPq]
      obtain ⟨W, hW, hNW⟩ := h.2.2.2.1 (U ∩ d ⁻¹' Ioi 0) inter_subset_left
        (hd.isOpen_inter_preimage h.1 isOpen_Ioi)
      refine ⟨Canon.Revolution.wedge ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp P')
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp P'), eventually_of_mem
          (hW.mem_nhds (hNW.subset ⟨q, ⟨⟨hq, by simp [hdq]⟩, h0⟩, rfl⟩).2) fun y hy =>
            ⟨fun u => by simp [Canon.Revolution.wedge, mul_comm], fun hyS u hu v hv hw => ?_⟩⟩
      obtain ⟨z, ⟨⟨hz, hdz⟩, hz0⟩, rfl⟩ := hNW.symm.subset ⟨hyS, hy⟩
      rw [tangentSpan_eq_range h hz hz0] at hu hv
      obtain ⟨α, rfl⟩ := hu
      obtain ⟨β, rfl⟩ := hv
      have h1 := (h.2.2.2.2 z hz hz0).1
      simp only [ContinuousLinearMap.coe_coe] at hw ⊢
      rw [wedge_fderiv, mul_pos_iff_of_pos_right h1] at hw
      rw [form_fderiv _ (fun u => by simp [Canon.Revolution.wedge, mul_comm])]
      have h2 : Canon.Revolution.wedge ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp P')
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp P') (fderiv ℝ φ z (1, 0)) (fderiv ℝ φ z (0, 1)) =
            -d z := by
        simp [Canon.Revolution.wedge, d]
      rw [h2]
      have := mul_pos hw (show 0 < d z from hdz)
      linarith
    · refine ⟨0, eventually_of_mem (S.isCompact.isClosed.isOpen_compl.mem_nhds hp) fun y hy =>
        ⟨fun u => rfl, fun h => absurd h hy⟩⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hloc
  exact ⟨g, g.continuous, fun p => (hg p).1, fun p hp => (hg p).2 hp⟩

/-- The positive frames that an oriented surface in four-space gives to a cobordism in the slab. -/
private def slabFrame (S : Knot.SurfaceInFourSpace L₀ L₁) (p u v : SpaceTime) : Prop :=
  p ∈ S.surface ∧ u ∈ tangentSpan S.surface p ∧ v ∈ tangentSpan S.surface p ∧
    0 < Knot.wedge (S.coframe p) v u

/-- An end of a surface that is nowhere tangent to the ends of the slab is the link of that end,
with its orientation. -/
private theorem isOrientedSlice
    (hS : ∀ p ∈ S.surface, p.2 = 0 ∨ p.2 = 1 → ∃ v ∈ tangentSpan S.surface p, v.2 ≠ 0) {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {t : ℝ} (ht : t = 0 ∨ t = 1)
    (hL : ∀ x, (x, t) ∈ S.surface ↔ x ∈ L.carrier)
    (hor : ∀ U φ, Knot.IsHalfPlaneChart S.surface S.coframe U φ → ∀ q ∈ U, q.2 = 0 →
      (fderiv ℝ φ q (0, 1)).2 ≠ 0 → ∀ i s, φ q = (L i s, t) →
        0 < (fderiv ℝ φ q (0, 1)).2 * inner ℝ (fderiv ℝ φ q (1, 0)).1 (deriv (L i) s)) :
    Canon.IsOrientedSlice S.surface (slabFrame S) t L.toPeriodOne := by
  refine ⟨by ext x; rw [L.image_toPeriodOne]; exact hL x, fun (i : Fin n) s => ?_⟩
  set y := 2 * Real.pi * s with hy
  have hd : deriv (L.toPeriodOne.curve i) s = (2 * Real.pi) • deriv (L i) y :=
    Knot.Link.deriv_curve_comp_const_mul (L i) _ s
  have hp : (L i y, t) ∈ S.surface := (hL _).2 (mem_iUnion.2 ⟨i, y, rfl⟩)
  obtain ⟨U, φ, h, q, hq, h0, hφ⟩ := S.exists_chart _ hp
  have hq0 : q.2 = 0 := (h.2.2.2.2 q hq h0).2.1 (by rwa [hφ])
  have hb := inward_ne_zero h hq hq0 (hS _ (hφ ▸ hp) (by rwa [hφ]))
  obtain ⟨l, hl⟩ := SurfaceImage.exists_smul_of_edge L h (fun x hx => (hL x).1 hx) hq hq0 hφ
  have hpos := hor U φ h q hq hq0 hb i y hφ
  have hlb : 0 < (fderiv ℝ φ q (0, 1)).2 * l := by
    rw [hl, real_inner_smul_left, ← mul_assoc] at hpos
    exact pos_of_mul_pos_left hpos real_inner_self_nonneg
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp at hlb
  have hv : ((2 * Real.pi) • deriv (L i) y, (0 : ℝ)) = (2 * Real.pi / l) • fderiv ℝ φ q (1, 0) := by
    rw [hl, Prod.smul_mk, smul_zero, smul_smul, div_mul_cancel₀ _ hl0]
  refine ⟨(fderiv ℝ φ q (0, 1)).2 • fderiv ℝ φ q (0, 1), by
    simpa using mul_self_pos.2 hb, hp, ?_, ?_, ?_⟩
  · change _ ∈ tangentSpan S.surface (L i y, t)
    rw [← hφ]
    exact Submodule.smul_mem _ _ (fderiv_mem_tangentSpan_of_isHalfPlaneChart h hq h0 _)
  · change _ ∈ tangentSpan S.surface (L i y, t)
    rw [hd, hv, ← hφ]
    exact Submodule.smul_mem _ _ (fderiv_mem_tangentSpan_of_isHalfPlaneChart h hq h0 _)
  · change 0 < Knot.wedge (S.coframe (L i y, t)) _ _
    rw [hd, hv, ← hφ]
    have hw := (h.2.2.2.2 q hq h0).1
    have e : ∀ (a b : ℝ) (u w : SpaceTime), Knot.wedge (S.coframe (φ q)) (a • u) (b • w) =
        a * b * Knot.wedge (S.coframe (φ q)) u w := fun a b u w => by
      simp only [Knot.wedge, map_smul, smul_eq_mul]
      ring
    rw [e]
    refine mul_pos ?_ hw
    have := div_pos (mul_pos Real.two_pi_pos hlb) (mul_self_pos.2 hl0)
    convert this using 1
    field_simp

/-- **Which surfaces in four-space are cobordisms in the slab.**  These are the surfaces that are
nowhere tangent to the two ends of the slab: at each of its points at the height `0` or `1` the
surface has a tangent vector that is not horizontal. -/
theorem exists_isSame_iff (S : Knot.SurfaceInFourSpace L₀ L₁) :
    (∃ T : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne, IsSame T S) ↔
      ∀ p ∈ S.surface, p.2 = 0 ∨ p.2 = 1 → ∃ v ∈ tangentSpan S.surface p, v.2 ≠ 0 := by
  constructor
  · rintro ⟨T, hT⟩ ⟨x, t⟩ hp (rfl | rfl)
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((S.bottom x).1 hp)
      obtain ⟨w, hw, hpos⟩ := exists_rising T.slice_zero i s
      exact ⟨w, hT.surface_eq ▸ (T.mem_tangentSpan_of_isPositiveFrame hpos).1, hw.ne'⟩
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((S.top x).1 hp)
      obtain ⟨w, hw, hpos⟩ := exists_rising T.slice_one i s
      exact ⟨w, hT.surface_eq ▸ (T.mem_tangentSpan_of_isPositiveFrame hpos).1, hw.ne'⟩
  · intro hS
    obtain ⟨form, hform, halt, hpos⟩ := exists_surfaceForm S
    -- the form and the coframe have the same sign on every tangent frame
    have hsign : ∀ p ∈ S.surface, ∀ u ∈ tangentSpan S.surface p, ∀ v ∈ tangentSpan S.surface p,
        ∃ d r s : ℝ, 0 < r ∧ 0 < s ∧ Knot.wedge (S.coframe p) v u = d * r ∧ form p u v = d * s ∧
          (LinearIndependent ℝ ![u, v] → d ≠ 0) := by
      intro p hp u hu v hv
      obtain ⟨U, φ, h, q, hq, h0, rfl⟩ := S.exists_chart p hp
      have hw := (h.2.2.2.2 q hq h0).1
      have h1 := hpos _ hp _ (fderiv_mem_tangentSpan_of_isHalfPlaneChart h hq h0 (0, 1)) _
        (fderiv_mem_tangentSpan_of_isHalfPlaneChart h hq h0 (1, 0)) hw
      rw [tangentSpan_eq_range h hq h0] at hu hv
      obtain ⟨α, rfl⟩ := hu
      obtain ⟨β, rfl⟩ := hv
      refine ⟨β.1 * α.2 - β.2 * α.1, _, _, hw, h1, wedge_fderiv _ _ _, ?_, fun hli hd => ?_⟩
      · simp only [ContinuousLinearMap.coe_coe]
        rw [form_fderiv _ (halt _) α β, form_fderiv _ (halt _) (0, 1) (1, 0)]
        ring
      · have key : ∀ a b : ℝ, a • α + b • β = 0 → a = 0 ∧ b = 0 := fun a b hab =>
          LinearIndependent.pair_iff.1 hli a b (by
            simp only [ContinuousLinearMap.coe_coe, ← map_smul, ← map_add, hab, map_zero])
        have h2 := (key (-β.1) α.1 (Prod.ext (by simp [mul_comm]) (by simp; linarith))).2
        have h3 := (key (-β.2) α.2 (Prod.ext (by simp; linarith) (by simp [mul_comm]))).2
        exact one_ne_zero (key 1 0 (by rw [show α = 0 from Prod.ext h2 h3]; simp)).1
    refine ⟨⟨S.surface, slabFrame S, S.isCompact, fun p hp => exists_slabChart hS hp,
      ⟨form, hform.continuousOn, fun p _ => halt p, fun p hp u hu v hv hli => ?_, fun p u v => ?_⟩,
      isOrientedSlice hS (.inl rfl) S.bottom fun U φ h q hq hq0 hb i s hφ => ?_,
      isOrientedSlice hS (.inr rfl) S.top fun U φ h q hq hq0 hb i s hφ => ?_⟩, rfl,
      fun p u v h => h.2.2.2⟩
    · obtain ⟨d, r, s, hr, hs, -, h2, h3⟩ := hsign p hp u hu v hv
      rw [h2]
      exact mul_ne_zero (h3 hli) hs.ne'
    · refine and_congr_right fun hp => and_congr_right fun hu => and_congr_right fun hv => ?_
      obtain ⟨d, r, s, hr, hs, h1, h2, -⟩ := hsign p hp u hu v hv
      rw [h1, h2, mul_pos_iff_of_pos_right hr, mul_pos_iff_of_pos_right hs]
    · exact mul_pos (lt_of_le_of_ne ((edge_derivatives h S.subset_slab hq hq0).2.1 (by rw [hφ]))
        hb.symm) (S.bottom_oriented U φ h q hq hq0 i s hφ)
    · exact mul_pos_of_neg_of_neg
        (lt_of_le_of_ne ((edge_derivatives h S.subset_slab hq hq0).2.2 (by rw [hφ])) hb)
        (S.top_oriented U φ h q hq hq0 i s hφ)

end Converse

end Published3.Links.SurfaceInFourSpace
