/-
Time slices of a link cobordism through critical points of the time.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Beside.Cobordism
import Canon.Lemmas.Knot.Cobordism.SpaceMap
import Canon.Lemmas.Links3.Knot.TangentPlane
import Canon.Lemmas.Links3.Knot.TimeHessian
import Canon.Published3.LinkCobordism.CriticalPoint
import Canon.Published3.LinkCobordism.RegularSlice

/-!
# Slices through critical points of the time

The critical points of the time on a link cobordism are the points at which the tangent plane is
horizontal.  If the surface lies over the plane `x₂ = 0` of space, then they are the only points at
which its slices can fail to have a regular projection.

## Main results

* `Published3.LinkCobordism.isCriticalPoint_iff_tangent`: critical points in terms of tangent
  planes.
* `Published3.LinkCobordism.HasMorseIndex.image`: a diffeomorphism of space preserves the index.
* `Published3.LinkCobordism.hasRegularProjectionOver_iff_of_flat`: surfaces over the plane `x₂ = 0`.
* `Published3.LinkCobordism.hasRegularProjectionOver_beside_iff`: surfaces with a cylinder beside
  them.
-/

namespace Published3.LinkCobordism

open scoped Manifold ContDiff Topology
open Set

variable {n₀ n₁ n₀' n₁' : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₀' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀'}
  {L₁' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁'}
  {S : Knot.LinkCobordism L₀ L₁} {t : ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ}

/-- A point of a link cobordism is a critical point of the time exactly if the tangent plane there
is horizontal. -/
theorem isCriticalPoint_iff_tangent (hp : p ∈ S.carrier) :
    IsCriticalPoint S p ↔ ∀ w ∈ tangentConeAt ℝ S.carrier p, w.2 = 0 := by
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
  have h1 : HasFDerivAt (fun r => (φ r).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ q)) q :=
    hasFDerivAt_snd.comp q (hφ.differentiableAt hq).hasFDerivAt
  have h2 : IsCriticalPoint S (φ q) ↔
      Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q :=
    ⟨fun ⟨_, _, hξ, r, hr, hrq, hc⟩ => (hφ.isCriticalPoint_iff hξ hq hr hrq).1 hc,
      fun h => ⟨V, φ, hφ, q, hq, rfl, h⟩⟩
  rw [h2, Manifold.isCriticalPoint_iff_fderiv, and_iff_right h1.differentiableAt, h1.fderiv,
    tangentConeAt_eq_range_fderiv hφ hq, forall_mem_range, ContinuousLinearMap.ext_iff]
  rfl

/-- A diffeomorphism of space that carries one link cobordism to another one preserves the index of
the critical points. -/
theorem HasMorseIndex.image {S' : Knot.LinkCobordism L₀' L₁'}
    (h : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3))
    (hS : S'.carrier = Knot.spaceProd h '' S.carrier) {k : ℕ} (hp : HasMorseIndex S p k) :
    HasMorseIndex S' (Knot.spaceProd h p) k := by
  obtain ⟨V, φ, hφ, q, hq, rfl, hc, hk⟩ := hp
  set Φ := Knot.spaceProd h
  have hΦ : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hv : ∀ p v, fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p v) = v := fun p v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p
        (Φ.symm.contMDiff.contDiff.differentiable (by simp) _) (hΦ.differentiable (by simp) p),
      show (Φ.symm ∘ Φ : _ → _) = id from funext Φ.symm_apply_apply, fderiv_id]
    rfl
  have hch : Knot.IsPositiveChart S'.carrier (fun y =>
      ((S.coframe (Φ.symm y)).1.comp (fderiv ℝ Φ.symm y),
        (S.coframe (Φ.symm y)).2.comp (fderiv ℝ Φ.symm y))) V (Φ ∘ φ) := by
    rw [hS]
    refine hφ.comp_homeomorph Φ.toHomeomorph hΦ fun r hr => ?_
    show 0 < Knot.wedge (_, _) (fderiv ℝ Φ (φ r) _) (fderiv ℝ Φ (φ r) _)
    simp only [Knot.wedge, ContinuousLinearMap.comp_apply, Diffeomorph.coe_toHomeomorph,
      Diffeomorph.symm_apply_apply, hv]
    exact hφ.wedge_pos hr
  obtain ⟨W, ξ, hξ, r, hr, hrq⟩ := S'.exists_chart' (Φ (φ q)) (hch.mapsTo hq)
  exact ⟨W, ξ, hξ, r, hr, hrq, hch.isNondegenerateCriticalPoint_of hξ hq hr hrq hc,
    (hch.morseIndex_eq hξ hq hr hrq hc.2.1).trans hk⟩

/-- If a link cobordism lies over the plane `x₂ = 0`, so do its tangent vectors. -/
theorem apply_two_eq_zero_of_flat (hS : ∀ p ∈ S.carrier, p.1 2 = 0) (hp : p ∈ S.carrier)
    {w : EuclideanSpace ℝ (Fin 3) × ℝ} (hw : w ∈ tangentConeAt ℝ S.carrier p) : w.1 2 = 0 := by
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 2)
      ((EuclideanSpace.proj 2).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p :=
    ((EuclideanSpace.proj 2).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt
  have h2 : HasFDerivWithinAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 2)
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ) S.carrier p :=
    (hasFDerivWithinAt_const (0 : ℝ) p S.carrier).congr hS (hS p hp)
  exact h1.hasFDerivWithinAt.unique_on h2 hw

/-- If a link cobordism lies over the plane `x₂ = 0`, then its slices have a regular projection over
every region without critical points. -/
theorem hasRegularProjectionOver_iff_of_flat (hS : ∀ p ∈ S.carrier, p.1 2 = 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} : HasRegularProjectionOver S t U ↔
      ∀ x, Diagram.vertProj x ∈ U → ¬ IsCriticalPoint S (x, t) := by
  have hplane : ∀ x ∈ timeSlice S t, ∀ y ∈ timeSlice S t,
      Diagram.vertProj x = Diagram.vertProj y → x = y := fun x hx y hy h =>
    Diagram.eq_of_vertProj_eq_of_apply_two_eq h ((hS _ hx).trans (hS _ hy).symm)
  have hmem : ∀ {x}, IsCriticalPoint S (x, t) → (x, t) ∈ S.carrier := fun {x} h => by
    obtain ⟨V, φ, hφ, q, hq, hqx, -⟩ := h
    exact hqx ▸ hφ.mapsTo hq
  constructor
  · intro h x hx hc
    obtain ⟨w, hw, hw0⟩ := h.exists_ne_zero x (hmem hc) hx
    exact hw0 ((isCriticalPoint_iff_tangent (hmem hc)).1 hc w hw)
  · intro h
    refine ⟨fun x hx hxU => ?_, fun x hx _ v hv hv0 h0 => hv0 ?_,
      fun x hx y hy hne hp _ => absurd (hplane x hx y hy hp) hne, fun p _ => ?_⟩
    · by_contra! hcon
      exact h x hxU ((isCriticalPoint_iff_tangent hx).2 hcon)
    · exact Diagram.eq_of_vertProj_eq_of_apply_two_eq (h0.trans Diagram.vertProjL.map_zero.symm)
        (apply_two_eq_zero_of_flat hS hx hv)
    · refine (Set.encard_le_one_iff_subsingleton.2 ?_).trans (by norm_num)
      exact fun x hx y hy => hplane x hx.1 y hy.1 (hx.2.trans hy.2.symm)

/-- Whether a slice has a regular projection over a region depends only on the surface over this
region. -/
theorem HasRegularProjectionOver.congr {S' : Knot.LinkCobordism L₀' L₁'}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (h : HasRegularProjectionOver S t U)
    (hS : ∀ x, Diagram.vertProj x ∈ U → (x ∈ timeSlice S t ↔ x ∈ timeSlice S' t) ∧
      𝓝[S.carrier] (x, t) = 𝓝[S'.carrier] (x, t)) : HasRegularProjectionOver S' t U := by
  have hT : ∀ x, Diagram.vertProj x ∈ U →
      tangentConeAt ℝ S'.carrier (x, t) = tangentConeAt ℝ S.carrier (x, t) := fun x hx =>
    (tangentConeAt_congr (hS x hx).2).symm
  refine ⟨fun x hx hxU => ?_, fun x hx hxU v hv => ?_, fun x hx y hy hne hp hxU => ?_,
    fun p hp => ?_⟩
  · rw [hT x hxU]
    exact h.exists_ne_zero x ((hS x hxU).1.2 hx) hxU
  · rw [sliceTangent, hT x hxU] at hv
    exact h.vertProj_ne_zero x ((hS x hxU).1.2 hx) hxU v hv
  · have hyU := hp ▸ hxU
    refine ⟨hx, hy, hne, hp, ?_⟩
    rw [sliceTangent, sliceTangent, hT x hxU, hT y hyU]
    exact (h.isTransverseCrossing x ((hS x hxU).1.2 hx) y ((hS y hyU).1.2 hy) hne hp hxU).2.2.2.2
  · refine (encard_le_encard fun x hx => ?_).trans (h.encard_le_two p hp)
    exact ⟨(hS x (hx.2.symm ▸ hp)).1.2 hx.1, hx.2⟩

variable {m : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A cylinder beside a surface does not change its tangent planes. -/
theorem tangentConeAt_beside (h : S.AvoidsLink K) (hp : p ∈ S.carrier) :
    tangentConeAt ℝ (S.beside K h).carrier p = tangentConeAt ℝ S.carrier p := by
  refine tangentConeAt_congr ?_
  have h1 : 𝓝[{p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ K.carrier}] p = ⊥ := by
    rw [← notMem_closure_iff_nhdsWithin_eq_bot,
      Knot.LinkCobordism.isClosed_preimage_carrier.closure_eq]
    exact h _ hp
  rw [Knot.LinkCobordism.beside_carrier, nhdsWithin_union, h1, sup_bot_eq]

/-- A surface beside a cylinder does not change the tangent planes of the cylinder. -/
theorem tangentConeAt_beside_right (h : S.AvoidsLink K) (hp : p.1 ∈ K.carrier) :
    tangentConeAt ℝ (S.beside K h).carrier p = tangentConeAt ℝ {p | p.1 ∈ K.carrier} p := by
  refine tangentConeAt_congr ?_
  have h1 : 𝓝[S.carrier] p = ⊥ := by
    rw [← notMem_closure_iff_nhdsWithin_eq_bot, S.isClosed_carrier'.closure_eq]
    exact fun hS => h _ hS hp
  rw [Knot.LinkCobordism.beside_carrier, nhdsWithin_union, h1, bot_sup_eq]

/-- Over a region that the slice of a surface does not meet, the surface may be left out beside a
cylinder. -/
theorem hasRegularProjectionOver_beside_iff (h : S.AvoidsLink K)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : ∀ x ∈ timeSlice S t, Diagram.vertProj x ∉ U) :
    HasRegularProjectionOver (S.beside K h) t U ↔
      HasRegularProjectionOver (Knot.LinkCobordism.cylinder K) t U := by
  have key : ∀ x, Diagram.vertProj x ∈ U →
      (x ∈ timeSlice (S.beside K h) t ↔ x ∈ timeSlice (Knot.LinkCobordism.cylinder K) t) ∧
        𝓝[(S.beside K h).carrier] (x, t) = 𝓝[(Knot.LinkCobordism.cylinder K).carrier] (x, t) := by
    intro x hx
    have h0 : (x, t) ∉ S.carrier := fun hS => hU x hS hx
    refine ⟨⟨fun h1 => h1.resolve_left h0, Or.inr⟩, ?_⟩
    show 𝓝[S.carrier ∪ _] (x, t) = _
    rw [nhdsWithin_union, notMem_closure_iff_nhdsWithin_eq_bot.1
      (S.isClosed_carrier'.closure_eq.symm ▸ h0), bot_sup_eq]
    rfl
  exact ⟨fun h => h.congr key, fun h => h.congr fun x hx => ⟨(key x hx).1.symm, (key x hx).2.symm⟩⟩

/-- A cylinder beside a surface does not change its critical points. -/
theorem HasMorseIndex.beside (h : S.AvoidsLink K) {k : ℕ} (hp : HasMorseIndex S p k) :
    HasMorseIndex (S.beside K h) p k := by
  obtain ⟨V, φ, hφ, q, hq, rfl, hc, hk⟩ := hp
  obtain ⟨W, ξ, hξ, hξ', r, hr, hrq⟩ :=
    Knot.LinkCobordism.exists_chart_beside_left h (hφ.mapsTo hq)
  exact ⟨W, ξ, hξ', r, hr, hrq, hφ.isNondegenerateCriticalPoint_of hξ hq hr hrq hc,
    (hφ.morseIndex_eq hξ hq hr hrq hc.2.1).trans hk⟩

end Published3.LinkCobordism
