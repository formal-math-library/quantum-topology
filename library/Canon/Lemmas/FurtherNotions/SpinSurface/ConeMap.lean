/-
A 2-handlebody without the cocores of its handles, read in four-space.
-/
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# A 2-handlebody without its cocores is star-shaped

Let `W` be the 2-handlebody of a tube `T` in the 3-sphere.  Off the cocores `0 × D²` of the handles
it embeds in `ℝ⁴`: the ball goes to the unit ball, and the point `(z, w)` of the `i`-th handle to
the point `T i (arg z, w) / ‖z‖` of the ray through the attaching region.  The image is star-shaped.

## Main definitions

* `FurtherNotions.SpinSurface.cocores η`: the cocores of the handles.
* `FurtherNotions.SpinSurface.coneMap φ`: the map to `ℝ⁴`.

## Main results

* `FurtherNotions.SpinSurface.isClosedEmbedding_coneMap`
* `FurtherNotions.SpinSurface.contractibleSpace_compl_cocores`
-/

open scoped Manifold ContDiff
open Metric Set Topology

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W]

/-- The map of a trace to `ℝ⁴` which is the identity on the ball and sends the point `(z, w)` of a
handle to the point of the ray through the point `(z / ‖z‖, w)` of the attaching region at distance
`1 / ‖z‖` from the origin. -/
def traceCone (T : Knot.Tube L) : Kirby.Trace (Kirby.attachingMap T) → EuclideanSpace ℝ (Fin 4) :=
  Quot.lift (Sum.elim Subtype.val fun p => ‖(p.2.1 : ℂ)‖⁻¹ •
    (T p.1 (Complex.arg (p.2.1 : ℂ), (p.2.2 : ℂ)) : EuclideanSpace ℝ (Fin 4))) (by
      rintro _ _ ⟨i, a, b, rfl, rfl⟩
      simp [Kirby.attachingMap, a.norm_coe])

/-- The map of a 2-handlebody to `ℝ⁴` given by the homeomorphism of the trace. -/
def coneMap (φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W) (p : W) : EuclideanSpace ℝ (Fin 4) :=
  traceCone T (φ.symm p)

/-- The cocores `0 × D²` of the handles. -/
def cocores (η : Fin m → ℂ × ℂ → W) : Set W :=
  ⋃ i, η i '' ({0} ×ˢ closedBall 0 1)

/-- The angle of the first coordinate enters a tube continuously off the origin. -/
theorem continuousOn_apply_arg (T : Knot.Tube L) (i : Fin m) :
    ContinuousOn (fun q : ℂ × ℂ => T i (Complex.arg q.1, q.2)) {q | q.1 ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hn : ∀ q : {q : ℂ × ℂ | q.1 ≠ 0}, 0 < ‖q.1.1‖ := fun q => norm_pos_iff.2 q.2
  let d : {q : ℂ × ℂ | q.1 ≠ 0} → Circle := fun q =>
    ⟨(‖q.1.1‖⁻¹ : ℝ) * q.1.1, mem_sphere_zero_iff_norm.2 (by simp [(hn q).ne'])⟩
  have hd : Continuous d := by
    refine Continuous.subtype_mk (Continuous.mul ?_ (by fun_prop)) _
    exact Complex.continuous_ofReal.comp
      (Continuous.inv₀ (by fun_prop) fun q => (hn q).ne')
  have h := (T.continuous_apply_int_mul_arg i 1).comp
    (hd.prodMk (continuous_snd.comp continuous_subtype_val))
  refine h.congr fun q => ?_
  show T i (((1 : ℤ) : ℝ) * Complex.arg ((‖q.1.1‖⁻¹ : ℝ) * q.1.1), q.1.2) = _
  rw [Complex.arg_real_mul _ (inv_pos.2 (hn q)), Int.cast_one, one_mul]
  rfl

variable [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
  {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- Handlebody data are handle maps. -/
theorem isHandleMaps (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    Lasagna.IsHandleMaps oW T b η :=
  ⟨φ, hW⟩

/-- On the ball the map to `ℝ⁴` is the identity. -/
theorem coneMap_ball (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : coneMap φ (b x) = x := by
  rw [coneMap, hW.1 ⟨x, hx⟩, φ.symm_apply_apply]
  rfl

/-- On the handles the map to `ℝ⁴` follows the rays through the attaching regions. -/
theorem coneMap_handle (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    coneMap φ (η i q) =
      ‖q.1‖⁻¹ • (T i (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4)) := by
  rw [coneMap, hW.2.1 i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), φ.symm_apply_apply]
  rfl

/-- Every point lies in the ball or in a handle. -/
theorem exists_ball_or_handle (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (p : W) :
    (∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, b x = p) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = p := by
  rcases Kirby.Trace.exists_ball_or_handle (Kirby.attachingMap T) (φ.symm p) with
    ⟨x, hx⟩ | ⟨i, q, hq⟩
  · exact Or.inl ⟨x, x.2, by rw [hW.1 x, hx, φ.apply_symm_apply]⟩
  · exact Or.inr ⟨i, (q.1, q.2), ⟨q.1.2, q.2.2⟩, by rw [hW.2.1 i q, hq, φ.apply_symm_apply]⟩

/-- The cocores are closed. -/
theorem isClosed_cocores (hW : Kirby.IsTwoHandlebodyData oW T φ b η) : IsClosed (cocores η) := by
  have h := isHandleMaps hW
  have := h.t2Space
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  exact (isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((h.continuousOn_handle i).mono (prod_mono (by simp) Subset.rfl))

/-- A point of a handle lies on a cocore exactly if its first coordinate vanishes. -/
theorem handle_mem_cocores_iff (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {i : Fin m} {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) : η i q ∈ cocores η ↔ q.1 = 0 := by
  constructor
  · intro h
    obtain ⟨j, q', ⟨h0, h1⟩, e⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := ((isHandleMaps hW).handle_eq_handle_iff
      (q := q') ⟨by simp [mem_singleton_iff.1 h0], h1⟩ hq).1 e
    exact h0
  · intro h
    exact mem_iUnion.2 ⟨i, q, ⟨h, hq.2⟩, rfl⟩

/-- The ball does not meet the cocores. -/
theorem ball_notMem_cocores (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    b x ∉ cocores η := by
  intro h
  obtain ⟨j, q, ⟨h0, h1⟩, e⟩ := mem_iUnion.1 h
  refine (isHandleMaps hW).ball_ne_handle (mem_closedBall_zero_iff.1 hx) (q := q)
    ⟨by simp [mem_singleton_iff.1 h0], h1⟩ (by simp [mem_singleton_iff.1 h0]) e.symm

/-- Off the cocores the map to `ℝ⁴` is continuous. -/
theorem continuousOn_coneMap (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    ContinuousOn (coneMap φ) (cocores η)ᶜ := by
  have ho : IsOpen (φ ⁻¹' (cocores η)ᶜ) :=
    (isClosed_cocores hW).isOpen_compl.preimage φ.continuous
  have hc : ContinuousOn (traceCone T) (φ ⁻¹' (cocores η)ᶜ) := by
    rw [(Kirby.Trace.isQuotientMap_mk (Kirby.attachingMap T)).continuousOn_isOpen_iff ho]
    rintro (x | ⟨i, q⟩) hx
    · refine (IsOpenEmbedding.inl.continuousAt_iff.1 ?_).continuousWithinAt
      exact continuous_subtype_val.continuousAt
    · have hq : (q.1 : ℂ) ≠ 0 := fun h => hx <| by
        show φ (Kirby.Trace.handle _ i q) ∈ cocores η
        rw [← hW.2.1 i q]
        exact (handle_mem_cocores_iff hW ⟨q.1.2, q.2.2⟩).2 h
      refine (IsOpenEmbedding.inr.continuousAt_iff.1 ?_).continuousWithinAt
      refine continuousAt_prod_of_discrete_left.2 ?_
      have h1 : ContinuousAt (fun q : ℂ × ℂ => ‖q.1‖⁻¹) ((q.1 : ℂ), (q.2 : ℂ)) :=
        ContinuousAt.inv₀ (by fun_prop) (norm_ne_zero_iff.2 hq)
      have h2 : ContinuousAt (fun q : ℂ × ℂ => (T i (Complex.arg q.1, q.2) :
          EuclideanSpace ℝ (Fin 4))) ((q.1 : ℂ), (q.2 : ℂ)) :=
        continuous_subtype_val.continuousAt.comp ((continuousOn_apply_arg T i).continuousAt
          ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hq))
      exact (h1.smul h2).comp (f := fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
        ((q.1 : ℂ), (q.2 : ℂ))) (by fun_prop)
  exact hc.comp φ.symm.continuous.continuousOn fun p hp => by simpa using hp

/-- The distance from the origin of the image of a point of a handle. -/
theorem norm_coneMap_handle (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    ‖coneMap φ (η i q)‖ = ‖q.1‖⁻¹ := by
  rw [coneMap_handle hW i hq, norm_smul, mem_sphere_zero_iff_norm.1 (T i _).2, mul_one, norm_inv,
    norm_norm]

/-- Off the cocores the map to `ℝ⁴` is injective. -/
theorem injOn_coneMap (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    InjOn (coneMap φ) (cocores η)ᶜ := by
  have h := isHandleMaps hW
  have key : ∀ {x : EuclideanSpace ℝ (Fin 4)}, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      ∀ {i : Fin m} {q : ℂ × ℂ}, q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 →
        η i q ∉ cocores η → coneMap φ (b x) = coneMap φ (η i q) → b x = η i q := by
    intro x hx i q hq hc e
    have h0 : 0 < ‖q.1‖ := norm_pos_iff.2 fun h0 => hc ((handle_mem_cocores_iff hW hq).2 h0)
    have hn := norm_coneMap_handle hW i hq
    rw [← e, coneMap_ball hW hx] at hn
    have h1 : ‖q.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hq.1)
      ((inv_le_one₀ h0).1 (hn ▸ mem_closedBall_zero_iff.1 hx))
    refine (h.ball_eq_handle_iff (mem_closedBall_zero_iff.1 hx) hq).2 ⟨h1, ?_⟩
    rw [coneMap_ball hW hx, coneMap_handle hW i hq, h1, inv_one, one_smul] at e
    exact e
  intro p hp p' hp' e
  rcases exists_ball_or_handle hW p with ⟨x, hx, rfl⟩ | ⟨i, q, hq, rfl⟩ <;>
  rcases exists_ball_or_handle hW p' with ⟨x', hx', rfl⟩ | ⟨i', q', hq', rfl⟩
  · rw [coneMap_ball hW hx, coneMap_ball hW hx'] at e
    rw [e]
  · exact key hx hq' hp' e
  · exact (key hx' hq hp e.symm).symm
  · have h0 : 0 < ‖q.1‖ := norm_pos_iff.2 fun h0 => hp ((handle_mem_cocores_iff hW hq).2 h0)
    have hn : ‖q.1‖ = ‖q'.1‖ := inv_injective <| by
      rw [← norm_coneMap_handle hW i hq, ← norm_coneMap_handle hW i' hq', e]
    rw [coneMap_handle hW i hq, coneMap_handle hW i' hq', ← hn] at e
    obtain ⟨rfl, h2, k, hk⟩ :=
      T.injective (Subtype.ext (smul_right_injective _ (inv_ne_zero h0.ne') e))
    have h1 : q.1 = q'.1 := by
      rw [← Complex.norm_mul_exp_arg_mul_I q.1, ← Complex.norm_mul_exp_arg_mul_I q'.1, hn]
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
      have hk' : (q.1.arg : ℂ) - q'.1.arg = k * (2 * Real.pi) := by exact_mod_cast hk
      linear_combination Complex.I * hk'
    rw [Prod.ext h1 h2]

/-- Off the cocores the map to `ℝ⁴` is an embedding onto a closed set. -/
theorem isClosedEmbedding_coneMap (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    IsClosedEmbedding fun p : ↥(cocores η)ᶜ => coneMap φ p := by
  have h := isHandleMaps hW
  have hc : Continuous fun p : ↥(cocores η)ᶜ => coneMap φ p :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_coneMap hW)
  refine .of_continuous_injective_isClosedMap hc
    (fun p p' e => Subtype.ext (injOn_coneMap hW p.2 p'.2 e))
    (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let A : Set ℂ := closedBall 0 1 ∩ {z | R⁻¹ ≤ ‖z‖}
  have hA : IsCompact (A ×ˢ closedBall (0 : ℂ) 1) := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)).prod (isCompact_closedBall _ _)
  let Q : Set W := b '' closedBall 0 1 ∪ ⋃ i, η i '' (A ×ˢ closedBall (0 : ℂ) 1)
  have hQ : IsCompact Q := ((isCompact_closedBall _ _).image_of_continuousOn
    h.continuousOn_ball).union (isCompact_iUnion fun i => hA.image_of_continuousOn
      ((h.continuousOn_handle i).mono (prod_mono inter_subset_left Subset.rfl)))
  have hQc : Q ⊆ range (Subtype.val : ↥(cocores η)ᶜ → W) := by
    rw [Subtype.range_coe]
    rintro _ (⟨x, hx, rfl⟩ | hp)
    · exact ball_notMem_cocores hW hx
    · obtain ⟨i, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hp
      refine fun hq => (inv_pos.2 hR0).not_ge ?_
      have h3 : R⁻¹ ≤ ‖q.1‖ := h1.2
      rwa [(handle_mem_cocores_iff hW ⟨h1.1, h2⟩).1 hq, norm_zero] at h3
  refine ((IsInducing.subtypeVal.isCompact_preimage_iff hQc).2 hQ).of_isClosed_subset
    (hK.isClosed.preimage hc) fun p hp => ?_
  have hp' : ‖coneMap φ p‖ ≤ R := mem_closedBall_zero_iff.1 (hR hp)
  rcases exists_ball_or_handle hW p with ⟨x, hx, hxp⟩ | ⟨i, q, hq, hqp⟩
  · exact Or.inl ⟨x, hx, hxp⟩
  · have h0 : 0 < ‖q.1‖ := norm_pos_iff.2 fun h0 =>
      p.2 (hqp ▸ (handle_mem_cocores_iff hW hq).2 h0)
    rw [← hqp, norm_coneMap_handle hW i hq] at hp'
    exact Or.inr (mem_iUnion.2 ⟨i, q, ⟨⟨hq.1, inv_le_of_inv_le₀ h0 hp'⟩, hq.2⟩, hqp⟩)

/-- The image of the complement of the cocores is star-shaped. -/
theorem starConvex_range_coneMap (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    StarConvex ℝ 0 (range fun p : ↥(cocores η)ᶜ => coneMap φ p) := by
  have hball : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ range fun p : ↥(cocores η)ᶜ => coneMap φ p := fun x hx =>
    ⟨⟨b x, ball_notMem_cocores hW hx⟩, coneMap_ball hW hx⟩
  refine starConvex_zero_iff.2 ?_
  rintro _ ⟨p, rfl⟩ t ht0 ht1
  by_cases ht : ‖t • coneMap φ p‖ ≤ 1
  · exact hball _ (mem_closedBall_zero_iff.2 ht)
  · rcases exists_ball_or_handle hW p with ⟨x, hx, hxp⟩ | ⟨i, q, hq, hqp⟩
    · refine absurd ?_ ht
      show ‖t • coneMap φ p‖ ≤ 1
      rw [← hxp, coneMap_ball hW hx, norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_one₀ ht1 (norm_nonneg _) (mem_closedBall_zero_iff.1 hx)
    · have h0 : 0 < ‖q.1‖ := norm_pos_iff.2 fun h0 =>
        p.2 (hqp ▸ (handle_mem_cocores_iff hW hq).2 h0)
      rw [← hqp, norm_smul, Real.norm_of_nonneg ht0, norm_coneMap_handle hW i hq, not_le,
        ← div_eq_mul_inv, one_lt_div h0] at ht
      have ht' : 0 < t⁻¹ := inv_pos.2 (h0.trans ht)
      have hn : ‖((t⁻¹ : ℝ) : ℂ) * q.1‖ = t⁻¹ * ‖q.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.le]
      have hq' : (((t⁻¹ : ℝ) : ℂ) * q.1, q.2) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
        refine ⟨mem_closedBall_zero_iff.2 (hn.le.trans ?_), hq.2⟩
        rw [inv_mul_le_iff₀ (h0.trans ht), mul_one]
        exact ht.le
      refine ⟨⟨η i (((t⁻¹ : ℝ) : ℂ) * q.1, q.2), fun hc => ?_⟩, ?_⟩
      · have := (handle_mem_cocores_iff hW hq').1 hc
        rw [← norm_eq_zero, hn] at this
        exact (mul_pos ht' h0).ne' this
      · show coneMap φ (η i _) = t • coneMap φ p
        rw [← hqp, coneMap_handle hW i hq', coneMap_handle hW i hq, hn,
          Complex.arg_real_mul _ ht', smul_smul, mul_inv, inv_inv]

/-- The complement of the cocores of a 2-handlebody is contractible. -/
theorem contractibleSpace_compl_cocores (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    ContractibleSpace ↥(cocores η)ᶜ := by
  have := (starConvex_range_coneMap hW).contractibleSpace
    ⟨_, ⟨⟨b 0, ball_notMem_cocores hW (by simp)⟩, rfl⟩⟩
  exact (isClosedEmbedding_coneMap hW).isEmbedding.toHomeomorph.contractibleSpace

end FurtherNotions.SpinSurface

end
