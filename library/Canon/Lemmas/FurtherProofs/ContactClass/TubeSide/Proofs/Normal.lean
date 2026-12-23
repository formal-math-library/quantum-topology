/-
Low heights that are the function of the surface near the surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Restrict
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Basic

/-!
# Normal low heights

On a closed three-manifold a low height between a tube `k ≤ 0` and a surface `h = 0` can be changed
so as to be `-h` near the surface and outside.

## Main results

* `FurtherProofs.ContactClass.isOpen_exists_rise`: two functions rise together in an open set.
* `FurtherProofs.ContactClass.exists_forall_abs_le`: bands about a level.
* `FurtherProofs.ContactClass.isCritical_congr_const_add`: critical points of germs.
* `FurtherProofs.ContactClass.IsLowHeight.exists_eq_neg`: the normal form.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {k h f F : M → ℝ}

/-- The differential of a smooth function is continuous on the tangent bundle. -/
theorem continuous_differential (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    Continuous fun p : TangentBundle (𝓡 3) M => differential (𝓡 3) 𝓘(ℝ, ℝ) f p.1 p.2 :=
  (contMDiff_snd_tangentBundle_modelSpace (n := 0) ℝ 𝓘(ℝ, ℝ)).continuous.comp
    (hf.contMDiff_tangentMap (m := 0) (by simp)).continuous

/-- The points at which a function rises in some direction against another one form an open set. -/
theorem isOpen_exists_rise (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsOpen {x | ∃ v, differential (𝓡 3) 𝓘(ℝ, ℝ) h x v < 0 ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x v} := by
  have ho := ((isOpen_Iio (a := (0 : ℝ))).preimage (continuous_differential hh)).inter
    ((isOpen_Ioi (a := (0 : ℝ))).preimage (continuous_differential hf))
  convert FiberBundle.isOpenMap_proj E3 (TangentSpace (𝓡 3) : M → Type) _ ho using 1
  ext x
  constructor
  · rintro ⟨v, h1, h2⟩
    exact ⟨⟨x, v⟩, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨y, v⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨v, h1, h2⟩

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- An open set about a level of a continuous function on a compact space contains a band. -/
theorem exists_forall_abs_le [CompactSpace M] (hh : Continuous h) {U : Set M} (hU : IsOpen U)
    (h0 : ∀ x, h x = 0 → x ∈ U) : ∃ ε > 0, ∀ x, |h x| ≤ ε → x ∈ U := by
  rcases Uᶜ.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x _ => compl_empty_iff.1 he ▸ mem_univ x⟩
  · obtain ⟨y, hy, hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hh.abs.continuousOn
    have hpos : 0 < |h y| := abs_pos.2 fun e => hy (h0 y e)
    exact ⟨|h y| / 2, half_pos hpos, fun x hx => by
      by_contra hxU
      linarith [isMinOn_iff.1 hmin x hxU]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function that is near a point another one plus a constant has there the differential of that
one, and is critical, non-degenerate or low if that one is. -/
theorem isCritical_congr_const_add (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : M} {c : ℝ}
    (hF : F =ᶠ[𝓝 x] fun y => c + f y) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) F x = differential (𝓡 3) 𝓘(ℝ, ℝ) f x ∧
      (IsCriticalPoint (𝓡 3) F x ↔ IsCriticalPoint (𝓡 3) f x) ∧
      (IsNondegenerateCriticalPoint (𝓡 3) f x → IsNondegenerateCriticalPoint (𝓡 3) F x) ∧
      (IsLowCritical F x ↔ IsLowCritical f x) := by
  refine ⟨?_, (isCriticalPoint_iff_of_eventuallyEq hF).trans (isCriticalPoint_const_add_iff hf c x),
    fun h => ?_, ?_⟩
  · refine (hF.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))).trans ?_
    exact ((hasMFDerivAt_const c x).add
      (hf.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv.trans (zero_add _)
  · have := isNondegenerateCriticalPoint_affine h c (one_ne_zero (α := ℝ))
    simp only [one_mul] at this
    exact this.congr_of_eventuallyEq hF
  · rw [← isLowCritical_const_add_iff hf c x]
    refine and_congr (isCriticalPoint_iff_of_eventuallyEq hF) ?_
    have h1 : F ∘ (extChartAt (𝓡 3) x).symm =ᶠ[𝓝 (extChartAt (𝓡 3) x x)]
        (fun y => c + f y) ∘ (extChartAt (𝓡 3) x).symm :=
      hF.comp_tendsto (by simpa using (continuousAt_extChartAt_symm (I := 𝓡 3) x).tendsto)
    rw [chartHessian, chartHessian, h1.fderiv.fderiv_eq]

/-- **The normal form of a low height.** -/
theorem IsLowHeight.exists_eq_neg [CompactSpace M] (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hkh : ∀ x, k x ≤ 0 → 0 < h x) (hf : IsLowHeight k h f) :
    ∃ F, IsLowHeight k h F ∧ (∀ x, 0 < h x → F x < 0) ∧ ∃ ε > 0, ∀ x, h x ≤ ε → F x = -h x := by
  -- a band about the surface, off the tube, where the height rises
  obtain ⟨ε, hε, hband⟩ := exists_forall_abs_le hh.continuous
    ((isOpen_exists_rise hh hf.contMDiff).inter (isOpen_lt continuous_const hk.continuous))
    fun x hx => ⟨hf.exists_outer x hx, not_le.1 fun hkx => (hkh x hkx).ne' hx⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x => |f x| + |h x|)
    (hf.contMDiff.continuous.abs.add hh.continuous.abs).continuousOn
  have hB' : ∀ x, f x - (B + 1) < -h x ∧ f x - (B + 1) < 0 := fun x => by
    have := (le_abs_self _).trans (hB x (mem_univ x))
    constructor <;>
      linarith [le_abs_self (f x), neg_abs_le (h x), le_abs_self (h x), abs_nonneg (h x)]
  have hsub : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => f x - (B + 1) := hf.contMDiff.sub contMDiff_const
  obtain ⟨F, hF, hF1, hF2, hF3⟩ := exists_join hh.neg hsub hh.neg
    (α := -ε) (β := -(ε / 2)) (by linarith) fun x _ _ => (hB' x).1.le
  have hneg : ∀ x v, differential (𝓡 3) 𝓘(ℝ, ℝ) (-h) x v = -differential (𝓡 3) 𝓘(ℝ, ℝ) h x v :=
    fun x v => by
      rw [differential, mfderiv_neg]
      rfl
  -- the two parts
  have hin : ∀ x, ε < h x → F =ᶠ[𝓝 x] fun y => -(B + 1) + f y := fun x hx =>
    (hh.continuous.continuousAt.eventually_const_lt hx).mono fun y hy => by
      rw [hF1 y (neg_le_neg hy.le)]
      ring
  have hout : ∀ x, h x < ε / 2 → F =ᶠ[𝓝 x] -h := fun x hx =>
    (hh.continuous.continuousAt.eventually_lt_const hx).mono fun y hy => hF2 y (neg_le_neg hy.le)
  have hdout : ∀ x, h x < ε / 2 → ∀ v,
      differential (𝓡 3) 𝓘(ℝ, ℝ) F x v = -differential (𝓡 3) 𝓘(ℝ, ℝ) h x v := fun x hx v => by
    rw [← hneg]
    exact DFunLike.congr_fun ((hout x hx).mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v
  have hcrit : ∀ {x v}, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) F x v → ¬IsCriticalPoint (𝓡 3) F x :=
    fun {x v} hv hc => by
      have : differential (𝓡 3) 𝓘(ℝ, ℝ) F x v = 0 := DFunLike.congr_fun hc.2 v
      exact hv.ne' this
  refine ⟨F, ⟨hF, fun x hx => ?_, fun x hx => ?_, fun x hkx hhx hc => ?_⟩, fun x hx => ?_,
    ε / 2, half_pos hε, fun x hx => hF2 x (neg_le_neg hx)⟩
  · have hεx : ε < h x := not_le.1 fun hle => (hband x
      (abs_le.2 ⟨by linarith [hkh x hx.le], hle⟩)).2.ne' hx
    rw [(isCritical_congr_const_add hf.contMDiff (hin x hεx)).1]
    exact hf.exists_inner x hx
  · obtain ⟨v, hv, -⟩ := hf.exists_outer x hx
    exact ⟨v, hv, by rw [hdout x (by linarith)]; linarith⟩
  · rcases lt_or_ge ε (h x) with h1 | h1
    · obtain ⟨-, h2, h3, h4⟩ := isCritical_congr_const_add hf.contMDiff (hin x h1)
      obtain ⟨h5, h6⟩ := hf.isLow x hkx hhx (h2.1 hc)
      exact ⟨h3 h5, h4.2 h6⟩
    · obtain ⟨⟨v, hv, hfv⟩, -⟩ := hband x (abs_le.2 ⟨by linarith, h1⟩)
      refine (hcrit (v := v) ?_ hc).elim
      rcases lt_or_ge (h x) (ε / 2) with h2 | h2
      · rw [hdout x h2]
        linarith
      · refine (hF3 x (neg_le_neg h1) (neg_le_neg h2)).2.2 v ?_ ?_ ?_
        · exact (hneg x v).symm ▸ neg_pos.2 hv
        · rwa [(isCritical_congr_const_add (c := -(B + 1)) hf.contMDiff
            (.of_forall fun y => by ring)).1]
        · exact (hneg x v).symm ▸ neg_pos.2 hv
  · rcases lt_or_ge ε (h x) with h1 | h1
    · rw [hF1 x (neg_le_neg h1.le)]
      exact (hB' x).2
    · rcases lt_or_ge (h x) (ε / 2) with h2 | h2
      · rw [hF2 x (neg_le_neg h2.le)]
        exact neg_neg_of_pos hx
      · exact (hF3 x (neg_le_neg h1) (neg_le_neg h2)).2.1.trans_lt (neg_neg_of_pos hx)

end FurtherProofs.ContactClass

end
