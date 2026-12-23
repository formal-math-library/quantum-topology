/-
Two complex frames of one almost complex structure differ by a change of frame.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.End
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invertible

/-!
# Changes of frame

Along a map two complex frames of one almost complex structure differ by a smooth family of complex
linear maps, and this family carries one linearised equation to the other.

## Main results

* `KnotContact.FramedTarget.termOn_gauge`: the linearised equation in another frame.
* `KnotContact.FramedTarget.exists_gauge`: the change of frame.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A smooth family of real linear maps that commute with `i` is a smooth family of complex linear
maps. -/
theorem exists_restrictScalars_eq {S : Set ℂ} {A : ℂ → Vec →L[ℝ] Vec} (hA : ContDiffOn ℝ ∞ A S)
    (hc : ∀ z ∈ S, ∀ v, A z (Complex.I • v) = Complex.I • A z v) :
    ∃ Φ : ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ Φ S ∧ ∀ z ∈ S, (Φ z).restrictScalars ℝ = A z := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (ContinuousLinearMap.restrictScalarsₗ ℂ Vec Vec ℝ ℝ) (LinearMap.ker_eq_bot.2 fun _ _ h =>
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  refine ⟨fun z => g.toContinuousLinearMap (A z),
    g.toContinuousLinearMap.contDiff.comp_contDiffOn hA, fun z hz => ?_⟩
  have hs : ∀ (c : ℂ) (v : Vec), c • v = c.re • v + c.im • Complex.I • v := fun c v =>
    funext fun i => Complex.ext (by simp [sub_eq_add_neg]) (by simp [add_comm])
  let B : Vec →L[ℂ] Vec :=
    { A z with
      map_smul' := fun c v => by
        change A z (c • v) = c • A z v
        rw [hs, map_add, map_smul, map_smul, hc z hz, hs c] }
  exact congrArg (ContinuousLinearMap.restrictScalars ℝ) (LinearMap.congr_fun hg B)

/-- Near a point of the domain there is no puncture. -/
theorem puncturedHalf_mem_nhdsWithin {k : ℕ} {x : Fin k → ℝ} {z : ℂ} (hz : z ∈ puncturedHalf x) :
    puncturedHalf x ∈ 𝓝[upperHalf] z := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Filter.eventually_all.2 fun i => isOpen_compl_singleton.mem_nhds (hz.2 i))] with w hw hw'
  exact ⟨hw, hw'⟩

namespace FramedTarget

variable {T T' : FramedTarget} {u : ℂ → Phase}

/-- The frame is invertible off the zero section. -/
theorem IsComplex.isInvertible (hT : T.IsComplex) {x : Phase} (hx : x.2 ≠ 0) :
    (T.frame x).IsInvertible :=
  isInvertible_of_bijective (hT.bijective x hx)

/-- In the frame the almost complex structure is the multiplication by `i`. -/
theorem IsComplex.inverse_acs (hT : T.IsComplex) {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    (T.frame x).inverse (T.acs x v) = Complex.I • (T.frame x).inverse v := by
  rw [(hT.isInvertible hx).inverse_apply_eq, hT.map_I_smul x hx,
    (hT.isInvertible hx).self_apply_inverse]

/-- The inverse frame is smooth along a map. -/
theorem IsComplex.contDiffOn_inverse (hT : T.IsComplex) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → Phase} {S : Set E} (hf : ContDiffOn ℝ ∞ f S)
    (h0 : ∀ z ∈ S, (f z).2 ≠ 0) : ContDiffOn ℝ ∞ (fun z => (T.frame (f z)).inverse) S :=
  fun z hz => ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) z
    (hT.isInvertible (h0 z hz)).contDiffAt_map_inverse (hT.contDiffOn_frame.comp hf h0 z hz)

/-- The term of order zero in another frame. -/
theorem termOn_gauge (hT : T.IsComplex) (h : T.acs = T'.acs) {S : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hu : DifferentiableWithinAt ℝ (fun w => T.frame (u w)) S z)
    (h0 : (u z).2 ≠ 0) {Φ : ℂ → Vec →L[ℂ] Vec}
    (hΦ : DifferentiableWithinAt ℝ (fun w => (Φ w).restrictScalars ℝ) S z)
    (hb : Function.Bijective (Φ z)) (hz : ∀ ζ, T'.frame (u z) ζ = T.frame (u z) (Φ z ζ))
    (hF : ∀ᶠ w in 𝓝[S] z, ∀ ζ, T'.frame (u w) ζ = T.frame (u w) (Φ w ζ)) :
    T'.termOn S u z = ((Φ z).inverse.restrictScalars ℝ).comp
      ((fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) S z 1 +
        Complex.I • fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) S z Complex.I) +
          (T.termOn S u z).comp ((Φ z).restrictScalars ℝ)) := by
  have hi' := hT.isInvertible h0
  have hi : (T'.frame (u z)).IsInvertible := isInvertible_of_bijective (by
    rw [show ⇑(T'.frame (u z)) = T.frame (u z) ∘ Φ z from funext hz]
    exact hi'.bijective.comp hb)
  have h3 := ((hu.hasFDerivWithinAt.clm_comp hΦ.hasFDerivWithinAt).congr_of_eventuallyEq
    (f₁ := fun w => T'.frame (u w)) (hF.mono fun w hw => ContinuousLinearMap.ext hw)
    (ContinuousLinearMap.ext hz)).fderivWithin hS
  refine ContinuousLinearMap.ext fun ζ => hi.inverse_apply_eq.2 ?_
  have hd : ∀ v, fderivWithin ℝ (fun w => T'.frame (u w)) S z v ζ =
      T.frame (u z) (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) S z v ζ) +
        fderivWithin ℝ (fun w => T.frame (u w)) S z v (Φ z ζ) := fun v => by
    rw [h3]
    rfl
  have hp : Φ z ((Φ z).inverse (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) S z 1 ζ +
        Complex.I • fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) S z Complex.I ζ +
          T.termOn S u z (Φ z ζ))) = _ := (isInvertible_of_bijective hb).self_apply_inverse _
  have hq : T.frame (u z) (T.termOn S u z (Φ z ζ)) =
      fderivWithin ℝ (fun w => T.frame (u w)) S z 1 (Φ z ζ) +
        T.acs (u z) (fderivWithin ℝ (fun w => T.frame (u w)) S z Complex.I (Φ z ζ)) +
          fderiv ℝ T.acs (u z) (T.frame (u z) (Φ z ζ)) (fderivWithin ℝ u S z Complex.I) :=
    hi'.self_apply_inverse _
  change fderivWithin ℝ (fun w => T'.frame (u w)) S z 1 ζ + T'.acs (u z)
    (fderivWithin ℝ (fun w => T'.frame (u w)) S z Complex.I ζ) +
      fderiv ℝ T'.acs (u z) (T'.frame (u z) ζ) (fderivWithin ℝ u S z Complex.I) =
    T'.frame (u z) ((Φ z).inverse (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) S z 1 ζ +
      Complex.I • fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) S z Complex.I ζ +
        T.termOn S u z (Φ z ζ)))
  rw [hz ζ, hz ((Φ z).inverse _), hp, map_add, map_add, hq, hT.map_I_smul _ h0, hd, hd, ← h,
    map_add]
  abel

/-- Two complex frames of one structure differ by a change of frame along every map, and it carries
one linearised equation to the other. -/
theorem exists_gauge (hT : T.IsComplex) (hT' : T'.IsComplex) (h : T.acs = T'.acs) {k : ℕ}
    {x : Fin k → ℝ} (hu : ContDiffOn ℝ ∞ u (puncturedHalf x))
    (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0) :
    ∃ Φ : ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ Φ (puncturedHalf x) ∧ ∀ z ∈ puncturedHalf x,
      Function.Bijective (Φ z) ∧ (∀ ζ, T'.frame (u z) ζ = T.frame (u z) (Φ z ζ)) ∧
        T'.potential u z = gaugePotential Φ (T.potential u) z := by
  obtain ⟨Φ, hΦ, he⟩ := exists_restrictScalars_eq
    (A := fun z => (T.frame (u z)).inverse.comp (T'.frame (u z)))
    ((hT.contDiffOn_inverse hu h0).clm_comp (hT'.contDiffOn_frame.comp hu h0)) fun z hz v => by
      rw [ContinuousLinearMap.comp_apply, hT'.map_I_smul _ (h0 z hz), ← h, hT.inverse_acs (h0 z hz)]
      rfl
  have hΦ' : ∀ z ∈ puncturedHalf x, ∀ ζ, Φ z ζ = (T.frame (u z)).inverse (T'.frame (u z) ζ) :=
    fun z hz ζ => DFunLike.congr_fun (he z hz) ζ
  have hF : ∀ z ∈ puncturedHalf x, ∀ ζ, T'.frame (u z) ζ = T.frame (u z) (Φ z ζ) :=
    fun z hz ζ => by rw [hΦ' z hz, (hT.isInvertible (h0 z hz)).self_apply_inverse]
  refine ⟨Φ, hΦ, fun z hz => ?_⟩
  have hb : Function.Bijective (Φ z) := by
    rw [show ⇑(Φ z) = (T.frame (u z)).inverse ∘ T'.frame (u z) from funext (hΦ' z hz)]
    exact (hT.isInvertible (h0 z hz)).inverse.bijective.comp (hT'.isInvertible (h0 z hz)).bijective
  have hn := puncturedHalf_mem_nhdsWithin hz
  exact ⟨hb, hF z hz, termOn_gauge hT h (uniqueDiffOn_upperHalf z hz.1)
    (((hT.contDiffOn_frame.comp hu h0 z hz).differentiableWithinAt
      (by simp)).mono_of_mem_nhdsWithin hn) (h0 z hz)
    ((((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      hΦ z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hn) hb (hF z hz)
    (Filter.mem_of_superset hn hF)⟩

end FramedTarget

end KnotContact

end
