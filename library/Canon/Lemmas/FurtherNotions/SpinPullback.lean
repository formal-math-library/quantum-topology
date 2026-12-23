/-
Pull-backs of spin structures in rigid form are pull-backs of double coverings.
-/
import Canon.Lemmas.Checks.Manifold.MarkedSpinCovering
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.SpinTQFT.Rigid.Transport

/-!
# Pull-backs of spin structures

A spin structure in rigid form is a double covering of the frame bundle with one point marked over
every frame.  `Manifold.RigidSpinStructure.IsPullback` is the pull-back of coverings: the double
covering of the source is isomorphic to the fibre product of the double covering of the target with
the map of the frame bundles, by an isomorphism that carries marks to marks over the given frames.

## Main results

* `FurtherNotions.SpinPullback.isPullback_iff_exists_homeomorph`
-/

open Checks.MarkedSpinCovering Manifold Manifold.OrientedFrameBundle Manifold.RigidSpinStructure
open scoped Manifold

namespace FurtherNotions.SpinPullback

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {P P' : Type*} [TopologicalSpace P]
  [TopologicalSpace P'] {π : P → OrientedFrameBundle o} {s : OrientedFrameBundle o → P}
  {π' : P' → OrientedFrameBundle o'} {s' : OrientedFrameBundle o' → P'}
  {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} {f : M → M'}

/-- The exact pull-back belongs to the fibre product of the double covering. -/
private theorem isCoveringOf_comap (h' : IsCoveringOf π' s' q') (hf : o.Preserves o' f)
    (hc : ContMDiff I I' 1 f) :
    IsCoveringOf (fun z : {z : OrientedFrameBundle o × P' // push hf hc z.1 = π' z.2} => z.1.1)
      (fun p => ⟨(p, s' (push hf hc p)), (h'.2 _).symm⟩) (comap hf hc q') := by
  refine ⟨⟨h'.1.1.pullback_fst (push hf hc).continuous, fun p => ?_⟩, fun _ => rfl,
    fun {p₁ p₂} γ Γ hΓ h0 => ?_⟩
  · rw [← h'.1.2 (push hf hc p)]
    refine Set.ncard_congr (fun z _ => z.1.2) (fun z hz => ?_) (fun z w hz hw hzw => ?_) fun y hy =>
      ⟨⟨(p, y), (Eq.symm hy)⟩, rfl, rfl⟩
    · rw [← (hz : z.1.1 = p)]
      exact z.2.symm
    · exact Subtype.ext (Prod.ext ((hz : z.1.1 = p).trans (hw : w.1.1 = p).symm) hzw)
  · let Γ' : C(unitInterval, P') := ⟨fun t => (Γ t).1.2, by fun_prop⟩
    have h1 := h'.toFun_eq_one_iff (γ.map (push hf hc).continuous) Γ'
      (fun t => (Γ t).2.symm.trans (congrArg (push hf hc) (hΓ t)))
      (congrArg (fun z => z.1.2) h0)
    refine h1.trans ⟨fun h2 => Subtype.ext (Prod.ext ((hΓ 1).trans γ.target) h2), fun h2 => ?_⟩
    exact congrArg (fun z => z.1.2) h2

/-- **The pull-back of a spin structure** in rigid form is the pull-back of double coverings of the
frame bundles, with the marks over the frames in `A` carried to the marks. -/
theorem isPullback_iff_exists_homeomorph (h : IsCoveringOf π s q) (h' : IsCoveringOf π' s' q')
    (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f) (A : Set (OrientedFrameBundle o)) :
    q.IsPullback f q' A ↔
      ∃ e : P ≃ₜ {z : OrientedFrameBundle o × P' // push hf hc z.1 = π' z.2},
        (∀ y, (e y).1.1 = π y) ∧ ∀ p ∈ A, (e (s p)).1.2 = s' (push hf hc p) := by
  have key : q.IsPullback f q' A ↔ q.IsPullback id (comap hf hc q') A := by
    rw [isPullback_iff hf hc]
    refine exists_congr fun k => and_congr_right fun _ => ⟨fun H p₁ p₂ γ =>
      ⟨p₁, p₂, γ, fun t => ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩, ?_⟩,
      fun H => PathTransport.ext' fun {p₁ p₂} γ => ?_⟩
    · have h1 := congrArg (fun τ => τ.toFun γ) H
      simp only [PathTransport.gauge_toFun, Int.units_inv_eq_self] at h1
      exact h1
    · obtain ⟨p₁', p₂', γ', hi, hv⟩ := H p₁ p₂ γ
      have he : ∀ t, γ' t = γ t := fun t => Subtype.ext (Prod.ext (hi t).1 (funext fun i => by
        rw [(hi t).2 i, tangentMap_id]; rfl))
      obtain rfl : p₁' = p₁ := γ'.source.symm.trans ((he 0).trans γ.source)
      obtain rfl : p₂' = p₂ := γ'.target.symm.trans ((he 1).trans γ.target)
      obtain rfl : γ' = γ := Path.ext (funext he)
      rw [PathTransport.gauge_toFun, Int.units_inv_eq_self]
      exact hv
  rw [key, isPullback_id_iff h (isCoveringOf_comap h' hf hc)]
  refine exists_congr fun e => and_congr_right fun he => forall₂_congr fun p _ =>
    ⟨fun h1 => congrArg (fun z => z.1.2) h1,
      fun h1 => Subtype.ext (Prod.ext ((he _).trans (h.2 p)) h1)⟩

end FurtherNotions.SpinPullback
