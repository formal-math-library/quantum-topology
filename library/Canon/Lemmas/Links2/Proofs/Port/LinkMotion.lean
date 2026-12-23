import Canon.Lemmas.Port.Manifold.Link.Motion
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Motions of a manifold with boundary

A motion `Port.LinkMotion` of a manifold with boundary is an ambient isotopy each stage of which
fixes the points near the boundary, and motions are composed as ambient isotopies are. The official
condition `Published2.AmbientIsotopy.FixesNear` asks for more: one neighbourhood of the boundary has
to be fixed at all times.

## Main results

* `Published2.Links.Port.linkMotionEquiv`: motions as ambient isotopies.
* `Published2.Links.Port.linkMotionEquiv_trans`: the composites agree.
* `Published2.Links.Port.fixesNear_linkMotionEquiv_iff`: the motions that satisfy the official
  condition.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A motion is an ambient isotopy each stage of which fixes the points near the boundary. -/
def linkMotionEquiv : Port.LinkMotion J M ≃
    {F : AmbientIsotopy J M // ∀ t, ∀ᶠ x in 𝓝ˢ (J.boundary M), F.stage t x = x} where
  toFun T := ⟨{
    track :=
      { toFun := fun p => (p.1, T.toFun p.1 p.2)
        invFun := fun p => (p.1, T.invFun p.1 p.2)
        left_inv := fun p => Prod.ext rfl (T.left_inv p.1 p.2)
        right_inv := fun p => Prod.ext rfl (T.right_inv p.1 p.2)
        contMDiff_toFun := contMDiff_fst.prodMk T.contMDiff_toFun
        contMDiff_invFun := contMDiff_fst.prodMk T.contMDiff_invFun }
    fst_track := fun _ => rfl
    track_zero := fun x => Prod.ext rfl (T.zero x) },
    fun t => eventually_nhdsSet_iff_forall.2 fun x hx => T.boundary t x hx⟩
  invFun F :=
    { toFun := fun t => F.1.stage t
      invFun := fun t => (F.1.stage t).symm
      contMDiff_toFun := contMDiff_snd.comp F.1.track.contMDiff
      contMDiff_invFun := contMDiff_snd.comp F.1.track.symm.contMDiff
      left_inv := fun t => (F.1.stage t).symm_apply_apply
      right_inv := fun t => (F.1.stage t).apply_symm_apply
      zero := fun x => congrArg Prod.snd (F.1.track_zero x)
      boundary := fun t x hx => eventually_nhdsSet_iff_forall.1 (F.2 t) x hx }
  left_inv _ := rfl
  right_inv F := Subtype.ext (AmbientIsotopy.ext (Diffeomorph.ext fun p =>
    (F.1.track_apply p.1 p.2).symm))

/-- The stages of a motion are its maps. -/
theorem stage_linkMotionEquiv (T : Port.LinkMotion J M) (t : ℝ) (x : M) :
    (linkMotionEquiv T).1.stage t x = T.toFun t x :=
  rfl

/-- Motions are composed as ambient isotopies are: time by time, the first motion first. -/
theorem linkMotionEquiv_trans (T S : Port.LinkMotion J M) :
    (linkMotionEquiv (T.trans S)).1 = (linkMotionEquiv T).1.trans (linkMotionEquiv S).1 :=
  AmbientIsotopy.ext (Diffeomorph.ext fun _ => rfl)

/-- A motion satisfies the official condition exactly when one neighbourhood of the boundary is
fixed at all times. -/
theorem fixesNear_linkMotionEquiv_iff (T : Port.LinkMotion J M) :
    (linkMotionEquiv T).1.FixesNear (J.boundary M) ↔
      ∃ U ∈ 𝓝ˢ (J.boundary M), ∀ t, ∀ x ∈ U, T.toFun t x = x :=
  eventually_iff_exists_mem.trans (exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h t x hx => h x hx t, fun h x hx t => h t x hx⟩)

end Published2.Links.Port
