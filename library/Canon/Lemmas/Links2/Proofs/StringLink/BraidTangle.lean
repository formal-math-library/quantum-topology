import Canon.Bridge.Proofs.Clasper.BraidBallStrand
import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.Lemmas.Checks.GeometricBraid.Class

/-!
# The tangle of a pure word

The tangles `Canon.SlabTangle.trackTangle` and `Canon.SlabTangle.braidTangle` of a pure word are
geometric braids, once they have been moved by one to the left into the standard box, and represent
the braid of the word.

## Main results

* `Published2.Links.StringLink.isGeometricBraidOf_trackTangle_iff`
* `Published2.Links.StringLink.isGeometricBraidOf_braidTangle_iff`
-/

open Set
open scoped ContDiff
open Braid (BraidGroup IsGeometricBraidOf strandPerm)
open Canon.BraidGroup (ofWord toPerm)
open Canon.SlabTangle (IsDepth trackTangle braidTangle)
open Checks.GeometricBraid (IsDeformation strandSet isGeometricBraidOf_iff
  existsUnique_isGeometricBraidOf)
open Clasper.BraidBall (blend)

namespace Published2.Links.StringLink

variable {m : ℕ} {w : Canon.BraidWord m} {ψ : ℝ → ℝ}

/-- **The tangles of a pure word are geometric braids of its class.** For every pure word `w` and
every reading `ψ` of the depth, the image of `Canon.SlabTangle.trackTangle`, moved by one to the
left, is a geometric braid of the class `b` in the sense of `Braid.IsGeometricBraidOf` exactly when
`b` is the braid of `w`. -/
theorem isGeometricBraidOf_trackTangle_iff (hw : toPerm (ofWord w) = 1) (hψ : IsDepth w.length ψ)
    {b : BraidGroup m} :
    IsGeometricBraidOf b ((· - EuclideanSpace.single 0 1) '' (trackTangle w hw ψ hψ).image) ↔
      b = BraidGroup.mk m (FreeGroup.mk w) := by
  have hsp : strandPerm w = 1 := by
    rw [← Braid.track_perm_eq_strandPerm]
    exact inv_eq_one.2 hw
  obtain ⟨δ, hδ, hlo, hhi⟩ := hψ.2
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hmem : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hmem' : ∀ v, 1 - Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨by linarith [(hmem v).2], by linarith [(hmem v).1]⟩
  -- the strands of the word are deformed into those of the tangle
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → Fin m → ℝ → ℂ, ∀ v k s, Γ v k s =
      blend w (1 - Real.smoothTransition v) k ((1 - Real.smoothTransition v) * (w.length * s) +
        Real.smoothTransition v * ψ (1 - s)) := ⟨_, fun _ _ _ => rfl⟩
  have htop : ∀ v k, Γ v k 0 = (k.val : ℂ) := fun v k => by
    rw [hΓ]
    refine Clasper.BraidBall.blend_of_outside hsp _ k (.inl ?_)
    have := hhi 1 (by linarith)
    simp
    nlinarith [(hmem v).1]
  have hbot : ∀ v k, Γ v k 1 = (k.val : ℂ) := fun v k => by
    rw [hΓ]
    refine Clasper.BraidBall.blend_of_outside hsp _ k (.inr ?_)
    have := hlo 0 hδ
    simp
    nlinarith [(hmem v).1]
  have hc : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2 := fun k => by
    have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 := hσ.comp contDiff_fst
    have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ (1 - p.2) :=
      hψ.1.comp (contDiff_const.sub contDiff_snd)
    simp only [hΓ]
    exact (Clasper.BraidBall.contDiff_blend w k).comp ((contDiff_const.sub h₁).prodMk
      (((contDiff_const.sub h₁).mul (contDiff_const.mul contDiff_snd)).add (h₁.mul h₂)))
  have hd : IsDeformation Γ := by
    refine ⟨hc, fun v _ => ⟨fun k => (hc k).comp (f := fun s : ℝ => (v, s))
      (contDiff_const.prodMk contDiff_id), htop v, fun k => ⟨k, hbot v k⟩, fun s _ => ⟨?_, ?_⟩⟩,
      fun v _ k => (hbot v k).trans (hbot 0 k).symm⟩
    · simp only [hΓ]
      exact Clasper.BraidBall.blend_injective w (hmem' v) _
    · simp only [hΓ]
      exact fun k => Clasper.BraidBall.blend_mem w (hmem' v) k _
  have himage : (· - EuclideanSpace.single 0 1) '' (trackTangle w hw ψ hψ).image =
      strandSet (Γ 1) := by
    have key : ∀ k t, (trackTangle w hw ψ hψ).toFun k t - EuclideanSpace.single 0 1 =
        !₂[(Γ 1 k (1 - t)).re, (Γ 1 k (1 - t)).im, 1 - (1 - t)] := fun k t => by
      rw [Canon.SlabTangle.trackTangle_toFun, hΓ]
      ext j
      fin_cases j <;> simp [blend]
    ext x
    constructor
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact ⟨k, 1 - t, by linarith [ht.2], by linarith [ht.1], key k t⟩
    · rintro ⟨k, s, h₀, h₁, rfl⟩
      refine ⟨_, mem_iUnion.2 ⟨k, 1 - s, ⟨by linarith, by linarith⟩, rfl⟩, (key k _).trans ?_⟩
      rw [sub_sub_cancel]
  have hmk : IsGeometricBraidOf (BraidGroup.mk m (FreeGroup.mk w)) (strandSet (Γ 1)) :=
    isGeometricBraidOf_iff.2 ⟨w, Γ, rfl, hd, by
      simp [hΓ, strandSet, Clasper.BraidBall.blend_one]
      rfl, rfl⟩
  rw [himage]
  exact ⟨fun h => (existsUnique_isGeometricBraidOf (hd.isStrands 1 (by simp))).unique h hmk,
    fun h => h ▸ hmk⟩

/-- For every pure word `w` the image of `Canon.SlabTangle.braidTangle w`, moved by one to the left,
is a geometric braid exactly of the class of `w`. -/
theorem isGeometricBraidOf_braidTangle_iff (hw : toPerm (ofWord w) = 1) {b : BraidGroup m} :
    IsGeometricBraidOf b ((· - EuclideanSpace.single 0 1) '' (braidTangle w hw).image) ↔
      b = BraidGroup.mk m (FreeGroup.mk w) :=
  isGeometricBraidOf_trackTangle_iff hw _

end Published2.Links.StringLink
