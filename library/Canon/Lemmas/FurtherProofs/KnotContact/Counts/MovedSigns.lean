/-
Symmetries keep the signs of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SymmetryParameters

/-!
# Signs of moved discs

The affine maps of the half plane and the scalings of the covectors form a connected group, and the
signs of discs are continuous.  So the sign of a disc that is oriented by its symmetries does not
change when they move the disc.

## Main results

* `KnotContact.FramedTarget.HasDiscSigns.hasSign_move`: symmetries keep the signs of discs.
-/

open Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A constant arc is smooth. -/
theorem IsDisc.isSmoothArcAt_const {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {k : ℕ}
    {x : Fin k → ℝ} {u c : ℂ → Phase} {e : Fin k → ℂ → Phase} (hu : IsDisc L J x u c e) (t : ℝ) :
    IsSmoothArcAt (fun _ => hu.halfMap) t := by
  refine ⟨Set.univ, univ_mem, ?_⟩
  have h1 : ContDiffOn ℝ 1 u {w | 0 < w.im} := (hu.contDiffOn.of_le (by simp)).mono fun w hw =>
    FramedTarget.coe_mem_puncturedHalf x ⟨w, hw⟩
  refine (h1.comp (t := {w | 0 < w.im}) contDiff_snd.contDiffOn fun q hq => hq.2).congr
    fun q hq => ?_
  exact congrArg hu.halfMap (ofComplex_apply ⟨q.2, hq.2⟩)

namespace FramedTarget.HasDiscSigns

variable {T : FramedTarget} {L : Set Phase} {k n : ℕ} {c : ℂ → Phase} {e : Fin k → ℂ → Phase}
  {r : Vec} {top : EndOperator} {E : Fin k → EndOperator} {x x' : Fin k → ℝ} {u u' : ℂ → Phase}
  {σ : ℤˣ} (H : T.HasDiscSigns L c e r top E n)
  (hs : ∀ {x u}, IsDisc L T.acs x u c e → (∀ i, T.IsSolution x u r (T.symmetries x u n i)) ∧
    LinearIndependent ℝ (T.symmetries x u n))
include H hs

/-- Discs that converge have the sign of their limit. -/
private theorem eventually_symmetries (hu : IsDisc L T.acs x u c e)
    (hσ : T.HasSign x u r (T.symmetries x u n) top E σ) {ι : Type} {l : Filter ι}
    {x' : ι → Fin k → ℝ} {u' : ι → ℂ → Phase} (hu' : ∀ j, IsDisc L T.acs (x' j) (u' j) c e)
    (h : Tendsto (fun j => (hu' j).halfMap) l (𝓝 hu.halfMap)) (hV : ∀ i, ∀ z : ℍ, Tendsto
      (fun j => (hu' j).halfMap.symmetryMap (symmetryParameter n i) z) l
        (𝓝 (hu.halfMap.symmetryMap (symmetryParameter n i) z))) :
    ∀ᶠ j in l, T.HasSign (x' j) (u' j) r (T.symmetries (x' j) (u' j) n) top E σ := by
  choose V hV1 hV2 using fun i => hu.exists_symmetries_eq (T := T) n i
  choose V' hV1' hV2' using fun j i => (hu' j).exists_symmetries_eq (T := T) n i
  have e1 : T.symmetries x u n = fun i => T.field x u (V i) := funext hV2
  have e2 (j) : T.symmetries (x' j) (u' j) n = fun i => T.field (x' j) (u' j) (V' j i) :=
    funext (hV2' j)
  simp only [e2]
  refine H.eventually hu (fun i => hV2 i ▸ (hs hu).1 i) (e1 ▸ hσ) hu'
    (fun j i => hV2' j i ▸ (hs (hu' j)).1 i) h fun i z => ?_
  simpa only [hV1, hV1'] using hV i z

/-- Discs that agree on the open half plane have the same sign. -/
private theorem congr_symmetries (hu : IsDisc L T.acs x u c e) (hu' : IsDisc L T.acs x' u' c e)
    (hσ : T.HasSign x u r (T.symmetries x u n) top E σ) (h : hu'.halfMap = hu.halfMap) :
    T.HasSign x' u' r (T.symmetries x' u' n) top E σ := by
  refine eventually_pure.1 (H.eventually_symmetries hs hu hσ (l := pure ()) (x' := fun _ => x')
    (u' := fun _ => u') (fun _ => hu') ?_ fun i z => ?_) <;> rw [h] <;> exact tendsto_const_nhds

/-- **Symmetries keep the signs of discs**, if they can be joined to the identity. -/
theorem hasSign_move (hu : IsDisc L T.acs x u c e) {a : ℝ} (ha : 0 < a)
    (hm : ∀ q : ℍ × ℝ, ∃ x' u', IsDisc L T.acs x' u' c e ∧
      ∀ z : ℍ, u' z = HalfMap.move q.1.toSL2R (a ^ q.2) hu.halfMap z)
    (hσ : T.HasSign x u r (T.symmetries x u n) top E σ) (hu' : IsDisc L T.acs x' u' c e)
    {q : ℍ × ℝ} (hq : ∀ z : ℍ, u' z = HalfMap.move q.1.toSL2R (a ^ q.2) hu.halfMap z) :
    T.HasSign x' u' r (T.symmetries x' u' n) top E σ := by
  choose y v hv hv' using hm
  have hv' (q) : (hv q).halfMap = HalfMap.move q.1.toSL2R (a ^ q.2) hu.halfMap :=
    ContinuousMap.ext (hv' q)
  choose s h1 h2 using fun q => H.existsUnique (hv q) (hs (hv q)).1 (hs (hv q)).2
  have h3 : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq s).2 fun q => by
    have h3 : Tendsto (fun q => (hv q).halfMap) (𝓝 q) (𝓝 (hv q).halfMap) := by
      simp only [hv']
      exact (hu.halfMap.continuous_move_rpow ha).tendsto q
    have h4 (i) (z : ℍ) : Tendsto
        (fun q => (hv q).halfMap.symmetryMap (symmetryParameter n i) z) (𝓝 q)
          (𝓝 ((hv q).halfMap.symmetryMap (symmetryParameter n i) z)) := by
      simp only [hv']
      exact ((hu.isSmoothArcAt_const 0).continuous_symmetryField_move ha _ _ _ z).tendsto q
    filter_upwards [H.eventually_symmetries hs (hv q) (h1 q) hv h3 h4] with q' hq'
    exact (h2 q' _ hq').symm
  have h4 : HalfMap.move (I : ℍ).toSL2R (a ^ (0 : ℝ)) hu.halfMap = hu.halfMap := by
    ext1 z
    have h5 : ((I : ℍ).toSL2R • z : ℍ) = z := UpperHalfPlane.ext (by simp [coe_toSL2R_smul])
    rw [Real.rpow_zero]
    exact Prod.ext (congrArg (fun z => (hu.halfMap z).1) h5)
      ((one_smul ℝ _).trans (congrArg (fun z => (hu.halfMap z).2) h5))
  have h5 : s (I, 0) = σ := (h2 (I, 0) σ (H.congr_symmetries hs hu (hv (I, 0)) hσ
    ((hv' (I, 0)).trans h4))).symm
  have h6 := h1 q
  rw [h3.apply_eq_of_preconnectedSpace _ (I, 0), h5] at h6
  exact H.congr_symmetries hs (hv q) hu' h6 ((ContinuousMap.ext hq).trans (hv' q).symm)

end FramedTarget.HasDiscSigns

end KnotContact

end
