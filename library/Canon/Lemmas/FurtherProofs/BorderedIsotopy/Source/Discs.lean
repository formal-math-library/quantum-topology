/-
Lifts to twisted curves on discs in a coordinate.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Discs
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Lifts

/-!
# Lifts on discs in a coordinate

Late lifts to twisted curves on two discs that the limit tells apart on the punctured discs, over
which the late curves are unbranched but for one point, do not meet.

## Main results

* `BorderedFloer.Isotopy.IsLift.eventually_ne_of_discs`: the lifts do not meet.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **Lifts on two discs do not meet.** -/
theorem IsLift.eventually_ne_of_discs
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {Φ Φ' : OpenPartialHomeomorph X ℂ}
    (hint : ∀ p ∈ Φ.source, p ∉ (𝓡∂ 2).boundary X) (hint' : ∀ p ∈ Φ'.source, p ∉ (𝓡∂ 2).boundary X)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hrt : closedBall (0 : ℂ) r ⊆ Φ.target)
    (hrt' : closedBall (0 : ℂ) r' ⊆ Φ'.target) (hdisj : Disjoint Φ.source Φ'.source)
    (hsep : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → ∀ p, completion v Pm Pp p =
      completion v Pm Pp (Φ.symm z) → u p = u (Φ.symm z) → p = Φ.symm z)
    (hsep' : ∀ z ∈ closedBall (0 : ℂ) r', z ≠ 0 → ∀ p, completion v Pm Pp p =
      completion v Pm Pp (Φ'.symm z) → u p = u (Φ'.symm z) → p = Φ'.symm z)
    {a a' : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) (ha' : Tendsto a' atTop (𝓝 0))
    (hfull : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r, z ≠ a n →
      (completion (vn n) (Pmn n) (Ppn n) ⁻¹'
        {completion (D.deform (b n)) Pm Pp (Φ.symm z)}).ncard = H.genus)
    (hfull' : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r', z ≠ a' n →
      (completion (vn n) (Pmn n) (Ppn n) ⁻¹'
        {completion (D.deform (b n)) Pm Pp (Φ'.symm z)}).ncard = H.genus)
    {F F' : ∀ n, X → Xn n} (hF : IsLift Pm Pp u D b Pmn Ppn un vn (Φ.symm '' closedBall 0 r) F)
    (hF' : IsLift Pm Pp u D b Pmn Ppn un vn (Φ'.symm '' closedBall 0 r') F') :
    ∀ᶠ n in atTop, ∀ p ∈ Φ.symm '' closedBall 0 r, ∀ p' ∈ Φ'.symm '' closedBall 0 r',
      F n p ≠ F' n p' := by
  classical
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hcpt : ∀ {Ψ : OpenPartialHomeomorph X ℂ} {s : ℝ}, closedBall (0 : ℂ) s ⊆ Ψ.target →
      IsCompact (Ψ.symm '' closedBall 0 s) := fun {Ψ s} hs =>
    (isCompact_closedBall _ _).image_of_continuousOn (Ψ.continuousOn_symm.mono hs)
  have hann : ∀ {Ψ : OpenPartialHomeomorph X ℂ} {s : ℝ}, closedBall (0 : ℂ) s ⊆ Ψ.target →
      IsCompact (Ψ.symm '' (closedBall 0 s ∩ {z : ℂ | s / 2 ≤ ‖z‖})) := fun {Ψ s} hs =>
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
      continuous_norm)).image_of_continuousOn (Ψ.continuousOn_symm.mono
        (inter_subset_left.trans hs))
  have hdisj' : ∀ {z z' : ℂ}, z ∈ closedBall (0 : ℂ) r → z' ∈ closedBall (0 : ℂ) r' →
      Φ.symm z ≠ Φ'.symm z' := fun {z z'} hz hz' h =>
    disjoint_left.1 hdisj (Φ.map_target (hrt hz)) (h ▸ Φ'.map_target (hrt' hz'))
  have h₁ := IsLift.eventually_ne (hF := hF.mono (image_mono inter_subset_left))
      hA.toApproximationOn hb
    (hann hrt) (hcpt hrt')
    hF' (by
      rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩ _ ⟨z', hz', rfl⟩ hf hu
      refine hdisj' hz hz' (hsep z hz (fun h => ?_) _ hf.symm hu.symm).symm
      rw [h] at hz2
      exact absurd (show r / 2 ≤ ‖(0 : ℂ)‖ from hz2) (by simp; linarith))
  have h₂ := IsLift.eventually_ne (hF := hF'.mono (image_mono inter_subset_left))
      hA.toApproximationOn hb
    (hann hrt') (hcpt hrt)
    hF (by
      rintro _ ⟨z', ⟨hz', hz2⟩, rfl⟩ _ ⟨z, hz, rfl⟩ hf hu
      refine hdisj' hz hz' (hsep' z' hz' (fun h => ?_) _ hf.symm hu.symm)
      rw [h] at hz2
      exact absurd (show r' / 2 ≤ ‖(0 : ℂ)‖ from hz2) (by simp; linarith))
  filter_upwards [h₁, h₂, hF.lifts, hF'.lifts, hfull, hfull',
    hb.eventually (D.eventually_image_mem_nhds hA.toApproximationOn.isStripMap),
    ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < r / 2 by simpa using half_pos hr)),
    ha'.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < r' / 2 by simpa using half_pos hr'))]
    with n hn₁ hn₂ hl hl' hfn hfn' hopen han han'
  obtain ⟨hf, hnc, hcount, hcirc⟩ := (hA.curves n).exists_fibre_count
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hdg : d = H.genus := by
    rw [← (hd 1 (by simp)).2 fun q hq => hcirc q (by rw [hq, norm_one]),
      hcount 1 (by simp) fun q hq => hcirc q (by rw [hq, norm_one])]
  subst hdg
  have hinterior : ∀ p ∈ Φ.symm '' closedBall 0 r ∪ Φ'.symm '' closedBall 0 r',
      p ∉ (𝓡∂ 2).boundary X := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact hint _ (Φ.map_target (hrt hz))
    · exact hint' _ (Φ'.map_target (hrt' hz))
  -- the geometry of one disc
  have hgeo : ∀ {Ψ : OpenPartialHomeomorph X ℂ} {s : ℝ} {c : ℂ}, 0 < s →
      closedBall (0 : ℂ) s ⊆ Ψ.target → ‖c‖ < s / 2 →
      Ψ.symm c ∈ interior (Ψ.symm '' closedBall 0 s) ∧
      IsPreconnected (interior (Ψ.symm '' closedBall 0 s) \ {Ψ.symm c}) ∧
      Ψ.symm c ∈ closure (interior (Ψ.symm '' closedBall 0 s) \ {Ψ.symm c}) ∧
      Ψ.symm '' ball 0 (s / 2) ⊆ interior (Ψ.symm '' closedBall 0 s) ∧
      ∃ p ∈ interior (Ψ.symm '' closedBall 0 s) \ {Ψ.symm c}, p ∉ Ψ.symm '' ball 0 (s / 2) := by
    intro Ψ s c hs hst hc
    have hcb : c ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 (hc.trans (half_lt_self hs))
    have hinj : InjOn Ψ.symm (ball (0 : ℂ) s) :=
      Ψ.symm.injOn.mono (ball_subset_closedBall.trans hst)
    have heq : Ψ.symm '' ball 0 s \ {Ψ.symm c} = Ψ.symm '' (ball 0 s \ {c}) := by
      rw [hinj.image_sdiff_subset (singleton_subset_iff.2 hcb), image_singleton]
    rw [interior_image_closedBall hs.ne' hst, heq]
    refine ⟨mem_image_of_mem _ hcb, (isPreconnected_ball_diff (hc.trans (half_lt_self hs))).image _
      (Ψ.continuousOn_symm.mono (sdiff_subset.trans (ball_subset_closedBall.trans hst))), ?_,
      image_mono (ball_subset_ball (by linarith)), ?_⟩
    · refine ((Ψ.continuousAt_symm (hst (ball_subset_closedBall hcb))).continuousWithinAt
        (s := ball 0 s \ {c})).mem_closure_image ?_
      rw [sdiff_eq, inter_comm, mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter',
        inf_eq_left.2 (le_principal_iff.2 (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hcb)))]
      exact inferInstance
    · refine ⟨Ψ.symm ((3 * s / 4 : ℝ) : ℂ), mem_image_of_mem _ ⟨?_, fun h => ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · have h1 := congrArg norm (show ((3 * s / 4 : ℝ) : ℂ) = c from h)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
        linarith
      · rintro ⟨y, hy, he⟩
        have hy' := mem_ball_zero_iff.1 hy
        have h1 := Ψ.symm.injOn (hst (mem_closedBall_zero_iff.2 (by linarith)))
          (hst (mem_closedBall_zero_iff.2 (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            linarith))) he
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hy'
        linarith
  obtain ⟨hc₀, hconn, hacc, hA₁, hne⟩ := hgeo hr hrt han
  obtain ⟨hc₀', hconn', hacc', hA₁', hne'⟩ := hgeo hr' hrt' han'
  refine hf.disjoint_lifts hnc (fun c hc => (hd c hc).1) (hcpt hrt) (hcpt hrt') hl.1 hl.2.1 hl.2.2
    hl'.1 hl'.2.1 hl'.2.2 (fun p hp => (hopen p (hinterior p hp)).1)
    (fun p hp => (hopen p (hinterior p hp)).2) hc₀ hc₀' ?_ ?_ hconn hconn' hacc hacc' hA₁ hA₁'
    ?_ hne hne'
  · rintro _ ⟨z, hz, rfl⟩ hne
    exact hfn z hz fun h => hne (congrArg Φ.symm h)
  · rintro _ ⟨z, hz, rfl⟩ hne
    exact hfn' z hz fun h => hne (congrArg Φ'.symm h)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    constructor
    · by_contra hnot
      exact hn₁ _ ⟨z, ⟨hz, not_lt.1 fun h =>
        hnot (mem_image_of_mem _ (mem_ball_zero_iff.2 h))⟩, rfl⟩
        _ (mem_image_of_mem _ hz') he
    · by_contra hnot
      exact hn₂ _ ⟨z', ⟨hz', not_lt.1 fun h => hnot (mem_image_of_mem _ (mem_ball_zero_iff.2 h))⟩,
        rfl⟩ _ (mem_image_of_mem _ hz) he.symm

end BorderedFloer.Isotopy
