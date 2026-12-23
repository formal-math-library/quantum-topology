/-
The moving maps of twisted curves near a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.DomainCount
import Canon.Lemmas.BorderedFloer.Strips.Source.BranchDisc
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Approximation

/-!
# Moving maps near a twisted curve

Inside, the moving map of a twisted curve follows the path of structures, so what the theory of
curves says about branch points holds for it.  The moving maps of curves near a twisted curve are
near its moving map: over a point near a simple one there is exactly one point with a nearby value,
and limits of values are values.

## Main definitions

* `BorderedFloer.Isotopy.TwistedSequence.movings`: the moving maps of a sequence of curves.

## Main results

* `BorderedFloer.Isotopy.eq_of_moving_eq`: the moving map and the projection separate points.
* `BorderedFloer.Isotopy.eventually_moving_eq_or_isSimple`: the moving map near an inner point.
* `BorderedFloer.Isotopy.IsApproximationOn.exists_nhds_existsUnique_moving`: the single points.
* `BorderedFloer.Isotopy.IsApproximationOn.exists_of_tendsto_moving`: limits of values.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover StripCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

section

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- Points with one image under the moving map have one image under the surface projection if
their images in the disc agree. -/
theorem eq_of_moving_eq_of_isStripMap [BorderedRiemannSurface X] [CompactSpace X]
    (hm : IsStripMap v Pm Pp) {q q' : X}
    (hu : H.moving Pm Pp u v q = H.moving Pm Pp u v q')
    (hf : completion v Pm Pp q = completion v Pm Pp q') : u q = u q' := by
  have hP : q ∈ Pm ∪ Pp ↔ q' ∈ Pm ∪ Pp := by
    rw [mem_union, mem_union, ← hm.completion_eq_one_iff, ← hm.completion_eq_one_iff (q := q'),
      ← hm.completion_eq_neg_one_iff, ← hm.completion_eq_neg_one_iff (q := q'), hf]
  by_cases hq : q ∈ Pm ∪ Pp
  · rwa [TwistedDiagram.moving_of_mem hq, TwistedDiagram.moving_of_mem (hP.1 hq)] at hu
  have hq' : q' ∉ Pm ∪ Pp := fun h => hq (hP.2 h)
  rw [IsStripMap.completion_of_notMem hq, IsStripMap.completion_of_notMem hq'] at hf
  have hv := toDisc_inj (hm.strip q hq) (hm.strip q' hq') hf
  rw [TwistedDiagram.moving_of_notMem hq, TwistedDiagram.moving_of_notMem hq', hv] at hu
  rw [← H.twist.inv_toFun (v q') (u q), hu, H.twist.inv_toFun]

/-- An embedded curve is determined at a point by the moving map and the projection. -/
theorem eq_of_moving_eq (h : H.IsCurve J x y ρs Pm Pp E u v) {q q' : X}
    (hu : H.moving Pm Pp u v q = H.moving Pm Pp u v q')
    (hf : completion v Pm Pp q = completion v Pm Pp q') (hE : q ∉ E) : q = q' := by
  have := h.source.1
  have := h.source.2
  exact eq_of_completion_eq h
    (eq_of_moving_eq_of_isStripMap (isSimpleCurve_of_isCurve h).isStripMap hu hf) hf hE

/-- Exactly the punctures at east infinity go to the puncture. -/
theorem IsCurveData.moving_eq_puncture_iff (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X} :
    H.moving Pm Pp u v q = H.puncture ↔ q ∈ E := by
  rw [← h.eq_puncture_iff q]
  by_cases hq : q ∈ Pm ∪ Pp
  · rw [TwistedDiagram.moving_of_mem hq]
  have hp : ∀ z, H.twist z H.puncture = H.puncture := fun z => H.twist.toFun_of_notMem z _ fun hp =>
    disjoint_left.1 H.twist.disjoint_support hp H.endChart_spec.1
  rw [TwistedDiagram.moving_of_notMem hq]
  refine ⟨fun he => ?_, fun he => by rw [he, hp]⟩
  rw [← H.twist.inv_toFun (v q) (u q), he, ← hp (v q), H.twist.inv_toFun, hp]

/-- Inside a chart the moving map is the twist applied to the surface projection. -/
theorem IsCurveData.eqOn_moving (h : IsCurveData H J x y ρs Pm Pp E u v)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) :
    EqOn (H.moving Pm Pp u v ∘ param e) (fun z => H.twist (v (param e z)) (u (param e z)))
      {z | 0 < z.im ∧ ofComplex z ∈ e.target} := fun z hz => by
  have := h.source.2
  refine TwistedDiagram.moving_of_notMem fun hP => hz.1.ne' ?_
  have hz' : z ∈ half e := ⟨hz.1.le, hz.2⟩
  rw [← coord_param e hz']
  exact (coord_im_eq_zero_iff he (param_mem_source e hz')).2 (h.isStripMap.subset_boundary hP)

/-- An embedded curve is immersed by the moving map and the projection. -/
theorem immersed_moving (h : H.IsCurve J x y ρs Pm Pp E u v)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im ∧ ofComplex z ∈ e.target) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.moving Pm Pp u v ∘ param e) z (1 : ℂ) : ℂ) ≠ 0 ∨
      deriv (v ∘ param e) z ≠ 0 := by
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
  have h1 := (h.holomorphic e he).2.2 z hz
  rw [((isSimpleCurve_of_isCurve h).eqOn_moving he).eventuallyEq_of_mem (ho.mem_nhds hz)
    |>.mfderiv_eq]
  exact h1.2

/-- Near an inner point the moving map of a curve is constant, or it takes the value only there, is
open there and is simple at the other points. -/
theorem eventually_moving_eq_or_isSimple {V : Set H.Surface}
    (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {q : X}
    (hq : q ∈ (𝓡∂ 2).interior X) :
    (∀ᶠ r in 𝓝 q, H.moving Pm Pp u v r = H.moving Pm Pp u v q) ∨
      (∀ᶠ r in 𝓝[≠] q, H.moving Pm Pp u v r ≠ H.moving Pm Pp u v q ∧
        DomainCount.IsSimple (H.moving Pm Pp u v) r) ∧
        ∀ N ∈ 𝓝 q, H.moving Pm Pp u v '' N ∈ 𝓝 (H.moving Pm Pp u v q) := by
  have := h.source.2
  rcases (h.isInsideCurve hJ).local_cases fun hb =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hq, hb⟩ with h1 | ⟨h1, h2, h3⟩
  exacts [.inl h1, .inr ⟨h1.and h3, h2⟩]

end

/-- The moving maps of a sequence of pairs, each for its twist. -/
abbrev TwistedSequence.movings {k : ℕ} {Z : PointedMatchedCircle k} (H : TwistedSequence Z)
    {Xn : ℕ → Type} (Pmn Ppn : ∀ n, Set (Xn n)) (un : ∀ n, Xn n → H.Surface) (vn : ∀ n, Xn n → ℂ)
    (n : ℕ) : Xn n → H.Surface :=
  (H.late n).moving (Pmn n) (Ppn n) (un n) (vn n)

/-- Late moving maps are, over a bounded part of the strip, the twist of the limit applied to the
surface projection. -/
theorem TwistedSequence.eventually_moving_eq {k : ℕ} {Z : PointedMatchedCircle k}
    (H : TwistedSequence Z) {Xn : ℕ → Type} (Pmn Ppn : ∀ n, Set (Xn n))
    (un : ∀ n, Xn n → H.Surface) (vn : ∀ n, Xn n → ℂ) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ q ∉ Pmn n ∪ Ppn n, |(vn n q).im| ≤ R →
      H.movings Pmn Ppn un vn n q = H.twist (vn n q) (un n q) := by
  filter_upwards [H.eventually_eq R] with n hn q hq hR
  exact (TwistedDiagram.moving_of_notMem hq).trans (hn _ hR _)

/-- Where late moving maps and the projections converge, so do the surface projections. -/
theorem TwistedSequence.tendsto_of_movings {k : ℕ} {Z : PointedMatchedCircle k}
    {H : TwistedSequence Z} {Xn : ℕ → Type} {Pmn Ppn : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {α : Type*} {l : Filter α} {n : α → ℕ}
    (hn : Tendsto n l atTop) {q : ∀ a, Xn (n a)} (hq : ∀ᶠ a in l, q a ∉ Pmn (n a) ∪ Ppn (n a))
    {ζ : ℂ} (hv : Tendsto (fun a => vn (n a) (q a)) l (𝓝 ζ)) {b : H.Surface}
    (hu : Tendsto (fun a => H.movings Pmn Ppn un vn (n a) (q a)) l (𝓝 b)) :
    Tendsto (fun a => un (n a) (q a)) l (𝓝 (H.twist.inv ζ b)) := by
  have hbd : ∀ᶠ a in l, |(vn (n a) (q a)).im| ≤ |ζ.im| + 1 :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.tendsto.comp hv).eventually_le_const
      (lt_add_one _)
  refine ((H.twist.contMDiff_inv.continuous.tendsto (ζ, b)).comp (hv.prodMk_nhds hu)).congr' ?_
  filter_upwards [hn.eventually (H.eventually_moving_eq Pmn Ppn un vn (|ζ.im| + 1)), hbd, hq]
    with a ha hR hqa
  rw [Function.comp_apply, ha _ hqa hR, H.twist.inv_toFun]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

namespace IsApproximationOn

variable (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
include hA

/-- **The single points of the moving maps.** -/
theorem exists_nhds_existsUnique_moving {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : DeformationData v ι κ) {r₀ : X} (hP : r₀ ∉ Pm ∪ Pp)
    (hO : completion v Pm Pp r₀ ∈ O) (hr : IsSimplePoint (completion v Pm Pp) r₀)
    (hsep : ∀ q, completion v Pm Pp q = completion v Pm Pp r₀ →
      H.moving Pm Pp u v q = H.moving Pm Pp u v r₀ → q = r₀)
    {N : Set H.Surface} (hN : N ∈ 𝓝 (H.moving Pm Pp u v r₀)) :
    ∃ N' ⊆ N, IsOpen N' ∧ H.moving Pm Pp u v r₀ ∈ N' ∧ ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀,
      ∃! q, completion (vn a.1) (Pmn a.1) (Ppn a.1) q = completion v Pm Pp a.2 ∧
        H.movings Pmn Ppn un vn a.1 q ∈ N' := by
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hm := hA.isStripMap
  have hmov : H.moving Pm Pp u v r₀ = H.twist (v r₀) (u r₀) := TwistedDiagram.moving_of_notMem hP
  have hsep' : ∀ q, completion v Pm Pp q = completion v Pm Pp r₀ → u q = u r₀ → q = r₀ := by
    intro q hf hu
    obtain ⟨hq, hv⟩ := (Set.ext_iff.1 (hm.completion_fibre (hm.strip r₀ hP)) q).1
      (hf.trans (IsStripMap.completion_of_notMem hP))
    refine hsep q hf ?_
    rw [hmov, TwistedDiagram.moving_of_notMem hq, hu, show v q = v r₀ from hv]
  have hT : Continuous fun a : ℂ × H.Surface => H.twist a.1 a.2 :=
    H.twist.contMDiff_toFun.continuous
  have hT' : Continuous fun a : ℂ × H.Surface => H.twist.inv a.1 a.2 :=
    H.twist.contMDiff_inv.continuous
  have hsingle := fun (M : Set H.Surface) (hM : M ∈ 𝓝 (u r₀)) =>
    hA.exists_nhds_existsUnique D (b := fun _ => 0) tendsto_const_nhds hO hr hsep' hM
  simp only [DeformationData.deform_zero] at hsingle
  obtain ⟨M₁, -, hM₁, hu₁, hev₁⟩ := hsingle univ univ_mem
  -- a neighbourhood of the value whose preimages lie in `M₁`
  obtain ⟨A₂, N', hA₂, hN'o, hz₂, hN'₀, hsub₂⟩ := isOpen_prod_iff.1 (hM₁.preimage hT') (v r₀)
    (H.moving Pm Pp u v r₀) (by rw [mem_preimage, hmov, H.twist.inv_toFun]; exact hu₁)
  obtain ⟨N'', hN'', hN''o, hN''₀⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hN'o.mem_nhds hN'₀))
  obtain ⟨A₃, M₃, hA₃, hM₃, hz₃, hu₃, hsub₃⟩ := isOpen_prod_iff.1 (hN''o.preimage hT) (v r₀) (u r₀)
    (by rw [mem_preimage, ← hmov]; exact hN''₀)
  obtain ⟨M₂, hM₂₃, -, -, hev₂⟩ := hsingle M₃ (hM₃.mem_nhds hu₃)
  refine ⟨N'', fun b hb => (hN'' hb).1, hN''o, hN''₀, ?_⟩
  have hvc : ContinuousAt v r₀ := hm.continuousOn.continuousAt
    (hm.finite.isClosed.isOpen_compl.mem_nhds hP)
  have hbd : ∀ᶠ r in 𝓝 r₀, |(v r).im| ≤ |(v r₀).im| + 1 :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.comp hvc).eventually_le_const
      (lt_add_one _)
  filter_upwards [hev₁, hev₂,
    tendsto_fst.eventually (H.eventually_moving_eq Pmn Ppn un vn (|(v r₀).im| + 1)),
    tendsto_snd.eventually hbd, tendsto_snd.eventually (hvc.eventually_mem (hA₂.mem_nhds hz₂)),
    tendsto_snd.eventually (hvc.eventually_mem (hA₃.mem_nhds hz₃)),
    tendsto_snd.eventually (hm.finite.isClosed.isOpen_compl.mem_nhds hP)]
    with a h₁ ⟨q, ⟨hqf, hqu⟩, _⟩ hmov' hR ha₂ ha₃ haP
  have hfib : ∀ p, completion (vn a.1) (Pmn a.1) (Ppn a.1) p = completion v Pm Pp a.2 →
      p ∉ Pmn a.1 ∪ Ppn a.1 ∧ vn a.1 p = v a.2 := fun p hp =>
    (Set.ext_iff.1 ((hA.curves a.1).isStripMap.completion_fibre (hm.strip a.2 haP)) p).1
      (hp.trans (IsStripMap.completion_of_notMem haP))
  have hval : ∀ p, completion (vn a.1) (Pmn a.1) (Ppn a.1) p = completion v Pm Pp a.2 →
      H.movings Pmn Ppn un vn a.1 p = H.twist (v a.2) (un a.1 p) :=
    fun p hp => by
      obtain ⟨hpP, hpv⟩ := hfib p hp
      rw [hmov' p hpP (by rwa [hpv]), hpv]
  have hin : ∀ p, completion (vn a.1) (Pmn a.1) (Ppn a.1) p = completion v Pm Pp a.2 →
      H.movings Pmn Ppn un vn a.1 p ∈ N'' → un a.1 p ∈ M₁ :=
    fun p hp hpN => by
      have h := hsub₂ (mk_mem_prod ha₂ (hN'' hpN).2)
      rw [hval p hp] at h
      simpa [H.twist.inv_toFun] using h
  have hqN : H.movings Pmn Ppn un vn a.1 q ∈ N'' := by
    rw [hval q hqf]
    exact hsub₃ (mk_mem_prod ha₃ (hM₂₃ hqu))
  exact ⟨q, ⟨hqf, hqN⟩, fun p ⟨hpf, hpN⟩ =>
    h₁.unique ⟨hpf, hin p hpf hpN⟩ ⟨hqf, hin q hqf hqN⟩⟩

/-- **Limits of values of the moving maps are values.** -/
theorem exists_of_tendsto_moving {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {q : ∀ j, Xn (φ j)}
    (hq : ∀ j, q j ∉ Pmn (φ j) ∪ Ppn (φ j)) {ζ : ℂ} (hζ : ζ.re ∈ Icc (0 : ℝ) 1)
    (hO : toDisc ζ ∈ O) (hv : Tendsto (fun j => vn (φ j) (q j)) atTop (𝓝 ζ)) {a : H.Surface}
    (hu : Tendsto (fun j => H.movings Pmn Ppn un vn (φ j) (q j)) atTop (𝓝 a)) :
    ∃ p, p ∉ Pm ∪ Pp ∧ v p = ζ ∧ H.moving Pm Pp u v p = a := by
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.2
  have hdisc : ContinuousAt toDisc ζ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (exp_add_I_ne_zero hζ)
  have hnorm : ∀ j, ‖toDisc (vn (φ j) (q j))‖ ≤ 1 := fun j =>
    norm_toDisc_le ((hA.curves _).isStripMap.strip _ (hq j))
  have hlu : Tendsto (fun j => un (φ j) (q j)) atTop (𝓝 (H.twist.inv ζ a)) :=
    TwistedSequence.tendsto_of_movings hφ (.of_forall hq) hv hu
  obtain ⟨wn, hwn, hwlim⟩ := hA.converges
  have hmem := SymmetricProductSpace.mem_points_of_tendsto
    ((hwlim _ hO).comp (hφ.prodMk (tendsto_nhdsWithin_iff.2 ⟨hdisc.tendsto.comp hv,
      Eventually.of_forall fun j => mem_closedBall_zero_iff.2 (hnorm j)⟩))) hlu
    (Eventually.of_forall fun j => ((hA.curves _).mem_fibreValues_iff (hwn _) (hnorm j) _).2
      ⟨q j, IsStripMap.completion_of_notMem (hq j), rfl⟩)
  obtain ⟨p, hp, hpu⟩ := (hA.curve.mem_fibreValues_iff hA.tautological (norm_toDisc_le hζ) _).1 hmem
  obtain ⟨hpP, hpv⟩ := (Set.ext_iff.1 (hA.isStripMap.completion_fibre hζ) p).1 hp
  refine ⟨p, hpP, hpv, ?_⟩
  rw [TwistedDiagram.moving_of_notMem hpP, hpu, show v p = ζ from hpv, H.twist.toFun_inv]

end IsApproximationOn

end BorderedFloer.Isotopy
