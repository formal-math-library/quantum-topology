/-
The perturbation of the neck of genus two as an official perturbation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.LoopMean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.RootMap
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm

/-!
# The perturbation of the neck as an official perturbation

Let the flat bundle of two functions without zeros be the quotient of a trivial bundle over a
manifold with a neck of genus two.  If on the upper sheet of the neck the first function depends on
the time alone, and the second one is constant, then the lift of the bundle has no holonomy round
the loops of the neck.  So official cylinder functions give the perturbation of the neck.

## Main results

* `FurtherProofs.InstantonKnot.TorusMap.IsPhase.isSpinHolonomy_cornerLift`: the holonomy.
* `FurtherProofs.InstantonKnot.TwistedCover.exists_perturbation_eq`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Manifold Filter MeasureTheory InstantonWeb GaugeAnalysis.TwistedTorus

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace TorusMap.IsPhase

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {Θ : TorusMap A}
  {a : PropertyP.RootData (Fin 2) M} (h : Θ.IsPhase a)
include h

/-- The frames of the lift do not change along curves on which both functions are constant. -/
theorem eventually_frame_eq {o : A.Index × Set (Coord n)} {γ : ℝ → Coord n} {s : Set ℝ} {t : ℝ}
    (hγ : ContinuousWithinAt γ s t) (ht : γ t ∈ A.domain o.1)
    (ha : ∀ k, ∀ r ∈ s, a.toFun k (A.chart o.1 (γ r)) = a.toFun k (A.chart o.1 (γ t))) :
    ∀ᶠ r in 𝓝[s] t, Θ.frame o (γ r) = Θ.frame o (γ t) := by
  filter_upwards [hγ.eventually (h.eventuallyEq ht 0), hγ.eventually (h.eventuallyEq ht 1),
    self_mem_nhdsWithin] with r h0 h1 hr
  rw [ha _ r hr, div_self (a.ne_zero _ _), Complex.log_one, Complex.zero_im, zero_div, add_zero]
    at h0 h1
  have h0' : Θ.toFun o.1 (γ r) 0 = Θ.toFun o.1 (γ t) 0 := h0
  have h1' : Θ.toFun o.1 (γ r) 1 = Θ.toFun o.1 (γ t) 1 := h1
  rw [frame, frame, frameJI, frameJI, h0', h1']

/-- **The lift has no holonomy** round loops on which both functions are constant. -/
theorem isSpinHolonomy_cornerLift {w : Set M} (hw : ∀ i, ∀ x ∈ A.domain i,
    A.chart i x ∈ w ↔ Θ.toFun i x ∉ offInteger 0 ∧ Θ.toFun i x ∉ offInteger 1) {c : ℝ → M}
    (hc : ∀ k t, a.toFun k (c t) = a.toFun k (c 0)) (o : A.Index × Set (Coord n)) (x : Coord n) :
    IsSpinHolonomy (Θ.cornerLift hw) (0 : FrameOneForm A) c o x 1 := by
  have h1 := mul_inv_cancel₀ (Θ.frame_ne_zero o x)
  refine ⟨fun _ p y => Θ.frame p y * (Θ.frame o x)⁻¹, h1, h1,
    fun t _ p _ p' _ y _ z _ _ _ => ?_, fun r r' p γ hp _ _ hγ hγp => ?_⟩
  · show _ = Θ.frame p' z * (Θ.frame p y)⁻¹ * _
    rw [mul_assoc, inv_mul_cancel_left₀ (Θ.frame_ne_zero _ _)]
  · have h2 : ∀ t ∈ Icc r r', ∀ᶠ s in 𝓝[Icc r r'] t,
        Θ.frame p (γ s) * (Θ.frame o x)⁻¹ = Θ.frame p (γ t) * (Θ.frame o x)⁻¹ := fun t ht => by
      obtain ⟨⟨i, m⟩, rfl⟩ := hp
      filter_upwards [h.eventually_frame_eq (hγ.continuousOn t ht) (hγp t ht).1.1
        fun k s hs => by rw [(hγp s hs).2, (hγp t ht).2, hc, hc k t]] with s hs
      rw [hs]
    refine ⟨fun t ht => continuousWithinAt_const.congr_of_eventuallyEq (h2 t ht) rfl,
      fun t ht => ?_⟩
    have h3 := h2 t (Ioo_subset_Icc_self ht)
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)] at h3
    refine ((hasDerivAt_const t _).congr_of_eventuallyEq h3).congr_deriv ?_
    simp [← FarTopology.Excision.ParallelFrame.spinCLM_apply]

end TorusMap.IsPhase

namespace TwistedCover

open Official PropertyP

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {Θ : TorusMap A}
  {a : RootData (Fin 2) M} {w : Set M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [Finite G] {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : G → ℍ[ℝ]}
  {C : TwistedCover (quaternionBundle (I := 𝓡 3) g ho hA Θ.isConnection_zero) he q}
  {d d' : Fin 3 → G} {up low : ℝ × ℂ → N} (hN : IsFramedNeck (𝓡 3) e q d d' up low)
  {κ : Fin 2 → ℝ → ℝ → ℝ} {hκ : IsLoopProfile κ}

omit [T2Space M] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The two functions are constant along the loops of the neck. -/
theorem toFun_flow (h0 : ∀ x ∈ sheet, a.toFun 0 (C.toFun (up x)) = Circle.exp (2 * π * x.1))
    (h1 : ∀ x : ℝ × ℂ, x.2 ∈ widePlane → a.toFun 1 (C.toFun (up x)) = -1) {k : Fin 2} {x : N}
    (hx : x ∈ (hN.layer he hκ k).region) (i : Fin 2) (s : ℝ) :
    a.toFun i (C.toFun ((hN.layer he hκ k).flow s x)) = a.toFun i (C.toFun x) := by
  obtain ⟨g, z, hz, rfl⟩ := hx
  have hzs := loopPart_subset (add_mem_loopPart hz s)
  have hz' := loopPart_subset hz
  rw [(hN.layer he hκ k).flow_smul g s ⟨1, z, hz, one_smul G _⟩, C.toFun_smul, C.toFun_smul,
    hN.flow_up hz]
  fin_cases i
  · have h2 : (z + s • sheetBasis (loopDirection k)).1 = z.1 := by
      fin_cases k <;> simp [loopDirection, sheetBasis]
    refine (h0 _ (widePlane_subset hzs)).trans (Eq.trans ?_ (h0 _ (widePlane_subset hz')).symm)
    rw [h2]
  · exact (h1 _ hzs).trans (h1 _ hz').symm

/-- **The perturbation of the neck is an official perturbation.** -/
theorem exists_perturbation_eq (h : Θ.IsPhase a) (hw : ∀ i, ∀ x ∈ A.domain i,
      A.chart i x ∈ w ↔ Θ.toFun i x ∉ offInteger 0 ∧ Θ.toFun i x ∉ offInteger 1)
    (h0 : ∀ x ∈ sheet, a.toFun 0 (C.toFun (up x)) = Circle.exp (2 * π * x.1))
    (h1 : ∀ x : ℝ × ℂ, x.2 ∈ widePlane → a.toFun 1 (C.toFun (up x)) = -1) :
    ∃ (P : Perturbation A univ w) (c : ℝ), ∀ b,
      (quaternionBundle (I := 𝓡 3) g ho hA Θ.isConnection_zero).IsConnection b →
        P.eval (Θ.cornerLift hw) (0 + ofForm g ho hA Θ.bundle b) =
          c + (hN.term he hκ).function (C.pullForm b) := by
  have hr : ∀ k, ∀ x ∈ (hN.layer he hκ k).region, C.toFun x ∉ w := fun k x hx hxw => by
    obtain ⟨i, y, hy, hyx⟩ := A.exists_chart (C.toFun x)
    rw [← hyx, hw i y hy] at hxw
    obtain ⟨g, z, hz, rfl⟩ := hx
    have h2 := (h.eq_norm_iff hy 1).2 hxw.2
    rw [hyx, C.toFun_smul, h1 z (loopPart_subset hz)] at h2
    norm_num at h2
  have hS (k : Fin 2) := mem_perturbationFunctions (hr k) (L := Θ.cornerLift hw) (fun x hx => by
    obtain ⟨o, ho, y, hy, hyx⟩ := (Θ.cornerLift hw).exists_piece (C.toFun x)
      ⟨mem_univ _, by simpa using hr k x hx⟩
    refine ⟨o, ho, y, hy, hyx, h.isSpinHolonomy_cornerLift hw (fun i t => ?_) o y⟩
    rw [toFun_flow hN h0 h1 hx, toFun_flow hN h0 h1 hx]) one_ne_zero
  obtain ⟨P, hP⟩ := Submodule.add_mem _ (hS 0) (hS 1)
  refine ⟨P, (∫ y, (hN.layer he hκ 0).weight y ∂frameVolume e) +
    ∫ y, (hN.layer he hκ 1).weight y ∂frameVolume e, fun b hb => (hP ⟨b, hb⟩).trans ?_⟩
  have hb' := C.isConnection_pullForm_iff.2 hb
  rw [IsFramedNeck.term, SliceTerm.add_function _ _ hb', Pi.add_apply,
    LoopLayer.integral_weight_mul_re_holonomy hN.isTwist hb',
    LoopLayer.integral_weight_mul_re_holonomy hN.isTwist hb']
  show 1 * _ + _ + (1 * _ + _) = _
  ring

end TwistedCover

end FurtherProofs.InstantonKnot
