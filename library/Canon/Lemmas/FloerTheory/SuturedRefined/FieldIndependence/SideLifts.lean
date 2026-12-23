/-
Compatible spinor lifts over the lower side of two aligned diagrams.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.CarriedFactor
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.FactorChange
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Homologous
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport

/-!
# The lifts over the lower side

Two aligned diagrams have closed sets, off the trajectories through the lower circles, such that
two compatible fields that are the fields of the diagrams there and do not cancel on the surface
have spinors over the lower side, the second the projection of the first on the boundary and on
the surface.  The spinors agree so on the common part of the zones; the factor left on the surface
has a logarithm off the circles, hence is the trace of a factor over the lower side that is `1` on
the boundary.

## Main results

* `FarFloer.Sutured.exists_sideLifts`: the lifts.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Topology PoleDegree EulerVect
open FloerAnalysis.SpinClass (snap isSpinor_snap continuousOn_snap spinorFactor_ne_zero)

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

namespace SideData

variable (P : SideData D D')

include P in
/-- Every component of the surface off the lower circles leaves the compact part. -/
theorem exists_notMem_core (x : ↥(Manifold3.circleSet D.lower)ᶜ) :
    ∃ y ∈ connectedComponent x, (y : D.Surface) ∉ P.core := by
  by_contra! hall
  have hsub : connectedComponentIn (Manifold3.circleSet D.lower)ᶜ x ⊆ P.core := by
    rw [connectedComponentIn_eq_image x.2]
    rintro _ ⟨y, hy, rfl⟩
    exact hall y hy
  obtain ⟨q, hq, hqb⟩ := D.lower_reaches x x.2
  obtain ⟨z, -, rfl⟩ := closure_minimal (image_mono hsub)
    ((P.isCompact_core.image D.isEmbedding.continuous).isClosed) hq
  rw [← ModelWithCorners.compl_interior] at hqb
  exact hqb (inclusion_mem D z).1

/-- Every point of the surface outside the interior of the compact part is in the common part. -/
theorem inclusion_mem_farZone {z : D.Surface} (hz : z ∉ interior P.core) :
    D.inclusion z ∈ P.farZone := by
  refine ⟨(inclusion_mem D z).2.le, Or.inr (Or.inr ⟨0, ?_, ?_⟩)⟩ <;> rw [P.side.flow.map_zero]
  · exact (inclusion_mem D z).2
  · exact fun h => hz (P.preimage_nearCore.subset h)

/-- Outside the compact part the points are off the middle parts of the bands. -/
theorem band_ne_of_notMem_core {z : D.Surface} (hz : z ∉ P.core) (k : Fin D.size) (w : Circle)
    (s : ℝ) (hs : |s| < 1) : z ≠ P.band k (w, s) := fun h => hz <| h ▸ P.band_subset k
  ⟨(w, s), ⟨mem_univ _, by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩, rfl⟩

variable {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
  (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
  (hpos : ∀ q, D.height q ≤ 0 → IsPositiveFrame o q (e q))
  {u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
  (hu' : Continuous fun q => (⟨q, u' q⟩ : TangentBundle (𝓡∂ 3) M))
  (huz : ∀ q ∈ P.zone, u q = D.field q) (hu'z : ∀ q ∈ P.zone', u' q = D'.field q)
  (hseg : ∀ z, ∀ τ ∈ Icc (0 : ℝ) 1,
    (1 - τ) • u (D.inclusion z) + τ • u' (D.inclusion z) ≠ 0)
  {s t : M → ℂ × ℂ} (hs : ContinuousOn s {q | D.height q ≤ 0})
  (ht : ContinuousOn t {q | D.height q ≤ 0})
  (hsp : ∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u q)) (s q) ∧ s q ≠ 0)
  (htp : ∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u' q)) (t q) ∧ t q ≠ 0)
  (hsnap : ∀ q ∈ P.farZone, t q = snap (frameCoordinates (e q) (u' q)) (s q))

include he hpos hu hu' huz hu'z hseg hs ht hsp htp hsnap in
/-- The factor on the surface is continuous without zeros, `1` outside the compact part, and has
a logarithm off the circles. -/
theorem exists_log_factor : ∃ (f l : D.Surface → ℂ), Continuous f ∧ (∀ z, f z ≠ 0) ∧
    (∀ z ∉ interior P.core, f z = 1) ∧
    ContinuousOn l (Manifold3.circleSet D.lower)ᶜ ∧
    (∀ z ∉ Manifold3.circleSet D.lower, Complex.exp (l z) = f z) ∧
    (∀ z ∉ P.core, l z = 0) ∧
    ∀ z, snap (frameCoordinates (e (D.inclusion z)) (u' (D.inclusion z))) (s (D.inclusion z)) =
      (f z * (t (D.inclusion z)).1, f z * (t (D.inclusion z)).2) := by
  classical
  set n' : M → ℝ × ℂ := fun q => frameCoordinates (e q) (u' q) with hn'
  have hlow : ∀ z, D.height (D.inclusion z) ≤ 0 := fun z => (inclusion_mem D z).2.le
  have hn'0 : ∀ z, n' (D.inclusion z) ≠ 0 := fun z =>
    D.lowerCoordinates_ne_zero hpos (hlow z) (by simpa using hseg z 1 (by simp))
  have hS : ∀ z, snap (n' (D.inclusion z)) (s (D.inclusion z)) ≠ 0 := fun z =>
    snap_ne_zero_of_segment (n := frameCoordinates (e (D.inclusion z)) (u (D.inclusion z)))
      (fun τ hτ => by
        simp only [n', ← map_smul, ← map_add]
        exact D.lowerCoordinates_ne_zero hpos (hlow z) (hseg z τ hτ))
      (hsp _ (hlow z)).1 (hsp _ (hlow z)).2
  set f : D.Surface → ℂ := fun z =>
    spinorFactor (t (D.inclusion z)) (snap (n' (D.inclusion z)) (s (D.inclusion z))) with hfdef
  have hι := D.isEmbedding.continuous
  have hf : Continuous f := continuousOn_univ.1 <| continuousOn_spinorFactor
    (ht.comp_continuous hι hlow).continuousOn
    (continuousOn_snap ((D.continuousOn_lowerCoordinates he hpos hu').comp_continuous hι
      hlow).continuousOn (hs.comp_continuous hι hlow).continuousOn fun z _ => hn'0 z)
    fun z _ => (htp _ (hlow z)).2
  have hf0 : ∀ z, f z ≠ 0 := fun z => spinorFactor_ne_zero (hn'0 z) (htp _ (hlow z)).1
    (htp _ (hlow z)).2 (isSpinor_snap _ _) (hS z)
  have hf1 : ∀ z ∉ interior P.core, f z = 1 := fun z hz => by
    simp only [f, n', ← hsnap _ (P.inclusion_mem_farZone hz)]
    simpa using spinorFactor_mul (htp _ (hlow z)).2 1
  -- the paths avoid the middle parts of the bands after a push
  set X : Set D.Surface := (Manifold3.circleSet D.lower)ᶜ with hX
  have hXo : IsOpen X := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed).isOpen_compl
  have : LocallyPathConnectedSpace D.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ D.Surface
  have : LocallyPathConnectedSpace X := hXo.locallyPathConnectedSpace
  obtain ⟨r, hr, hr0, hfix, hpush⟩ :=
    exists_push_off_bands P.band_isOpenEmbedding P.band_disjoint
  have hXiff : ∀ x : D.Surface, x ∈ X ↔ ∀ k z, x ≠ P.band k (z, 0) := fun x => by
    simp only [X, Manifold3.circleSet, mem_compl_iff, mem_iUnion, mem_range, P.band_core,
      not_exists]
    exact forall₂_congr fun k z => ne_comm
  set g : X → ℂ := fun x => f x
  have hgc : Continuous g := hf.comp continuous_subtype_val
  obtain ⟨l, hl, hle, hl0⟩ := exists_log_of_pathLogChange_eq_zero (f := g)
    hgc (fun x => hf0 _) (U := {x : X | (x : D.Surface) ∉ P.core})
    (fun x hx => hf1 _ fun h => hx (interior_subset h))
    (fun x => let ⟨y, hy, hyc⟩ := P.exists_notMem_core x; ⟨y, hyc, hy⟩)
    (fun {x y} hx hy p => by
      have hin : ∀ a b, r a (p b : D.Surface) ∈ X := fun a b =>
        (hXiff _).2 (hr a _ ((hXiff _).1 (p b).2)).1
      have hendx : ∀ a, r a (x : D.Surface) = x := hfix _ (P.band_ne_of_notMem_core hx)
      have hendy : ∀ a, r a (y : D.Surface) = y := hfix _ (P.band_ne_of_notMem_core hy)
      have hcont : Continuous fun q : I × I => r q.1 (p q.2 : D.Surface) :=
        continuous_iff_continuousAt.2 fun q =>
          (hr q.1 _ ((hXiff _).1 (p q.2).2)).2.comp
            (f := fun q : I × I => (q.1, (p q.2 : D.Surface))) (by fun_prop)
      let p' : Path x y :=
        ⟨⟨fun b => ⟨r 1 (p b), hin 1 b⟩,
          (hcont.comp (f := fun b : I => ((1 : I), b)) (by fun_prop)).subtype_mk _⟩,
          Subtype.ext (by simp [hendx]), Subtype.ext (by simp [hendy])⟩
      have hhom : p.Homotopic p' := ⟨{
        toFun := fun q => ⟨r q.1 (p q.2), hin _ _⟩
        continuous_toFun := hcont.subtype_mk _
        map_zero_left := fun b => Subtype.ext (hr0 _)
        map_one_left := fun b => rfl
        prop' := fun a b hb => by
          rcases hb with rfl | rfl
          · exact Subtype.ext (by simp [hendx])
          · exact Subtype.ext (by simp [hendy]) }⟩
      rw [Complex.pathLogChange_eq_of_homotopic hgc (fun z => hf0 _) hhom]
      refine P.pathLogChange_factor_eq_zero he hpos hu hu' huz hu'z hs ht hsp htp hsnap hx hy
        (p'.map continuous_subtype_val) fun b hb => ?_
      obtain ⟨k, ⟨w, τ⟩, ⟨-, hτ⟩, he'⟩ := mem_iUnion.1 (P.preimage_nearCircles.subset hb)
      exact hpush _ ((hXiff _).1 (p b).2) k w τ (abs_lt.2 hτ) he'.symm)
  refine ⟨f, fun z => if h : z ∈ X then l ⟨z, h⟩ else 0, hf, hf0, hf1, ?_, fun z hz => ?_,
    fun z hz => ?_, fun z => eq_spinorFactor (hn'0 z) (htp _ (hlow z)).1 (htp _ (hlow z)).2
      (isSpinor_snap _ _)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hl.congr fun x => by simp [Set.domRestrict, x.2]
  · simp only [show z ∈ X from hz, ↓reduceDIte]
    exact hle _
  · by_cases h : z ∈ X
    · simp only [h, ↓reduceDIte]
      exact hl0 ⟨z, h⟩ hz
    · simp only [h, ↓reduceDIte]

end SideData

/-- **The lifts over the lower side.**  Two aligned diagrams have closed sets off the trajectories
through the lower circles such that two compatible fields, the fields of the diagrams there and not
cancelling on the surface, have spinors over the lower side, the second the projection of the
first on the boundary and on the surface. -/
theorem exists_sideLifts {c : ℝ} (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) (h : D.IsAligned D' c) :
    ∃ Z Z' : Set M, IsClosed Z ∧ IsClosed Z' ∧
      (∀ z ∈ Manifold3.circleSet D.lower, ∀ ρ : ℝ → M, IsMIntegralCurve ρ D.field →
        ρ 0 = D.inclusion z → Disjoint (closure (range ρ)) Z) ∧
      (∀ z ∈ Manifold3.circleSet D.lower, ∀ ρ : ℝ → M, IsMIntegralCurve ρ D'.field →
        ρ 0 = D.inclusion z → Disjoint (closure (range ρ)) Z') ∧
      ∀ u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q, γ.IsBoundaryCompatible u →
        γ.IsBoundaryCompatible u' → (∀ q ∈ Z, u q = D.field q) →
        (∀ q ∈ Z', u' q = D'.field q) →
        (∀ z, ∀ τ ∈ Icc (0 : ℝ) 1,
          (1 - τ) • u (D.inclusion z) + τ • u' (D.inclusion z) ≠ 0) →
        HasSnapLifts o {q | D.height q ≤ 0} ((𝓡∂ 3).boundary M ∪ range D.inclusion) u u' := by
  obtain ⟨P⟩ := exists_sideData h
  refine ⟨P.zone, P.zone', P.isClosed_zone, P.isClosed_zone',
    fun z hz ρ hρ hρ0 => P.disjoint_closure_trajectory hz hρ hρ0,
    fun z hz ρ hρ hρ0 => P.disjoint_closure_trajectory' hz hρ hρ0,
    fun u u' hu hu' huz hu'z hseg => ?_⟩
  obtain ⟨e, he, hpos, hbot⟩ := D.exists_lowerFrame hγ
  obtain ⟨s, t, hs, ht, hsp, htp, hsnap⟩ := D.exists_lifts_eq_snap he hpos hbot hu hu' P.side
    P.isClosed_farZone (fun q hq => hq.1) (fun q hq r hr => P.side.flow_mem_outside hq hr)
    (fun i hi => (P.side.notMem_range_outside P.c_lt hi (P.side.mem_interior i)).2
      (mem_range_self i))
    (fun q hq τ hτ => by
      rw [huz q (P.farZone_subset hq), hu'z q (P.farZone_subset' hq)]
      exact P.segment_ne_zero_farZone hq hτ)
  obtain ⟨f, l, hf, hf0, hf1, hl, hle, hl0, hfs⟩ :=
    P.exists_log_factor he hpos hu.1 hu'.1 huz hu'z hseg hs ht hsp htp hsnap
  obtain ⟨A, hA, hA0, hAf, hA1⟩ := P.exists_carried_factor hf hf0 hf1 hl hle hl0
  refine ⟨e, he, hpos, s, fun q => (A q * (t q).1, A q * (t q).2), hs,
    (hA.mul ht.fst).prodMk (hA.mul ht.snd), hsp,
    fun q hq => ⟨(htp q hq).1.mul _, fun h0 => (htp q hq).2 ?_⟩, ?_⟩
  · simp only [Prod.mk_eq_zero, mul_eq_zero, hA0 q hq, false_or] at h0
    exact Prod.ext h0.1 h0.2
  · rintro q ⟨hq, hqb | ⟨z, rfl⟩⟩
    · simp only [hA1 q hq (Or.inr hqb), one_mul, Prod.mk.eta]
      exact hsnap q ⟨hq, Or.inr (Or.inl hqb)⟩
    · simp only [hAf z]
      exact (hfs z).symm

end FarFloer.Sutured

end
