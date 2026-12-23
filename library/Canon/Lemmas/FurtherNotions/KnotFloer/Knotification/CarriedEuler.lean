/-
The Euler measure of a function carried to another surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairDomain
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.CarriedCircles
import Canon.Lemmas.Sutured.Decomposition.SheetEuler

/-!
# The Euler measure on another surface

Let a partial diffeomorphism carry the circles of a diagram to those of another one.  A function on
the regions that vanishes outside its source may be read on the other surface, and keeps its Euler
measure: the closures of the regions where it does not vanish lie in the source.

## Main results

* `FurtherNotions.KnotFloer.IsCarried.eulerMeasure_eq`: the Euler measures agree.
* `FurtherNotions.KnotFloer.IsCarried.isMaslovIndex_eq`: the indices of corresponding classes.
-/

open Set Metric Filter Function Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- The regions of a diagram are open and finitely many. -/
private theorem isOpen_and_finite_regions (D : PointedDiagram) :
    (∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), IsOpen R) ∧
      (regions (range ∘ D.lower) (range ∘ D.upper)).Finite := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have ho : IsOpen (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
    ((BP.PairData.isClosed_circleSet D).1.union (BP.PairData.isClosed_circleSet D).2).isOpen_compl
  obtain ⟨Z, hZ, -, -, hmeet⟩ := Diag.exists_finite_meetsEveryRegion D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses finite_empty (empty_disjoint _)
  refine ⟨?_, (hZ.image (connectedComponentIn (offCurves (range ∘ D.lower)
    (range ∘ D.upper)))).subset ?_⟩
  · rintro R ⟨q, -, rfl⟩
    exact ho.connectedComponentIn
  · rintro R ⟨q, hq, rfl⟩
    have e : (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ =
        offCurves (range ∘ D.lower) (range ∘ D.upper) := by
      rw [iUnion_union_distrib]
      rfl
    obtain ⟨z, hz, hzq⟩ := hmeet q (e.ge hq)
    exact ⟨z, hz, (connectedComponentIn_eq (e ▸ hzq)).symm⟩

variable {D E : PointedDiagram} {f : OpenPartialHomeomorph D.Surface E.Surface}

/-- The closure of a region where a function is not zero lies in the source, when the function
vanishes outside. -/
private theorem closure_subset_source (h : IsCarried f) {g : D.Surface → ℤ}
    (hg : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, g y = g x)
    (h0 : ∀ x ∉ f.source, g x = 0) {R : Set D.Surface} {n : ℤ} (hn : n ≠ 0)
    (hR : ∀ x ∈ R, g x = n) : closure R ⊆ f.source := fun x hx => by
  by_contra hxs
  have hxc : x ∉ circleSet D.lower ∪ circleSet D.upper := fun hc => hxs <|
    hc.elim (fun hc => h.lower.subset_source hc) fun hc => h.upper.subset_source hc
  obtain ⟨y, hy, hyR⟩ := mem_closure_iff_nhds.1 hx _ (hg x hxc)
  exact hn ((hR y hyR).symm.trans (hy.trans (h0 x hxs)))

/-- The value of a function on a region. -/
private theorem apply_eq_regionValue {g : D.Surface → ℤ}
    (hg : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, g y = g x)
    {R : Set D.Surface} (hR : R ∈ regions (range ∘ D.lower) (range ∘ D.upper)) {x : D.Surface}
    (hx : x ∈ R) : g x = regionValue g R := by
  have hne : R.Nonempty := ⟨x, hx⟩
  obtain ⟨q, hq, rfl⟩ := hR
  rw [regionValue, dif_pos hne, BP.eq_on_regions hg q hq x hx,
    BP.eq_on_regions hg q hq _ hne.some_mem]

/-- **The Euler measures agree** for functions on the regions that agree near the circles and vanish
outside the source and the target. -/
theorem IsCarried.eulerMeasure_eq (h : IsCarried f) {g : D.Surface → ℤ} {g' : E.Surface → ℤ}
    (hg : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, g y = g x)
    (hg' : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper, ∀ᶠ y in 𝓝 x, g' y = g' x)
    (hgg' : ∀ x ∈ f.source, g' (f x) = g x) (h0 : ∀ x ∉ f.source, g x = 0)
    (h0' : ∀ y ∉ f.target, g' y = 0) :
    eulerMeasure (range ∘ E.lower) (range ∘ E.upper) g' =
      eulerMeasure (range ∘ D.lower) (range ∘ D.upper) g := by
  classical
  obtain ⟨hopen, hfin⟩ := isOpen_and_finite_regions D
  have hcar : Sheet.CarriesCurves f (range ∘ E.lower) (range ∘ E.upper) (range ∘ D.lower)
      (range ∘ D.upper) := ⟨fun q hq => h.lower.mem_iff hq, fun q hq => h.upper.mem_iff hq⟩
  have hcl : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), regionValue g R ≠ 0 →
      closure R ⊆ f.source := fun R hR hne =>
    closure_subset_source h hg h0 hne fun x hx => apply_eq_regionValue hg hR hx
  have hfin' : {R | R ∈ regions (range ∘ D.lower) (range ∘ D.upper) ∧ regionValue g R ≠ 0}.Finite :=
    hfin.subset fun R hR => hR.1
  refine Sheet.eulerMeasure_pushforward (π := ⇑f) f.open_source (fun z hz => ⟨f, hz, rfl⟩) hcar.fst
    hcar.snd hopen (fun R hR hne => ⟨hcl R hR hne, f.injOn.mono (hcl R hR hne)⟩) hfin'
    fun Q hQ => ?_
  have hval : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), regionValue g R ≠ 0 → f '' R = Q →
      regionValue g' Q = regionValue g R := by
    rintro R hR hne rfl
    obtain ⟨q, hq⟩ : R.Nonempty := by
      obtain ⟨q, hq, rfl⟩ := hR
      exact ⟨q, mem_connectedComponentIn hq⟩
    rw [← apply_eq_regionValue hg' hQ (mem_image_of_mem f hq), ← apply_eq_regionValue hg hR hq,
      hgg' q (hcl R hR hne (subset_closure hq))]
  by_cases h0Q : regionValue g' Q = 0
  · rw [h0Q]
    refine (Finset.sum_eq_zero fun R hR => ?_).symm
    obtain ⟨hR, he⟩ := Finset.mem_filter.1 hR
    obtain ⟨hR, hne⟩ := hfin'.mem_toFinset.1 hR
    exact (hval R hR hne he).symm.trans h0Q
  · have hclQ : closure Q ⊆ f.target := closure_subset_source h.symm hg' h0' h0Q
      fun x hx => apply_eq_regionValue hg' hQ hx
    have hR := Sheet.image_mem_regions hcar.symm hQ hclQ ((isOpen_and_finite_regions E).1 Q hQ)
    have hfR : f '' (f.symm '' Q) = Q := by
      rw [image_image]
      exact (image_congr fun y hy => f.right_inv (hclQ (subset_closure hy))).trans (image_id' Q)
    have hv : regionValue g (f.symm '' Q) = regionValue g' Q := by
      obtain ⟨q, hq⟩ : Q.Nonempty := by
        obtain ⟨q, hq, rfl⟩ := hQ
        exact ⟨q, mem_connectedComponentIn hq⟩
      have hqt := hclQ (subset_closure hq)
      rw [← apply_eq_regionValue hg' hQ hq, ← apply_eq_regionValue hg hR (mem_image_of_mem _ hq),
        ← hgg' _ (f.map_target hqt), f.right_inv hqt]
    rw [Finset.sum_eq_single (f.symm '' Q), hv]
    · intro R hRm hne
      obtain ⟨hRm, he⟩ := Finset.mem_filter.1 hRm
      obtain ⟨hRr, hR0⟩ := hfin'.mem_toFinset.1 hRm
      refine absurd ?_ hne
      rw [← he, image_image]
      exact ((image_congr fun y hy => f.left_inv (hcl R hRr hR0 (subset_closure hy))).trans
        (image_id' R)).symm
    · intro hno
      exact absurd (Finset.mem_filter.2 ⟨hfin'.mem_toFinset.2 ⟨hR, hv ▸ h0Q⟩, hfR⟩) hno

/-- **The index on another surface.**  Two classes whose ends and domains correspond have the same
index, except for twice the value of the domains outside the source and the target for each handle
more. -/
theorem IsCarried.isMaslovIndex_eq (h : IsCarried f) {x y : D.Generator} {x' y' : E.Generator}
    (hx : IsImage f x x') (hy : IsImage f y y')
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {φ' : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x'.1 y'.1} {μ μ' : ℤ}
    {P : D.Surface → ℤ} {P' : E.Surface → ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ' μ')
    (hP : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P)
    (hP' : IsDomain (range ∘ E.lower) (range ∘ E.upper) φ' P')
    (hPP' : ∀ p ∈ f.source, P' (f p) = P p) {c : ℤ} (hc : ∀ p ∉ f.source, P p = c)
    (hc' : ∀ p ∉ f.target, P' p = c) : μ' + 2 * c * E.genus = μ + 2 * c * D.genus := by
  have hg := BP.eventually_domain_eq D hP
  have hg' := BP.eventually_domain_eq E hP'
  have key : ∀ (F : PointedDiagram) (Q : F.Surface → ℤ),
      (∀ z ∉ circleSet F.lower ∪ circleSet F.upper, ∀ᶠ w in 𝓝 z, Q w = Q z) →
      eulerMeasure (range ∘ F.lower) (range ∘ F.upper) (fun p => Q p + -c) =
        eulerMeasure (range ∘ F.lower) (range ∘ F.upper) Q - c * (2 - 2 * F.genus) := by
    intro F Q hQ
    have : ConnectedSpace F.Surface := F.isOfType.connectedSpace
    rw [FloerAnalysis.eulerMeasure_add_const F.isCurveFamily_lower F.isCurveFamily_upper F.crosses
      F.contMDiff_lower F.contMDiff_upper (fun R hR s hs => apply_eq_regionValue hQ hR hs),
      F.isOfType.eulerCharacteristic_eq_of_punctured]
    push_cast
    ring
  have h1 := h.eulerMeasure_eq (g := fun p => P p + -c) (g' := fun p => P' p + -c)
    (fun x hx => (hg x hx).mono fun y hy => by rw [hy])
    (fun x hx => (hg' x hx).mono fun y hy => by rw [hy]) (fun p hp => by rw [hPP' p hp])
    (fun p hp => by rw [hc p hp, add_neg_cancel]) (fun p hp => by rw [hc' p hp, add_neg_cancel])
  rw [key E P' hg', key D P hg] at h1
  have e := D.maslovIndex_eq_measures x y hμ hP
  have e' := E.maslovIndex_eq_measures x' y' hμ' hP'
  rw [h.pointMeasure_eq hg hg' hPP' hx, h.pointMeasure_eq hg hg' hPP' hy] at e'
  have e'' : ((μ' + 2 * c * E.genus : ℤ) : ℚ) = ((μ + 2 * c * D.genus : ℤ) : ℚ) := by
    push_cast
    linear_combination e' - e + h1
  exact_mod_cast e''

end FurtherNotions.KnotFloer
