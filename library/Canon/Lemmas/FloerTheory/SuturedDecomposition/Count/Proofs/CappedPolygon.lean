/-
The polygon of a domain of index one on a capping.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.CappedMeasures
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PictureSupport
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonTransfer

/-!
# The polygon of a domain of index one on a capping

The sum over the fibres of a domain of index one over a nice picture is a bigon or a square of the
coarse pair.  The projection is a homeomorphism near a compact set that carries the domain and its
ends, so the domain is a polygon of the pair with as many corners, and so is its extension by zero
to a capping that holds this set.

## Main results

* `FarFloer.Sutured.exists_polygonDisc_lifted`: the polygon of a domain of index one.
* `FarFloer.Sutured.isPolygonDomain_extend`: its extension is a polygon domain.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open _root_.Sutured _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open scoped Manifold ContDiff

namespace FarFloer.Sutured

/-- The domain of a class that is a polygon disc of a pair on the same curves, without an end
inside, is a polygon domain. -/
theorem isPolygonDomain_of_isPolygonDisc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d d' : ℕ} {P : CurvePair S d} {a b : Fin d' → Set S}
    (ha : curveUnion a = P.union false) (hb : curveUnion b = P.union true)
    {x y : SymmetricProductSpace S d'} {f : S → ℤ} {e : ℂ → S} {n : ℕ}
    (hφ : ∃ φ : WhitneyClass (torus a) (torus b) x y, IsDomain a b φ f)
    (he : P.IsPolygonDisc f e) (hn : {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n)
    (hne : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      p ∉ interior (P.polygonSet f)) :
    IsPolygonDomain a b n x y f := by
  classical
  obtain ⟨hcross, -⟩ := crossingChart_congr_union (a' := P.circles false) (b' := P.circles true)
    ha hb
  have hm := pointMeasureAt_congr_union (a' := P.circles false) (b' := P.circles true) ha hb f
  have hoff : offCurves a b = P.off := by
    rw [offCurves, ha, hb]; rfl
  have hset : closure {q ∈ offCurves a b | f q = 1} = P.polygonSet f := by rw [hoff]; rfl
  have h3 : ∀ q, IsCrossing (P.circles false) (P.circles true) q →
      pointMeasureAt (P.circles false) (P.circles true) f q ≠ 3 / 4 := fun q hq hm3 => by
    set p : P.Crossing := ⟨q, P.isCrossing_iff.1 hq⟩
    rw [show q = (p : S) from rfl, CurvePair.pointMeasureAt_eq he.const] at hm3
    have h4 : ∑ j, P.dartValue f (p, j) = 3 := by
      field_simp at hm3
      exact_mod_cast hm3
    have h01 : ∀ j, P.dartValue f (p, j) = 0 ∨ P.dartValue f (p, j) = 1 := fun j =>
      he.zero_or_one _ (P.cornerPoint_mem_off _)
    obtain ⟨j, hj⟩ : ∃ j, P.dartValue f (p, j) = 0 := by
      by_contra! h
      rw [Finset.sum_congr rfl fun j _ => (h01 j).resolve_left (h j)] at h4
      norm_num at h4
    refine he.no_three p ⟨j, by rw [hj]; exact zero_ne_one, fun k hk => (h01 k).resolve_left
      fun hk0 => ?_⟩
    have hle := Finset.sum_le_card_nsmul (Finset.univ.erase j |>.erase k)
      (fun i => P.dartValue f (p, i)) 1 fun i _ => by rcases h01 i with h | h <;> omega
    rw [Finset.sum_erase (f := fun i => P.dartValue f (p, i)) _ hk0,
      Finset.sum_erase (f := fun i => P.dartValue f (p, i)) _ hj, h4, Finset.card_erase_of_mem
      (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ j)]
      at hle
    simp at hle
  obtain ⟨hcor, -⟩ := P.corners_eq he.const he.zero_or_one h3
  refine ⟨hφ, fun q hq => he.zero_or_one q (hoff ▸ hq), ?_, ?_, ?_, fun p hp => hset ▸ hne p hp⟩
  · rw [hset]
    set e' : closedBall (0 : ℂ) 1 → S := fun z => e z
    have hc : Continuous e' := continuousOn_iff_continuous_domRestrict.1 he.continuousOn
    have hi : Function.Injective e' := fun z w h => Subtype.ext (he.injOn z.2 w.2 h)
    have hemb := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
    have hrange : range e' = P.polygonSet f := by
      rw [← he.image_closedBall, image_eq_range]
    exact ⟨(hemb.trans (Homeomorph.setCongr hrange)).symm⟩
  · have hfin : {p : P.Crossing | P.IsCorner f p}.Finite :=
      have := P.finite_crossings_set.to_subtype
      toFinite _
    rw [show {q | IsCrossing a b q ∧ pointMeasureAt a b f q = 1 / 4} =
        Subtype.val '' {p : P.Crossing | P.IsCorner f p} by simp only [hcross, hm, hcor],
      Subtype.val_injective.encard_image, ← hfin.cast_ncard_eq, hn]
  · intro p hp
    rw [hm]
    exact h3 p ((hcross p).1 hp)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C₀ : SurfaceCut D.Surface}
  {N : NicePicture D C₀} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [Nonempty T] {L : N.LiftedPair T} {x y : SymmetricProductSpace T D.size} {f : T → ℤ}

/-- **The polygon of a domain of index one.**  It is the closed disc of a polygon of the pair with
two or four corners and without an end inside. -/
theorem exists_polygonDisc_lifted
    (hx : x ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hy : y ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      L.proj p ∉ closure (N.inclusion '' C₀.region))
    (hedge : ∀ b, C₀.freeEdge b ⊆ frontier C₀.region)
    (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C₀.region,
      L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
    (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C₀.freeEdge b)
    (hf : L.IsCountedDomain x y 1 f) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∃ e : ℂ → T, L.pair.IsPolygonDisc f e ∧
      {p : L.pair.Crossing | L.pair.IsCorner f p}.ncard = 2 * r ∧
      ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
        p ∉ interior (L.pair.polygonSet f) := by
  classical
  have : Fintype N.fine.Dart := Fintype.ofFinite _
  have : Nonempty N.Closed := ⟨L.proj (Classical.arbitrary T)⟩
  obtain ⟨K₂, hK₂, hends, hsupp, hinj⟩ := exists_compact_injOn hx hy hout hedge hsep hfree hf
  obtain ⟨hg, hi⟩ := hf.fibreSum hx hy hout
  have hx₀ := And.intro (L.map_mem_torus hx.1) (L.map_mem_torus hx.2)
  have hy₀ := And.intro (L.map_mem_torus hy.1) (L.map_mem_torus hy.2)
  obtain ⟨x', hx', hpx⟩ := N.refinement.exists_extension _ hx₀
  obtain ⟨y', hy', hpy⟩ := N.refinement.exists_extension _ hy₀
  have hrc := N.refinement.isRegionConstant hg.const
  have h4 := hi x' y' hx' hy' hpx hpy
  rw [mul_one] at h4
  obtain ⟨r, hr, h01, hΦ, hcard, h3, hempty⟩ := N.fine.polygon_of_indexSum_eq_four N.isNice hrc
    hg.marked hx' hy' (hg.isNiceDomain hx₀ hy₀ hx' hy' hpx hpy) h4
  obtain ⟨-, e, he, -, hn⟩ := N.fine.exists_polygonDisc hrc h01 hΦ hcard h3
  have he₀ := N.refinement.isPolygonDisc hg.const he
  have hn₀ := (N.refinement.ncard_corners hg.const).trans hn
  set g := Sheet.fibreSum L.proj f
  obtain ⟨φ, hφ, -⟩ := hf.exists_class
  have hrcf := L.pair.isRegionConstant_of_isDomain hφ
  -- the projection near the compact set
  obtain ⟨e₁, hK₂e, -, hcoe⟩ := Sheet.exists_partialHomeomorph (π := L.proj) isOpen_univ
    L.isLocalDiffeomorph.isLocalHomeomorph.isLocalHomeomorphOn hK₂ (subset_univ _) hinj
  have hzero' : ∀ q ∈ L.pair.off, q ∉ K₂ → f q = 0 := fun q hq hqK =>
    by_contra fun h => hqK (hsupp q hq h)
  have hoff : ∀ q ∈ e₁.source, e₁ q ∈ N.coarse.off → q ∈ L.pair.off := fun q _ hq =>
    Sheet.mem_off_of_mem_off L.curve_eq (by rwa [hcoe] at hq)
  have hval : ∀ q ∈ e₁.source, e₁ q ∈ N.coarse.off → f q = g (e₁ q) := fun q hq hqo => by
    rw [hcoe] at hqo ⊢
    show f q = Sheet.fibreSum L.proj f (L.proj q)
    rw [Sheet.fibreSum_eq_sum (L.finite_fibre _), Finset.sum_eq_single q (fun z hz hne => ?_)
      fun h => absurd ((L.finite_fibre _).mem_toFinset.2 rfl) h]
    have hzq : L.proj z = L.proj q := (L.finite_fibre _).mem_toFinset.1 hz
    exact hzero' z (Sheet.mem_off_of_mem_off L.curve_eq (hzq ▸ hqo)) fun hzK =>
      hne (e₁.injOn (hK₂e hzK) hq (by rw [hcoe]; exact hzq))
  have hzero : ∀ q ∈ N.coarse.off, q ∉ e₁ '' K₂ → g q = 0 := fun q hq hqK =>
    Sheet.fibreSum_eq_zero fun z hz => hzero' z (Sheet.mem_off_of_mem_off L.curve_eq (hz.symm ▸ hq))
      fun hzK => hqK ⟨z, hzK, by rw [hcoe]; exact hz⟩
  have hd : ∀ p' : L.pair.Crossing, (p' : T) ∈ K₂ → ∃ p : N.coarse.Crossing,
      e₁ (p' : T) = (p : N.Closed) ∧
        ∀ j, L.pair.dartValue f (p', j) = N.coarse.dartValue g (p, j) := by
    intro p' hp'
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 p'.2.1
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 p'.2.2
    obtain ⟨e₂, hpe, heq, hhol, hcar, ι, hι⟩ :=
      IND.exists_sheet_carriesCurves (α := id) (β := id) L.isLocalDiffeomorph
        (L.pair.isCurveFamily false) (L.pair.isCurveFamily true) (fun i => L.curve_eq false i)
        (fun i => L.curve_eq true i) hs ht
    set e₃ := e₂.restrOpen e₁.source e₁.open_source
    have hsrc : e₃.source = e₂.source ∩ e₁.source := e₂.restrOpen_source _ e₁.open_source
    have hsub : e₃.source ⊆ e₂.source := hsrc ▸ inter_subset_left
    have hpc : L.proj p' ∈ N.coarse.crossings :=
      ⟨Sheet.mem_union_of_mem L.curve_eq p'.2.1, Sheet.mem_union_of_mem L.curve_eq p'.2.2⟩
    refine ⟨⟨L.proj p', hpc⟩, by rw [hcoe], fun k => ?_⟩
    refine Sheet.dartValue_eq (h := e₃) (P' := L.pair) (fun q hq => hhol q (hsub hq))
      ⟨fun q hq => hcar.fst q (hsub hq), fun q hq => hcar.snd q (hsub hq)⟩
      (fun c k θ hθ => hι L.pair rfl rfl c k θ hθ.1) hg.const hrcf (p' := p')
      (p := ⟨L.proj p', hpc⟩) (by rw [hsrc]; exact ⟨hpe, hK₂e hp'⟩) (heq hpe).symm (fun q hq => ?_) k
    have hqs : q ∈ e₂.source ∩ e₁.source := hsrc ▸ hq.1
    have hqo : L.proj q ∈ N.coarse.off := N.coarse.mem_off_iff.2 fun c hc => by
      rw [heq hqs.1] at hc
      refine L.pair.mem_off_iff.1 hq.2 c ?_
      cases c
      exacts [(hcar.fst q hqs.1).2 hc, (hcar.snd q hqs.1).2 hc]
    show f q = g (e₂ q)
    rw [← heq hqs.1, hval q hqs.2 (by rwa [hcoe]), hcoe]
  have hcor : ∀ p : N.coarse.Crossing, N.coarse.IsCorner g p →
      ∃ p' : L.pair.Crossing, (p' : T) ∈ K₂ ∧ e₁ (p' : T) = (p : N.Closed) := by
    rintro p ⟨j, hj, hother⟩
    have h0 : ∀ k, k ≠ j → N.coarse.dartValue g (p, k) = 0 := fun k hk =>
      (he₀.zero_or_one _ (N.coarse.cornerPoint_mem_off _)).resolve_right (hother k hk)
    have hdef := hg.defect p
    obtain ⟨w, hw, hwp, hwc⟩ : ∃ w, (w ∈ SymmetricProductSpace.points x ∨
        w ∈ SymmetricProductSpace.points y) ∧ L.proj w = (p : N.Closed) ∧
          w ∈ L.pair.crossings := by
      by_contra! hno
      have hcount : ∀ z : SymmetricProductSpace T D.size,
          z ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true) →
          (∀ w ∈ SymmetricProductSpace.points z,
            w ∈ SymmetricProductSpace.points x ∨ w ∈ SymmetricProductSpace.points y) →
          (SymmetricProductSpace.points (SymmetricProductSpace.map L.proj z)).count
            (p : N.Closed) = 0 := fun z hz hzm =>
        Multiset.count_eq_zero_of_notMem fun hm => by
          rw [SymmetricProductSpace.points_map, Multiset.mem_map] at hm
          obtain ⟨w, hw, hwp⟩ := hm
          exact hno w (hzm w hw) hwp (CurvePair.mem_crossings_of_mem_points hz hw)
      rw [hcount x hx fun w h => Or.inl h, hcount y hy fun w h => Or.inr h] at hdef
      have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases key j with rfl | rfl | rfl | rfl
      · rw [hj, h0 1 (by decide), h0 2 (by decide), h0 3 (by decide)] at hdef; omega
      · rw [hj, h0 0 (by decide), h0 2 (by decide), h0 3 (by decide)] at hdef; omega
      · rw [hj, h0 0 (by decide), h0 1 (by decide), h0 3 (by decide)] at hdef; omega
      · rw [hj, h0 0 (by decide), h0 1 (by decide), h0 2 (by decide)] at hdef; omega
    exact ⟨⟨w, hwc⟩, hends w hw, by rw [hcoe]; exact hwp⟩
  obtain ⟨hdisc, hnum⟩ :=
    isPolygonDisc_transfer hK₂ hK₂e hrcf hoff hval hzero' hzero hd hcor he₀
  refine ⟨r, hr, _, hdisc, hnum.trans hn₀, fun p hp hint => ?_⟩
  have hint' := ((isImage_polygonSet hK₂ hK₂e hrcf hoff hval hzero' hzero).2.2.interior
    (hK₂e (hends p hp))).2 hint
  rw [hcoe] at hint'
  rcases hp with hp | hp
  · exact N.refinement.notMem_interior_polygonSet hg.const hpx (fun q hq => hempty q (Or.inl hq))
      (by rw [SymmetricProductSpace.points_map]; exact Multiset.mem_map_of_mem _ hp) hint'
  · exact N.refinement.notMem_interior_polygonSet hg.const hpy (fun q hq => hempty q (Or.inr hq))
      (by rw [SymmetricProductSpace.points_map]; exact Multiset.mem_map_of_mem _ hp) hint'

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'} {E : BalancedDiagram γ'} {L' : N.LiftedPair E.Surface}
  {K : Set E.Surface} (C : E.Capping K)

/-- **The polygon on a capping.**  The extension of a polygon of the pair in a compact part of the
domain of the capping, that is the domain of a class, is a polygon domain. -/
theorem isPolygonDomain_extend (hlo : L'.pair.union false = Manifold3.circleSet E.lower)
    (hup : L'.pair.union true = Manifold3.circleSet E.upper) {Q : CurvePair C.Closed D.size}
    (hQ : ∀ c i t, Q.curve c i t = C.map (L'.pair.curve c i t)) {f : E.Surface → ℤ}
    {K₁ : Set E.Surface} (hK₁ : IsCompact K₁) (hsub : K₁ ⊆ C.map.source)
    (hsupp : ∀ z ∈ L'.pair.off, z ∉ K₁ → f z = 0) {x₀ y₀ : SymmetricProductSpace E.Surface D.size}
    (hends : ∀ p, p ∈ SymmetricProductSpace.points x₀ ∨ p ∈ SymmetricProductSpace.points y₀ →
      p ∈ K₁)
    {e : ℂ → E.Surface} {r : ℕ} (he : L'.pair.IsPolygonDisc f e)
    (hn : {p : L'.pair.Crossing | L'.pair.IsCorner f p}.ncard = 2 * r)
    (hne : ∀ p, p ∈ SymmetricProductSpace.points x₀ ∨ p ∈ SymmetricProductSpace.points y₀ →
      p ∉ interior (L'.pair.polygonSet f))
    {X Y : SymmetricProductSpace C.Closed E.size}
    (hX : SymmetricProductSpace.points X = (SymmetricProductSpace.points x₀).map C.map)
    (hY : SymmetricProductSpace.points Y = (SymmetricProductSpace.points y₀).map C.map)
    (hφ : ∃ φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) X Y,
      IsDomain (range ∘ C.lower) (range ∘ C.upper) φ (C.extend f)) :
    IsPolygonDomain (range ∘ C.lower) (range ∘ C.upper) r X Y (C.extend f) := by
  have : T2Space E.Surface := E.t2Space_surface
  obtain ⟨hunion, hcl, hcu⟩ := curveUnion_lower_eq C hlo hup hQ
  obtain ⟨hrcF, hF0⟩ := isRegionConstant_extend C hunion he.const hK₁ hsub hsupp
  set h := C.map.symm
  have hK' : IsCompact (C.map '' K₁) := hK₁.image_of_continuousOn (C.map.continuousOn.mono hsub)
  have hK'h : C.map '' K₁ ⊆ h.source := image_subset_iff.2 fun z hz => C.map.map_source (hsub hz)
  have hback : h '' (C.map '' K₁) = K₁ := C.map.symm_image_image_of_subset_source hsub
  have hoff : ∀ q ∈ h.source, h q ∈ L'.pair.off → q ∈ Q.off := fun q hq hqo =>
    Q.mem_off_iff.2 fun c hc => by
      rw [hunion] at hc
      obtain ⟨z, hz, rfl⟩ := hc
      have hzs : z ∈ C.map.source := by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        exact curve_mem_source C hlo hup c i t
      exact L'.pair.mem_off_iff.1 hqo c (by rwa [show h (C.map z) = z from C.map.left_inv hzs])
  have hval : ∀ q ∈ h.source, h q ∈ L'.pair.off → C.extend f q = f (h q) := fun q hq _ =>
    indicator_of_mem hq _
  have hzero : ∀ q ∈ L'.pair.off, q ∉ h '' (C.map '' K₁) → f q = 0 := by
    rw [hback]; exact hsupp
  have hd : ∀ p' : Q.Crossing, (p' : C.Closed) ∈ C.map '' K₁ → ∃ p : L'.pair.Crossing,
      h (p' : C.Closed) = (p : E.Surface) ∧
        ∀ j, Q.dartValue (C.extend f) (p', j) = L'.pair.dartValue f (p, j) := by
    rintro ⟨_, hp'⟩ ⟨z, hz, rfl⟩
    obtain ⟨hc, -⟩ := carriesCurves_map C hlo hup hQ
    have hzc : z ∈ L'.pair.crossings :=
      ⟨(hc.fst z (hsub hz)).2 hp'.1, (hc.snd z (hsub hz)).2 hp'.2⟩
    exact ⟨⟨z, hzc⟩, C.map.left_inv (hsub hz),
      fun j => (dartValue_extend C hlo hup hQ he.const hK₁ hsub hsupp ⟨z, hzc⟩ j).symm⟩
  have hcor : ∀ p : L'.pair.Crossing, L'.pair.IsCorner f p →
      ∃ p' : Q.Crossing, (p' : C.Closed) ∈ C.map '' K₁ ∧ h (p' : C.Closed) = (p : E.Surface) := by
    rintro p ⟨j, hj, -⟩
    have hp : (p : E.Surface) ∈ K₁ := by_contra fun hpK => zero_ne_one
      ((dartValue_eq_zero_of_notMem he.const hK₁.isClosed hsupp p hpK j).symm.trans hj)
    exact ⟨⟨C.map p, (map_mem_crossings C hlo hup hQ p.2).2⟩, ⟨_, hp, rfl⟩,
      C.map.left_inv (hsub hp)⟩
  obtain ⟨hdisc, hnum⟩ := isPolygonDisc_transfer hK' hK'h hrcF hoff hval hF0 hzero hd hcor he
  have himg := (isImage_polygonSet hK' hK'h hrcF hoff hval hF0 hzero).2.2.interior
  refine isPolygonDomain_of_isPolygonDisc hcl hcu hφ hdisc (hnum.trans hn) fun q hq hint => ?_
  rw [hX, hY, Multiset.mem_map, Multiset.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ : ∃ p, (p ∈ SymmetricProductSpace.points x₀ ∨
      p ∈ SymmetricProductSpace.points y₀) ∧ C.map p = q := by
    rcases hq with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
    exacts [⟨p, Or.inl hp, h⟩, ⟨p, Or.inr hp, h⟩]
  refine hne p hp ?_
  have hi := (himg (hK'h (mem_image_of_mem _ (hends p hp)))).2 hint
  rwa [show h (C.map p) = p from C.map.left_inv (hsub (hends p hp))] at hi

end FarFloer.Sutured
