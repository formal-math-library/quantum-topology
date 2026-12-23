/-
The corners, point measures and index on a capping of a domain over a nice picture.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.CappedEuler
import Canon.Lemmas.Surface.CapOff.Curves

/-!
# Measures on a capping of a domain over a nice picture

On the domain of a capping the map to the closed surface carries the pair with the parametrised
circles to the pair of their images, so the extension of a function by zero has at the image of a
crossing the values of the function at the crossing.  With the Euler measure of the capping that
of the fine pair, the Euler measure and the two point measures of the extension add up to a quarter
of the index sum of the sum over the fibres, when the ends are alone in their fibres.

## Main results

* `FarFloer.Sutured.exists_class_cast`: classes under a change of the numbering of the circles.
* `FarFloer.Sutured.dartValue_extend`, `FarFloer.Sutured.hasDefect_of_hasDefect_extend`: the
  corners.
* `FarFloer.Sutured.measures_extend_eq`: the three measures and the index sum.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Cells
open _root_.Sutured _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open scoped Manifold ContDiff

namespace FarFloer.Sutured

/-- A tuple on two tori and a class between two, with the circles numbered again. -/
theorem exists_class_cast {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d d' : ℕ}
    (h : d' = d) {a b : Fin d → Set S} {a' b' : Fin d' → Set S}
    (ha : ∀ k, a' k = a (Fin.cast h k)) (hb : ∀ k, b' k = b (Fin.cast h k))
    {x y : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S d'}
    (hx : SymmetricProductSpace.points x = SymmetricProductSpace.points x')
    (hy : SymmetricProductSpace.points y = SymmetricProductSpace.points y') :
    (x ∈ torus a ∩ torus b ↔ x' ∈ torus a' ∩ torus b') ∧
    (∀ φ' : WhitneyClass (torus a') (torus b') x' y', ∃ φ : WhitneyClass (torus a) (torus b) x y,
      ∀ f, IsDomain a' b' φ' f → IsDomain a b φ f) ∧
    ∀ φ : WhitneyClass (torus a) (torus b) x y, ∃ φ' : WhitneyClass (torus a') (torus b') x' y',
      ∀ f, IsDomain a b φ f → IsDomain a' b' φ' f := by
  subst h
  obtain rfl : a' = a := funext ha
  obtain rfl : b' = b := funext hb
  obtain rfl : x = x' := SymmetricProductSpace.ext hx
  obtain rfl : y = y' := SymmetricProductSpace.ext hy
  exact ⟨Iff.rfl, fun φ => ⟨φ, fun _ h => h⟩, fun φ => ⟨φ, fun _ h => h⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C₀ : SurfaceCut D.Surface}
  {N : NicePicture D C₀} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {E : BalancedDiagram γ'}
  {L : N.LiftedPair E.Surface} {K : Set E.Surface} (C : E.Capping K)

/-- The map of a capping is holomorphic in the charts. -/
theorem isHolomorphic_map : Sheet.IsHolomorphic C.map := fun q hq =>
  ⟨Surface.CapOff.chartFactor C.map q, C.isCapOff.chartFactor_ne_zero hq,
    Surface.CapOff.hasDerivAt_chartFactor
      ((C.isCapOff.mdifferentiableOn q hq).mdifferentiableAt (C.map.open_source.mem_nhds hq))⟩

variable (hlo : L.pair.union false = Manifold3.circleSet E.lower)
  (hup : L.pair.union true = Manifold3.circleSet E.upper) {Q : CurvePair C.Closed D.size}
  (hQ : ∀ c i t, Q.curve c i t = C.map (L.pair.curve c i t))
include hlo hup hQ

/-- The map carries the pair to that of the images. -/
theorem carriesCurves_map :
    Sheet.CarriesCurves C.map (Q.circles false) (Q.circles true) (L.pair.circles false)
      (L.pair.circles true) ∧
    ∀ c i θ, Q.path c i θ ∈ C.map.target → C.map.symm (Q.path c i θ) = L.pair.path c i θ := by
  have hs := curve_mem_source C hlo hup
  have key : ∀ c, ∀ z ∈ C.map.source, (z ∈ L.pair.union c ↔ C.map z ∈ Q.union c) := fun c z hz => by
    simp only [CurvePair.union, curveUnion, mem_iUnion, mem_range]
    refine ⟨fun ⟨i, t, h⟩ => ⟨i, t, by rw [hQ, h]⟩, fun ⟨i, t, h⟩ => ⟨i, t, ?_⟩⟩
    exact C.map.injOn (hs c i t) hz ((hQ c i t).symm.trans h)
  refine ⟨⟨key false, key true⟩, fun c i θ _ => ?_⟩
  simp only [CurvePair.path, hQ]
  exact C.map.left_inv (hs c i _)

/-- A crossing of the pair lies in the domain and goes to a crossing of the images. -/
theorem map_mem_crossings {z : E.Surface} (hz : z ∈ L.pair.crossings) :
    z ∈ C.map.source ∧ C.map z ∈ Q.crossings := by
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hz.1
  have hzs : z ∈ C.map.source := ht ▸ curve_mem_source C hlo hup false i t
  obtain ⟨hc, -⟩ := carriesCurves_map C hlo hup hQ
  exact ⟨hzs, (hc.fst z hzs).1 hz.1, (hc.snd z hzs).1 hz.2⟩

variable {f : E.Surface → ℤ} (hf : L.pair.IsRegionConstant f) {K₁ : Set E.Surface}
  (hK₁ : IsCompact K₁) (hsub : K₁ ⊆ C.map.source) (hsupp : ∀ z ∈ L.pair.off, z ∉ K₁ → f z = 0)
include hf hK₁ hsub hsupp

/-- **The corners of an extension** are those of the function. -/
theorem dartValue_extend (z : L.pair.Crossing) (j : ZMod 4) :
    L.pair.dartValue f (z, j) =
      Q.dartValue (C.extend f) (⟨C.map z, (map_mem_crossings C hlo hup hQ z.2).2⟩, j) := by
  obtain ⟨hc, hpath⟩ := carriesCurves_map C hlo hup hQ
  exact Sheet.dartValue_eq (h := C.map) (ι := fun _ => id) (isHolomorphic_map C) hc hpath
    (isRegionConstant_extend C (curveUnion_lower_eq C hlo hup hQ).1 hf hK₁ hsub hsupp).1 hf
    (map_mem_crossings C hlo hup hQ z.2).1 rfl (fun q hq => (C.extend_map f hq.1).symm) j

/-- **The point measure of an extension** at the image of a crossing is that of the function. -/
theorem pointMeasureAt_extend_map {z : E.Surface} (hz : z ∈ L.pair.crossings) :
    pointMeasureAt (Q.circles false) (Q.circles true) (C.extend f) (C.map z) =
      pointMeasureAt (L.pair.circles false) (L.pair.circles true) f z := by
  have h1 := CurvePair.pointMeasureAt_eq
    (isRegionConstant_extend C (curveUnion_lower_eq C hlo hup hQ).1 hf hK₁ hsub hsupp).1
    ⟨C.map z, (map_mem_crossings C hlo hup hQ hz).2⟩
  have h2 := CurvePair.pointMeasureAt_eq hf ⟨z, hz⟩
  rw [Finset.sum_congr rfl fun j _ => dartValue_extend C hlo hup hQ hf hK₁ hsub hsupp ⟨z, hz⟩ j]
    at h2
  exact h1.trans h2.symm

/-- **The corners of two tuples.**  If the extension has the corners of the images of two tuples,
the function has those of the tuples. -/
theorem hasDefect_of_hasDefect_extend {x₀ y₀ : SymmetricProductSpace E.Surface D.size}
    (hx : x₀ ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hy : y₀ ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    {X Y : SymmetricProductSpace C.Closed D.size}
    (hX : SymmetricProductSpace.points X = (SymmetricProductSpace.points x₀).map C.map)
    (hY : SymmetricProductSpace.points Y = (SymmetricProductSpace.points y₀).map C.map)
    (hdef : Q.HasDefect X Y (C.extend f)) : L.pair.HasDefect x₀ y₀ f := by
  classical
  intro z
  have hcount : ∀ {w : SymmetricProductSpace E.Surface D.size},
      w ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true) →
      ((SymmetricProductSpace.points w).map C.map).count (C.map z) =
        (SymmetricProductSpace.points w).count (z : E.Surface) := fun {w} hw => by
    rw [Multiset.count_map, ← Multiset.countP_eq_card_filter, Multiset.count]
    refine Multiset.countP_congr rfl fun a ha => propext ⟨fun h => ?_, fun h => h ▸ rfl⟩
    exact C.map.injOn (map_mem_crossings C hlo hup hQ z.2).1
      (map_mem_crossings C hlo hup hQ (CurvePair.mem_crossings_of_mem_points hw ha)).1 h
  have h := hdef ⟨C.map z, (map_mem_crossings C hlo hup hQ z.2).2⟩
  simp only [dartValue_extend C hlo hup hQ hf hK₁ hsub hsupp] at h ⊢
  rw [← hcount hx, ← hcount hy, ← hX, ← hY]
  exact h

open scoped Classical in
/-- **The measures on a capping.**  For ends alone in their fibres the Euler measure and the two
point measures of the extension are a quarter of the index sum of the sum over the fibres. -/
theorem measures_extend_eq [Fintype N.fine.Dart] (hfW : ∀ z, L.proj z ∈ N.marked → f z = 0)
    {x₀ y₀ : SymmetricProductSpace E.Surface D.size}
    (hx : x₀ ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hy : y₀ ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x₀ ∨ p ∈ SymmetricProductSpace.points y₀ →
      L.proj p ∉ closure (N.inclusion '' C₀.region))
    {X Y : SymmetricProductSpace C.Closed E.size}
    (hX : SymmetricProductSpace.points X = (SymmetricProductSpace.points x₀).map C.map)
    (hY : SymmetricProductSpace.points Y = (SymmetricProductSpace.points y₀).map C.map)
    {x' y' : SymmetricProductSpace N.Closed N.num}
    (hx' : x' ∈ torus (N.fine.circles false) ∩ torus (N.fine.circles true))
    (hy' : y' ∈ torus (N.fine.circles false) ∩ torus (N.fine.circles true))
    (hpx : SymmetricProductSpace.points x' =
      SymmetricProductSpace.points (SymmetricProductSpace.map L.proj x₀) + N.refinement.pad)
    (hpy : SymmetricProductSpace.points y' =
      SymmetricProductSpace.points (SymmetricProductSpace.map L.proj y₀) + N.refinement.pad) :
    4 * (eulerMeasure (range ∘ C.lower) (range ∘ C.upper) (C.extend f) +
        pointMeasure (range ∘ C.lower) (range ∘ C.upper) (C.extend f) X +
        pointMeasure (range ∘ C.lower) (range ∘ C.upper) (C.extend f) Y) =
      ((DartMap.indexSum N.fine.dartMap (N.fine.vertexSet x') (N.fine.vertexSet y')
        (N.fine.dartValue (Sheet.fibreSum L.proj f)) : ℤ) : ℚ) := by
  set g := Sheet.fibreSum L.proj f
  have hg : N.coarse.IsRegionConstant g :=
    Sheet.isRegionConstant_fibreSum L.curve_eq L.isLocalDiffeomorph L.finite_fibre hf hK₁ hsupp
  have hgW : ∀ q ∈ N.marked, g q = 0 := fun q hq => Sheet.fibreSum_eq_zero fun z hz =>
    hfW z (hz.symm ▸ hq)
  -- the point measures
  have hpm : ∀ (z₀ : SymmetricProductSpace E.Surface D.size),
      z₀ ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true) →
      (∀ p ∈ SymmetricProductSpace.points z₀, L.proj p ∉ closure (N.inclusion '' C₀.region)) →
      ∀ (Z : SymmetricProductSpace C.Closed E.size),
      SymmetricProductSpace.points Z = (SymmetricProductSpace.points z₀).map C.map →
      pointMeasure (range ∘ C.lower) (range ∘ C.upper) (C.extend f) Z =
        pointMeasure (N.coarse.circles false) (N.coarse.circles true) g
          (SymmetricProductSpace.map L.proj z₀) := by
    intro z₀ hz₀ hzout Z hZ
    obtain ⟨-, hcl, hcu⟩ := curveUnion_lower_eq C hlo hup hQ
    rw [pointMeasure, pointMeasure,
      pointMeasureAt_congr_union (a' := Q.circles false) (b' := Q.circles true) hcl hcu, hZ,
      SymmetricProductSpace.points_map, Multiset.map_map, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
    have hpc := CurvePair.mem_crossings_of_mem_points hz₀ hp
    rw [Function.comp_apply, Function.comp_apply,
      pointMeasureAt_extend_map C hlo hup hQ hf hK₁ hsub hsupp hpc]
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hpc.1
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hpc.2
    obtain ⟨e, hpe, heq, hhol, hcar, ι, hι⟩ :=
      IND.exists_sheet_carriesCurves (α := id) (β := id) L.isLocalDiffeomorph
        (L.pair.isCurveFamily false) (L.pair.isCurveFamily true) (fun i => L.curve_eq false i)
        (fun i => L.curve_eq true i) hs ht
    obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 (L.eventually_singleton (hzout p hp))
    set e' := e.restrOpen U hUo
    have hsrc : e'.source = e.source ∩ U := e.restrOpen_source U hUo
    have hsub' : e'.source ⊆ e.source := hsrc ▸ inter_subset_left
    have hpc' : L.proj p ∈ N.coarse.crossings :=
      ⟨Sheet.mem_union_of_mem L.curve_eq hpc.1, Sheet.mem_union_of_mem L.curve_eq hpc.2⟩
    refine Sheet.pointMeasureAt_eq (h := e') (P' := L.pair) (fun q hq => hhol q (hsub' hq))
      ⟨fun q hq => hcar.fst q (hsub' hq), fun q hq => hcar.snd q (hsub' hq)⟩
      (fun c k θ hθ => hι L.pair rfl rfl c k θ hθ.1) hg hf (p' := ⟨p, hpc⟩) (p := ⟨L.proj p, hpc'⟩)
      (by rw [hsrc]; exact ⟨hpe, hpU⟩) (heq hpe).symm fun q hq => ?_
    have hqs : q ∈ e.source ∩ U := hsrc ▸ hq.1
    show f q = g (e q)
    rw [← heq hqs.1]
    exact (Sheet.fibreSum_of_unique (hU hqs.2)).symm
  rw [hpm x₀ hx (fun p hp => hout p (Or.inl hp)) X hX,
    hpm y₀ hy (fun p hp => hout p (Or.inr hp)) Y hY,
    eulerMeasure_extend_eq C hlo hup hf hK₁ hsub hsupp,
    ← N.refinement.pointMeasure_eq hg hgW ⟨L.map_mem_torus hx.1, L.map_mem_torus hx.2⟩ hx' hpx,
    ← N.refinement.pointMeasure_eq hg hgW ⟨L.map_mem_torus hy.1, L.map_mem_torus hy.2⟩ hy' hpy,
    DartMap.indexSum, Int.cast_add, Int.cast_add, mul_add, mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · convert N.fine.eulerMeasure_eq N.isNice (N.refinement.isRegionConstant hg) hgW using 2
    · rfl
    · exact Finset.sum_congr (Finset.filter_congr_decidable ..) fun _ _ => rfl
  · convert (CurvePair.sum_vertexSet_eq (N.refinement.isRegionConstant hg) hx').symm
  · convert (CurvePair.sum_vertexSet_eq (N.refinement.isRegionConstant hg) hy').symm

end FarFloer.Sutured
