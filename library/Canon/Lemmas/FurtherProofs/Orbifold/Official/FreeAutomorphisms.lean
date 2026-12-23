/-
Automorphisms of irreducible connections on a marked bundle.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.WebElliptic.InnerEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.RemoveCurve
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Calculus
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Automorphisms of irreducible connections

An automorphism of a connection which lifts to determinant one over a region has a quaternion over
it there, which is parallel.  If the connection is irreducible over the region, then the imaginary
part vanishes there, and the automorphism is the identity over the components which the region
meets.

## Main result

* `FurtherProofs.Orbifold.Official.eq_one_of_isCompatible`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (imQuaternion_injective spinCLM unit_mul_star)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn fderiv_of_lifts
  liftsRotation_quaternionTurn quaternionTurn quaternionTurn_mul_apply quaternionTurn_of_lifts
  skewOf_quaternionTurn skewOf_spinValue)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Lift

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S R T : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {B : FrameOneForm A} {τ : FrameZeroForm A}

/-- The set over which a bundle has a lift is open. -/
theorem isOpen_of_spinLift (L : SpinLift P R) : IsOpen R := by
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
  obtain ⟨ho, hr⟩ := L.isOpen_piece p hp
  exact mem_of_superset ((A.isOpen_image p.1 p.2 ho fun y hy => (hr y hy).1.1).mem_nhds
    ⟨x, hx, rfl⟩) (image_subset_iff.2 fun y hy => (hr y hy).2)

/-- Smooth unit quaternions over the rotations `τ` at the points of the charts over `T`, which the
changes of frames carry to each other. -/
private structure IsLiftOver (P : BifoldBundle A) (τ : FrameZeroForm A) (T : Set M)
    (θ : A.Index → Coord n → ℍ[ℝ]) : Prop where
  isRegularPoint {i : A.Index} {x : Coord n} : x ∈ A.domain i → A.chart i x ∈ T →
    A.IsRegularPoint i x
  liftsRotation {i : A.Index} {x : Coord n} : x ∈ A.domain i → A.chart i x ∈ T →
    LiftsRotation (θ i x) (τ i x)
  contDiffAt {i : A.Index} {x : Coord n} : x ∈ A.domain i → A.chart i x ∈ T →
    ContDiffAt ℝ ∞ (θ i) x
  turn_eq {i j : A.Index} {x y : Coord n} : x ∈ A.domain i → y ∈ A.domain j →
    A.chart i x = A.chart j y → A.chart i x ∈ T →
      quaternionTurn (P.transition i j x y) (θ i x) = θ j y

/-- An automorphism which extends to a lift has such quaternions. -/
private theorem exists_isLiftOver [IsManifold I ∞ M] (hτ : P.IsBundleIso P τ) {L : SpinLift P R}
    (hT : IsOpen T) (hTR : T ⊆ R) (hL : L.IsCompatible L T τ) : ∃ θ, IsLiftOver P τ T θ := by
  obtain ⟨u, hu, hu', hc⟩ := hL
  have hr {p} (hp : p ∈ L.pieces) {y} (hy : y ∈ p.2) : A.IsRegularPoint p.1 y :=
    ((L.isOpen_piece p hp).2 y hy).1
  have h1 {p} (hp : p ∈ L.pieces) {y} (hy : y ∈ p.2) (ht : A.chart p.1 y ∈ T) :
      LiftsRotation (u p p y y) (τ p.1 y) := by
    have h := hu p hp p hp y hy y hy rfl ht
    rwa [P.transition_self _ _ (hr hp hy), one_mul] at h
  have h2 (i x) : ∃ v : ℍ[ℝ], x ∈ A.domain i → A.chart i x ∈ T → ∀ p ∈ L.pieces, ∀ y ∈ p.2,
      A.chart p.1 y = A.chart i x → v = quaternionTurn (P.transition p.1 i y x) (u p p y y) := by
    by_cases hx : x ∈ A.domain i ∧ A.chart i x ∈ T
    · obtain ⟨p, hp, y, hy, e⟩ := L.exists_piece _ (hTR hx.2)
      refine ⟨quaternionTurn (P.transition p.1 i y x) (u p p y y), fun _ _ q hq z hz e' => ?_⟩
      have e₂ := e.trans e'.symm
      have h3 := hu' p hp q hq p hp q hq y hy z hz y hy z hz e₂ rfl e₂ (e ▸ hx.2)
      have hpq := P.isRotation p.1 q.1 y z (hr hp hy) (hr hq hz) e₂
      have hl := L.liftsRotation p hp q hq y hy z hz e₂
      have h4 : u q q z z = quaternionTurn (P.transition p.1 q.1 y z) (u p p y y) := by
        rw [quaternionTurn_of_lifts hpq hl, ← h3, mul_assoc, (unit_mul_star hl.1).1, mul_one]
      have hi := isRegularPoint_of_chart_eq (hr hp hy) hx.1 e
      rw [h4, ← quaternionTurn_mul_apply (P.isRotation q.1 i z x (hr hq hz) hi e') hpq,
        P.transition_comp _ _ _ _ _ _ (hr hp hy) (hr hq hz) hi e₂ e']
    · exact ⟨0, fun h h' => (hx ⟨h, h'⟩).elim⟩
  choose θ hθ using h2
  have h3 {i x} (hx : x ∈ A.domain i) (ht : A.chart i x ∈ T) : LiftsRotation (θ i x) (τ i x) := by
    obtain ⟨p, hp, y, hy, e⟩ := L.exists_piece _ (hTR ht)
    have hi := isRegularPoint_of_chart_eq (hr hp hy) hx e
    have h4 := P.isRotation p.1 i y x (hr hp hy) hi e
    have h5 := liftsRotation_quaternionTurn h4 (h1 hp hy (e ▸ ht))
    rw [hτ.2.2 _ _ _ _ (hr hp hy) hi e, mul_assoc, mul_star_of_isRotation h4, mul_one] at h5
    rwa [hθ i x hx ht p hp y hy e]
  have h4 {i j x y} (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (e : A.chart i x = A.chart j y)
      (ht : A.chart i x ∈ T) : quaternionTurn (P.transition i j x y) (θ i x) = θ j y := by
    obtain ⟨p, hp, z, hz, e'⟩ := L.exists_piece _ (hTR ht)
    have hi := isRegularPoint_of_chart_eq (hr hp hz) hx e'
    have hj := isRegularPoint_of_chart_eq (hr hp hz) hy (e'.trans e)
    rw [hθ i x hx ht p hp z hz e', hθ j y hy (e ▸ ht) p hp z hz (e'.trans e),
      ← quaternionTurn_mul_apply (P.isRotation _ _ _ _ hi hj e)
        (P.isRotation _ _ _ _ (hr hp hz) hi e'),
      P.transition_comp _ _ _ _ _ _ (hr hp hz) hi hj e' e]
  refine ⟨θ, fun {i x} hx ht => ?_, h3, fun {i x} hx ht => ?_, h4⟩
  · obtain ⟨p, hp, y, hy, e⟩ := L.exists_piece _ (hTR ht)
    exact isRegularPoint_of_chart_eq (hr hp hy) hx e
  · obtain ⟨p, hp, y, hy, e⟩ := L.exists_piece _ (hTR ht)
    obtain ⟨hpo, -⟩ := L.isOpen_piece p hp
    have hi := isRegularPoint_of_chart_eq (hr hp hy) hx e
    obtain ⟨U, ψ, hl, hU, hψ, hreg⟩ := exists_lift_regular hi (hr hp hy).1 e.symm
    obtain ⟨h, hh, hh'⟩ := P.exists_extension _ _ _ _ hl
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    have h5 : ContinuousAt ψ x := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hU)
    have h6 {i x} (hx : x ∈ A.domain i) (ht : A.chart i x ∈ T) : ∀ᶠ r in 𝓝 x, A.chart i r ∈ T :=
      ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).eventually_mem
        (hT.mem_nhds ht)
    have h7 : ContinuousAt (fun r => u p p r r) (ψ x) := by
      rw [hψ]
      refine (hc p hp p hp p.2 id ⟨hpo, fun z hz => (hr hp hz).1, fun z hz => (hr hp hz).1,
        contDiffOn_id, fun _ _ => rfl⟩).continuousAt ?_
      filter_upwards [hpo.mem_nhds hy, h6 (hr hp hy).1 (e ▸ ht)] with r h8 h9
      exact ⟨⟨h8, h8⟩, h8, h9⟩
    refine contDiffAt_of_liftsRotation (R := τ i) ?_ ((hτ.1 i).contDiffAt
      ((A.isOpen_domain i).mem_nhds hx)) ?_
    · have h8 := hΛ.continuous.comp BifoldConnection.contDiff_star.continuous
      refine ((h8.continuousAt.comp (hh.continuousOn.continuousAt (hl.1.mem_nhds hU))).clm_apply
        (h7.comp h5)).congr ?_
      filter_upwards [hl.1.mem_nhds hU, h5.eventually_mem (hpo.mem_nhds (hψ.symm ▸ hy)), h6 hx ht]
        with r h8 h9 h10
      have e' := (hl.2.2.2.2 r h8).symm
      obtain ⟨hri, hrp⟩ := hreg r h8
      have h11 := P.isRotation _ _ _ _ hri hrp e'
      have h12 := P.transition_comp _ _ _ _ _ _ hri hrp hri e' e'.symm
      rw [P.transition_self _ _ hri] at h12
      have h13 : P.transition p.1 i (ψ r) r = star (h r) := by
        rw [hh' r h8 hri.2, ← one_mul (star _), ← h12, mul_assoc, mul_star_of_isRotation h11,
          mul_one]
      rw [hθ i r hri.1 h10 p hp _ h9 e'.symm, h13]
      exact hΛ' _ (h13 ▸ P.isRotation _ _ _ _ hrp hri e'.symm) _
    · filter_upwards [(A.isOpen_domain i).mem_nhds hx, h6 hx ht] with r h8 h9 using h3 h8 h9

/-- The imaginary parts of quaternions in the charts, cut off by a function on the bifold. -/
private def cutSection (A : BifoldAtlas n I M S) (χ : M → ℝ) (θ : A.Index → Coord n → ℍ[ℝ]) :
    FrameZeroForm A := fun i x =>
  skewOf ((A.domain i).indicator (fun x => χ (A.chart i x) • θ i x) x)

namespace IsLiftOver

variable {θ : A.Index → Coord n → ℍ[ℝ]} (h : IsLiftOver P τ T θ) {χ : M → ℝ}
include h

private theorem isZeroForm_cutSection (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχT : tsupport χ ⊆ T) :
    P.IsZeroForm (cutSection A χ θ) := by
  refine ⟨fun i x hx => ContDiffAt.contDiffWithinAt ?_, fun i x hx => ?_,
    fun i x => star_skewOf _, fun i j U ψ hl r hr _ => ?_⟩
  · have hd := (A.isOpen_domain i).mem_nhds hx
    by_cases ht : A.chart i x ∈ tsupport χ
    · have h1 := ((hχ.contMDiffAt.comp x (A.contMDiffAt_chart i x hx
        (h.isRegularPoint hx (hχT ht)).2)).contDiffAt.smul (h.contDiffAt hx (hχT ht)))
      refine (skewOf.contDiff.contDiffAt.comp x h1).congr_of_eventuallyEq ?_
      filter_upwards [hd] with r hr
      exact congrArg skewOf (indicator_of_mem hr _)
    · refine (contDiffAt_const (c := (0 : End3))).congr_of_eventuallyEq ?_
      filter_upwards [hd, ((A.continuousOn_chart i).continuousAt hd).eventually_mem
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds ht)] with r hr hr'
      rw [cutSection, indicator_of_mem hr, image_eq_zero_of_notMem_tsupport hr', zero_smul,
        map_zero]
  · rw [cutSection, indicator_of_notMem hx, map_zero]
  · have e := hl.2.2.2.2 r hr
    rw [cutSection, cutSection, indicator_of_mem (hl.2.2.1 hr), indicator_of_mem (hl.2.1 hr), e]
    by_cases ht : A.chart i r ∈ T
    · have h1 := h.isRegularPoint (hl.2.1 hr) ht
      have h2 := h.isRegularPoint (hl.2.2.1 hr) (e.symm ▸ ht)
      rw [← h.turn_eq h1.1 h2.1 e.symm ht, ← map_smul]
      exact skewOf_quaternionTurn (P.isRotation _ _ _ _ h1 h2 e.symm) _
    · rw [image_eq_zero_of_notMem_tsupport fun h => ht (hχT h), zero_smul, zero_smul, map_zero,
        zero_mul, mul_zero]

private theorem covDeriv_cutSection (hT : IsOpen T) (hB : P.IsConnection B) (hc : Carries τ B B)
    {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (ht : A.chart i x ∈ T)
    (hχ : χ =ᶠ[𝓝 (A.chart i x)] fun _ => 1) : covDeriv B (cutSection A χ θ) i x = 0 := by
  funext μ
  have hd := (A.isOpen_domain i).mem_nhds hx
  have h0 := (A.continuousOn_chart i).continuousAt hd
  have h1 : cutSection A χ θ i =ᶠ[𝓝 x] fun r => skewOf (θ i r) := by
    filter_upwards [hd, h0.eventually hχ] with r hr hr'
    rw [cutSection, indicator_of_mem hr, hr', one_smul]
  have h2 := (h.contDiffAt hx ht).differentiableAt (by simp)
  have h3 := fderiv_of_lifts h2 (by
    filter_upwards [hd, h0.eventually_mem (hT.mem_nhds ht)] with r hr hr'
    exact h.liftsRotation hr hr') (hB.2.2.1 i x μ) (hc i x hx μ)
  have h4 : pderiv μ (cutSection A χ θ i) x = skewOf (pderiv μ (θ i) x) := by
    rw [pderiv, h1.fderiv_eq]
    exact congrArg (fun L : Coord n →L[ℝ] End3 => L (EuclideanSpace.single μ 1))
      (skewOf.hasFDerivAt.comp x h2.hasFDerivAt).fderiv
  have h5 := skewOf_spinValue (hB.2.2.1 i x μ)
  rw [covDeriv, h4, h1.eq_of_nhds, ← h5, pderiv, h3,
    ← FurtherProofs.InstantonKnot.skewOf_lie, ← map_add, Ring.lie_def, sub_add_sub_cancel,
    sub_self, map_zero]
  rfl

end IsLiftOver

end Lift

section Identity

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {B : FrameOneForm A} {τ : FrameZeroForm A}
  (hτ : P.IsBundleIso P τ) (hB : P.IsConnection B) (hc : Carries τ B B)
  (hA : ∀ i, Convex ℝ (A.domain i))
include hτ hB hc hA

/-- An automorphism of a connection is the identity in a chart if it is so at one point. -/
private theorem eq_one_of_mem {i : A.Index} {x y : Coord n} (hx : x ∈ A.domain i)
    (hy : y ∈ A.domain i) (h : τ i x = 1) : τ i y = 1 := by
  let f (z : Coord n) : End3 := τ i z - 1
  have hf {z} (hz : z ∈ A.domain i) : DifferentiableAt ℝ f z :=
    (((hτ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)).sub_const 1
  have h1 {z} (hz : z ∈ A.domain i) (μ) : covAt (B i) μ f z = 0 := by
    have h2 : pderiv μ f z = pderiv μ (τ i) z :=
      congrArg (fun L : Coord n →L[ℝ] End3 => L (EuclideanSpace.single μ 1)) (fderiv_sub_const 1)
    have h3 := hc i z hz μ
    rw [covAt, h2, mul_sub, sub_mul, h3, mul_one, one_mul]
    abel
  have h2 : (A.domain i).EqOn (fderiv ℝ fun z => innerEnd (f z) (f z)) 0 := fun z hz =>
    ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun μ => by
      have h3 := pderiv_innerEnd (hB.2.2.1 i z μ) (hf hz) (hf hz)
      rw [h1 hz, innerEnd_comm (f z), show innerEnd 0 (f z) = 0 from map_zero (innerEndLeft (f z)),
        add_zero] at h3
      simpa [pderiv] using h3)
  have h3 (k : Fin 3) : DifferentiableOn ℝ (fun z => f z (EuclideanSpace.single k 1))
      (A.domain i) := fun z hz =>
    ((hf hz).clm_apply (differentiableAt_const _)).differentiableWithinAt
  have h4 := (A.isOpen_domain i).is_const_of_fderiv_eq_zero (hA i).isPreconnected (by
    simp only [innerEnd, div_eq_mul_inv]
    exact (DifferentiableOn.fun_sum fun k _ => (h3 k).inner ℝ (h3 k)).mul_const _) h2 hy hx
  refine sub_eq_zero.1 (innerEnd_self_eq_zero (h4.trans ?_))
  simp [f, h, innerEnd]

/-- An automorphism of a connection is the identity if it is so at one point of each component. -/
private theorem eq_one_of_connectedComponent (h : ∀ m : M, ∃ m' ∈ connectedComponent m, ∃ i,
    ∃ x ∈ A.domain i, A.chart i x = m' ∧ τ i x = 1) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : τ i x = 1 := by
  let G : Set A.Index := {i | ∀ x ∈ A.domain i, τ i x = 1}
  have key {i j x y} (hi : i ∈ G) (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
      (e : A.chart i x = A.chart j y) : j ∈ G := by
    have hd := (A.isOpen_domain i).mem_nhds hx
    have h1 := ((A.continuousOn_chart i).continuousAt hd).eventually_mem
      ((A.isOpen_image j _ (A.isOpen_domain j) subset_rfl).mem_nhds ⟨y, hy, e.symm⟩)
    have := neBot_isFree (A.axes i) x
    obtain ⟨r, hf, hr, s, hs, e'⟩ := this.nonempty_of_mem
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Filter.inter_mem hd h1)))
    have hri : A.IsRegularPoint i r := ⟨hr, hf⟩
    have hrs := isRegularPoint_of_chart_eq hri hs e'.symm
    have h2 := hτ.2.2 _ _ _ _ hri hrs e'.symm
    rw [hi r hr, mul_one] at h2
    refine fun z hz => eq_one_of_mem hτ hB hc hA hs hz ?_
    have h3 := mul_star_of_isRotation (P.isRotation _ _ _ _ hri hrs e'.symm)
    rw [← mul_one (τ j s), ← h3, ← mul_assoc, ← h2, h3]
  let O : Set M := ⋃ i ∈ G, A.chart i '' A.domain i
  have hO : IsClopen O := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun m hm => ?_),
      isOpen_biUnion fun i _ => A.isOpen_image i _ (A.isOpen_domain i) subset_rfl⟩
    obtain ⟨j, y, hy, rfl⟩ := A.exists_chart m
    filter_upwards [(A.isOpen_image j _ (A.isOpen_domain j) subset_rfl).mem_nhds ⟨y, hy, rfl⟩]
      with m' ⟨z, hz, hz'⟩ hm'
    obtain ⟨i, hi, r, hr, e⟩ := mem_iUnion₂.1 hm'
    exact hm (mem_biUnion (key hi hr hz (e.trans hz'.symm)) ⟨y, hy, rfl⟩)
  obtain ⟨_, hm', j, y, hy, rfl, h1⟩ := h (A.chart i x)
  have h2 : A.chart j y ∈ O :=
    mem_biUnion (show j ∈ G from fun z hz => eq_one_of_mem hτ hB hc hA hy hz h1) ⟨y, hy, rfl⟩
  obtain ⟨k, hk, z, hz, e⟩ := mem_iUnion₂.1 (hO.connectedComponent_subset h2
    ((connectedComponent_eq hm').subset mem_connectedComponent))
  exact key hk hz hx e x hx

end Identity

section Irreducible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M] {S R T : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A} {τ : FrameZeroForm A}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  (hB : P.IsConnection B)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem toForm_eq_zero {b : FrameOneForm A} {p : Bifold A}
    (hb : b (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) = 0) :
    toForm g hA b p = 0 := PiLp.ext fun j => by
  refine (toForm_over g hA (overForm b) (lift p) j).trans
    ((congrArg spinValue ((formValue_over _ _ _).trans (Finset.sum_eq_zero fun μ _ => ?_))).trans
      (map_zero spinCLM))
  rw [show overForm b (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) μ = 0 from
    congrFun hb μ]
  exact smul_zero (M := ℝ) (A := End3) _

/-- An automorphism with quaternions over it is the identity where the connection is irreducible. -/
private theorem IsLiftOver.eq_one {θ : A.Index → Coord 3 → ℍ[ℝ]} (h : IsLiftOver P τ T θ)
    (hT : IsOpen T) (hc : Carries τ B B) (hRT : R ⊆ T)
    (hi : (quaternionBundle g ho hA hB).IsIrreducibleOver R 0) {m : M} (hm : m ∈ R) :
    ∃ i, ∃ x ∈ A.domain i, A.chart i x = m ∧ τ i x = 1 := by
  let f : Bifold A → ℍ[ℝ] := toSection fun i x => skewOf (θ i x)
  have h0 (m : M) (hm : m ∈ T) : ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ T ∧
      χ =ᶠ[𝓝 m] fun _ => 1 := by
    obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) m).mem_iff.1
      (hT.mem_nhds hm)
    exact ⟨χ, χ.contMDiff, hχ, χ.eventuallyEq_one⟩
  have h1 (p : Bifold A) (hp : p ∈ R) : (quaternionBundle g ho hA hB).IsSmoothAt f p ∧
      (f p).re = 0 ∧ (quaternionBundle g ho hA hB).covForm 0 f p = 0 := by
    obtain ⟨χ, hχ, hχT, hχ1⟩ := h0 p (hRT hp)
    have h2 := h.isZeroForm_cutSection hχ hχT
    have h3 : f =ᶠ[𝓝 p] toSection (cutSection A χ θ) := by
      filter_upwards [hχ1] with q hq
      rw [toSection, cutSection, indicator_of_mem (Over.coord_mem _), chart_coord, proj_lift,
        show χ q = 1 from hq, one_smul]
      rfl
    refine ⟨((isSmooth_toSection g ho hA hB h2).isSmoothAt p).congr_of_eventuallyEq h3,
      re_toSection _ _, ?_⟩
    have h4 := congrFun (covForm_toSection g ho hA hB hB h2) p
    rw [toForm_sub, sub_self] at h4
    refine Eq.trans (PiLp.ext fun i => ?_) (h4.trans (toForm_eq_zero g hA
      (h.covDeriv_cutSection hT hB hc (Over.coord_mem _) ?_ ?_)))
    · rw [FurtherProofs.Orbifold.QuaternionBundle.covForm_apply,
        FurtherProofs.Orbifold.QuaternionBundle.covForm_apply,
        FurtherProofs.Orbifold.MetricBundle.deriv_congr_of_eventuallyEq h3, h3.eq_of_nhds]
    · rw [chart_coord, proj_lift]
      exact hRT hp
    · rw [chart_coord, proj_lift]
      exact hχ1
  have h2 : f m = 0 := hi f h1 m hm
  set y : Over A := lift m
  have hy : A.chart y.index y.coord = m := (chart_coord y).trans (proj_lift (X := Bifold A) m)
  have h3 : skewOf (θ y.index y.coord) = 0 := by
    rw [← skewOf_spinValue (star_skewOf _)]
    exact (congrArg skewOf h2).trans (map_zero _)
  have h4 := h.liftsRotation y.coord_mem (hy ▸ hRT hm)
  refine ⟨_, _, y.coord_mem, hy, ContinuousLinearMap.ext fun v => imQuaternion_injective ?_⟩
  have h5 := imQuaternion_skewOf (θ y.index y.coord) v
  rw [h3] at h5
  have h6 : θ y.index y.coord * imQuaternion v = imQuaternion v * θ y.index y.coord :=
    sub_eq_zero.1 (h5.symm.trans (map_zero imQuaternionCLM))
  rw [h4.2, h6, mul_assoc, (unit_mul_star h4.1).1, mul_one]
  rfl

/-- **Automorphisms of an irreducible connection** which lift to determinant one over a region in
each component are the identity. -/
theorem eq_one_of_isCompatible (hτ : P.IsBundleIso P τ) (h : Carries τ B B) {R' : Set M}
    {L : SpinLift P R'} (hL : L.IsCompatible L T τ) (hT : IsOpen T) (hRT : R ⊆ T ∩ R')
    (hR0 : ∀ x, (R ∩ connectedComponent x).Nonempty)
    (hi : (quaternionBundle g ho hA hB).IsIrreducibleOver R 0) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) : τ i x = 1 := by
  have hT' := hT.inter (isOpen_of_spinLift L)
  obtain ⟨θ, hθ⟩ := exists_isLiftOver (T := T ∩ R') hτ hT' inter_subset_right
    (BifoldConnection.isCompatible_mono inter_subset_left hL)
  refine eq_one_of_connectedComponent hτ hB h hA (fun m => ?_) hx
  obtain ⟨m', hm, hm'⟩ := hR0 m
  exact ⟨m', hm', hθ.eq_one g ho hA hB hT' h hRT hi hm⟩

end Irreducible

end FurtherProofs.Orbifold.Official
