/-
The canonical grading modulo two exists, is unique and is a grading.
-/
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.InstantonFloer.Admissible.CarriedFramings
import Canon.Lemmas.InstantonFloer.Admissible.RelativeParity
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ReducibleFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CurveLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedExistence

/-!
# The canonical grading is a grading

Each admissible bundle has reducible connections.  The canonical degree of a generator is the sum of
one and the indices of framings of its operator and of that of a reducible connection, on any
bundle.  So it does not depend on the choice of the reducible connection.

The index of a framing of the operator of a connection is the spectral flow from an operator which
commutes with a complex structure.  So the indices for two connections differ, modulo two, by the
index of the linearised equation along any path between them.

## Main results

* `FurtherProofs.InstantonKnot.Official.even_sub_of_hasIndex`: the indices.
* `FurtherProofs.InstantonKnot.eq_intCast_of_isCanonicalParity`: the canonical degree.
* `FurtherProofs.InstantonKnot.exists_isCanonicalParity`,
  `FurtherProofs.InstantonKnot.isCanonicalParity_unique`: there is one canonical grading.
* `FurtherProofs.InstantonKnot.isParity_of_isCanonicalParity`: it is a grading.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_comm isSymmetric_complexPart)
open InstantonFloer.Admissible
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B α β : FrameOneForm A} (hB : P.IsConnection B) {w : Set M} [MeasurableSpace M] [BorelSpace M]
  (π : InstantonWeb.Perturbation A univ w) {L : SpinLift P (univ \ (∅ ∪ w))}
  {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} {C : ℝ → FrameOneForm A}
  {Q Q' : Set (FramePairPath A → ℝ)}

/-- **The indices of framings** at the ends of a path of connections differ by the index along the
path, modulo two. -/
theorem even_sub_of_hasIndex (hS : IsTermOf g ho hA π L hB S) (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (h : IsConstantAtEnds C α β) (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β) {n : ℤ}
    (hn : HasIndex g π L C n) {b b' : Border (FramePairPath A) (FramePairPath A)}
    (hb : b.IsFraming (endOperator ξ π L α) (weightedSections P) (weightedSections P) Q)
    (hb' : b'.IsFraming (endOperator ξ π L β) (weightedSections P) (weightedSections P) Q') :
    Even ((b'.n : ℤ) - b'.m - (b.n - b.m) - n) :=
  (isSliceFlow_of_hasIndex hS hC hs h hα hβ hnα hnβ hn).even_sub
    (quaternionBundle (I := I) g ho hA hB).isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol (S.isSymmetric_hessian _) (S.isSymmetric_hessian _)
    (isSymmetric_complexPart (inner_fieldEnd ho hA ξ hB) (S.isSymmetric_hessian _))
    (isSymmetric_complexPart (inner_fieldEnd ho hA ξ hB) (S.isSymmetric_hessian _))
    (bijective_hessian hS hα hnα).2 (bijective_hessian hS hβ hnβ).2 (fieldEnd_fieldEnd ho hA ξ hB)
    (inner_fieldEnd ho hA ξ hB) (complexPart_comm (fieldEnd_fieldEnd ho hA ξ hB))
    (complexPart_comm (fieldEnd_fieldEnd ho hA ξ hB))
    (eventually_isSliceFlow_of_isFraming ho hA ξ hB π hS hα _ hb)
    (eventually_isSliceFlow_of_isFraming ho hA ξ hB π hS hβ _ hb')

end Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

/-- **Reducible connections exist** on each admissible bundle. -/
theorem exists_isReducible (c : MarkedConnection a.atlas univ w) :
    ∃ θ, IsReducible c.bundle θ := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hA (i : a.atlas.Index) := (a.isPositive i).1
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  obtain ⟨P, hP⟩ := Official.exists_isLineOf o hw
  obtain ⟨s, hs⟩ := (hP.isOfLine a.metric a.isOriented hA c hw
    (by rw [symmDiff_self]; exact boundsModTwo_empty)).exists_isUnitSection
  obtain ⟨b, hb, hs⟩ := hs.exists_isParallelUnit
  refine ⟨_, (Official.isReducible_iff (g := a.metric) a.isOriented hA c.isConnection
    (isConnection_add c.isConnection
      (Official.isOneForm_ofForm a.metric a.isOriented hA c.isConnection hb.1))).2 ⟨s, ?_⟩⟩
  rwa [add_sub_cancel_left, Official.toForm_ofForm a.metric a.isOriented hA _ hb.2]

variable {d : OrientationData a} {ε ε' : a.CriticalClass → ZMod 2}

/-- **The canonical degree in terms of framings**: it is the sum of one and the indices of framings
of the operators of the generator and of a reducible connection on any bundle. -/
theorem eq_intCast_of_isCanonicalParity (hε : IsCanonicalParity d ε) (c : a.toWebData.CriticalPoint)
    {ξ : UnitField a.metric} {b b₀ : Border (FramePairPath a.atlas) (FramePairPath a.atlas)}
    (hb : IsFraming c.1.bundle (endOperator ξ a.perturbation c.1.spin c.1.form) b)
    {P : BifoldBundle a.atlas} {θ : FrameOneForm a.atlas} (hθ : IsReducible P θ) {w' : Set M}
    {L : SpinLift P (univ \ (∅ ∪ w'))}
    (hb₀ : IsFraming P (endOperator ξ ([] : InstantonWeb.Perturbation a.atlas univ w') L θ) b₀) :
    ε (Quot.mk _ c) = ((1 + (b.n - b.m) + (b₀.n - b₀.m) : ℤ) : ZMod 2) := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hA (i : a.atlas.Index) := (a.isPositive i).1
  obtain ⟨θ', hθ', h⟩ := hε (Quot.mk _ c)
  obtain ⟨τ, hτ⟩ := (criticalClass_eq_iff _ _ _).1 (d.representative (Quot.mk _ c)).2.symm
  obtain ⟨b', hb'⟩ := Official.exists_isFraming_endOperator a.isOriented hA ξ
    (π := ([] : InstantonWeb.Perturbation a.atlas univ w)) (L := (d.rep (Quot.mk _ c)).spin) hθ'.1
  have h1 := isFraming_transport_conjugate a.isOriented hA ξ a.perturbation c.1.isConnection
    (d.rep (Quot.mk _ c)).isConnection hτ.1 hτ.2.1 hτ.2.2 hb
  obtain ⟨δ, ⟨n, hn, e⟩, h2⟩ := (h.and (Official.eventually_even_of_isSpectralFlow a.isOriented hA
    hθ'.1 (d.rep (Quot.mk _ c)).isConnection
    (Supplements.isGoodOver a.isGood _ (d.representative (Quot.mk _ c)).1.2).1 h1 hb')).exists
  have h3 := Official.even_of_isReducible a.isOriented hA hθ' hθ hb' hb₀
  have h4 : Even (n + (b'.n - b'.m) - (b.n - b.m)) := by
    obtain ⟨_, _, _, _, _⟩ := b
    exact h2 n hn
  rw [e, ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨r, hr⟩ := h3
  obtain ⟨s, hs⟩ := h4
  exact ⟨r - s, by push_cast; linarith⟩

/-- **The canonical grading modulo two exists.** -/
theorem exists_isCanonicalParity (d : OrientationData a) : ∃ ε, IsCanonicalParity d ε := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hA (i : a.atlas.Index) := (a.isPositive i).1
  choose θ hθ using fun x => exists_isReducible (d.rep x)
  have key {P : BifoldBundle a.atlas} (π : InstantonWeb.Perturbation a.atlas univ w)
      (L : SpinLift P (univ \ (∅ ∪ w))) {α : FrameOneForm a.atlas} (hα : P.IsConnection α) :=
    Official.exists_isFraming_endOperator a.isOriented hA d.field (π := π) (L := L) hα
  choose b hb using fun x => key a.perturbation (d.rep x).spin (d.rep x).isConnection
  choose b₀ hb₀ using fun x => key [] (d.rep x).spin (hθ x).1
  refine ⟨fun x => ((1 + ((b x).n - (b x).m - ((b₀ x).n - (b₀ x).m)) : ℤ) : ZMod 2),
    fun x => ⟨θ x, hθ x, ?_⟩⟩
  filter_upwards [Official.eventually_even_of_isSpectralFlow a.isOriented hA (hθ x).1
    (d.rep x).isConnection (Supplements.isGoodOver a.isGood _ (d.representative x).1.2).1 (hb x)
    (hb₀ x)] with δ h
  obtain ⟨n, hn⟩ := Official.exists_isSpectralFlow (g := a.metric) (π := a.perturbation)
    (L := (d.rep x).spin) a.isOriented hA (hθ x).1 (d.rep x).isConnection δ
  obtain ⟨r, hr⟩ := h n hn
  exact ⟨n, hn, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨r, by push_cast; linarith⟩⟩

/-- **The canonical grading modulo two is unique**, for all orientations of the generators. -/
theorem isCanonicalParity_unique {d' : OrientationData a} (h : IsCanonicalParity d ε)
    (h' : IsCanonicalParity d' ε') : ε = ε' := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hA (i : a.atlas.Index) := (a.isPositive i).1
  funext x
  obtain ⟨c, rfl⟩ := Quot.exists_rep x
  obtain ⟨θ, hθ⟩ := exists_isReducible c.1
  obtain ⟨b, hb⟩ := Official.exists_isFraming_endOperator a.isOriented hA d.field
    (π := a.perturbation) (L := c.1.spin) c.1.isConnection
  obtain ⟨b₀, hb₀⟩ := Official.exists_isFraming_endOperator a.isOriented hA d.field
    (π := ([] : InstantonWeb.Perturbation a.atlas univ w)) (L := c.1.spin) hθ.1
  rw [eq_intCast_of_isCanonicalParity h c hb hθ hb₀, eq_intCast_of_isCanonicalParity h' c hb hθ hb₀]

/-- **The canonical grading modulo two is the same** for all orientations of the generators. -/
theorem isCanonicalParity_iff {d' : OrientationData a} :
    IsCanonicalParity d ε ↔ IsCanonicalParity d' ε := by
  have key {d d' : OrientationData a} (h : IsCanonicalParity d ε) : IsCanonicalParity d' ε := by
    obtain ⟨ε', h'⟩ := exists_isCanonicalParity d'
    rwa [isCanonicalParity_unique h h']
  exact ⟨key, key⟩

/-- **The canonical grading modulo two is a grading.** -/
theorem isParity_of_isCanonicalParity (hε : IsCanonicalParity d ε) : d.IsParity ε := by
  rintro x y p ⟨C, τ, n, hC, hs, hcon, ⟨hβ, hiso⟩, hn, rfl⟩
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  borelize M
  have hA (i : a.atlas.Index) := (a.isPositive i).1
  set c := (d.representative x).1
  let c' : a.toWebData.CriticalPoint := ⟨⟨c.1.bundle, C 1, hβ, c.1.spin, c.1.isMarking⟩,
    mem_criticalSet_of_isIso a.metric a.perturbation hiso (d.representative y).1.2⟩
  have hy : (Quot.mk _ c' : a.CriticalClass) = y :=
    ((criticalClass_eq_iff _ (d.representative y).1 c').2 ⟨τ, hiso⟩).symm.trans
      (d.representative y).2
  have key (π : InstantonWeb.Perturbation a.atlas univ w) {α : FrameOneForm a.atlas}
      (hα : c.1.bundle.IsConnection α) := Official.exists_isFraming_endOperator a.isOriented hA
    d.field (π := π) (L := c.1.spin) hα
  obtain ⟨θ, hθ⟩ := exists_isReducible c.1
  obtain ⟨b₀, hb₀⟩ := key [] hθ.1
  obtain ⟨b, hb⟩ := key a.perturbation c.1.isConnection
  obtain ⟨b', hb'⟩ := key a.perturbation hβ
  obtain ⟨S, hS⟩ := Official.exists_isTermOf (I := 𝓡 3) a.metric a.isOriented hA a.perturbation
    c.1.spin c.1.isConnection
  obtain ⟨r, hr⟩ := Official.even_sub_of_hasIndex a.isOriented hA d.field c.1.isConnection
    a.perturbation hS hC hs hcon c.1.isConnection hβ (Supplements.isGoodOver a.isGood c.1 c.2).1
    (Supplements.isGoodOver a.isGood c'.1 c'.2).1 hn
    ((Official.isFraming_endOperator_iff a.isOriented hA d.field c.1.isConnection).1 hb).2
    ((Official.isFraming_endOperator_iff a.isOriented hA d.field hβ).1 hb').2
  rw [← hy, ← (d.representative x).2, eq_intCast_of_isCanonicalParity hε c' hb' hθ hb₀,
    eq_intCast_of_isCanonicalParity hε c hb hθ hb₀, ← Int.cast_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-r, by push_cast; linarith⟩

end FurtherProofs.InstantonKnot
