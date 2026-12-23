/-
Numbers of solutions over an orbifold with ends as numbers of solutions on a bordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Realised
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CopiedData
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedSums
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsCount
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# Numbers of solutions over an orbifold with ends

The four-orbifold of a bordism is modelled on the product of a line and a three-dimensional space.
Let it be identified with another four-orbifold with ends, which may have another model.  Then
numbers of solutions over that orbifold are numbers of solutions on the bordism.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsRealisedBy.isCounted`: the solutions can be counted.
* `FurtherProofs.Orbifold.Bordism.IsRealisedBy.isOrbitCount`: **the numbers of solutions**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Identification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- **Identifications of bundles** are equivalences. -/
private theorem isEquivalence {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M'] {n : ℕ}
    {T : MetricFrame I M n} {T' : MetricFrame I' M' n} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph M' M}
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hs : j.source = univ)
    (ht : j.target = univ) :
    F'.IsEquivalence F j (fun _ => .refl ℝ ℍ[ℝ]) ∅ where
  source_eq := hs
  target_eq := ht
  isPositive := hj.toIsIdentification.isPositive
  isCovered := hj.isCovered
  map_mul _ _ _ := rfl
  isCompact := isCompact_empty
  isIdentification := by simpa using hj
  lift_eq _ := rfl

/-- All perturbations live on the whole orbifold. -/
private theorem isWithin_univ [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} (P : Perturbation F) : P.IsWithin univ :=
  ⟨subset_univ _, fun h _ _ => congrFun (congrArg _ ((eqOn_univ _ _).1 h)) _⟩

end Identification

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {Y : Bordism N N'}
  {G : ∀ i, (N i).Symmetry} {G' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {V : F.Ends (slice N N') (endSign ι κ)}

/-- Solutions modulo automorphisms, with signs which belong to a two-form, can be counted, and their
numbers are sums over the limits of the solutions. -/
private theorem isCounted_and_eq [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {P : Family F Unit} (hP : P.metric () = 1)
    (hR : P.IsRegularOver V (fun _ _ => ()) univ 0)
    (hG : (1, P.term ()) ∈ F.commutingData (V.symmetries (groups G G')))
    (hM : HasIndexStep 4 I M ∧
      ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < V.time y)
    {w : F.TwoForm} {o : ∀ x, P.Signs (V.withLimits x)} (ho : IsCoherent r r' P o)
    (ho' : V.IsOrientedBy (normalSigns G G') (Sum.elim r r') w o)
    {τ : Unit × (M → FormSpace) → ℤ} (hτ : ∀ x, ∀ A ∈ V.withLimits x,
      τ ((), A) = (o x).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A)))
    (s : ∀ e, (slice N N' e).Orbit (groups G G' e)) :
    ((P.problem fun _ _ => ()).coarsen (F.AreSymmetric (V.symmetries (groups G G')))).IsCounted
        {z | z.2 ∈ V.withOrbits (groups G G') s} τ ∧
      F.orbitNumber (V.symmetries (groups G G')) (P.problem fun _ _ => ())
          {z | z.2 ∈ V.withOrbits (groups G G') s} τ =
        V.orbitSum (groups G G') (fun x => (P.problem fun _ _ => ()).number
          {z | z.2 ∈ V.withLimits x ∧ z.1 ∈ univ} (o x).sgn / V.hiddenOrder) s := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have hS : ∀ e, (slice N N' e).IsSymmetryGroup (groups G G' e) :=
    Sum.rec (fun i => (G i).isSymmetryGroup) fun k => (G' k).isSymmetryGroup
  have hN (e : ι ⊕ κ) : (slice N N' e).IsMorse := (Sum.elim N N' e).isMorse
  have hf (x) : (P.problem fun _ _ => ()).IsCounted {z | z.2 ∈ V.withLimits x ∧ z.1 ∈ univ} τ := by
    have h := hR.isCounted le_rfl hN hM.1 hM.2 (by simp [Module.finrank_zero_of_subsingleton])
      (ho.isInvariant x)
    refine ⟨fun z hz z' hz' h1 h2 hr => ?_, h.exists_finset⟩
    obtain ⟨h3, h4⟩ := h.eq_of_isGaugeEquivalent z hz z' hz' h1 h2 hr
    exact ⟨h3, (hτ x z.2 hz.2.1).trans (h4.trans (hτ x z'.2 hz'.2.1).symm)⟩
  have hσ (l : Unit) (A B : M → FormSpace) (hA : (P.problem fun _ _ => ()).IsSolution (l, A))
      (hr : (P.problem fun _ _ => ()).IsRegular (l, A)) : (∃ x, A ∈ V.withLimits x) →
        F.AreSymmetric (V.symmetries (groups G G')) A B → τ (l, A) = τ (l, B) := by
    rintro ⟨x, hx⟩ hAB
    obtain ⟨y, hy⟩ : ∃ y, B ∈ V.withLimits y := by
      obtain ⟨U, hU, b, h, rfl⟩ := hAB
      obtain ⟨p, -, hp⟩ := QuaternionBundle.Ends.exists_permutations
        (fun e => (hS e).isUniformGroup) hU
      exact ⟨_, hp b h x A hx⟩
    rw [hτ x A hx, hτ y B hy]
    exact ho'.sgn_eq_of_areSymmetric ho.isInvariant hR.isCylindrical ⟨(), hP⟩ (fun _ => hG)
      (fun e => (hN e).isRegular) hS
      (Sum.rec (fun i _ => (G i).isKeptBy) fun k _ => (G' k).isKeptBy) hA hr hx hy hAB
  have h1 := QuaternionBundle.Ends.orbitNumber_eq_orbitSum hS hN
    (fun U hU => hM.2 U (isClopenOnStrata hU)) (P := P) (fun _ => hG) (fun _ _ _ _ => rfl) (σ := τ)
    (V := univ) hσ hf s
  have h2 := QuaternionBundle.Ends.isCounted_withOrbits (fun e => (hS e).isUniformGroup) hN (P := P)
    (fun _ => hG) (fun _ _ _ _ => rfl) (σ := τ) (V := univ) hσ hf s
  simp only [mem_univ, and_true] at h1 h2 ⊢
  refine ⟨h2, h1.trans (congrArg (V.orbitSum _ · s) (funext fun x => congrArg (· / _) ?_))⟩
  classical exact finsum_congr fun c => ite_congr rfl (fun _ => hτ x _ c.out.2.2) fun _ => rfl

namespace IsRealisedBy

variable {j : OpenPartialHomeomorph Y.Space M} (hj : IsRealisedBy Y V j)
include hj

/-- The ends of the orbifold as ends of the bordism. -/
private abbrev model : Y.Model where
  frame := Y.frame
  bundle := Y.bundle
  agreesAlong := .refl _
  ends := V.carry hj.isIdentification.symm hj.target_eq hj.source_eq
  exists_incoming i := ⟨0, fun p hp => (congrArg j.symm (hj.incoming_eq i p
    (neg_zero (G := ℝ) ▸ hp)).symm).trans (j.left_inv (hj.source_eq ▸ mem_univ _))⟩
  exists_outgoing k := ⟨0, fun p hp => (congrArg j.symm (hj.outgoing_eq k p hp).symm).trans
    (j.left_inv (hj.source_eq ▸ mem_univ _))⟩

/-- The orders of the local groups, and the ends of the strata. -/
private theorem hasIndexStep_and_exists_time_pos : HasIndexStep 4 I M ∧
    ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < V.time y := by
  have e := isEquivalence hj.isIdentification hj.source_eq hj.target_eq
  refine ⟨⟨by norm_num, fun y => e.isPositive.hasOrderAt Y.hasIndexStep.hasOrder
    (hj.target_eq ▸ mem_univ _)⟩, fun U hU hne => ?_⟩
  obtain ⟨x, hx, h⟩ := hj.model.exists_time_pos (U := j ⁻¹' U) (hU.preimage fun x =>
    (e.isPositive x (hj.source_eq ▸ mem_univ x)).imp fun _ => And.left) (hne.preimage'
      fun y _ => ⟨_, e.apply_symm_apply y⟩)
  refine ⟨j x, hx, ?_⟩
  have hm (k : ι ⊕ κ) (t : ℝ) (y : (slice N N' k).Slice) (_ : 0 < endSign ι κ k * t) :
      j ((hj.model.ends.endAt k).map (t, y)) = (V.endAt k).map (t, y) := e.apply_symm_apply _
  have h' := e.max_time_eq hm le_rfl le_rfl x
  exact (lt_max_iff.1 ((lt_max_of_lt_right h).trans_eq h'.symm)).resolve_left (lt_irrefl _)

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {P : Family F Unit}

/-- **The equations** over the orbifold as equations on the bordism. -/
private theorem exists_family (hP : P.metric () = 1)
    (hs : ∃ R > 0, P.IsSlicedAfter V 0 R) (hR : P.IsRegularOver V (fun _ _ => ()) univ 0)
    (hG : (1, P.term ()) ∈ F.commutingData (V.symmetries (groups G G'))) :
    ∃ P' : Family Y.bundle Unit, P'.metric () = 1 ∧
      (∃ R > 0, P'.IsSlicedAfter hj.model.ends 0 R) ∧
      P'.IsRegularOver hj.model.ends (fun _ _ => ()) univ 0 ∧
      (1, P'.term ()) ∈ Y.bundle.commutingData (hj.model.ends.symmetries (groups G G')) ∧
      (isEquivalence hj.isIdentification hj.source_eq hj.target_eq).IsImage
        (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) := by
  have e := isEquivalence hj.isIdentification hj.source_eq hj.target_eq
  have hm (k : ι ⊕ κ) (t : ℝ) (y : (slice N N' k).Slice) (_ : 0 < endSign ι κ k * t) :
      j ((hj.model.ends.endAt k).map (t, y)) = (V.endAt k).map (t, y) := e.apply_symm_apply _
  have hPw : P.IsWithin univ := ⟨isWithin_univ _, fun _ => isWithin_univ _⟩
  have hK (x : Y.Space) (hx : x ∈ (∅ : Set Y.Space)) : j x ∉ (univ : Set M) := hx.elim
  have hP1 (l x) : ((P.metric l).toFun x).PosDef :=
    congrArg (fun G => G.toFun x) hP ▸ Matrix.PosDef.one
  have hPm (l x) := Family.metric_carry hPw e isClosed_univ hK (l := l) (notMem_empty x) (hP1 l _)
  have hI := Family.isImage_carry hPw e isClosed_univ hK hP1 (c := fun _ _ => ())
    (c' := fun _ _ => ()) fun _ _ => rfl
  refine ⟨P.carry hPw e isClosed_univ hK, (MetricFrame.Stretch.mk.injEq ..).mpr (funext fun x =>
    (hPm () x).trans (congrArg (fun G => G.toFun (j x)) hP)), hs.imp fun R h => ⟨h.1, fun l => ?_⟩,
      ?_, fun U' hU' b' h' => ?_, hI⟩
  · obtain ⟨η, Ω, t, S, J', h1, h2, h3⟩ := h.2 l
    exact ⟨η, j ⁻¹' Ω, fun k => t k ∘ j, fun k => j ⁻¹' S k, J',
      e.isProductSystem_ends (fun x hx => hx.elim) hm (fun x _ => hPm l x) h1,
      e.isSliced (fun A hA => e.carryTerm_carry isClosed_univ hK hPw.fixedTerm hA) h2,
      e.isSliced (fun A hA => Family.term_carry hPw e isClosed_univ hK hA l) h3⟩
  · have h (x k) := hI.isRegularTo_inter_iff (fun _ => continuous_of_discreteTopology)
      (fun _ => continuous_of_discreteTopology) hm (x := x) (k := k) (L := closure univ)
    exact ⟨hR.isCylindrical.carry hPw e isClosed_univ hK hm,
      Y.bundle.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const, hR.isOpen,
      hR.isCompact_closure, fun x => (h x 0).2 (hR.isRegularTo x),
      fun x => (h x (-1)).2 (hR.isRegularTo_neg x), by simp⟩
  · obtain ⟨U, hU, ⟨b, h⟩, hUU⟩ := e.exists_isTurn_symm hm hU' h'
    exact Family.keeps_carry hPw e isClosed_univ hK h' hUU (hG U hU b h)

/-- **The solutions over an orbifold** modulo automorphisms can be counted. -/
theorem isCounted [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (hP : P.metric () = 1)
    (hR : P.IsRegularOver V (fun _ _ => ()) univ 0)
    (hG : (1, P.term ()) ∈ F.commutingData (V.symmetries (groups G G'))) {w : F.TwoForm}
    {o : ∀ x, P.Signs (V.withLimits x)} (ho : IsCoherent r r' P o)
    (ho' : V.IsOrientedBy (normalSigns G G') (Sum.elim r r') w o)
    {τ : Unit × (M → FormSpace) → ℤ} (hτ : ∀ x, ∀ A ∈ V.withLimits x,
      τ ((), A) = (o x).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A)))
    (s : ∀ e, (slice N N' e).Orbit (groups G G' e)) :
    ((P.problem fun _ _ => ()).coarsen (F.AreSymmetric (V.symmetries (groups G G')))).IsCounted
      {z | z.2 ∈ V.withOrbits (groups G G') s} τ :=
  (isCounted_and_eq hP hR hG hj.hasIndexStep_and_exists_time_pos ho ho' hτ s).1

omit [T2Space M] in
/-- The self-dual parts of a two-form on the orbifold and on the bordism. -/
private theorem toFun_eq {w : F.TwoForm}
    {θ : Y.OrientingForm G G'} (hθ : w.IsPartOf Y.frame j.symm θ.toFun) {w' : Y.bundle.TwoForm}
    (hw' : w'.IsPartOf Y.frame (.refl Y.Space) θ.toFun) (y : M) :
    w.toFun y = w'.toFun (j.symm y) := by
  have h := hj.isIdentification.symm.toIsIdentification
  have hy : y ∈ j.symm.source := hj.target_eq.symm.subset (mem_univ y)
  obtain ⟨b, hb, h1⟩ := hθ y hy
  obtain ⟨b', hb', h2⟩ := hw' (j.symm y) (mem_univ _)
  have h3 := (h.isPulledBackAt (a := fun _ => b') hy).trans hb'
  rw [OpenPartialHomeomorph.trans_refl] at h3
  exact hb.eq_of_norm_eq_one h3 h.isPositive θ.isOrientingForm (w.norm_eq_one y)
    (w'.norm_eq_one _) h1 h2

/-- **Numbers of solutions over an orbifold** are numbers of solutions on a bordism. -/
theorem isOrbitCount [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (hr : Injective r)
    (hr' : Injective r') (hP : P.metric () = 1) (hs : ∃ R > 0, P.IsSlicedAfter V 0 R)
    (hR : P.IsRegularOver V (fun _ _ => ()) univ 0)
    (hG : (1, P.term ()) ∈ F.commutingData (V.symmetries (groups G G'))) {w : F.TwoForm}
    {θ : Y.OrientingForm G G'} (hθ : w.IsPartOf Y.frame j.symm θ.toFun)
    {o : ∀ x, P.Signs (V.withLimits x)} (ho : IsCoherent r r' P o)
    (ho' : V.IsOrientedBy (normalSigns G G') (Sum.elim r r') w o)
    {τ : Unit × (M → FormSpace) → ℤ} (hτ : ∀ x, ∀ A ∈ V.withLimits x,
      τ ((), A) = (o x).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A))) :
    Y.IsOrbitCount r r' θ fun s t => F.orbitNumber (V.symmetries (groups G G'))
      (P.problem fun _ _ => ()) {z | z.2 ∈ V.withOrbits (groups G G') (orbits s t)} τ := by
  have e := isEquivalence hj.isIdentification hj.source_eq hj.target_eq
  have hm (k : ι ⊕ κ) (t : ℝ) (y : (slice N N' k).Slice) (_ : 0 < endSign ι κ k * t) :
      j ((hj.model.ends.endAt k).map (t, y)) = (V.endAt k).map (t, y) := e.apply_symm_apply _
  obtain ⟨P', h1, h2, h3, h4, hI⟩ := hj.exists_family hP hs hR hG
  obtain ⟨w', hw', hwW'⟩ := θ.exists_isPartOf hj.model
  obtain ⟨b, hb, hbθ⟩ := e.symm.isPositive.exists_isPulledBackAt hj.target_eq θ.isOrientingForm
  have hT : T.IsPositive T (.refl M) :=
    F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
  have hw : w.IsPartOf T (.refl M) b := fun y _ => by
    obtain ⟨b', hb', h⟩ := hθ y (e.symm.mem_source y)
    exact ⟨b', .of_trans (j := j.symm) (by rwa [OpenPartialHomeomorph.refl_trans]) (hbθ y)
      (mem_univ y) hT e.symm.isPositive θ.isOrientingForm, h⟩
  have hwj : w'.IsPartOf T j b := fun x hx => by
    obtain ⟨b', hb', h⟩ := hw' x (mem_univ x)
    exact ⟨b', (hb'.congr (j' := j.trans j.symm) (by simp [hj.source_eq, hj.target_eq])
      (.of_forall fun x => e.symm_apply_apply x)).of_trans (hbθ _) hx e.isPositive
        e.symm.isPositive θ.isOrientingForm, h⟩
  obtain ⟨o', ho1, ho2, hn⟩ := hI.exists_isOrientedBy hR.isCylindrical h3.isCylindrical
    (fun _ _ _ _ => rfl) hm (fun k => (Sum.elim N N' k).isRegular) (eq_of_order_eq hr hr') hb hT hw
    (hwW'.imp fun R h k p hp => (hj.toFun_eq hθ hw' _).trans (h k p hp)) hwj hwW' ho ho'
  refine ⟨hr, hr', hj.model, w', P', o', h1, h2, h3, h4, hw', ho1, ho2, funext₂ fun s t => ?_⟩
  refine (isCounted_and_eq hP hR hG hj.hasIndexStep_and_exists_time_pos ho ho' hτ _).2.trans
    (Eq.trans ?_ (isCounted_and_eq h1 h3 h4 ⟨Y.hasIndexStep, fun _ => hj.model.exists_time_pos⟩
      ho1 ho2 (fun x A hA => ?_) _).2.symm)
  · rw [e.orbitSum_eq hm, e.hiddenOrder_eq hm]
    simp only [hn]
  · have h : ∃ y, A ∈ hj.model.ends.withLimits y := ⟨x, hA⟩
    obtain rfl : x = h.choose := QuaternionBundle.Ends.eq_of_mem_withLimits hA h.choose_spec
    exact dif_pos h

end IsRealisedBy

end Bordism

end FurtherProofs.Orbifold
