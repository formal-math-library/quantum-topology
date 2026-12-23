/-
Isomorphisms of bundles over a bifold with ends from those of their models.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Isomorphic
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ModelSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RelativeModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnGroup

/-!
# Isomorphic models

Two bundles over a bifold with cylindrical ends, which are the same on the ends, have models over
the orbifold.  If the models are isomorphic by a gauge transformation far out, then the bundles are
isomorphic, by unit sections far out.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.turn_pieceTurn`: isomorphisms over a piece.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isBundleIso_of_areIsomorphicAlong`
-/

open scoped Manifold Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.ParallelFrame (conjTurn)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul_apply)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {S : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ}
  {c : ℝ × M → W} {k : A'.Index → A.Index} {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- At a regular point the turn to the chosen point is a change of frames. -/
private theorem turnChosen_eq (P : BifoldBundle A) {i : A.Index} {x : Coord 4}
    (hx : A.IsRegularPoint i x) :
    turnChosen P i x = P.transition i (chosen i x).index x (chosen i x).coord := by
  obtain ⟨U, t, ht, hU, h2, h3⟩ := exists_isFrameChange_toChosen P hx.1
  rw [← h3, ht.apply_eq hU hx.2, h2]

omit [LindelofSpace W] [T2Space W] [Nonempty M] in
/-- The regular points of a piece. -/
private theorem IsPiece.isRegularPoint_timeCons (h : IsPiece g g' T c k) {q : ℝ × Bifold A'}
    (hq : q.1 ∈ T) (hS : q.2 ∉ S) : A.IsRegularPoint (k (Over.index (lift q.2 : Over A')))
      (timeCons q.1 (Over.coord (lift q.2 : Over A'))) :=
  ⟨h.timeCons_mem hq (Over.coord_mem _), by
    rw [h.axes_eq, GaugeAnalysis.WebProductCylinder.isFree_map]
    exact mem_regular_iff.1 ((lift_mem_regular_iff_notMem q.2).2 hS)⟩

/-- **Isomorphisms of bifold bundles** over a piece are given by those over the slices. -/
theorem IsPiece.turn_pieceTurn (h : IsPiece g g' T c k) (hτ : P.IsBundleIso Q τ)
    {q : ℝ × Bifold A'} (hq : q.1 ∈ T) (hS : q.2 ∉ S) (v : ℍ[ℝ]) :
    turn τ (h.map q) (pieceTurn P k q v) =
      pieceTurn Q k q (turn (fun i x => τ (k i) (timeCons q.1 x)) q.2 v) := by
  have hx := h.isRegularPoint_timeCons hq hS
  have hu := isRegularPoint_chosen hx
  have h1 (P : BifoldBundle A) := P.isRotation _ _ _ _ hx hu (chart_chosen _ _).symm
  have h2 := hτ.2.2 _ _ _ _ hx hu (chart_chosen _ _).symm
  rw [pieceTurn, pieceTurn, turnChosen_eq P hx, turnChosen_eq Q hx, turn, h.lift_map hq]
  refine (quaternionTurn_mul_apply (hτ.2.1 _ _ hu.1) (h1 P) v).symm.trans ?_
  rw [← h2]
  exact quaternionTurn_mul_apply (h1 Q) (hτ.2.1 _ _ hx.1) v

end Pieces

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P P₁ P₂ : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

/-- **Isomorphic models** belong to isomorphic bifold bundles.  Far out on the ends the isomorphism
is given by unit sections if that of the models is a gauge transformation there. -/
theorem Model.exists_isBundleIso_of_areIsomorphicAlong (m : D.Model ho hA S δ)
    {h₁ : ∀ e, IsPullBack P₁ (N e).bundle {t | ρ e < ε e * t} (D.index e)}
    {h₂ : ∀ e, IsPullBack P₂ (N e).bundle {t | ρ e < ε e * t} (D.index e)}
    (m₁ : (D.withBundle h₁).Model ho hA S δ) (m₂ : (D.withBundle h₂).Model ho hA S δ) (hδ : 0 ≤ δ)
    {r : ℝ} (hr : 0 ≤ r)
    (h : m.bundle.AreIsomorphicAlong {x | r ≤ m.ends.time x} m₁.bundle m₂.bundle) :
    ∃ τ, P₁.IsBundleIso P₂ τ ∧ ∀ e t, ρ e + δ + r < ε e * t → ∃ q, IsUnitSection (N e).bundle q ∧
      ∀ i, ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = conjTurn (q i x) := by
  obtain ⟨U, b, u, hU, hu⟩ := h
  have hu' := hu.self_of_nhdsSet
  have h1 := ((m₁.isBundleMap.symm m₁.isIsometry.isPositive).trans hU).trans m₂.isBundleMap
  obtain ⟨τ, hτ, hτV⟩ := exists_isIsoOver g ho hA m₁.isConnection m₂.isConnection h1.map_mul
    (fun _ _ => rfl) h1.isCovered isOpen_univ
      fun _ _ => ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
  have hτ' : P₁.IsBundleIso P₂ τ := ⟨fun i => (hτ.contDiffOn i).mono fun _ hx => ⟨hx, mem_univ _⟩,
    fun i x hx => hτ.isRotation hx (mem_univ _),
    fun i j x y hx hy e => hτ.transition_mul hx hy e (mem_univ _)⟩
  refine ⟨τ, hτ', fun e t ht => ?_⟩
  obtain ⟨s, rfl, hs⟩ := D.exists_time_eq δ e t
  have hs0 : 0 < ε e * s := by linarith
  have ht' : ρ e < ε e * D.time δ e s := by linarith
  have hus (y : (N e).Slice) := hu' ((m.ends.endAt e).map (s, y)) ((show r ≤ ε e * s by
    linarith).trans_eq (m.ends.isEndSystem.apply_map e (s, y)
      (((m.ends.endAt e).mem_source_map (s, y)).2 hs0)).symm)
  have hv : (fun y => u ((m.ends.endAt e).map (s, y))) ∈ (N e).quaternions.gaugeGroup :=
    ⟨MetricBundle.isSmooth_iff.2 fun y => (((m.ends.endAt e).isIdentification.isSmoothAt_comp_iff
      (((m.ends.endAt e).mem_source_map (s, y)).2 hs0)).2 (hus y).1.1).slice, fun y => (hus y).1.2⟩
  obtain ⟨q, hq, hqv⟩ := exists_isUnitSection_of_mem_gaugeGroup _ _ _ (N e).isConnection
    (QuaternionBundle.inv_mem_gaugeGroup hv)
  have hτs := (D.isPiece e).isBundleIso_slice (h₁ e) (h₂ e) hτ' ht'
  refine ⟨q, hq, fun i x => eq_of_turn_eq hτs hq.isBundleIso ?_ i⟩
  obtain ⟨C, hC, hCm⟩ := exists_isConnection_carries hτs (N e).isConnection
  obtain ⟨C', hC', hCm'⟩ := exists_isConnection_carries hq.isBundleIso (N e).isConnection
  refine (isBundleMap_turn (N e).metric (N e).isOriented (N e).convex_domain (N e).isConnection
    (N e).isConnection hτs hC hCm).ext_of_regular (isBundleMap_turn (N e).metric (N e).isOriented
      (N e).convex_domain (N e).isConnection (N e).isConnection hq.isBundleIso hC' hCm')
        fun z hz => LinearIsometryEquiv.ext fun w => ?_
  have hz' : proj z ∉ (N e).singular :=
    (lift_mem_regular_iff_notMem _).1 (lift_mem_regular_iff.2 hz)
  generalize proj z = y at hz' ⊢
  obtain ⟨p, hp⟩ : ∃ p, (D.isPiece e).map (D.time δ e s, y) = p := ⟨_, rfl⟩
  have hp' : (m.ends.endAt e).map (s, y) = p := (m.map_eq e (s, y) hs0).trans hp
  have hpr : lift p ∈ (regular : Set (Over A)) := by
    rw [← hp, (D.isPiece e).lift_map (q := (D.time δ e s, y)) ht']
    exact mem_regular_iff.2 (isRegularPoint_chosen
      ((D.isPiece e).isRegularPoint_timeCons (q := (D.time δ e s, y)) ht' hz')).2
  have h2 := (D.isPiece e).turn_pieceTurn hτ' (q := (D.time δ e s, y)) ht' hz' w
  have h3 : m₁.turn p = pieceTurn P₁ (D.index e) (D.time δ e s, y) :=
    (congrArg m₁.turn hp.symm).trans (m₁.turn_eq e (by linarith) ht' hz')
  have h4 : m₂.turn p = pieceTurn P₂ (D.index e) (D.time δ e s, y) :=
    (congrArg m₂.turn hp.symm).trans (m₂.turn_eq e (by linarith) ht' hz')
  have h5 : Official.turn τ p (m₁.turn p w) = m₂.turn p (U p ((m₁.turn p).symm (m₁.turn p w))) :=
    congrArg (fun V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => V (m₁.turn p w)) (hτV p (mem_univ _) hpr)
  have h6 := (hus y).2 w
  rw [hp, ← h3, ← h4, h5, LinearIsometryEquiv.symm_apply_apply] at h2
  rw [turn_conjTurn hq, congrFun hqv y, ← (m₂.turn p).injective h2, ← hp', h6, inv_inv]

end BifoldEnds

end FurtherProofs.Orbifold.Official
