/-
The chain maps of excision cobordisms as numbers of solutions on parts of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Excision.InstantonCounts
import Canon.Lemmas.FurtherProofs.Excision.Proofs.CobordismParts
import Canon.Lemmas.FurtherProofs.Excision.StandardBordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Parts of four-orbifolds and the chain maps of excision cobordisms

If the orbifold of an excision cobordism is a part of a four-orbifold, then it is, with the slices
cut into their components, a bordism which is the same part.  The entries of the official chain map
are the numbers of solutions on this bordism.

## Main result

* `FarTopology.Excision.CobordismData.IsPart.exists_isOrbitCount`
-/

open scoped Manifold Quaternion
open Set Function InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open GaugeAnalysis.BifoldConnection (carries_refl isBundleIso_refl)
open FurtherProofs.InstantonKnot.Official (quaternionTurn_one)

noncomputable section

namespace FarTopology.Excision.CobordismData

/-- Regular points of the cylinders over the slices do not lie on the link. -/
private theorem part_notMem {X : TwistedLink} [Nonempty X.Y] {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
    {α : MarkedConnection a.atlas univ X.curve} {Q : SliceTerm (a.bundleSlice hA α).quaternions}
    {O : Set (a.bundleSlice hA α).Slice} {ι : Type} (D : BifoldSlice.Division a.field Q O ι) {i : ι}
    {z : OrbifoldSpace.Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × (D.slice i).Space)}
    (hz : z ∈ OrbifoldSpace.regular) :
    (D.part i (OrbifoldSpace.proj z).2 : X.Y) ∉ X.link :=
  have h := D.hasParts.isClopenPart i
  (lift_mem_regular_iff_notMem (A := a.atlas) _).1
    ((h.isIdentification.toIsIdentification.isPositive.lift_mem_regular_iff (h.mem_source _)).2
      (OrbifoldSpace.lift_mem_regular_iff.2 hz).2)

attribute [local instance] borel

local instance {X X' : TwistedLink} {T : TorusExcision X X'} {S : T.StandardCobordism} :
    BorelSpace S.W := ⟨rfl⟩

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι}
  {D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ} {r : ι → ℕ} {r' : κ → ℕ}
  {cls : a.OrientedPoint → ∀ i, (D.symmetry i).Orbit} {σ : a.OrientedPoint → ℤ}
  {cls' : b.OrientedPoint → ∀ i, (D'.symmetry i).Orbit} {σ' : b.OrientedPoint → ℤ}
  {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} {Z : Type} [TopologicalSpace Z]
  [OrbifoldSpace I Z] {T₀ : MetricFrame I Z 4} {F₀ : QuaternionBundle T₀} {U : Set Z}
  {f : ℝ × Bifold a.atlas → Z} {f' : ℝ × Bifold b.atlas → Z}
  {n : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {n' : Bifold b.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {e : OpenPartialHomeomorph (Bifold E.atlas) Z} {R : Bifold E.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The official chain map** of an excision has the numbers of solutions modulo automorphisms on
the bordism of its slices as entries.  This bordism is the same part of a four-orbifold as the
orbifold of the cobordism. -/
theorem IsPart.exists_isOrbitCount (hE : E.IsPart c (3 / 2) F₀ U f f' n n' e R)
    (hα : E.leftEnd.IsAsymptotic c α (Iic (-2))) (hβ : E.rightEnd.IsAsymptotic c β (Ici 2))
    (hg : E.IsGood 1) (hr : Injective r) (hr' : Injective r')
    (h : TwistedFloerData.IsReadBy D r cls σ) (h' : TwistedFloerData.IsReadBy D' r' cls' σ') :
    ∃ (L : Bordism D.slice D'.slice) (a₁ : OpenPartialHomeomorph L.Space Z)
      (V₁ : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      L.IsPart F₀ U (fun i p => f (p.1, D.part i p.2)) (fun k p => f' (p.1, D'.part k p.2))
        (fun i p => n (D.part i p.2)) (fun k p => n' (D'.part k p.2)) a₁ V₁ ∧
      ∀ β₀, T₀.IsOrientingForm β₀ →
        IsFieldFrom E.isOriented E.isConvex E.complexField T₀ e β₀ →
          ∀ w : L.OrientingForm D.symmetry D'.symmetry, w.IsFrom T₀ a₁ β₀ →
            ∃ N, L.IsOrbitCount r r' w N ∧ HasEntries TwistedFloerData.SamePoint
              TwistedFloerData.SamePoint cls σ cls' σ' E.IsCounted N := by
  obtain ⟨m⟩ : Nonempty ((E.bifoldEnds hα hβ).Model E.isOriented E.isConvex
      (sliceTerms Q Q') (1 / 2)) :=
    BifoldEnds.nonempty_model c.isConnection (by norm_num)
  obtain ⟨w₁, hw₁, hn⟩ := exists_hasEntries hg (by norm_num) (by norm_num) hr hr' h h' m
  obtain ⟨V, hV⟩ := exists_isDivided m D D'
  obtain ⟨Y, j, hj⟩ := hV.exists_isRealisedBy
  have hje : (j.trans e).source = univ := by
    simp [hj.source_eq, hE.source_eq]
  have hjT := hj.isIdentification.toIsIdentification.isPositive
  have hme : m.frame.IsPositive T₀ e := by
    have h1 := m.isIsometry.isPositive.trans hE.isPositive
    rwa [OpenPartialHomeomorph.refl_trans] at h1
  have hin (i : ι) (p : ℝ × (D.slice i).Space) (hp : p.1 < 0) :
      j (Y.incoming i p) = S.left (p.1 - 3 / 2, D.part i p.2) := by
    refine (hj.incoming_eq i p hp).trans ((hV.map_inl i p).trans ((m.map_eq (.inl 0)
      (p.1, D.part i p.2) (show 0 < -1 * p.1 by linarith)).trans ?_))
    exact congrArg (fun t => S.left (t, (D.part i p.2 : X.Y)))
      (show p.1 + -1 * (1 + 1 / 2) = p.1 - 3 / 2 by ring)
  have hout (k : κ) (p : ℝ × (D'.slice k).Space) (hp : 0 < p.1) :
      j (Y.outgoing k p) = S.right (p.1 + 3 / 2, D'.part k p.2) := by
    refine (hj.outgoing_eq k p hp).trans ((hV.map_inr k p).trans ((m.map_eq (.inr 0)
      (p.1, D'.part k p.2) (show 0 < 1 * p.1 by linarith)).trans ?_))
    exact congrArg (fun t => S.right (t, (D'.part k p.2 : X'.Y)))
      (show p.1 + 1 * (1 + 1 / 2) = p.1 + 3 / 2 by ring)
  refine ⟨Y, j.trans e, fun x => (m.turn (j x)).trans (R (j x)), ⟨hje, ?_, hjT.trans hme,
    fun x p q => ?_, ?_, fun i p hp => ?_, fun k p hp => ?_, fun i z hz hp => ?_,
      fun k z hz hp => ?_⟩, fun β₀ h₀ hJ w hw => hn V hV Y j hj w fun y _ => ?_⟩
  · simp [hj.target_eq, hE.target_eq]
  · simp [m.isBundleMap.map_mul, hE.map_mul]
  · have h1 : (quaternionBundle E.metric E.isOriented E.isConvex m.isConnection).IsCovered
        (quaternionBundle E.metric E.isOriented E.isConvex c.isConnection).toMetricBundle
        (.refl _) (turn 1) := fun x _ => by
      obtain ⟨s, hs, W, h2⟩ := (isBundleMap_turn E.metric E.isOriented E.isConvex m.isConnection
        c.isConnection (isBundleIso_refl _) c.isConnection (carries_refl _)).exists_isCoveredLift x
      exact ⟨_, W, h2⟩
    have h2 := hj.isIdentification.isCovered.trans (m.isBundleMap.isCovered.trans
      (h1.trans hE.isCovered))
    have h3 : turn (1 : FrameZeroForm E.atlas) = fun _ => .refl ℝ ℍ[ℝ] :=
      funext fun p => LinearIsometryEquiv.ext fun v => quaternionTurn_one v
    simpa [h3] using h2
  · exact (congrArg e (hin i p (by linarith))).trans (hE.left_eq (p.1, D.part i p.2) hp)
  · exact (congrArg e (hout k p (by linarith))).trans (hE.right_eq (p.1, D'.part k p.2) hp)
  · set p := OrbifoldSpace.proj z
    have hp : p.1 < -1 := hp
    have hS := part_notMem D hz
    have h1 := m.turn_eq (.inl 0) (q := (p.1 - 3 / 2, D.part i p.2))
      (show 1 + 1 / 2 < -1 * (p.1 - 3 / 2) by linarith)
      (show 1 < -1 * (p.1 - 3 / 2) by linarith) hS
    exact (congrArg (fun x => (m.turn x).trans (R x)) (hin i p (by linarith))).trans
      (.trans (congrArg (fun V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => V.trans (R _)) h1)
        (hE.turn_left (p.1, D.part i p.2) hp hS))
  · set p := OrbifoldSpace.proj z
    have hp : 1 < p.1 := hp
    have hS := part_notMem D' hz
    have h1 := m.turn_eq (.inr 0) (q := (p.1 + 3 / 2, D'.part k p.2))
      (show 1 + 1 / 2 < 1 * (p.1 + 3 / 2) by linarith)
      (show 1 < 1 * (p.1 + 3 / 2) by linarith) hS
    exact (congrArg (fun x => (m.turn x).trans (R x)) (hout k p (by linarith))).trans
      (.trans (congrArg (fun V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => V.trans (R _)) h1)
        (hE.turn_right (p.1, D'.part k p.2) hp hS))
  · obtain ⟨b', hb, hb'⟩ := hw₁.isPartOf hJ h₀.transpose_eq y (hE.source_eq.ge trivial)
    refine ⟨b', IsPulledBackAt.of_trans (j := j.trans e) (hb.congr ?_ ?_) (hw _ (hje.ge trivial))
      (hj.target_eq.ge trivial) hjT.symm (hjT.trans hme) h₀, hb'⟩
    · simp [hj.source_eq, hj.target_eq, hE.source_eq]
    · exact .of_forall fun z => congrArg e (j.right_inv (hj.target_eq.ge trivial))

end FarTopology.Excision.CobordismData
