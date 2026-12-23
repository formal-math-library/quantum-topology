/-
Regular data of a cobordism of links are regular over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OldInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.UniversalCharts
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionOrbits

/-!
# Regular data over the orbifold of a cobordism

The data of a cobordism of links are regular if the linearised equations at all solutions are onto,
between spaces of sections over the complement of surface and sheet.  Then they are onto at all
solutions over the orbifold of the cobordism.

## Main results

* `FurtherProofs.Orbifold.BordismSpaces.IsOperator.surjective`: operators which are onto.
* `SingularInstanton.CobordismData.isRegularTo`: **regular data**.
* `SingularInstanton.CobordismData.hasInnerLimits`: limits without bubbles.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton MeasureTheory
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm isOntoOver_top readPath)

set_option maxSynthPendingDepth 3

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

omit [I.Boundaryless] in
/-- **Operators which are onto** the square integrable values over a cobordism. -/
theorem BordismSpaces.IsOperator.surjective {𝒮 : BordismSpaces F V G R r}
    {hr : T.IsExponent fun x => (r x).1} {D : PairPath → PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (h : 𝒮.IsOperator hr D L)
    (hL : L.IsFredholm) (hs : SurjOn ((cobordismSpaces V G).extend D 0)
      ((cobordismSpaces V G).domain D 0) ((cobordismSpaces V G).values 0)) :
    Function.Surjective L := by
  have h1 := h.realises 0
  rw [QuaternionBundle.withWeight_zero hr] at h1
  rw [h.domain_eq, ← 𝒮.coe_values] at hs
  have h2 : range (𝒮.realisation 0).tgt ⊆ range L := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨u, hu, e⟩ := hs f.2
    exact ⟨_, (h1.comm ⟨u, hu⟩).trans (congrArg _ (Subtype.ext e))⟩
  have h3 : IsClosed (range L) := hL.closedComplemented_range.isClosed
  exact range_eq_univ.1
    (h3.closure_eq.symm.trans ((𝒮.realisation 0).denseRange_tgt.mono h2).closure_eq)

variable [T2Space X] {κ : Type*} [Fintype κ] {N : κ → SliceDatum (𝓡 3)} {ς c : κ → ℝ}
  {W : F.Ends N ς}

/-- The linearised equation is onto over the orbifold if it is onto over the complement of surface
and sheet, for an equivalent solution. -/
private theorem surjective_of_surjOn (h : IsCobordism V G A₀ R F r)
    (hr : W.IsClock (fun x => (r x).1) c) (hN : ∀ k, (N k).term.IsRegular) {Q : Family F Unit}
    (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W) {P : ℝ → Form → Form}
    (hP : IsPathTermOf F V R A₀ r P (Q.term ()))
    (hQt : ∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    {A : PairPath} {a b : X → FormSpace} (ha : F.theory.IsField a) (hb : F.theory.IsField b)
    (hab : F.IsGaugeEquivalent a b)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r (A - A₀) x)
    {x : ∀ k, (N k).CriticalClass} (hx : b ∈ W.withLimits x)
    (hs : SurjOn ((cobordismSpaces V G).extend (cobordismOperator V G P A) 0)
      ((cobordismSpaces V G).domain (cobordismOperator V G P A) 0) ((cobordismSpaces V G).values 0))
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (Q.problem fun _ _ => ()).IsLinearization ((), a) L) : Function.Surjective L := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  obtain ⟨B, hB, e⟩ := Family.exists_operator_eq_diracOperator hC hQ hQt hb
  have h1 := h.isReadAs_operator hC hQ hP hb hA
  rw [e] at h1
  have h2 := (𝒮.isOperator h hr hB h1).surjective
    (e ▸ QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hQW hN
      (fun x => by rw [hQ]; exact .one) hb hx) hs
  rw [← e] at h2
  obtain ⟨L', hL', h3⟩ := Q.exists_operator_eq () hb hC
  refine isOntoOver_top.1 (hL'.isOntoOver (Q.isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton _)) hb ha (F.theory.equivalence.symm hab) hL
      (isOntoOver_top.2 fun y => ?_))
  obtain ⟨J, hJ⟩ := h2 y.1
  exact ⟨(0, J), Prod.ext ((h3 J).symm.trans hJ) (Subsingleton.elim _ _)⟩

end Operators

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {R : Gram4}
  {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle}

variable (hc : c.IsTransverse) (hD : IsStructureOf D Z c.metric)
  (h : IsCobordism c.complement c.metric c.model R F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
  (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
  (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    Γ₁.complement R₁ r₁ 0)
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    Γ₀.complement R₀ r₀ 1)
  (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
  (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term)
  (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
  (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀) {Q : Family F Unit}
  (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
  (hQP : IsPathTermOf F c.complement R c.model
    (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
  (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
    (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
include hc hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hS₁ hS₀ hQ hQW hQP hQt

/-- **Regular data of a cobordism** are regular over the orbifold: the linearised equations at all
solutions are onto. -/
theorem _root_.SingularInstanton.CobordismData.isRegularTo
    (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass) (k : ℤ) :
    (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x} k := by
  rintro ⟨⟨⟩, a⟩ ⟨hz, hx⟩ L hL - -
  have hx' : a ∈ W.between (fun i => x (.inl i)) fun i => x (.inr i) :=
    (congrArg (QuaternionBundle.Ends.withLimits W) (funext fun k => by
      rcases k with k | k <;> rfl)).subset hx
  obtain ⟨S, -, hS, -⟩ := Q.exists_perturbation ()
  have ha := Family.isSolution_of_metric_eq_one (fun x => by rw [hQ]; rfl) hS hz
  obtain ⟨g, hg, β₁, hβ₁, β₀, hβ₀, hc₁, hc₀, -, -, hA⟩ := c.exists_isInstanton hD h h₁ h₀ hk₁ hk₀
    hf₁ hf₀ hS₁ hS₀ hQP (hS ▸ S.isSmooth ha.isConnection) (hS ▸ ha) hx'
  obtain ⟨b, hb, hAb, -, _, _, -, -, hxb⟩ :=
    hA.exists_isSolution hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hβ₁ hβ₀
  refine surjective_of_surjOn h (h.isClock hk₁ hk₀) (fun k => ?_) hQ hQW hQP hQt hz.isField hb
    ⟨g, hg, h.form_eq_of_eqOn (ha.isConnection.gaugeTransform hg).1 hb.1.1 fun x hx =>
      (h.eq_readPath_ofPath _ x hx).trans (hAb x hx).symm⟩ hAb
    (QuaternionBundle.Ends.near_subset W _ hxb) (hc β₁ hβ₁ β₀ hβ₀ _ hA) hL
  rcases k with k | k
  · exact h₁.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
  · exact h₀.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1

/-- **Solutions of small dimension** for regular data have limits without bubbles, if the ends meet
all strata. -/
theorem _root_.SingularInstanton.CobordismData.hasInnerLimits
    (hW : QuaternionBundle.Ends.MeetStrata W) : Q.HasInnerLimits W univ 4 := by
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).Slice := by
    rcases k with k | k <;> assumption
  refine hQW.hasInnerLimits ConeManifold.isLocallyDouble.hasIndexStep
    (fun U hU hU' => hW.exists_time_pos_of_isClopenOnStrata ConeManifold.isLocallyDouble hU hU')
    (fun k => ?_) fun x d z hz _ => not_lt.1 fun hd => hd.not_ge ((c.isRegularTo hc hD h h₁ h₀ hk₁
      hk₀ hf₁ hf₀ hS₁ hS₀ hQ hQW hQP hQt x (-1)).nonneg ⟨hz.1, hz.2.1⟩ hz.2.2 (by omega))
  rcases k with k | k
  · exact h₁.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
  · exact h₀.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1

end FurtherProofs.Orbifold
