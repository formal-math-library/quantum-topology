/-
The orbits of isolated solutions over a cobordism of links as classes of solutions over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.OrbitSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrderZero
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.Instantons
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismLinearised
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismMap

/-!
# Orbits of isolated solutions over a cobordism

The map of a cobordism of links with an arc counts the orbits of isolated solutions: the linearised
equation is a bijection between spaces of sections over the complement of surface and sheet.  These
orbits are the gauge classes of regular solutions over the orbifold of the cobordism.

## Main definition

* `FurtherProofs.Orbifold.HasFieldSigns`: the signs of solutions over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.bijOn_iff_isRegular`: **isolated solutions** are the regular
  ones.
* `SingularInstanton.CobordismData.solutionOrbits_eq`: **the orbits**.
* `SingularInstanton.CobordismData.exists_hasFieldSigns`: **the signs** of isolated solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton MeasureTheory
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginarySymbol readPath)

set_option maxSynthPendingDepth 3

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

omit [I.Boundaryless] in
/-- **Operators which are bijections** onto the square integrable values over a cobordism. -/
theorem BordismSpaces.IsOperator.bijOn_iff {𝒮 : BordismSpaces F V G R r}
    {hr : T.IsExponent fun x => (r x).1} {D : PairPath → PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (h : 𝒮.IsOperator hr D L)
    (hL : L.IsFredholm) : BijOn ((cobordismSpaces V G).extend D 0)
      ((cobordismSpaces V G).domain D 0) ((cobordismSpaces V G).values 0) ↔ L.IsInvertible := by
  have h1 := h.realises 0
  rw [QuaternionBundle.withWeight_zero hr] at h1
  rw [h.domain_eq, ← 𝒮.coe_values]
  constructor
  · intro hb
    have hi : Function.Injective L := fun J J' e => by
      obtain ⟨u, rfl⟩ := 𝒮.surjective_emb 0 J
      obtain ⟨u', rfl⟩ := 𝒮.surjective_emb 0 J'
      rw [h1.comm, h1.comm] at e
      exact congrArg _ (Subtype.ext (hb.injOn u.2 u'.2
        (congrArg Subtype.val ((𝒮.realisation 0).tgt_injective e))))
    have hs : range (𝒮.realisation 0).tgt ⊆ range L := by
      rintro _ ⟨f, rfl⟩
      obtain ⟨u, hu, e⟩ := hb.surjOn f.2
      exact ⟨_, (h1.comm ⟨u, hu⟩).trans (congrArg _ (Subtype.ext e))⟩
    have hc : IsClosed (range L) := hL.closedComplemented_range.isClosed
    have hr : range L = univ :=
      hc.closure_eq.symm.trans ((𝒮.realisation 0).denseRange_tgt.mono hs).closure_eq
    exact ⟨.ofBijective L (LinearMap.ker_eq_bot.2 hi) (LinearMap.range_eq_top.2
      (range_eq_univ.1 hr)), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · intro hL
    refine ⟨fun u hu => h1.mapsTo ⟨u, hu⟩, fun u hu u' hu' e => ?_, fun f hf => ?_⟩
    · exact congrArg Subtype.val (a₁ := ⟨u, hu⟩) (a₂ := ⟨u', hu'⟩)
        ((𝒮.realisation 0).emb_injective (hL.bijective.1 ((h1.comm _).trans
          ((congrArg _ (Subtype.ext e)).trans (h1.comm _).symm))))
    · obtain ⟨J, hJ⟩ := hL.bijective.2 ((𝒮.realisation 0).tgt ⟨f, hf⟩)
      obtain ⟨u, rfl⟩ := 𝒮.surjective_emb 0 J
      exact ⟨u, u.2, congrArg Subtype.val ((𝒮.realisation 0).tgt_injective
        ((h1.comm u).symm.trans hJ))⟩

/-- **Regular solutions** of an equation without parameters are those with an invertible linearised
equation. -/
theorem Family.isRegular_iff [T2Space X] {Q : Family F Unit} {a : X → FormSpace}
    (ha : F.theory.IsField a) {C : NNReal} (hC : F.imaginaryForms.IsEmbedded C) :
    (Q.problem fun _ _ => ()).IsRegular ((), a) ↔ (Q.operator () a).IsInvertible := by
  obtain ⟨L, hL, h1⟩ := Q.exists_operator_eq () ha hC
  have h2 : Q.operator () a = (ContinuousLinearEquiv.prodUnique ℝ _ Unit).toContinuousLinearMap ∘L
      L ∘L (ContinuousLinearEquiv.uniqueProd ℝ _ Unit).symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext h1
  rw [h2, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]
  exact ⟨fun ⟨L', hL', hi⟩ => hL'.eq hL ▸ hi, fun hi => ⟨L, hL, hi⟩⟩

/-- Solutions for the metric of the orbifold solve the equation of a family. -/
private theorem equation_eq_zero_of_isSolution {Q : Family F Unit}
    (hl : ∀ x, (Q.metric ()).toFun x = 1) {S : Perturbation F} (hS : S.toFun = Q.term ())
    {a : X → FormSpace} (ha : F.IsConnection a) (h : F.IsSolution S.toFun a) :
    (Q.problem fun _ _ => ()).equation ((), a) = 0 := by
  funext x
  refine Eq.trans ?_ (congrFun (Perturbation.isSolution_iff.1 h).2 x)
  show F.theory.equation (Q.metric ()) a x + Q.term () a x = _
  rw [QuaternionBundle.equation_of_eq_one hl (ha.1.isSmoothAt x), ← hS]
  rfl

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum (𝓡 3)} {ς c : κ → ℝ} {W : F.Ends N ς}

/-- **Isolated solutions**: the linearised equation over the complement is a bijection if the
solution over the orbifold is regular. -/
theorem IsCobordism.bijOn_iff_isRegular [T2Space X] (h : IsCobordism V G A₀ R F r)
    (hr : W.IsClock (fun x => (r x).1) c) (hN : ∀ k, (N k).term.IsRegular) {Q : Family F Unit}
    (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W) {P : ℝ → Form → Form}
    (hP : IsPathTermOf F V R A₀ r P (Q.term ()))
    (hQt : ∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    {A : PairPath} {a : X → FormSpace} (ha : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    {x : ∀ k, (N k).CriticalClass} (hx : a ∈ W.withLimits x) :
    BijOn ((cobordismSpaces V G).extend (cobordismOperator V G P A) 0)
        ((cobordismSpaces V G).domain (cobordismOperator V G P A) 0)
        ((cobordismSpaces V G).values 0) ↔
      (Q.problem fun _ _ => ()).IsRegular ((), a) := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  obtain ⟨B, hB, e⟩ := Family.exists_operator_eq_diracOperator hC hQ hQt ha
  have h1 := h.isReadAs_operator hC hQ hP ha hA
  rw [e] at h1
  rw [Family.isRegular_iff ha hC, e]
  refine (𝒮.isOperator h hr hB h1).bijOn_iff (e ▸ ?_)
  exact QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hQW hN
    (fun x => by rw [hQ]; exact .one) ha hx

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

omit [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)] in
/-- Connections near given limits have these limits. -/
private theorem mem_between {X₁ : {B // N₁.term.IsCritical B}} {X₀ : {B // N₀.term.IsCritical B}}
    {a : ConeManifold D → FormSpace}
    (ha : a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀)) :
    a ∈ W.between (fun _ => ⟦X₁⟧) fun _ => ⟦X₀⟧ := by
  refine (congrArg (QuaternionBundle.Ends.withLimits W) (funext fun k => ?_)).subset
    (QuaternionBundle.Ends.near_subset W _ ha)
  rcases k with k | k <;> rfl

variable (W R₁ R₀ R r₁ r₀ c) in
/-- The regular solutions `a` over the orbifold, which are the connections `A` over the complement,
have the transported signs `s β₁ β₀ A a`, up to those of the framings of their limits `β₁`, `β₀`. -/
def AreFieldSigns (Q : Family F Unit) {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
    (j : AlmostComplexStructure Z J₁ J₀) (cls₁ : Form → N₁.CriticalClass)
    (cls₀ : Form → N₀.CriticalClass) (σ₁ σ₀ : Form → Border PairPath PairPath → ℤ)
    (s : Form → Form → PairPath → (ConeManifold D → FormSpace) → ℤ) : Prop :=
  ∀ {β₁ β₀ A a b₁ b₀ τ} {X₁ : {B // N₁.term.IsCritical B}} {X₀ : {B // N₀.term.IsCritical B}},
    β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation →
    β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation →
    X₁.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁) →
    X₀.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀) →
    (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
      a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q) →
    a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀) →
    ((), a) ∈ (Q.problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.between (fun _ => cls₁ β₁) fun _ => cls₀ β₀} →
    (Q.problem fun _ _ => ()).IsRegular ((), a) →
    (cylinderData Γ₁.complement a₁.metric).IsFraming (endOperator Γ₁.complement a₁.metric
      a₁.perturbation (unitField a₁.metric J₁.toFun) β₁) b₁ →
    (cylinderData Γ₀.complement a₀.metric).IsFraming (endOperator Γ₀.complement a₀.metric
      a₀.perturbation (unitField a₀.metric J₀.toFun) β₀) b₀ →
    (HasTransportSign c.complement c.metric c.perturbation (j.orthogonal c.metric)
      (fun T => b₁.transport (shift (-T)) (shift T)) b₀ A τ ↔
        τ = σ₁ β₁ b₁ * σ₀ β₀ b₀ * s β₁ β₀ A a)

variable (W R₁ R₀ R r₁ r₀ c) in
/-- The isolated solutions over the cobordism have signs, and the regular solutions over the
orbifold have the signs of their orbits. -/
structure HasFieldSigns (Q : Family F Unit) {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
    (j : AlmostComplexStructure Z J₁ J₀) (cls₁ : Form → N₁.CriticalClass)
    (cls₀ : Form → N₀.CriticalClass) (σ₁ σ₀ : Form → Border PairPath PairPath → ℤ)
    (ε : Set PairPath → ℤ) (n : N₁.CriticalClass → N₀.CriticalClass → ℤ) : Prop
    extends HasSolutionSigns c j cls₁ cls₀ σ₁ σ₀ ε n where
  areFieldSigns : AreFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀ σ₁ σ₀
    fun _ _ A _ => ε (cobordismGaugeOrbit c.complement A)

variable (h : IsCobordism c.complement c.metric c.model R F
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
  {Q : Family F Unit} (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
  (hQP : IsPathTermOf F c.complement R c.model
    (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
  (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
    (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
include h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP hQt

omit [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice] in
/-- The linearised equation is a bijection over the complement if the solution over the orbifold is
regular. -/
private theorem bijOn_iff_isRegular {A : PairPath} {a : ConeManifold D → FormSpace}
    (ha : F.theory.IsField a) (hA : ∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
      a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q)
    {x₁ : Fin 1 → N₁.CriticalClass} {x₀ : Fin 1 → N₀.CriticalClass} (hx : a ∈ W.between x₁ x₀) :
    BijOn ((cobordismSpaces c.complement c.metric).extend (cobordismOperator c.complement c.metric
        c.perturbation A) 0) ((cobordismSpaces c.complement c.metric).domain (cobordismOperator
          c.complement c.metric c.perturbation A) 0)
        ((cobordismSpaces c.complement c.metric).values 0) ↔
      (Q.problem fun _ _ => ()).IsRegular ((), a) := by
  refine IsCobordism.bijOn_iff_isRegular h (h.isClock hk₁ hk₀) (fun k => ?_) hQ hQW hQP hQt ha hA hx
  rcases k with k | k
  · exact h₁.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
  · exact h₀.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1

variable (hD : IsStructureOf D Z c.metric) {cls₁ : Form → N₁.CriticalClass}
  {cls₀ : Form → N₀.CriticalClass}
  (hcls₁ : ∀ β ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
    ∀ X : {B // N₁.term.IsCritical B}, X.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β - M₁) →
      cls₁ β = ⟦X⟧)
  (hcls₀ : ∀ β ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation,
    ∀ X : {B // N₀.term.IsCritical B}, X.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β - M₀) →
      cls₀ β = ⟦X⟧)
include hD hcls₁ hcls₀

omit [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice] in
/-- An isolated solution is a regular solution over the orbifold. -/
private theorem exists_isRegular {β₁ β₀ : Form} {A : PairPath}
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : IsOrbifoldForm Z c.complement c.metric c.model (A - c.model))
    (hA' : IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) :
    ∃ (a : ConeManifold D → FormSpace) (X₁ : {B // N₁.term.IsCritical B})
      (X₀ : {B // N₀.term.IsCritical B}),
      (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
        a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q) ∧
      X₁.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁) ∧
      X₀.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀) ∧
      a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀) ∧
      ((), a) ∈ (Q.problem fun _ _ => ()).solutions
        {z | z.2 ∈ W.between (fun _ => cls₁ β₁) fun _ => cls₀ β₀} ∧
      (Q.problem fun _ _ => ()).IsRegular ((), a) := by
  obtain ⟨S, -, hS, -⟩ := Q.exists_perturbation ()
  obtain ⟨a, ha, hAa, hs, X₁, X₀, hX₁, hX₀, hx⟩ := CobordismData.IsInstanton.exists_isSolution
    (c := c) ⟨hA, hA'.1⟩ hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hβ₁ hβ₀
  have hs := hs _ hQP (hS ▸ S.isSmooth ha.1)
  have hx' := mem_between hx
  refine ⟨a, X₁, X₀, hAa, hX₁, hX₀, hx, ⟨⟨ha, equation_eq_zero_of_isSolution (fun x => ?_) hS ha.1
    (hS ▸ hs), rfl⟩, ?_⟩, (bijOn_iff_isRegular h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP hQt ha hAa hx').1
      hA'.2⟩
  · rw [hQ]
    rfl
  · rwa [← hcls₁ β₁ hβ₁ X₁ hX₁, ← hcls₀ β₀ hβ₀ X₀ hX₀] at hx'

variable (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
  (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀)
include hS₁ hS₀

/-- **The orbits of isolated solutions** over a cobordism are the gauge classes of regular solutions
over the orbifold. -/
theorem _root_.SingularInstanton.CobordismData.solutionOrbits_eq (s : N₁.CriticalClass)
    (t : N₀.CriticalClass) :
    {O | ∃ β₁ β₀, IsSolutionOrbit c β₁ β₀ O ∧ cls₁ β₁ = s ∧ cls₀ β₀ = t} =
      (fun z : Unit × (ConeManifold D → FormSpace) => cobordismGaugeOrbit c.complement (c.model +
        ofPath c.complement R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) z.2)) ''
          {z ∈ (Q.problem fun _ _ => ()).solutions {z | z.2 ∈ W.between (fun _ => s) fun _ => t} |
            (Q.problem fun _ _ => ()).IsRegular z} := by
  ext O
  constructor
  · rintro ⟨β₁, β₀, ⟨A, hβ₁, hβ₀, hA, hA', rfl⟩, rfl, rfl⟩
    obtain ⟨a, -, -, hAa, -, -, -, hz, hr⟩ := exists_isRegular h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP
      hQt hD hcls₁ hcls₀ hβ₁ hβ₀ hA hA'
    exact ⟨_, ⟨hz, hr⟩, (h.cobordismGaugeOrbit_eq_iff hz.1.isField.1 hz.1.isField.1
      (h.eq_readPath_ofPath a) hAa).2 (.refl a)⟩
  · rintro ⟨⟨⟨⟩, a⟩, ⟨⟨hz, hx⟩, hr⟩, rfl⟩
    obtain ⟨S, -, hS, -⟩ := Q.exists_perturbation ()
    have ha := Family.isSolution_of_metric_eq_one (fun x => by rw [hQ]; rfl) hS hz
    obtain ⟨g, hg, β₁, hβ₁, β₀, hβ₀, hc₁, hc₀, e₁, e₀, hA⟩ := c.exists_isInstanton hD h h₁ h₀ hk₁
      hk₀ hf₁ hf₀ hS₁ hS₀ hQP (hS ▸ S.isSmooth ha.isConnection) (hS ▸ ha) hx
    obtain ⟨b, hb, hAb, -, _, _, -, -, hxb⟩ :=
      hA.exists_isSolution hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hβ₁ hβ₀
    have hab : F.IsGaugeEquivalent a b := ⟨g, hg, h.form_eq_of_eqOn
      (ha.isConnection.gaugeTransform hg).1 hb.1.1 fun x hx =>
        (h.eq_readPath_ofPath _ x hx).trans (hAb x hx).symm⟩
    exact ⟨β₁, β₀, ⟨_, hβ₁, hβ₀, hA.1, ⟨hA.2, (bijOn_iff_isRegular h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW
      hQP hQt hb hAb (mem_between hxb)).2 (hr.of_isGaugeEquivalent (Q.isGaugeInvariant_problem
        (F.theory.isCondition_of_subsingleton _)) hz.isField hb hab)⟩,
      (h.cobordismGaugeOrbit_eq_iff ha.isConnection hb.1 (h.eq_readPath_ofPath a) hAb).2 hab⟩,
      (hcls₁ β₁ hβ₁ ⟨_, hc₁⟩ rfl).trans e₁.symm, (hcls₀ β₀ hβ₀ ⟨_, hc₀⟩ rfl).trans e₀.symm⟩

variable {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {j : AlmostComplexStructure Z J₁ J₀}
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}
  {σ : N₁.CriticalClass → N₀.CriticalClass → Unit × (ConeManifold D → FormSpace) → ℤ}

/-- **The signs of isolated solutions** over a cobordism, from signs of the regular solutions over
the orbifold. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasFieldSigns
    (hσ : ∀ s t, (Q.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ W.between (fun _ => s) fun _ => t} (σ s t))
    (hu : ∀ s t, ∀ z ∈ (Q.problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.between (fun _ => s) fun _ => t}, (Q.problem fun _ _ => ()).IsRegular z →
        IsUnit (σ s t z))
    (hT : AreFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀ σ₁ σ₀
      fun β₁ β₀ _ a => σ (cls₁ β₁) (cls₀ β₀) ((), a)) :
    ∃ ε, HasFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀ σ₁ σ₀ ε fun s t =>
      (Q.problem fun _ _ => ()).count {z | z.2 ∈ W.between (fun _ => s) fun _ => t} (σ s t) := by
  have h1 := CobordismData.solutionOrbits_eq h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP hQt hD hcls₁ hcls₀
    hS₁ hS₀
  let e (z : Unit × (ConeManifold D → FormSpace)) : Set PairPath := cobordismGaugeOrbit c.complement
    (c.model + ofPath c.complement R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) z.2)
  obtain ⟨ε, hε⟩ := Problem.exists_classSigns (ι := N₁.CriticalClass × N₀.CriticalClass) (e := e)
    (fun i => hσ i.1 i.2) fun i z hz k w hw => by
      have h2 := h.cobordismGaugeOrbit_eq_iff hz.1.isField.1 hw.1.isField.1
        (h.eq_readPath_ofPath z.2) (h.eq_readPath_ofPath w.2)
      refine ⟨h2.trans (and_iff_right rfl).symm, fun h3 => ?_⟩
      obtain ⟨A₀, r, hA₀, h4, hr⟩ := hz.2
      have h5 := QuaternionBundle.Ends.eq_of_mem_withLimits (W := W)
        ⟨A₀, r, hA₀, h4.of_isGaugeEquivalent (h2.1 h3), hr⟩ hw.2
      exact Prod.ext (congrFun h5 (.inl 0)) (congrFun h5 (.inr 0))
  have h2 : AreFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀ σ₁ σ₀
      fun _ _ A _ => ε (cobordismGaugeOrbit c.complement A) := by
    intro β₁ β₀ A a b₁ b₀ τ X₁ X₀ hβ₁ hβ₀ hX₁ hX₀ hAa hX hz hr hb₁ hb₀
    have h2 := (h.cobordismGaugeOrbit_eq_iff hz.1.isField.1 hz.1.isField.1
      (h.eq_readPath_ofPath a) hAa).2 (.refl a)
    exact (hT hβ₁ hβ₀ hX₁ hX₀ hAa hX hz hr hb₁ hb₀).trans (iff_of_eq (congrArg (fun m => τ = _ * m)
      (((hε (cls₁ β₁, cls₀ β₀)).1 _ hz hr).symm.trans (congrArg ε h2))))
  refine ⟨ε, ⟨fun s t => h1 s t ▸ (hε (s, t)).2.1, fun {β₁ β₀ O} hO => ?_,
    fun {β₁ β₀ A b₁ b₀ τ} hβ₁ hβ₀ hA hA' hb₁ hb₀ => ?_,
      fun s t => h1 s t ▸ (hε (s, t)).2.2⟩, h2⟩
  · have h3 := (h1 (cls₁ β₁) (cls₀ β₀)).subset ⟨β₁, β₀, hO, rfl, rfl⟩
    obtain ⟨z, ⟨hz, hr⟩, rfl⟩ := h3
    exact (hε (cls₁ β₁, cls₀ β₀)).1 z hz hr ▸ hu _ _ z hz hr
  · obtain ⟨a, X₁, X₀, hAa, hX₁, hX₀, hX, hz, hr⟩ := exists_isRegular h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW
      hQP hQt hD hcls₁ hcls₀ hβ₁ hβ₀ hA hA'
    exact h2 hβ₁ hβ₀ hX₁ hX₀ hAa hX hz hr hb₁ hb₀

end FurtherProofs.Orbifold
