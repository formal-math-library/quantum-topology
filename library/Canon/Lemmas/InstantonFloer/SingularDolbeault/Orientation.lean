/-
The orientation that an almost complex structure on a cobordism gives by the operator `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalExists
import Canon.Lemmas.InstantonFloer.SingularDolbeault.EndOrientations
import Canon.Lemmas.InstantonFloer.SingularDolbeault.Transport
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameCobordisms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnperturbedLimits

/-!
# The orientation of an almost complex structure

An almost complex structure on a cobordism orients the linearised operators `D_A`, because they are
homotopic to complex linear operators.  It does not matter whether these are the complex linear
parts of the operators `D_A` or the operators `∂̄_A + ∂̄_A*`.

## Main definitions

* `SingularInstanton.AuxData.AreMatchingFramings`: framings of the two operators of a connection of
  an end which stand for the same orientation.
* `SingularInstanton.dolbeaultOrientation`: the orientation by the homotopy to `∂̄_A + ∂̄_A*`.

## Main results

* `FurtherProofs.Orbifold.setOf_hasProductSign_eq`: **both operators** give the same orientation.
* `SingularInstanton.CobordismData.complexOrientation_baseConnection`: **the I-orientation of an
  almost complex structure** by the operator `∂̄ + ∂̄*`.
* `SingularInstanton.CobordismData.complexOrientation_of_isInstanton`: **the orientation of a
  solution** by the operator `∂̄ + ∂̄*`.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction Matrix
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton

/-- Framings of two operators of the connection `β` stand for the same orientation: `b` belongs to
the operator which begins with the complex linear part of the linearised operator, and `b'` to the
one which begins with `∂̄_β + ∂̄_β*`. -/
structure AuxData.AreMatchingFramings {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (J : TangentField Γ.link) (β : Form) (b b' : Border PairPath PairPath) : Prop where
  isFraming : (cylinderData Γ.complement a.metric).IsFraming
    (endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β) b
  isFraming' : (cylinderData Γ.complement a.metric).IsFraming
    (dolbeaultEndOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β) b'
  matchesDolbeault : MatchesDolbeault Γ.complement a.metric a.perturbation
    (unitField a.metric J.toFun) β b b'

/-- **The orientation that the almost complex structure `J` gives by `∂̄_A + ∂̄_A*`**, as a set of
framings `b` of the linearised operator `D_A` over a cobordism.  The standard homotopy goes from
`D_A` to `∂̄_A + ∂̄_A*`.  On the ends it stops at the operators of the limits which begin with
`∂̄ + ∂̄*`, with the framings `b₁` and `b₀`.  Transport carries `b` followed by `b₁` to a complex
framing followed by `b₀`. -/
def dolbeaultOrientation (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (J : Gram4)
    (A : PairPath) (b₁ b₀ : Border PairPath PairPath) : Set (Border PairPath PairPath) :=
  {b | (cobordismSpaces W G).IsFraming (cobordismOperator W G P A) b ∧
    HasHomotopySign W G J (standardHomotopy W G P J A)
      (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ (b.productSign b₁)}

end SingularInstanton

namespace FurtherProofs.Orbifold

open InstantonKnot (component readPath readValue)
open OrbifoldSpace (Cover)
open QuaternionBundle.Cobordism (bothForms)

/-- Framings which stand for the same orientation have the same sign. -/
private theorem exists_hasSign {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Form} {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)}
    [CompactSpace (Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm}
    {𝒮 : WeightedSpaces N Γ.complement a.metric} (h : a.IsReadOver J N R r v 𝒮) {β : Form}
    (hβ : β ∈ configurationSpace Γ.complement a.metric M) {b b' : Border PairPath PairPath}
    (hb : a.AreMatchingFramings J β b b') {x : Fin 2 → N.ZeroTerm}
    (hx : N.term.limitTerm (h.isSphere.isConnection_toForm hβ) = x 0)
    (hz : v.dolbeaultPart
      ((0 : SliceTerm N.bundle).limitTerm (h.isSphere.isConnection_toForm hβ)) = x 1) :
    ∃ (ε : ℝ) (ς : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → N.WeightSigns) (p : ℝ →ᵇ N.ZeroTerm) (s : ℤ),
      SliceDatum.AreLimitSigns v x ε ς ∧
      (∀ t, p t = (1 - endTransition t) • x 0 + endTransition t • x 1) ∧
      𝒮.HasSign (v.switch (x 0)) (ς (.inl 0) (.inr 0)) b s ∧
      𝒮.HasSign p (ς (.inl 0) (.inr 1)) b' s := by
  have h1 := SliceDatum.exists_areLimitSigns v x
  obtain ⟨ε, ς, hς⟩ := h1
  obtain ⟨p, hp⟩ := exists_transition (x 0) (x 1)
  have h2 := (h.areSigns_endOperator hβ hς hx).exists_sign hb.isFraming
  obtain ⟨s, -, hs⟩ := h2
  have h3 := (h.areSigns_dolbeaultEndOperator hβ hς hx hz hp).exists_sign hb.isFraming'
  obtain ⟨s', -, hs'⟩ := h3
  have h4 := (h.matchesDolbeault_iff hβ hς hx hz hp hb.isFraming hb.isFraming' hs hs').1
    hb.matchesDolbeault
  exact ⟨ε, ς, p, s, hς, hp, hs, h4 ▸ hs'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R J : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

omit [I.Boundaryless] in
/-- Almost complex structures which agree over the complement have the same two-form. -/
theorem QuaternionBundle.TwoForm.IsOf.congr {w : F.TwoForm} (hw : w.IsOf V G R r J) {J' : Gram4}
    (h : ∀ t, ∀ x ∈ V t, J' t x = J t x) : w.IsOf V G R r J' where
  isSmoothOver μ ν := ContDiffOn.congr (hw.isSmoothOver μ ν) fun _ hq => congrFun₂ (h _ _ hq) μ ν
  readPath_eq u x hx := by
    have h1 (ν : Fin 4) : component (oneFormStructure J' u) ν (r x).1 (r x).2 =
        component (oneFormStructure J u) ν (r x).1 (r x).2 := by
      refine Fin.cases ?_ (fun k => ?_) ν <;>
        simp [component, oneFormStructure, applyMatrix, h _ _ hx]
    rw [← hw.readPath_eq u hx]
    simp [readPath, h1]
  readValue_eq u x hx := by
    rw [← hw.readValue_eq u hx]
    simp [readValue, valueStructure, applyMatrix, h _ _ hx]

variable [T2Space X] {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {A : PairPath} {a : X → FormSpace}

/-- The linearised operator without a perturbation over the orbifold. -/
private theorem exists_isReadAs_zero (h : IsCobordism V G A₀ R F r) (ha : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    {B₁ : N₁.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {B₀ : N₀.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB₁ : N₁.bundle.IsConnection B₁) (hB₀ : N₀.bundle.IsConnection B₀)
    (hl : QuaternionBundle.Ends.HasLimits W (bothForms B₁ B₀) a) :
    ∃ L, IsReadAs F V G R r (cobordismOperator V G 0 A) L ∧ F.IsDiracOver (fun x => (r x).1) L ∧
      L ∈ W.operators ((0 : SliceTerm N₁.bundle).limitTerm hB₁)
        ((0 : SliceTerm N₀.bundle).limitTerm hB₀) := by
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  obtain ⟨A₁, q, hA₁, hn, hl⟩ := hl
  have hB (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => N₁) (fun _ => N₀)
      k : SliceDatum (𝓡 3)).bundle.IsConnection (bothForms B₁ B₀ k) := by
    rcases k with k | k
    exacts [hB₁, hB₀]
  refine ⟨((0 : Perturbation F).family Unit).operator () a,
    h.isReadAs_operator hC rfl (fun _ _ _ _ x _ => ?_) ha hA,
    Family.exists_operator_eq_diracOperator hC rfl (fun _ _ _ _ _ _ => rfl) ha,
    (congrArg (QuaternionBundle.Ends.operators W) (funext fun k => ?_)).le
      (QuaternionBundle.Ends.operator_zero_mem_operators_of_isNear hB hA₁ hl ha hn)⟩
  · rw [Perturbation.family_term]
    exact PiLp.ext fun i => i.cases rfl fun j => by simp [readValue]
  · rcases k with k | k <;> rfl

/-- **The orientation of a connection `A` by an almost complex structure**: the homotopies from its
linearised operator to the complex linear part and to `∂̄_A + ∂̄_A*` give the same one. -/
theorem setOf_hasProductSign_eq [CompactSpace (Cover (𝓡 3) N₁.Slice)]
    [CompactSpace (Cover (𝓡 3) N₀.Slice)] {c : Fin 1 ⊕ Fin 1 → ℝ} {R₁ R₀ : Gram} {M₁ M₀ : Form}
    {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {β₁ β₀ : Form} {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {Q : Family F Λ} {l : Λ} {P : ℝ → Form → Form}
    {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
    {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {v₁ : N₁.UnitForm}
    {v₀ : N₀.UnitForm} {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
    {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric}
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
    (h₁ : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁) (h₀ : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r Γ₁.complement R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r Γ₀.complement R₀ r₀ (c (.inr 0)))
    (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
    (hQ : IsReadAs F V G R r (cobordismOperator V G P A) (Q.operator l a))
    (hQ' : F.IsDiracOver (fun x => (r x).1) (Q.operator l a))
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) (ha : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hl₁ : QuaternionBundle.Ends.HasLimits W
      (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
        (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    {w : F.TwoForm} (hw : w.IsOf V G R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hJ : ∀ t, ∀ x ∈ V t, J t x * J t x = -1 ∧ IsPositive (J t x) ∧
      (J t x)ᵀ * G t x * J t x = G t x) {b₁ b₁' b₀ b₀' : Border PairPath PairPath}
    (hb₁ : a₁.AreMatchingFramings J₁ β₁ b₁ b₁') (hb₀ : a₀.AreMatchingFramings J₀ β₀ b₀ b₀') :
    {b | (cobordismSpaces V G).IsFraming (cobordismOperator V G P A) b ∧
      HasProductSign V G P J A {b} {b₁} {b₀} 1} = dolbeaultOrientation V G P J A b₁' b₀' := by
  have hB₁ := h₁.isSphere.isConnection_toForm hβ₁
  have hB₀ := h₀.isSphere.isConnection_toForm hβ₀
  have e₁ := exists_hasSign h₁ hβ₁ hb₁ (x := ![N₁.term.limitTerm hB₁,
    v₁.dolbeaultPart ((0 : SliceTerm N₁.bundle).limitTerm hB₁)]) rfl rfl
  have e₀ := exists_hasSign h₀ hβ₀ hb₀ (x := ![N₀.term.limitTerm hB₀,
    v₀.dolbeaultPart ((0 : SliceTerm N₀.bundle).limitTerm hB₀)]) rfl rfl
  obtain ⟨ε₁, ς₁, p₁, s₁, hς₁, hp₁, hs₁, hs₁'⟩ := e₁
  obtain ⟨ε₀, ς₀, p₀, s₀, hς₀, hp₀, hs₀, hs₀'⟩ := e₀
  have e := exists_isReadAs_zero h ha hA hB₁ hB₀ hl₁
  obtain ⟨L, hL, hL', hLW⟩ := e
  refine Set.ext fun b => and_congr_right fun hb => ?_
  have key := hasTransportSign_iff_hasHomotopySign (σ := 1) (v₁ := v₁) (v₀ := v₀) hr h h₁.isSphere
    h₀.isSphere hk₁ hk₀ h₁.isReadBy h₀.isReadBy hw hwv hJ hQ hL hQ' hL'
    (operator_mem_of_hasLimits hQc hl hB₁ hB₀ ha hl₁) hLW hς₁ hς₀ hb hb₁.isFraming.1
    hb₀.isFraming.1 hb₁.isFraming'.1 hb₀.isFraming'.1 hp₁ hp₀ hs₁ hs₀ hs₁' hs₀'
  simpa [HasProductSign] using key

end FurtherProofs.Orbifold

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold
open FurtherProofs.InstantonKnot (readPath)
open OrbifoldSpace (Cover)
open QuaternionBundle.Cobordism (bothForms)

variable {Z : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {β₁ β₀ : Form} {A : PairPath}
  {b₁ b₁' b₀ b₀' : Border PairPath PairPath} (j : AlmostComplexStructure Z J₁ J₀)

/-- The orientation of a connection which is read over the orbifold. -/
private theorem IsReadOver.complexOrientation_eq
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
    [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)]
    {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {R : Gram4}
    {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm}
    {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
    {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric} {Q : Family F Unit}
    (h : c.IsReadOver J₁ J₀ W R R₁ R₀ r₁ r₀ v₁ v₀ 𝒮₁ 𝒮₀ Q)
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    {a : ConeManifold D → FormSpace} (ha : F.theory.IsField a)
    (hA : ∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
      a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q)
    (hl : QuaternionBundle.Ends.HasLimits W
      (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
        (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    (hb₁ : a₁.AreMatchingFramings J₁ β₁ b₁ b₁') (hb₀ : a₀.AreMatchingFramings J₀ β₀ b₀ b₀') :
    c.complexOrientation j A b₁ b₀ = dolbeaultOrientation c.complement c.metric c.perturbation
      (j.orthogonal c.metric) A b₁' b₀' := by
  obtain ⟨J, hJ⟩ := j.exists_isOrthogonalPart c
  obtain ⟨w, hw, hwv, -⟩ := h.isStructureOf.exists_twoForm h.isCobordism (fun t x hx => hx.2.1)
    hJ.toIsOrbifoldComplex hJ.isometry zero_le_one h.isReadAt_incoming h.isReadAt_outgoing
    (fun t ht x hx => c.metric_of_nonpos ht.le hx) (fun t ht x hx => c.metric_of_one_le ht.le hx)
    h.incoming.toFun_eq h.outgoing.toFun_eq
    (fun t ht x hx u => hJ.ends₁ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
    (fun t ht x hx u => hJ.ends₀ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
  have e (t : ℝ) (x : ℍ[ℝ]) (hx : x ∈ c.complement t) : j.orthogonal c.metric t x = J t x :=
    hJ.orthogonal_eq t x hx.1 hx.2.1
  exact setOf_hasProductSign_eq (h.isCobordism.isClock h.isReadAt_incoming h.isReadAt_outgoing)
    h.isCobordism h.incoming h.outgoing h.isReadAt_incoming h.isReadAt_outgoing h.isCylindrical
    h.metric_eq (h.isReadAs_operator ha hA) (h.isDiracOver_operator ha) hβ₁ hβ₀ ha hA hl
    (hw.congr e) hwv (fun t x hx => e t x hx ▸ ⟨hJ.mul_self t x hx.1, hJ.isPositive t x hx.1 hx.2.1,
      hJ.isometry t x hx.1 hx.2.1⟩) hb₁ hb₀

variable (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
  (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
  (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
include hs₁ hs₀ ha₁ ha₀

/-- **The I-orientation of an almost complex structure** is that of the standard homotopy from the
linearised operator of the connection between the base points to `∂̄ + ∂̄*`. -/
theorem complexOrientation_baseConnection
    (hb₁ : a₁.AreMatchingFramings J₁ a₁.basepoint b₁ b₁')
    (hb₀ : a₀.AreMatchingFramings J₀ a₀.basepoint b₀ b₀') :
    c.complexOrientation j c.baseConnection b₁ b₀ =
      dolbeaultOrientation c.complement c.metric c.perturbation (j.orthogonal c.metric)
        c.baseConnection b₁' b₀' := by
  have h1 := c.exists_isReadOver hs₁ hs₀ ha₁ ha₀ J₁ J₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h1
  obtain ⟨a, ha, hA, hl⟩ := h.exists_isField_baseConnection
  exact h.complexOrientation_eq j a₁.isAdmissible.2.2.2.2.2.2 a₀.isAdmissible.2.2.2.2.2.2 ha hA hl
    hb₁ hb₀

/-- **The orientation of a solution `A` by an almost complex structure** is that of the standard
homotopy from its linearised operator to `∂̄_A + ∂̄_A*`. -/
theorem complexOrientation_of_isInstanton
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : c.IsInstanton β₁ β₀ A) (hb₁ : a₁.AreMatchingFramings J₁ β₁ b₁ b₁')
    (hb₀ : a₀.AreMatchingFramings J₀ β₀ b₀ b₀') :
    c.complexOrientation j A b₁ b₀ = dolbeaultOrientation c.complement c.metric c.perturbation
      (j.orthogonal c.metric) A b₁' b₀' := by
  have h1 := c.exists_isReadOver hs₁ hs₀ ha₁ ha₀ J₁ J₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h1
  have h2 := hA.exists_isSolution h.isStructureOf h.isCobordism h.incoming.isSphere
    h.outgoing.isSphere h.isReadAt_incoming h.isReadAt_outgoing h.incoming.isTermOf
    h.outgoing.isTermOf hβ₁ hβ₀
  obtain ⟨a, ha, hAa, -, X₁, X₀, hX₁, hX₀, hl⟩ := h2
  refine h.complexOrientation_eq j hβ₁.1 hβ₀.1 ha hAa ?_ hb₁ hb₀
  refine (congrArg (fun B => QuaternionBundle.Ends.HasLimits _ B a) (funext fun k => ?_)).mp hl
  rcases k with k | k
  exacts [hX₁, hX₀]

end SingularInstanton.CobordismData
