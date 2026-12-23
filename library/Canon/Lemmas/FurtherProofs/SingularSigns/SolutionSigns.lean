/-
The official signs of solutions over a cobordism of links, from coherent signs over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.BordismSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallFormSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionOrbits

/-!
# Signs of solutions over a cobordism

The official signs of the isolated solutions over a cobordism of links with an arc compare framings
of their limits.  The signs of these framings belong to orientations of the linearised equations
over the cylinders.  Then the official signs are those of coherent orientations over the orbifold of
the cobordism.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.exists_hasTransportSign_iff`: **the
  sign of a connection** with further unknowns and equations, up to one common sign.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy.hasTransportSign_iff`: the sign, for
  the orientations which belong to the two-form of the cobordism.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm OrientsMoving corner readPath)

set_option maxSynthPendingDepth 3

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {f₁ f₀ : Form → ℝ} {u₁ u₀ : Fin 3 → ℍ[ℝ] → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {o₁ : N₁.Signs} {o₀ : N₀.Signs} {τ₁ : SliceDatum.LabelSigns v₁}
  {τ₀ : SliceDatum.LabelSigns v₀} {ε₁ ε₀ : ℝ} {ς₁ ς₀} {𝒮₁ : WeightedSpaces N₁ V₁ G₁}
  {𝒮₀ : WeightedSpaces N₀ V₀ G₀} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {w : F.TwoForm}
  {J : Gram4} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {l : Λ}
  {d : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass → ZMod 2}
  {o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x)}

section Core

variable (hP : P.IsCylindrical W) (hl : ∀ x, (P.metric l).toFun x = 1)
  (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
  (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
  (hw : w.IsOf V G R r J)
  (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
  (hς₁ : SliceDatum.AreContinuedSigns τ₁ ε₁ ς₁) (hς₀ : SliceDatum.AreContinuedSigns τ₀ ε₀ ς₀)
  (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
  (hσ₁ : 𝒮₁.AreFramingSigns R₁ M₁ r₁ f₁ u₁ v₁ ς₁ σ₁)
  (hσ₀ : 𝒮₀.AreFramingSigns R₀ M₀ r₀ f₀ u₀ v₀ ς₀ σ₀)
include hP hl hr h h₁ h₀ hk₁ hk₀ hw hwv hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁ hσ₀

/-- The official sign of a connection, from relative signs for small weights. -/
private theorem hasTransportSign_iff_of_areSmallSigns {β₁ β₀ : Form}
    {X₁ : {B // N₁.term.IsCritical B}} {X₀ : {B // N₀.term.IsCritical B}} {Q : ℝ → Form → Form}
    {A : PairPath} {a : X → FormSpace} (hβ₁ : β₁ ∈ criticalSet V₁ G₁ M₁ f₁)
    (hβ₀ : β₀ ∈ criticalSet V₀ G₀ M₀ f₀) (hX₁ : X₁.1 = toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
    (hX₀ : X₀.1 = toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))
    (ha : a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀))
    (hL : IsReadAs F V G R r (cobordismOperator V G Q A) (P.operator l a))
    (hL' : F.IsDiracOver (fun x => (r x).1) (P.operator l a)) (𝒮 : BordismSpaces F V G R r)
    {b : Border PairPath PairPath}
    {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)}
    (hb : (cobordismSpaces V G).IsWeightedBorder b)
    (hS : (𝒮.realisation 0).IsExtension (P.operator l a) (classBorder b) S) (i : S.IsInvertible)
    {δ : F.WeightSigns}
    (hδ : QuaternionBundle.Cobordism.AreSmallSigns W w v₁ v₀ (N₁.term.limitTerm X₁.2.1)
      (N₀.term.limitTerm X₀.2.1) (fun ε => ς₁ ε (.inl X₁) (.inr X₁))
      (fun ε => ς₀ ε (.inl X₀) (.inr X₀)) δ)
    (hK : ∃ ε₂ > 0, ∃ D, OrientsMoving D (fun ε : Icc (0 : ℝ) ε₂ =>
        QuaternionBundle.Cobordism.operators W (N₁.term.limitTerm X₁.2.1 - (ε : ℝ) • .id ℝ _)
          (N₀.term.limitTerm X₀.2.1 - (ε : ℝ) • .id ℝ _)) fun ε => δ ε)
    {b₁ b₀ : Border PairPath PairPath} {τ : ℤ}
    (hb₁ : (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ u₁ β₁) b₁)
    (hb₀ : (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ u₀ β₀) b₀) :
    HasTransportSign V G Q J (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A τ ↔
      τ = b.productSign b₁ * (σ₁ β₁ b₁ * σ₀ β₀ b₀ * δ 0 S) := by
  obtain ⟨ε₂, hε₂, hK⟩ := hK
  have e1 : corner S = P.operator l a := ContinuousLinearMap.ext fun x =>
    (hS.fst_eq x 0).trans (by simp)
  have hLW : P.operator l a ∈
      W.operators (N₁.term.limitTerm X₁.2.1) (N₀.term.limitTerm X₀.2.1) := by
    have h1 := QuaternionBundle.Ends.operator_mem_limitClass hP
      (P.isField_of_isInvertible (z := (l, a)) e1 i) ha (l := l)
    rw [QuaternionBundle.Ends.limitClass_eq_operators hP hl fun | .inl _ => v₁ | .inr _ => v₀] at h1
    refine (congrArg (QuaternionBundle.Ends.operators W) (funext fun k => ?_)).le h1
    rcases k with k | k <;> rfl
  have hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (N₁.line (.const ℝ (v₁.complexPart (N₁.term.limitTerm X₁.2.1) - ε • .id ℝ _))).IsInvertible ∧
        (N₀.line (.const ℝ
          (v₀.complexPart (N₀.term.limitTerm X₀.2.1) - ε • .id ℝ _))).IsInvertible := by
    filter_upwards [Ioc_mem_nhdsGT hς₁.pos, Ioc_mem_nhdsGT hς₀.pos] with ε h3 h4
    exact ⟨hς₁.areEndSigns.isInvertible h3 (.inr X₁), hς₀.areEndSigns.isInvertible h4 (.inr X₀)⟩
  obtain ⟨hu₁, hs₁⟩ := hσ₁ hβ₁ hX₁ hb₁
  obtain ⟨hu₀, hs₀⟩ := hσ₀ hβ₀ hX₀ hb₀
  exact hasTransportSign_iff_of_isExtension hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hL hL' hLW hδ hv
    hε₂ hK hb hS i hb₁.1 hb₀.1 hs₁ hs₀ hu₁ hu₀

end Core

/-- **The official sign of a connection** over a cobordism, with further unknowns and equations, is
that of its linearised equation for coherent orientations over the orbifold. -/
theorem QuaternionBundle.Ends.IsCoherent.exists_hasTransportSign_iff
    (ho : QuaternionBundle.Ends.IsCoherent W (fun _ => 0) d (fun | .inl _ => o₁ | .inr _ => o₀) P o)
    (hP : P.IsCylindrical W) (hl : ∀ x, (P.metric l).toFun x = 1)
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    (hw : w.IsOf V G R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hτ₁ : SliceDatum.IsNormal v₁ o₁ τ₁) (hτ₀ : SliceDatum.IsNormal v₀ o₀ τ₀)
    (hς₁ : SliceDatum.AreContinuedSigns τ₁ ε₁ ς₁) (hς₀ : SliceDatum.AreContinuedSigns τ₀ ε₀ ς₀)
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hσ₁ : 𝒮₁.AreFramingSigns R₁ M₁ r₁ f₁ u₁ v₁ ς₁ σ₁)
    (hσ₀ : 𝒮₀.AreFramingSigns R₀ M₀ r₀ f₀ u₀ v₀ ς₀ σ₀) :
    ∃ e : ℤˣ, ∀ {β₁ β₀ : Form} {X₁ : {B // N₁.term.IsCritical B}}
      {X₀ : {B // N₀.term.IsCritical B}} {Q : ℝ → Form → Form} {A : PairPath} {a : X → FormSpace},
      β₁ ∈ criticalSet V₁ G₁ M₁ f₁ → β₀ ∈ criticalSet V₀ G₀ M₀ f₀ →
      X₁.1 = toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁) → X₀.1 = toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀) →
      ∀ (ha : a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀)),
        IsReadAs F V G R r (cobordismOperator V G Q A) (P.operator l a) →
        F.IsDiracOver (fun x => (r x).1) (P.operator l a) →
        ∀ (𝒮 : BordismSpaces F V G R r) {b : Border PairPath PairPath}
          {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
            Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)},
          (cobordismSpaces V G).IsWeightedBorder b →
          (𝒮.realisation 0).IsExtension (P.operator l a) (classBorder b) S → S.IsInvertible →
          ∀ {b₁ b₀ : Border PairPath PairPath} {τ : ℤ},
            (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ u₁ β₁) b₁ →
            (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ u₀ β₀) b₀ →
            (HasTransportSign V G Q J
                (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A τ ↔
              τ = b.productSign b₁ * (σ₁ β₁ b₁ * σ₀ β₀ b₀ * (e *
                (QuaternionBundle.Ends.nearSigns W o univ
                  (fun | .inl _ => X₁ | .inr _ => X₀)).sign ⟨(l, a), mem_univ l, ha⟩ S))) := by
  obtain ⟨e, he⟩ := ho.exists_areSmallSigns hN₁ hN₀ hwv hτ₁ hτ₀ hς₁ hς₀ hP hl
  refine ⟨e, fun {β₁ β₀ X₁ X₀ Q A a} hβ₁ hβ₀ hX₁ hX₀ ha hL hL' 𝒮 b S hb hS i b₁ b₀ τ hb₁ hb₀ => ?_⟩
  obtain ⟨δ, hδ, hK, hs⟩ := he X₁ X₀
  have e1 : corner S = P.operator l a := ContinuousLinearMap.ext fun x =>
    (hS.fst_eq x 0).trans (by simp)
  refine (hasTransportSign_iff_of_areSmallSigns hP hl hr h h₁ h₀ hk₁ hk₀ hw hwv hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁
    hσ₀ hβ₁ hβ₀ hX₁ hX₀ ha hL hL' 𝒮 hb hS i hδ hK hb₁ hb₀).trans (Eq.congr_right (congrArg
      (fun s => b.productSign b₁ * (σ₁ β₁ b₁ * σ₀ β₀ b₀ * s))
        (((congrArg ((e : ℤ) * ·) (hs ha e1 i)).trans ?_).symm)))
  rw [← mul_assoc, Int.units_coe_mul_self, one_mul]

/-- **The official sign of a connection** over a cobordism is that of its linearised equation for
the orientations over the orbifold which belong to the two-form of the cobordism. -/
theorem QuaternionBundle.Ends.IsOrientedBy.hasTransportSign_iff {D₁ : N₁.NormalSigns}
    {D₀ : N₀.NormalSigns}
    (ho : QuaternionBundle.Ends.IsOrientedBy W (LongNeck.bothSigns (fun _ => D₁) fun _ => D₀)
      (fun _ => 0) w o)
    (hP : P.IsCylindrical W) (hl : P.metric l = 1)
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    (hw : w.IsOf V G R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds W
      (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm) w)
    (hς₁ : SliceDatum.AreContinuedSigns D₁.signs ε₁ ς₁)
    (hς₀ : SliceDatum.AreContinuedSigns D₀.signs ε₀ ς₀)
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hσ₁ : 𝒮₁.AreFramingSigns R₁ M₁ r₁ f₁ u₁ D₁.unitForm ς₁ σ₁)
    (hσ₀ : 𝒮₀.AreFramingSigns R₀ M₀ r₀ f₀ u₀ D₀.unitForm ς₀ σ₀) {β₁ β₀ : Form}
    {X₁ : {B // N₁.term.IsCritical B}} {X₀ : {B // N₀.term.IsCritical B}} {Q : ℝ → Form → Form}
    {A : PairPath} {a : X → FormSpace} (hβ₁ : β₁ ∈ criticalSet V₁ G₁ M₁ f₁)
    (hβ₀ : β₀ ∈ criticalSet V₀ G₀ M₀ f₀) (hX₁ : X₁.1 = toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
    (hX₀ : X₀.1 = toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))
    (ha : a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀))
    (hL : IsReadAs F V G R r (cobordismOperator V G Q A) (P.operator l a))
    (hL' : F.IsDiracOver (fun x => (r x).1) (P.operator l a)) (𝒮 : BordismSpaces F V G R r)
    {b : Border PairPath PairPath}
    {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)}
    (hb : (cobordismSpaces V G).IsWeightedBorder b)
    (hS : (𝒮.realisation 0).IsExtension (P.operator l a) (classBorder b) S) (i : S.IsInvertible)
    {b₁ b₀ : Border PairPath PairPath} {τ : ℤ}
    (hb₁ : (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ u₁ β₁) b₁)
    (hb₀ : (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ u₀ β₀) b₀) :
    HasTransportSign V G Q J (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A τ ↔
      τ = b.productSign b₁ * (σ₁ β₁ b₁ * σ₀ β₀ b₀ *
        (QuaternionBundle.Ends.nearSigns W o univ
          (fun | .inl _ => X₁ | .inr _ => X₀)).sign ⟨(l, a), mem_univ l, ha⟩ S) := by
  obtain ⟨σ, hσ, ho⟩ := ho
  obtain ⟨δ, hδ, hK, hs⟩ := hσ.exists_areSmallSigns hN₁ hN₀ hς₁ hς₀ X₁ X₀
  have hl' (x : X) : (P.metric l).toFun x = 1 := by rw [hl]; rfl
  have e1 : corner S = P.operator l a := ContinuousLinearMap.ext fun x =>
    (hS.fst_eq x 0).trans (by simp)
  refine (hasTransportSign_iff_of_areSmallSigns hP hl' hr h h₁ h₀ hk₁ hk₀ hw hwv hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁
    hσ₀ hβ₁ hβ₀ hX₁ hX₀ ha hL hL' 𝒮 hb hS i hδ hK hb₁ hb₀).trans (Eq.congr_right (congrArg
      (fun s => b.productSign b₁ * (σ₁ β₁ b₁ * σ₀ β₀ b₀ * s)) ?_))
  have hF := P.isField_of_isInvertible (z := (l, a)) e1 i
  refine Eq.trans ?_ (ho l 1 hl (fun | .inl _ => X₁ | .inr _ => X₀) hF ha S e1 i)
  have h1 := QuaternionBundle.Ends.operator_mem_limitClass hP hF ha (l := l)
  rw [QuaternionBundle.Ends.limitClass_eq_operators hP hl' fun
    | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm] at h1
  have e2 : (fun k => .inl ((fun | .inl _ => X₁ | .inr _ => X₀ : ∀ k, {B // (Sum.elim
      (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).term.IsCritical B}) k)) =
        LongNeck.bothLabels (DK := fun _ : Fin 1 => D₁) (DN := fun _ : Fin 1 => D₀)
          (fun _ => .inl X₁) fun _ => .inl X₀ := funext fun k => by rcases k with k | k <;> rfl
  rw [e2]
  refine (hs S ?_ i).trans (one_mul _)
  rw [e1]
  refine (congrArg (QuaternionBundle.Ends.operators W) (funext fun k => ?_)).le h1
  rcases k with k | k <;> rfl

end Transport

end FurtherProofs.Orbifold
