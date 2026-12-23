/-
The orientations of a connection of an end from the operator `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.InstantonFloer.SingularDolbeault.Transition
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameSlices
import Canon.Lemmas.FurtherNotions.SingularFamilies.ConstantSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation

/-!
# Orientations of a connection from the operator `∂̄_β + ∂̄_β*`

The two orientations of a connection `β` are those of an operator over the cylinder which changes
from a complex linear operator to the linearised operator of `β`.  Complex linear operators are
joined by complex linear ones, so it does not matter whether the first one is the complex linear
part of the linearised operator or `∂̄_β + ∂̄_β*`.

## Main results

* `SingularInstanton.AuxData.IsReadOver.matchesDolbeault_iff`: framings stand for the same
  orientation if their signs agree.
* `SingularInstanton.AuxData.existsUnique_endOrientations_equiv_dolbeault`: **the orientations** are
  those of the operator which changes from `∂̄_β + ∂̄_β*` to the linearised operator.
-/

open scoped BoundedContinuousFunction Manifold Matrix Quaternion Topology
open Filter Set SingularInstanton FurtherProofs.Orbifold
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton

namespace SobolevData.AreSigns

variable {S : SobolevData} {D D' : PairPath → PairPath} {R R' : Border PairPath PairPath → ℤ → Prop}

/-- Signs as orientations. -/
private theorem exists_equiv (h : S.AreSigns D R) : ∃ e : ℤˣ ≃ S.orientations D,
    ∀ s : ℤˣ, (e s).1 = S.signClass D R s := by
  refine ⟨.ofBijective (fun s => ⟨_, h.signClass_mem s.isUnit⟩) ⟨fun s s' e => ?_, fun o => ?_⟩,
    fun _ => rfl⟩
  · exact Units.ext ((h.signClass_eq_iff s.isUnit).1 (congrArg Subtype.val e))
  · obtain ⟨s, hs, e⟩ := h.mem_orientations_iff.1 o.2
    exact ⟨hs.unit, Subtype.ext e.symm⟩

/-- **A relation between framings** of two operators, which says that their signs agree, gives a
bijection between the orientations. -/
theorem existsUnique_equiv (h : S.AreSigns D R) (h' : S.AreSigns D' R')
    {P : Border PairPath PairPath → Border PairPath PairPath → Prop}
    (hP : ∀ {b b' s s'}, S.IsFraming D b → S.IsFraming D' b' → R b s → R' b' s' →
      (P b b' ↔ s = s')) :
    ∃! e : S.orientations D ≃ S.orientations D', ∀ o, ∀ b ∈ o.1, ∀ b' ∈ (e o).1, P b b' := by
  obtain ⟨E, hE⟩ := h.exists_equiv
  obtain ⟨E', hE'⟩ := h'.exists_equiv
  have h1 {s s' : ℤˣ} : (∀ b ∈ (E s).1, ∀ b' ∈ (E' s').1, P b b') ↔ s = s' := by
    rw [hE, hE', ← Units.val_inj]
    obtain ⟨b, hb⟩ := h.exists_isFraming s.isUnit
    obtain ⟨b', hb'⟩ := h'.exists_isFraming s'.isUnit
    exact ⟨fun h2 => (hP hb.1 hb'.1 hb.2 hb'.2).1 (h2 b hb b' hb'),
      fun h2 b hb b' hb' => (hP hb.1 hb'.1 hb.2 hb'.2).2 h2⟩
  refine ⟨E.symm.trans E', fun o => ?_, fun e he => Equiv.ext fun o => ?_⟩
  · obtain ⟨s, rfl⟩ := E.surjective o
    simpa using h1.2 rfl
  · obtain ⟨s, rfl⟩ := E.surjective o
    obtain ⟨s', hs'⟩ := E'.surjective (e (E s))
    have h2 := he (E s)
    rw [← hs'] at h2 ⊢
    simp [h1.1 h2]

end SobolevData.AreSigns

private theorem endTransition_mem (t : ℝ) : endTransition t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

@[fun_prop]
private theorem continuous_endTransition : Continuous endTransition :=
  contDiff_endTransition.continuous

private theorem exists_pair {Z : Type*} (x z : Z) : ∃ f : Bool → Z, x = f true ∧ z = f false :=
  ⟨fun i => cond i x z, rfl, rfl⟩

/-- A vector which changes in time from `z` to `x`. -/
theorem exists_transition {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (x z : Z) :
    ∃ p : ℝ →ᵇ Z, ∀ t, p t = (1 - endTransition t) • x + endTransition t • z := by
  let θ : ℝ →ᵇ ℝ := .ofNormedAddCommGroup endTransition continuous_endTransition 1 fun t =>
    (Real.norm_of_nonneg (endTransition_mem t).1).trans_le (endTransition_mem t).2
  exact ⟨(1 - θ) • .const ℝ x + θ • .const ℝ z, fun _ => rfl⟩

/-- The border without unknowns and equations. -/
private def emptyBorder : Border PairPath PairPath := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

private theorem append_emptyBorder (b : Border PairPath PairPath) (T : ℝ) :
    b.append (emptyBorder.transport (shift (-T)) (shift T)) = b :=
  b.append_of_level_zero ⟨rfl, rfl⟩

namespace AuxData

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

namespace IsReadOver

variable {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)}
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]}
  {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric} {β : Form} {ι : Type*}
  {x : ι → N.ZeroTerm} {ε₀ : ℝ} {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i j : ι} {p : ℝ →ᵇ N.ZeroTerm}
  (h : a.IsReadOver J N R r v 𝒮) (hβ : β ∈ configurationSpace Γ.complement a.metric M)
  (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
  (hi : N.term.limitTerm (h.isSphere.isConnection_toForm hβ) = x i)
  (hj : v.dolbeaultPart
    ((0 : SliceTerm N.bundle).limitTerm (h.isSphere.isConnection_toForm hβ)) = x j)
  (hp : ∀ t, p t = (1 - endTransition t) • x i + endTransition t • x j)
include h hβ hi hj

private theorem isLine_dolbeaultTransition {s χ : ℝ → ℝ} (hs : Continuous s ∧ ∀ t, s t ∈ Icc 0 1)
    (hχ : Continuous χ ∧ ∀ t, χ t ∈ Icc 0 1) {b : ℝ → N.ZeroTerm}
    (hb : ∀ t, b t = (1 - χ t) • x i + χ t • x j) {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, c t = (1 - s t) • b t + s t • v.complexPart (b t)) : 𝒮.IsLine (dolbeaultTransition
      Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β s χ) c :=
  h.isReadBy.isLine_dolbeaultTransition h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun _ hq => (h.isSphere.eq_inter_sphere.le hq).2) J)
    (fun q hq => dotProduct_unitField (h.isSphere.isReading.posDef hq)
      (J.exists_ne_zero q (mem_sphere_zero_iff_norm.1 (h.isSphere.eq_inter_sphere.le hq).2)))
    h.toFun_eq hβ hi hj hs hχ hb hc

include hς hp

/-- **Signs of the framings** of the operator which begins with `∂̄_β + ∂̄_β*`. -/
theorem areSigns_dolbeaultEndOperator : (cylinderData Γ.complement a.metric).AreSigns
    (dolbeaultEndOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β)
      (𝒮.HasSign p (ς (.inl i) (.inr j))) := by
  have h1 : v.complexPart (x j) = x j := hj ▸ v.complexPart_dolbeaultPart _
  have h2 := (tendsto_transition hp).1
  rw [← h1] at h2
  exact (h.isLine_dolbeaultTransition hβ hi hj ⟨continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    ⟨continuous_endTransition, endTransition_mem⟩ hp fun t => by simp).areSigns
      (hς.areSmallSigns (.inr j) (.inl i)) h2 (tendsto_transition hp).2

/-- **Framings stand for the same orientation** exactly if their signs agree. -/
theorem matchesDolbeault_iff {b b' : Border PairPath PairPath} {s s' : ℤ}
    (hb : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric J.toFun) β) b)
    (hb' : (cylinderData Γ.complement a.metric).IsFraming (dolbeaultEndOperator Γ.complement
      a.metric a.perturbation (unitField a.metric J.toFun) β) b')
    (hs : 𝒮.HasSign (v.switch (x i)) (ς (.inl i) (.inr i)) b s)
    (hs' : 𝒮.HasSign p (ς (.inl i) (.inr j)) b' s') :
    MatchesDolbeault Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β b b' ↔
      s = s' := by
  have h1 : v.complexPart (x j) = x j := hj ▸ v.complexPart_dolbeaultPart _
  let D := dolbeaultTransition Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β
  have hD {s χ : ℝ → ℝ} (hs : Continuous s ∧ ∀ t, s t ∈ Icc 0 1)
      (hχ : Continuous χ ∧ ∀ t, χ t ∈ Icc 0 1) {b : ℝ → N.ZeroTerm}
      (hb : ∀ t, b t = (1 - χ t) • x i + χ t • x j) {c : ℝ →ᵇ N.ZeroTerm}
      (hc : ∀ t, c t = (1 - s t) • b t + s t • v.complexPart (b t)) : 𝒮.IsLine (D s χ) c :=
    h.isLine_dolbeaultTransition hβ hi hj hs hχ hb hc
  have h₀ : Continuous (fun _ : ℝ => (0 : ℝ)) ∧ ∀ _ : ℝ, (0 : ℝ) ∈ Icc 0 1 :=
    ⟨continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have h₁ : Continuous (fun _ : ℝ => (1 : ℝ)) ∧ ∀ _ : ℝ, (1 : ℝ) ∈ Icc 0 1 :=
    ⟨continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have hE : 𝒮.IsLine (D (fun _ => 0) fun _ => 1) (.const ℝ (x j)) :=
    hD h₀ h₁ (b := fun _ => x j) (fun t => by simp) fun t => by simp
  have h2 : 𝒮.HasSign (v.switch (x j)) (ς (.inr j) (.inr j)) emptyBorder 1 := by
    have e : v.switch (x j) = .const ℝ (x j) := BoundedContinuousFunction.ext fun t =>
      (congrArg ((1 - endTransition t) • x j + endTransition t • ·) h1).trans
        (Convex.combo_self (sub_add_cancel _ _) _)
    exact e ▸ h.isReadBy.hasSign_of_isComplexFraming h.isSphere h.toFun_eq hς hE
      (a := .const ℝ (x j)) (fun _ => h1.symm) (h1.symm ▸ tendsto_const_nhds)
        (h1.symm ▸ tendsto_const_nhds) (hE.isComplexFraming_of_level_zero ⟨rfl, rfl⟩ _ _)
  obtain ⟨⟨c₁, hc₁⟩, h3⟩ := h.isReadBy.isTransportSign_switched_iff h.isSphere
    (h.isSphere.isReading.smoothOn_unitField (fun _ hq => (h.isSphere.eq_inter_sphere.le hq).2) J)
    h.toFun_eq (tendsto_transition hp).1 (tendsto_transition hp).2 hς (s := .inr j) (t := .inl i)
    h1.symm rfl rfl rfl
    (D := fun q q' => D (fun t => endTransition (t + q)) fun t => endTransition (t + q'))
    (D₁ := D (fun _ => 1) endTransition)
    (fun q q' c hc => hD ⟨by fun_prop, fun t => endTransition_mem _⟩
      ⟨by fun_prop, fun t => endTransition_mem _⟩ (fun t => hp (t + q')) hc)
    (fun c hc => hD h₁ ⟨continuous_endTransition, endTransition_mem⟩ hp fun t => by simp [hc t])
  have e₁ (T r : ℝ) : (fun t => endTransition (t + T * (1 - 2 * r))) = gluingCutoff T r :=
    funext fun t => congrArg endTransition (by ring)
  have e₂ (T r : ℝ) : (fun t => endTransition (t + T * (2 * r - 1))) = gluingCutoff T (1 - r) :=
    funext fun t => congrArg endTransition (by ring)
  simp only [e₁, e₂] at h3
  have h4 (c) (hc) := h3 c hc (τ := 1) hb'.1 (hE.isFraming_of_level_zero ⟨rfl, rfl⟩).1 hb.1 hs' h2
    hs
  have h5 : b'.productSign emptyBorder = 1 := pow_zero _
  have h6 := h.areSigns_endOperator hβ hς hi
  obtain ⟨u, hu, hu'⟩ := h6.exists_sign hb
  obtain rfl := h6.unique hb hs hu'
  have h7 := Int.isUnit_mul_self hu
  simp only [append_emptyBorder, h5, one_mul, mul_one] at h4
  refine ⟨fun h8 => ?_, fun h8 => ⟨⟨c₁, hc₁⟩, fun c hc => (h4 c hc).2 (h8 ▸ h7.symm)⟩⟩
  linear_combination s * (h4 c₁ hc₁).1 (h8.2 c₁ hc₁) + s' * h7

end IsReadOver

/-- **The elements of `Λ̄(β)` are the orientations** of the operator over `ℝ × S³` which is
`∂̄_β + ∂̄_β*` at `-∞` and the linearised operator of `β` at `+∞`.  There is only one bijection for
which framings of the two operators stand for the same orientation
(`SingularInstanton.MatchesDolbeault`). -/
theorem existsUnique_endOrientations_equiv_dolbeault (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link) {β : Form}
    (hβ : β ∈ configurationSpace Γ.complement a.metric M)
    (h : β ∈ criticalSet Γ.complement a.metric M a.perturbation ∨
      ∀ i, Set.EqOn (β i) (a.basepoint i) Γ.complement) :
    ∃! e : endOrientations a J β ≃ (cylinderData Γ.complement a.metric).orientations
        (dolbeaultEndOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β),
      ∀ o, ∀ b ∈ o.1, ∀ b' ∈ (e o).1, MatchesDolbeault Γ.complement a.metric a.perturbation
        (unitField a.metric J.toFun) β b b' := by
  have e₀ : endOrientations a J β = (cylinderData Γ.complement a.metric).orientations (endOperator
      Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β) :=
    Set.sep_eq_self_iff_mem_true.2 fun _ _ => h
  obtain ⟨N, _, R, r, v, 𝒮, h⟩ := a.exists_isReadOver ha J
  obtain ⟨x, hi, hj⟩ := exists_pair (N.term.limitTerm (h.isSphere.isConnection_toForm hβ))
    (v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm (h.isSphere.isConnection_toForm hβ)))
  obtain ⟨ε₀, ς, hς⟩ := SliceDatum.exists_areLimitSigns v x
  obtain ⟨p, hp⟩ := exists_transition (x true) (x false)
  rw [e₀]
  exact (h.areSigns_endOperator hβ hς hi).existsUnique_equiv
    (h.areSigns_dolbeaultEndOperator hβ hς hi hj hp)
    fun hb hb' hs hs' => h.matchesDolbeault_iff hβ hς hi hj hp hb hb' hs hs'

end AuxData

end SingularInstanton
