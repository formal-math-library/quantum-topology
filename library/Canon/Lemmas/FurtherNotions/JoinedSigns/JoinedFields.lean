/-
Connections over a cobordism which are joined to paths of connections over its ends.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedTransport
import Canon.Lemmas.FurtherNotions.JoinedSigns.LateForms
import Canon.Lemmas.FurtherNotions.JoinedSigns.PathTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.SingularCobordism.Reference

/-!
# Connections over a cobordism joined to paths over its ends

A connection over a cobordism of links with an arc is joined to a path of connections over an end.
Transport of the linearised operators between two such connections compares the framings of four
operators.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsSplitting component readPath)
open OrbifoldSpace (Cover)

set_option maxSynthPendingDepth 3

theorem isSwitch_endTransition : QuaternionBundle.Ends.IsSwitch (-1) endTransition where
  contDiff := contDiff_endTransition
  mem := endTransition_mem
  eq_zero h := endTransition_eq_zero (by linarith)
  eq_one h := endTransition_eq_one (by linarith)

theorem isSwitch_one_sub : QuaternionBundle.Ends.IsSwitch 1 fun t => 1 - endTransition t where
  contDiff := contDiff_const.sub contDiff_endTransition
  mem t := ⟨sub_nonneg.2 (endTransition_mem t).2, sub_le_self 1 (endTransition_mem t).1⟩
  eq_zero h := sub_eq_zero.2 (endTransition_eq_one (by linarith)).symm
  eq_one h := by rw [endTransition_eq_zero (by linarith), sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r} [T2Space X]
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ} {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form}
  {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {𝒮₁ : WeightedSpaces N₁ V₁ G₁}
  {𝒮₀ : WeightedSpaces N₀ V₀ G₀} {θ₁ θ₀ β₁ β₀ : Form}

/-- Forms on the slices of the two ends. -/
def QuaternionBundle.Cobordism.bothForms (B₁ : N₁.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (B₀ : N₀.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ∀ k : Fin 1 ⊕ Fin 1,
      (Sum.elim (fun _ => N₁) (fun _ => N₀) k : SliceDatum (𝓡 3)).Slice →
        PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  | .inl _ => B₁
  | .inr _ => B₀

open QuaternionBundle.Cobordism (bothForms)

section Forms

variable [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)]
  (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
  (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀) (hc : c (.inl 0) ≤ c (.inr 0))
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- The difference of two connections of the cobordism. -/
private theorem readPath_sub (u v : PairPath) (x : X) :
    readPath R r u x - readPath R r v x = readPath R r (u - v) x := by
  rw [sub_eq_iff_eq_add, ← InstantonKnot.readPath_add, sub_add_cancel]

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- Multiples of the values at one point. -/
private theorem smul_readPath {u v : PairPath} {x : X} {s : ℝ} (e : v (r x).1 = s • u (r x).1) :
    s • readPath R r u x = readPath R r v x := by
  have h1 (ν : Fin 4) : component v ν (r x).1 (r x).2 = s • component u ν (r x).1 (r x).2 := by
    refine Fin.cases ?_ (fun a => ?_) ν
    · exact congrArg (fun w : Pair => w.1 (r x).2) e
    · exact congrArg (fun w : Pair => w.2 a (r x).2) e
  refine PiLp.ext fun μ => ?_
  simp [readPath, h1, Finset.smul_sum, smul_comm s]

include h h₁ h₀ hc hk₁ hk₀

omit [MeasurableSpace X] [BorelSpace X] in
/-- The difference of two connections of the incoming end. -/
private theorem exists_isOnEnd_left (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁)
    (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀) :
    ∃ u, QuaternionBundle.Ends.IsOnEnd W (.inl 0) (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁) -
        toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁)) u ∧ ∀ x, (r x).2 ∈ V (r x).1 → u x = readPath R r
          (fun t => (0, Real.smoothTransition (c (.inl 0) - t) • (θ₁ - β₁))) x := by
  obtain ⟨a, ⟨ha, C, hC⟩, har, ha₁, ha₀⟩ := h.exists_isField_between h₁ h₀ hc hk₁ hk₀ hθ₁ hβ₀
    fun t => rfl
  obtain ⟨b, ⟨hb, D, hD⟩, hbr, hb₁, hb₀⟩ := h.exists_isField_between h₁ h₀ hc hk₁ hk₀ hβ₁ hβ₀
    fun t => rfl
  refine ⟨a - b, ⟨⟨ha.sub hb, C + D, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩,
    fun {t} y ht => ?_, fun {j} hj t y ht => ?_⟩, fun x hx => ?_⟩
  · have ht' : 1 < -1 * t := ht
    rw [Pi.sub_apply, ha₁ t (by linarith) y, hb₁ t (by linarith) y]
    exact PiLp.ext (Fin.cases (sub_zero 0) fun i => rfl)
  · rcases j with j | j <;> obtain rfl := Subsingleton.elim j 0
    · exact absurd rfl hj
    · have ht' : 1 < 1 * t := ht
      exact sub_eq_zero.2 ((ha₀ t (by linarith) y).trans (hb₀ t (by linarith) y).symm)
  · rw [Pi.sub_apply, har x hx, hbr x hx, readPath_sub]
    refine congrArg (fun u => readPath R r u x) (funext fun t => ?_)
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Pi.sub_apply, Prod.snd_sub, Prod.snd_add]
      module

omit [MeasurableSpace X] [BorelSpace X] in
/-- The difference of two connections of the outgoing end. -/
private theorem exists_isOnEnd_right (hθ₀ : θ₀ ∈ configurationSpace V₀ G₀ M₀)
    (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀) (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁) :
    ∃ u, QuaternionBundle.Ends.IsOnEnd W (.inr 0) (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀) -
        toForm V₀ R₀ r₀ N₀.bundle (θ₀ - M₀)) u ∧ ∀ x, (r x).2 ∈ V (r x).1 → u x = readPath R r
          (fun t => (0, Real.smoothTransition (t - c (.inr 0)) • (β₀ - θ₀))) x := by
  obtain ⟨a, ⟨ha, C, hC⟩, har, ha₁, ha₀⟩ := h.exists_isField_between h₁ h₀ hc hk₁ hk₀ hβ₁ hβ₀
    fun t => rfl
  obtain ⟨b, ⟨hb, D, hD⟩, hbr, hb₁, hb₀⟩ := h.exists_isField_between h₁ h₀ hc hk₁ hk₀ hβ₁ hθ₀
    fun t => rfl
  refine ⟨a - b, ⟨⟨ha.sub hb, C + D, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩,
    fun {t} y ht => ?_, fun {j} hj t y ht => ?_⟩, fun x hx => ?_⟩
  · have ht' : 1 < 1 * t := ht
    rw [Pi.sub_apply, ha₀ t (by linarith) y, hb₀ t (by linarith) y]
    exact PiLp.ext (Fin.cases (sub_zero 0) fun i => rfl)
  · rcases j with j | j <;> obtain rfl := Subsingleton.elim j 0
    · have ht' : 1 < -1 * t := ht
      exact sub_eq_zero.2 ((ha₁ t (by linarith) y).trans (hb₁ t (by linarith) y).symm)
    · exact absurd rfl hj
  · rw [Pi.sub_apply, har x hx, hbr x hx, readPath_sub]
    refine congrArg (fun u => readPath R r u x) (funext fun t => ?_)
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Pi.sub_apply, Prod.snd_sub, Prod.snd_add]
      module

end Forms

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [T2Space X] in
private theorem isField_add {A A' : X → FormSpace} (hA : F.theory.IsField A)
    (hA' : F.theory.IsField A') : F.theory.IsField (A + A') := by
  obtain ⟨a, ha⟩ := hA.2
  obtain ⟨b, hb⟩ := hA'.2
  exact ⟨hA.1.add hA'.1, a + b, fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

section Cylinder

variable {N : SliceDatum (𝓡 3)} {A B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hA : N.bundle.IsConnection A} {hB : N.bundle.IsConnection B} {K : ℝ →ᵇ N.ZeroTerm}

/-- **The linearised equations over the cylinder** along the path. -/
private theorem operator_eq_line (h : N.term.AreJoinedTerms hA hB K)
    {g : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hg : g = fun t => A + endTransition t • (B - A)) :
    N.bundle.cylinder.theory.IsField (InstantonKnot.pathForm g) ∧
      N.operator (InstantonKnot.pathForm g) = N.line K := by
  subst hg
  have h1 := exists_norm_line_le hA hB endTransition_mem
  exact ⟨⟨h.isConnectionPath.isConnection_pathForm, h1⟩, SliceDatum.operator_eq_line
    h.isConnectionPath ⟨h.isConnectionPath.isConnection_pathForm, h1⟩ h.apply_eq⟩

/-- **The linearised equations over the cylinder** along the path, from its beginning. -/
private theorem operator_eq_line' (h : N.term.AreJoinedTerms hA hB K) :
    N.bundle.cylinder.theory.IsField
        (InstantonKnot.pathForm fun t => B + (1 - endTransition t) • (A - B)) ∧
      N.operator (InstantonKnot.pathForm fun t => B + (1 - endTransition t) • (A - B)) =
        N.line K :=
  operator_eq_line h (funext fun t => by module)

end Cylinder

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {Q : Family F Λ} {l : Λ} {A A' : PairPath} {a a' : X → FormSpace}
  {K₁ : ℝ →ᵇ N₁.ZeroTerm} {K₀ : ℝ →ᵇ N₀.ZeroTerm}

/-- **The limits of the linearised equations.** -/
theorem operator_mem_of_hasLimits (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
    {B₁ : N₁.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {B₀ : N₀.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB₁ : N₁.bundle.IsConnection B₁) (hB₀ : N₀.bundle.IsConnection B₀) (ha : F.theory.IsField a)
    (h : QuaternionBundle.Ends.HasLimits W (bothForms B₁ B₀) a) :
    Q.operator l a ∈ W.operators (N₁.term.limitTerm hB₁) (N₀.term.limitTerm hB₀) := by
  have hB (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => N₁) (fun _ => N₀)
      k : SliceDatum (𝓡 3)).bundle.IsConnection (bothForms B₁ B₀ k) := by
    rcases k with k | k
    exacts [hB₁, hB₀]
  refine (congrArg (QuaternionBundle.Ends.operators W) (funext fun k => ?_)).le
    (h.operator_mem hQc hl hB ha)
  rcases k with k | k <;> rfl

section Ends

variable [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)]
  (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (hc : c (.inl 0) ≤ c (.inr 0))
  (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
  (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
  (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
include hr hc h h₁ h₀ hk₁ hk₀ hQc hl

/-- **A path of connections over the incoming end** is joined to a connection. -/
private theorem exists_joined_left (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁)
    (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀)
    (ha : F.theory.IsField a) (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hl₁ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    (hK₁ : N₁.term.AreJoinedTerms (h₁.isConnection_toForm hβ₁) (h₁.isConnection_toForm hθ₁) K₁) :
    ∃ x : ℝ → X → FormSpace, (∀ t, F.theory.IsField (x t)) ∧
      (∀ t, QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁))
        (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))) (x t)) ∧
      (∀ᶠ t in atTop, ∀ z, (r z).2 ∈ V (r z).1 → x t z =
        readPath R r (A + (fun s => (0, endTransition (s + t) • (θ₁ - β₁))) - A₀) z) ∧
      IsSplitting atTop (W.pieces (.inl 0)) (fun a => Q.operator l (x (2 * a + 3 - c (.inl 0))))
        ((Q.operator l a).prodMap (N₁.line K₁)) := by
  obtain ⟨u, hu, hr₁⟩ := exists_isOnEnd_left h h₁ h₀ hc hk₁ hk₀ hθ₁ hβ₁ hβ₀
  have hψ : QuaternionBundle.Ends.IsSwitch (Sum.elim (fun _ => -1) (fun _ => 1)
    (.inl 0 : Fin 1 ⊕ Fin 1)) endTransition := isSwitch_endTransition
  refine ⟨fun t => a + fun x => endTransition ((r x).1 - -t) • u x,
    fun t => isField_add ha (hu.isField_late hr hψ (-t)),
    fun t => hl₁.add_late hr hψ hu (add_sub_cancel _ _).symm (fun j hj => ?_) (-t), ?_, ?_⟩
  · rcases j with j | j
    exacts [absurd (congrArg _ (Subsingleton.elim j 0)) hj, rfl]
  · filter_upwards [eventually_ge_atTop (1 - c (.inl 0))] with t ht x hx
    rw [add_sub_right_comm, InstantonKnot.readPath_add, Pi.add_apply, hA x hx, hr₁ x hx,
      sub_neg_eq_add]
    refine congrArg (_ + ·) (smul_readPath (Prod.ext (smul_zero _).symm ?_))
    rcases le_or_gt 0 ((r x).1 + t) with h2 | h2
    · simp only [endTransition_eq_zero h2, zero_smul, Prod.snd_zero]
    · simp only [Real.smoothTransition.one_of_one_le
        (by linarith : 1 ≤ c (.inl 0) - (r x).1), one_smul, Prod.smul_mk]
  · have e (a : ℝ) : -(2 * a + 3 - c (.inl 0)) = -1 * (2 * a + 3) + c (.inl 0) := by ring
    simp only [e]
    have h2 := operator_eq_line hK₁ rfl
    exact hl₁.isSplitting_late hQc hl ha hr hψ hu h2.1 h2.2

/-- **A path of connections over the outgoing end** is joined to a connection. -/
private theorem exists_joined_right (hθ₀ : θ₀ ∈ configurationSpace V₀ G₀ M₀)
    (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀) (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁)
    (ha : F.theory.IsField a) (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hl₀ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (θ₀ - M₀))) a)
    (hK₀ : N₀.term.AreJoinedTerms (h₀.isConnection_toForm hβ₀) (h₀.isConnection_toForm hθ₀) K₀) :
    ∃ x : ℝ → X → FormSpace, (∀ t, F.theory.IsField (x t)) ∧
      (∀ t, QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁))
        (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))) (x t)) ∧
      (∀ᶠ t in atTop, ∀ z, (r z).2 ∈ V (r z).1 → x t z =
        readPath R r (A + (fun s => (0, (1 - endTransition (s - t)) • (β₀ - θ₀))) - A₀) z) ∧
      IsSplitting atTop (W.pieces (.inr 0)) (fun a => Q.operator l (x (2 * a + 3 + c (.inr 0))))
        ((Q.operator l a).prodMap (N₀.line K₀)) := by
  obtain ⟨u, hu, hr₁⟩ := exists_isOnEnd_right h h₁ h₀ hc hk₁ hk₀ hθ₀ hβ₀ hθ₁
  have hψ : QuaternionBundle.Ends.IsSwitch (Sum.elim (fun _ => -1) (fun _ => 1)
    (.inr 0 : Fin 1 ⊕ Fin 1)) fun t => 1 - endTransition t := isSwitch_one_sub
  refine ⟨fun t => a + fun x => (1 - endTransition ((r x).1 - t)) • u x,
    fun t => isField_add ha (hu.isField_late hr hψ t),
    fun t => hl₀.add_late hr hψ hu (add_sub_cancel _ _).symm (fun j hj => ?_) t, ?_, ?_⟩
  · rcases j with j | j
    exacts [rfl, absurd (congrArg _ (Subsingleton.elim j 0)) hj]
  · filter_upwards [eventually_ge_atTop (2 + c (.inr 0))] with t ht x hx
    rw [add_sub_right_comm, InstantonKnot.readPath_add, Pi.add_apply, hA x hx, hr₁ x hx]
    refine congrArg (_ + ·) (smul_readPath (Prod.ext (smul_zero _).symm ?_))
    rcases le_or_gt ((r x).1 - t) (-1) with h2 | h2
    · simp only [endTransition_eq_one h2, sub_self, zero_smul, Prod.snd_zero]
    · simp only [Real.smoothTransition.one_of_one_le
        (by linarith : 1 ≤ (r x).1 - c (.inr 0)), one_smul, Prod.smul_mk]
  · have e (a : ℝ) : 2 * a + 3 + c (.inr 0) = 1 * (2 * a + 3) + c (.inr 0) := by ring
    simp only [e]
    have h2 := operator_eq_line' hK₀
    exact hl₀.isSplitting_late hQc hl ha hr hψ hu h2.1 h2.2

end Ends

/-- **Transport between joined connections** over a cobordism compares the framings of four
operators. -/
theorem isTransportSign_between_iff [CompactSpace (Cover (𝓡 3) N₁.Slice)]
    [CompactSpace (Cover (𝓡 3) N₀.Slice)]
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (hc : c (.inl 0) ≤ c (.inr 0))
    (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀) {P : ℝ → Form → Form}
    (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
    (hQ : ∀ {A : PairPath} {a : X → FormSpace}, F.theory.IsField a →
      (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) →
        𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) (Q.operator l a))
    (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁)
    (hθ₀ : θ₀ ∈ configurationSpace V₀ G₀ M₀) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀)
    (ha : F.theory.IsField a) (ha' : F.theory.IsField a')
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hA' : ∀ x, (r x).2 ∈ V (r x).1 → a' x = readPath R r (A' - A₀) x)
    (hl₁ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    (hl₀ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (θ₀ - M₀))) a')
    (hK₁ : N₁.term.AreJoinedTerms (h₁.isConnection_toForm hβ₁) (h₁.isConnection_toForm hθ₁) K₁)
    (hK₀ : N₀.term.AreJoinedTerms (h₀.isConnection_toForm hβ₀) (h₀.isConnection_toForm hθ₀) K₀)
    {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns} {δ δ' : F.WeightSigns}
    (hδ : W.AreJoinedSigns (N₁.term.limitTerm (h₁.isConnection_toForm hθ₁))
      (N₁.term.limitTerm (h₁.isConnection_toForm hβ₁))
      (N₀.term.limitTerm (h₀.isConnection_toForm hθ₀))
      (N₀.term.limitTerm (h₀.isConnection_toForm hβ₀)) σ₁ σ₀ δ δ')
    {b k₁ k₀ m : Border PairPath PairPath} {s s₁ s₀ s' σ : ℤ}
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hm : ∀ i, (fun u => m.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hk₁' : (cylinderData V₁ G₁).IsTestBorder k₁) (hk₀' : (cylinderData V₀ G₀).IsTestBorder k₀)
    (hs : 𝒮.HasSign hr.isExponent (Q.operator l a) δ b s)
    (hs' : 𝒮.HasSign hr.isExponent (Q.operator l a') δ' m s')
    (hs₁ : 𝒮₁.HasSign K₁ σ₁ k₁ s₁) (hs₀ : 𝒮₀.HasSign K₀ σ₀ k₀ s₀) :
    (cobordismSpaces V G).IsTransportSign
      (fun T ρ => cobordismOperator V G P
        ((1 - ρ) • (A + fun t => (0, endTransition (t + T) • (θ₁ - β₁))) +
          ρ • (A' + fun t => (0, (1 - endTransition (t - T)) • (β₀ - θ₀)))))
      (fun T => b.append (k₁.transport (shift (-T)) (shift T)))
      (fun T => (k₀.transport (shift T) (shift (-T))).append m) σ ↔
        σ = b.productSign k₁ * k₀.productSign m * (s * s₁ * (s₀ * s')) := by
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  obtain ⟨x, hx, hxl, hxr, hxs⟩ := exists_joined_left hr hc h h₁ h₀ hk₁ hk₀ hQc hl hθ₁ hβ₁ hβ₀ ha hA
    hl₁ hK₁
  obtain ⟨y, hy, hyl, hyr, hys⟩ := exists_joined_right hr hc h h₁ h₀ hk₁ hk₀ hQc hl hθ₀ hβ₀ hθ₁ ha'
    hA' hl₀ hK₀
  have hD : ∀ᶠ t in atTop, ContinuousOn (fun ρ : ℝ => Q.operator l (x t + ρ • (y t - x t)))
      (Icc 0 1) ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, 𝒮.IsOperator hr.isExponent (cobordismOperator V G P
        ((1 - ρ) • (A + fun s => (0, endTransition (s + t) • (θ₁ - β₁))) +
          ρ • (A' + fun s => (0, (1 - endTransition (s - t)) • (β₀ - θ₀)))))
            (Q.operator l (x t + ρ • (y t - x t))) ∧
      Q.operator l (x t + ρ • (y t - x t)) ∈ W.operators
        (N₁.term.limitTerm (h₁.isConnection_toForm hθ₁))
        (N₀.term.limitTerm (h₀.isConnection_toForm hβ₀)) := by
    filter_upwards [hxr, hyr] with t hx' hy'
    refine ⟨(Q.continuous_operator_line l (hx t) (hy t) ((hyl t).isNear (hxl t)).memLp_four
      hC).continuousOn, fun ρ _ => ⟨hQ (Family.isField_line (hx t) (hy t) ρ) fun z hz => ?_, ?_⟩⟩
    · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hx' z hz, hy' z hz, readPath_sub,
        smul_readPath (v := ρ • _) rfl, ← InstantonKnot.readPath_add]
      exact congrArg (fun u => readPath R r u z) (by module)
    · exact operator_mem_of_hasLimits hQc hl (h₁.isConnection_toForm hθ₁)
        (h₀.isConnection_toForm hβ₀) (Family.isField_line (hx t) (hy t) ρ) ((hxl t).line (hyl t) ρ)
  refine isTransportSign_joined_iff hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hD ?_ ?_
    (operator_mem_of_hasLimits hQc hl _ _ ha hl₁) (operator_mem_of_hasLimits hQc hl _ _ ha' hl₀)
      hK₁.tendsto_atBot hK₁.tendsto_atTop hK₀.tendsto_atBot hK₀.tendsto_atTop hδ hb hm hk₁' hk₀' hs
        hs' hs₁ hs₀
  · simpa only [zero_smul, add_zero] using hxs
  · simpa only [one_smul, add_sub_cancel] using hys

end FurtherProofs.Orbifold
