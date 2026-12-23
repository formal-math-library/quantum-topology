import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Count
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Cycles
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Representation

/-!
# The admissible configurations of a pointed model as flows

The configurations that are admissible at every vertex are the flows with values in the classes
of lifted labels modulo the kernel. With this identification the count of the fixed vectors of the
representation by the plaquette operators gives the dimension of the ground space: `|G|^P` times
it is the number of flows times the number of families of classes with zero boundary and trivial
character.

## Main definitions

* `LatticeConjectures.PointedLift.stateOf`: the configuration of a flow.

## Main results

* `LatticeConjectures.PointedLift.exists_flow_of_liftsTo`: admissible configurations are flows.
* `LatticeConjectures.PointedLift.card_pow_mul_finrank_groundSpace`: the dimension formula.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The configuration whose labels along the branching are those of a flow. -/
noncomputable def stateOf (y : Flows.flows Γ (A ⧸ K.kernel)) : (x : E ⊕ V) → T.SiteBasis Γ x :=
  (K.exists_dartLabel_eq b.2 fun e => Quotient.out (y.1 (b.1 e))).choose

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq D] in
/-- The label of the configuration of a flow on an edge. -/
theorem dartLabel_stateOf (y : Flows.flows Γ (A ⧸ K.kernel)) (e : E) :
    T.dartLabel Γ (K.stateOf b y) (b.1 e) = K.labelOf (y.1 (b.1 e)) := by
  rw [stateOf, (K.exists_dartLabel_eq b.2 fun e => Quotient.out (y.1 (b.1 e))).choose_spec e,
    ← labelOf_mk]
  exact congrArg _ (Quotient.out_eq _)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A flow is given by its values along the branching. -/
theorem flow_ext {y y' : Flows.flows Γ (A ⧸ K.kernel)} (h : ∀ e, y.1 (b.1 e) = y'.1 (b.1 e)) :
    y = y' := by
  refine Subtype.ext (funext fun d => ?_)
  by_cases ho : b.1 (Γ.edge d) = d
  · rw [← ho, h]
  · have hd : Γ.flip (b.1 (Γ.edge d)) = d := by
      rw [IsBranching.dir_edge_eq_flip b.2 ho, Γ.flip_flip]
    rw [← hd, ((Flows.mem_flows Γ).1 y.2).1, ((Flows.mem_flows Γ).1 y'.2).1, h]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Different flows have different configurations. -/
theorem stateOf_injective : Function.Injective (K.stateOf b) := fun y y' h =>
  K.flow_ext b fun e => K.labelOf_bijective.1 <| by
    rw [← K.dartLabel_stateOf b y, ← K.dartLabel_stateOf b y', h]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A configuration with lifted labels without outflow is the configuration of a flow. -/
theorem exists_flow_of_liftsTo {c : (x : E ⊕ V) → T.SiteBasis Γ x} {lam : E → A}
    (hc : K.LiftsTo b.1 c lam) :
    ∃ y, K.stateOf b y = c ∧ ∀ e, y.1 (b.1 e) = (lam e : A ⧸ K.kernel) := by
  let y : D → A ⧸ K.kernel := fun d => ((flow Γ b.1 d (lam (Γ.edge d)) : A) : A ⧸ K.kernel)
  have hy : y ∈ Flows.flows Γ (A ⧸ K.kernel) := (Flows.mem_flows Γ).2
    ⟨fun d => by simp [y, Γ.edge_flip_apply, flow_flip Γ b.2], fun v => by
      have h := congrArg (QuotientAddGroup.mk' K.kernel) (congrFun hc.2 v)
      rw [outflow_apply, map_sum, Pi.zero_apply, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h
      split_ifs <;> simp [y]⟩
  have hval : ∀ e, y (b.1 e) = (lam e : A ⧸ K.kernel) := fun e => by
    simp [y, flow, b.2.1 e]
  refine ⟨⟨y, hy⟩, (K.config_eq_iff b.2 _ _).2 fun e => ?_, hval⟩
  rw [K.dartLabel_stateOf b, hc.1]
  exact congrArg K.labelOf (hval e)

variable {P : Type*} [Fintype P] [DecidableEq P] (L : PlaquetteCurves Γ P)

omit [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] in
include L in
/-- The configuration of a flow has lifted labels without outflow. -/
theorem exists_liftsTo_stateOf (y : Flows.flows Γ (A ⧸ K.kernel)) :
    ∃ lam, K.LiftsTo b.1 (K.stateOf b y) lam ∧ ∀ e, y.1 (b.1 e) = (lam e : A ⧸ K.kernel) := by
  classical
  have hadm : ∀ v, T.IsAdmissibleAt Γ b.1 (K.stateOf b y) v := fun v => by
    rw [K.isAdmissibleAt_iff b.2 L.trivalent (lam := fun e => Quotient.out (y.1 (b.1 e)))
      (fun e => by
        rw [K.dartLabel_stateOf b, ← labelOf_mk]
        exact congrArg _ (Quotient.out_eq _).symm) v,
      ← QuotientAddGroup.eq_zero_iff, outflow_apply, ← QuotientAddGroup.mk'_apply, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (((Flows.mem_flows Γ).1 y.2).2 v)
    split_ifs with hd
    · rw [flow]
      by_cases ho : b.1 (Γ.edge d) = d
      · rw [if_pos ho, QuotientAddGroup.mk'_apply, ho]
        exact Quotient.out_eq _
      · rw [if_neg ho, map_neg, QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq',
          IsBranching.dir_edge_eq_flip b.2 ho, ((Flows.mem_flows Γ).1 y.2).1 d, neg_neg]
    · exact map_zero _
  obtain ⟨lam, hlam⟩ := K.exists_liftsTo b L.trivalent hadm
  exact ⟨lam, hlam, fun e => K.labelOf_bijective.1 <| by
    rw [labelOf_mk, ← hlam.1, K.dartLabel_stateOf b]⟩

/-- **The dimension of the ground space.** For a boundary `bd` and phases `φ` with the cocycle
law that give the columns of the loop operators, a boundary `bdG` on classes compatible with `bd`
and characters `ψ` by which the phases vary where the boundary vanishes, `|G|^P` times the
dimension of the ground space is the number of flows times the number of families of classes with
zero boundary and trivial character, if each of these has a lift with phase one at zero. -/
theorem card_pow_mul_finrank_groundSpace [Fintype (A ⧸ K.kernel)]
    (bd : (P → A) →+ (E → A)) (φ : (P → A) → (E → A) → Circle)
    (hφ : ∀ σ τ lam, φ (σ + τ) lam = φ σ (lam + bd τ) * φ τ lam)
    (hcol : ∀ p (s : A) c lam, K.LiftsTo b.1 c lam →
      ∃ c', K.LiftsTo b.1 c' (lam + bd (Pi.single p s)) ∧
        L.loopOp T B b p (K.proj s) (EuclideanSpace.single c 1) =
          (φ (Pi.single p s) lam : ℂ) • EuclideanSpace.single c' 1)
    (bdG : (P → A ⧸ K.kernel) → Flows.flows Γ (A ⧸ K.kernel))
    (hbdG : ∀ σ : P → A, ∀ e,
      (bdG fun p => (σ p : A ⧸ K.kernel)).1 (b.1 e) = (bd σ e : A ⧸ K.kernel))
    (ψ : (P → A ⧸ K.kernel) → AddChar (Flows.flows Γ (A ⧸ K.kernel)) ℂ)
    (hψ : ∀ (σ : P → A) (lam : E → A) (y : Flows.flows Γ (A ⧸ K.kernel)),
      bdG (fun p => (σ p : A ⧸ K.kernel)) = 0 → outflow Γ b.1 lam = 0 →
        (∀ e, y.1 (b.1 e) = (lam e : A ⧸ K.kernel)) →
          (φ σ lam : ℂ) = φ σ 0 * ψ (fun p => (σ p : A ⧸ K.kernel)) y)
    (h₀ : ∀ k, bdG k = 0 → ψ k = 0 →
      ∃ σ : P → A, (fun p => (σ p : A ⧸ K.kernel)) = k ∧ φ σ 0 = 1) :
    ((Nat.card (A ⧸ K.kernel) ^ Fintype.card P : ℕ) : ℂ) *
        Module.finrank ℂ (L.groundSpace T B b) =
      Nat.card (Flows.flows Γ (A ⧸ K.kernel)) * Nat.card {k // bdG k = 0 ∧ ψ k = 0} := by
  classical
  rw [K.groundSpace_eq_fixedSpace L b bd φ hφ hcol]
  let := Fintype.ofFinite (Flows.flows Γ (A ⧸ K.kernel))
  choose lift hlift hliftv using fun y => K.exists_liftsTo_stateOf b L y
  let χ : (P → A ⧸ K.kernel) → Flows.flows Γ (A ⧸ K.kernel) → ℂ := fun k y =>
    φ (fun p => Quotient.out (k p)) (lift y)
  have key : ∀ (σ : P → A) (y : Flows.flows Γ (A ⧸ K.kernel)) (lam : E → A),
      K.LiftsTo b.1 (K.stateOf b y) lam →
        K.gaugeOp L b (fun p => (σ p : A ⧸ K.kernel)) (EuclideanSpace.single (K.stateOf b y) 1) =
          (φ σ lam : ℂ) • EuclideanSpace.single
            (K.stateOf b (y + bdG fun p => (σ p : A ⧸ K.kernel))) 1 := by
    intro σ y lam h
    obtain ⟨c', hc', e'⟩ := K.gaugeOp_single L b bd φ hφ hcol σ h
    obtain ⟨y', hy', hv'⟩ := K.exists_flow_of_liftsTo b hc'
    have hyy : y' = y + bdG fun p => (σ p : A ⧸ K.kernel) := K.flow_ext b fun e => by
      rw [hv' e, AddSubgroup.coe_add, Pi.add_apply, Pi.add_apply, hbdG σ e, QuotientAddGroup.mk_add]
      congr 1
      exact K.labelOf_bijective.1 (by rw [labelOf_mk, ← h.1, K.dartLabel_stateOf b])
    rw [e', ← hy', hyy]
  have hχ : ∀ (σ : P → A) (y : Flows.flows Γ (A ⧸ K.kernel)) (lam : E → A),
      K.LiftsTo b.1 (K.stateOf b y) lam → χ (fun p => (σ p : A ⧸ K.kernel)) y = φ σ lam := by
    intro σ y lam h
    have h1 := key σ y lam h
    have h2 := key (fun p => Quotient.out (σ p : A ⧸ K.kernel)) y (lift y) (hlift y)
    have hk : (fun p => ((Quotient.out (σ p : A ⧸ K.kernel) : A) : A ⧸ K.kernel)) =
        fun p => (σ p : A ⧸ K.kernel) := funext fun p => Quotient.out_eq _
    rw [hk] at h2
    have := congrArg (fun w => w (K.stateOf b (y + bdG fun p => (σ p : A ⧸ K.kernel))))
      (h2.symm.trans h1)
    simpa [χ] using this
  have hmk : ∀ k : P → A ⧸ K.kernel,
      (fun p => ((Quotient.out (k p) : A) : A ⧸ K.kernel)) = k :=
    fun k => funext fun p => Quotient.out_eq _
  have hzero : K.LiftsTo b.1 (K.stateOf b 0) 0 :=
    ⟨fun e => by rw [K.dartLabel_stateOf b]; rfl, map_zero _⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := Flows.flows Γ (A ⧸ K.kernel))]
  refine MonomialRep.card_mul_finrank_eq_card_mul _ (K.gaugeOp_comp L b bd φ hφ hcol) (K.stateOf b)
    (K.stateOf_injective b) bdG χ (fun k y => ?_) (fun k c hc => ?_) ψ (fun k hk y => ?_)
    fun k hk hψ0 => ?_
  · have := key (fun p => Quotient.out (k p)) y (lift y) (hlift y)
    rwa [hmk] at this
  · refine K.gaugeOp_single_of_not L b k fun hadm => hc ?_
    obtain ⟨lam, hlam⟩ := K.exists_liftsTo b L.trivalent hadm
    obtain ⟨y, hy, -⟩ := K.exists_flow_of_liftsTo b hlam
    exact ⟨y, hy⟩
  · have h := hψ (fun p => Quotient.out (k p)) (lift y) y (by rw [hmk, hk]) (hlift y).2 (hliftv y)
    rw [hmk] at h
    have hz := hχ (fun p => Quotient.out (k p)) 0 0 hzero
    rw [hmk] at hz
    rw [hz]
    exact h
  · obtain ⟨σ, rfl, hσ⟩ := h₀ k hk hψ0
    rw [hχ σ 0 0 hzero, hσ, Circle.coe_one]

end LatticeConjectures.PointedLift
