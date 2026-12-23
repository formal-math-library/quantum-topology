import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Swing
import Mathlib.Algebra.BigOperators.Pi

/-!
# Configurations with lifted labels

A configuration of a pointed theory is given by the labels of its edges, read along the branching.
With lifted labels `lam : E → A` it is admissible at a vertex exactly when the outflow of `lam`
there lies in the kernel of the projection, and every configuration that is admissible everywhere
has lifted labels whose outflow vanishes at every vertex: the defects sum to zero on each
component of the graph, so they are the outflow of a chain with values in the kernel.

## Main definitions

* `LatticeConjectures.PointedLift.outflow`: the outflow of a chain at a vertex.

## Main results

* `LatticeConjectures.PointedLift.exists_outflow_eq_zero`: correcting a chain to a cycle.
* `LatticeConjectures.PointedLift.exists_dartLabel_eq`: every chain is the lift of a configuration.
* `LatticeConjectures.PointedLift.config_eq_iff`: configurations are equal when their labels are.
* `LatticeConjectures.PointedLift.isStateAt_iff`: the state at a root from lifted labels.
* `LatticeConjectures.PointedLift.isAdmissibleAt_iff`: admissibility from lifted labels.
* `LatticeConjectures.PointedLift.exists_balanced_lift`: admissible configurations lift to
  balanced labels.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

section Chains

variable {A : Type*} [AddCommGroup A] {D : Type*} [Fintype D] [DecidableEq D] {V E F : Type*}
  [DecidableEq V] (Γ : CombinatorialMapB D V E F) (dir : E → D)

omit [DecidableEq V] in
/-- What flows out of a vertex at a dart flows in at the other end of its edge. -/
theorem flow_flip {dir : E → D} (hb : Γ.IsBranching dir) (d : D) (x : A) :
    flow Γ dir (Γ.flip d) x = -flow Γ dir d x := by
  simp only [flow, Γ.edge_flip_apply]
  by_cases ho : dir (Γ.edge d) = d
  · simp [ho, (Γ.flip_ne d).symm]
  · simp [IsBranching.dir_edge_eq_flip hb ho, Γ.flip_ne d]

/-- The outflow of a chain at each vertex, as a homomorphism. -/
def outflow : (E → A) →+ V → A where
  toFun lam v := ∑ d, if Γ.vert d = v then flow Γ dir d (lam (Γ.edge d)) else 0
  map_zero' := by
    funext v
    simp [flow_zero]
  map_add' lam lam' := by
    funext v
    simp only [Pi.add_apply, flow_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

/-- The outflow of a chain at a vertex. -/
theorem outflow_apply (lam : E → A) (v : V) :
    outflow Γ dir lam v = ∑ d, if Γ.vert d = v then flow Γ dir d (lam (Γ.edge d)) else 0 :=
  rfl

variable [DecidableEq E]

/-- The outflow of a chain on one edge. -/
theorem outflow_single {dir : E → D} (hb : Γ.IsBranching dir) (e : E) (x : A) :
    outflow Γ dir (Pi.single e x) =
      Pi.single (Γ.vert (dir e)) x - Pi.single (Γ.vert (Γ.flip (dir e))) x := by
  funext v
  rw [outflow_apply, Fintype.sum_eq_add (dir e) (Γ.flip (dir e)) (Γ.flip_ne _).symm]
  · have hf : flow Γ dir (dir e) x = x := by simp [flow, hb.1 e]
    rw [Γ.edge_flip_apply, hb.1 e, Pi.single_eq_same, flow_flip Γ hb, hf, Pi.sub_apply,
      Pi.single_apply, Pi.single_apply, sub_eq_add_neg]
    simp only [eq_comm (a := v)]
    split_ifs <;> simp
  · rintro d ⟨h₁, h₂⟩
    have hne : Γ.edge d ≠ e := fun h => by
      rcases (Γ.edge_eq_iff (dir e) d).1 ((hb.1 e).trans h.symm) with h' | h'
      exacts [h₁ h', h₂ h']
    simp [Pi.single_eq_of_ne hne, flow_zero]

/-- A chain whose outflow lies in a subgroup differs by a chain with values in that subgroup from
one without outflow. -/
theorem exists_outflow_eq_zero {dir : E → D} (hb : Γ.IsBranching dir) [Fintype V]
    (S : AddSubgroup A) (lam : E → A) (h : ∀ v, outflow Γ dir lam v ∈ S) :
    ∃ δ : E → A, (∀ e, δ e ∈ S) ∧ ∀ v, outflow Γ dir (lam + δ) v = 0 := by
  classical
  let r : Setoid V :=
    ⟨fun v w => ∀ x ∈ S, ∃ μ : E → A, (∀ e, μ e ∈ S) ∧
        outflow Γ dir μ = Pi.single v x - Pi.single w x,
      fun v x _ => ⟨0, fun _ => zero_mem S, by simp⟩,
      fun {v w} hvw x hx => by
        obtain ⟨μ, h₁, h₂⟩ := hvw x hx
        exact ⟨-μ, fun e => neg_mem (h₁ e), by rw [map_neg, h₂, neg_sub]⟩,
      fun {u v w} huv hvw x hx => by
        obtain ⟨μ, h₁, h₂⟩ := huv x hx
        obtain ⟨ν, k₁, k₂⟩ := hvw x hx
        exact ⟨μ + ν, fun e => add_mem (h₁ e) (k₁ e), by rw [map_add, h₂, k₂, sub_add_sub_cancel]⟩⟩
  let rep : V → V := fun v => (Quotient.mk r v).out
  have hrep : ∀ v, r.r v (rep v) := fun v => r.iseqv.symm (Quotient.mk_out (s := r) v)
  have hflip : ∀ d, rep (Γ.vert (Γ.flip d)) = rep (Γ.vert d) := fun d => by
    refine congrArg Quotient.out (Quotient.sound ?_)
    have hedge : ∀ e, r.r (Γ.vert (dir e)) (Γ.vert (Γ.flip (dir e))) := fun e x hx =>
      ⟨Pi.single e x, fun e' => by
        rcases eq_or_ne e' e with rfl | he
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne he]
          exact zero_mem S, outflow_single Γ hb e x⟩
    by_cases ho : dir (Γ.edge d) = d
    · exact r.iseqv.symm (ho ▸ hedge (Γ.edge d))
    · have e := IsBranching.dir_edge_eq_flip hb ho
      have := hedge (Γ.edge d)
      rwa [e, Γ.flip_flip] at this
  choose μ hμS hμ using fun v => hrep v (outflow Γ dir lam v) (h v)
  refine ⟨-∑ v, μ v, fun e => by
    rw [Pi.neg_apply, Finset.sum_apply]
    exact neg_mem (sum_mem fun v _ => hμS v e), fun w => ?_⟩
  have hcancel : ∑ v, (if rep v = w then outflow Γ dir lam v else 0) = 0 := by
    simp only [outflow_apply, Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    have hd : ∀ d, ∑ v, (if rep v = w then
        if Γ.vert d = v then flow Γ dir d (lam (Γ.edge d)) else 0 else 0) =
          if rep (Γ.vert d) = w then flow Γ dir d (lam (Γ.edge d)) else 0 := fun d => by
      rw [Fintype.sum_eq_single (Γ.vert d) fun v hv => by rw [if_neg (Ne.symm hv)]; simp,
        if_pos rfl]
    simp only [hd]
    refine Finset.sum_involution (fun d _ => Γ.flip d) (fun d _ => ?_)
      (fun d _ _ => Γ.flip_ne d) (fun d _ => Finset.mem_univ _) (fun d _ => Γ.flip_flip d)
    rw [hflip, Γ.edge_flip_apply, flow_flip Γ hb]
    split_ifs <;> simp
  simp only [map_add, map_neg, map_sum, hμ, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
    Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, eq_comm (a := w), hcancel,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_zero, add_neg_cancel]

end Chains

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The label of a sum depends on the labels of the summands alone. -/
theorem proj_add_congr {x x' y y' : A} (hx : K.proj x = K.proj x') (hy : K.proj y = K.proj y') :
    K.proj (x + y) = K.proj (x' + y') :=
  K.eq_proj_add x' y' _ (hx ▸ hy ▸ K.nonempty_V x y)

/-- The elements over the vacuum label form a subgroup. -/
def kernel : AddSubgroup A where
  carrier := {x | K.proj x = T.one}
  zero_mem' := K.proj_zero
  add_mem' {x y} hx hy := (K.proj_add_congr (hx.trans K.proj_zero.symm)
    (hy.trans K.proj_zero.symm)).trans (by rw [add_zero, K.proj_zero])
  neg_mem' {x} hx := by
    change K.proj (-x) = T.one
    rw [K.proj_neg, hx, ← K.proj_zero, ← K.proj_neg, neg_zero]

/-- An element is in the kernel exactly when its label is the vacuum. -/
theorem mem_kernel {x : A} : x ∈ K.kernel ↔ K.proj x = T.one :=
  Iff.rfl

/-- Two elements have one label exactly when their difference is in the kernel. -/
theorem proj_eq_iff {x y : A} : K.proj x = K.proj y ↔ x - y ∈ K.kernel := by
  rw [mem_kernel, sub_eq_add_neg]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [K.proj_add_congr h (rfl : K.proj (-y) = _), add_neg_cancel, K.proj_zero]
  · have := K.proj_add_congr (h.trans K.proj_zero.symm) (rfl : K.proj y = _)
    rwa [neg_add_cancel_right, zero_add] at this

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {dir : E → D} (hb : Γ.IsBranching dir)

include K in
omit [DecidableEq D] in
/-- The site of a vertex is blank. -/
theorem site_vertex_eq_none (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    c (Sum.inr v) = none := by
  rcases h : c (Sum.inr v) with _ | ⟨⟨a, b, w, ψ⟩, hx⟩
  · rfl
  · exact absurd (Fintype.card_le_one_iff_subsingleton.2 (K.subsingleton_V a b w)) (not_le.2 hx)

include hb

/-- The label of every dart of a configuration with lifted labels `lam`. -/
theorem dartLabel_eq {c : (x : E ⊕ V) → T.SiteBasis Γ x} {lam : E → A}
    (h : ∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e)) (d : D) :
    T.dartLabel Γ c d = K.proj (flow Γ dir d (lam (Γ.edge d))) := by
  unfold flow
  by_cases ho : dir (Γ.edge d) = d
  · rw [if_pos ho, ← h, ho]
  · have hd : Γ.flip (dir (Γ.edge d)) = d := by
      rw [IsBranching.dir_edge_eq_flip hb ho, Γ.flip_flip]
    rw [if_neg ho, K.proj_neg, ← h]
    conv_lhs => rw [← hd]
    exact dartLabel_flip c _

omit [DecidableEq D] in
/-- Every chain is the lift of a configuration. -/
theorem exists_dartLabel_eq (lam : E → A) :
    ∃ c : (x : E ⊕ V) → T.SiteBasis Γ x, ∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e) := by
  classical
  obtain ⟨c, hc⟩ := exists_localConfig_eq (T := T) hb (FusionTheory.dual_dual T)
    (fun v => (fun d => K.proj (lam (Γ.edge d.1)), none))
    fun d => by simp [hb.1]
  refine ⟨c, fun e => ?_⟩
  have := congrFun (congrArg Prod.fst (hc (Γ.vert (dir e)))) ⟨dir e, rfl⟩
  simpa [localConfig, hb.1] using this

omit [DecidableEq D] hb in
/-- Every configuration has lifted labels. -/
theorem exists_lift (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    ∃ lam : E → A, ∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e) :=
  ⟨fun e => (K.proj_surjective (T.dartLabel Γ c (dir e))).choose,
    fun e => (K.proj_surjective (T.dartLabel Γ c (dir e))).choose_spec.symm⟩

include K in
/-- Two configurations are equal exactly when their labels along the branching are. -/
theorem config_eq_iff (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    c = c' ↔ ∀ e, T.dartLabel Γ c (dir e) = T.dartLabel Γ c' (dir e) := by
  refine ⟨fun h e => h ▸ rfl, fun h => localConfig_injective hb (funext fun v => ?_)⟩
  exact Prod.ext (funext fun d => h _)
    ((K.site_vertex_eq_none c v).trans (K.site_vertex_eq_none c' v).symm)

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit hb in
/-- The outflow at a vertex is the flow at the three darts of any of its darts. -/
theorem outflow_eq [DecidableEq V] (lam : E → A) (r : D) :
    outflow Γ dir lam (Γ.vert r) = flow Γ dir r (lam (Γ.edge r)) +
      flow Γ dir (Γ.rot r) (lam (Γ.edge (Γ.rot r))) +
      flow Γ dir (Γ.rot (Γ.rot r)) (lam (Γ.edge (Γ.rot (Γ.rot r)))) := by
  have he : Finset.univ.filter (fun d => Γ.vert d = Γ.vert r) =
      {r, Γ.rot r, Γ.rot (Γ.rot r)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => hΓ.eq_or_eq_or_eq_of_vert_eq h, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp [Γ.vert_rot_apply]
  rw [outflow_apply, ← Finset.sum_filter, he, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, add_assoc]
  · simpa using (hΓ.rot_ne (Γ.rot r)).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hΓ.rot_ne r).symm, (hΓ.rot_rot_ne r).symm⟩

omit hb in
/-- The outflow at the vertex of a root is, up to sign, the amount by which its legs exceed it. -/
theorem outflow_root [DecidableEq V] (lam : E → A) {r : D} (hr : Γ.IsRoot dir r) :
    outflow Γ dir lam (Γ.vert r) = (if dir (Γ.edge r) = r then -1 else (1 : ℤ)) •
      (lam (Γ.edge (Γ.firstLeg dir r)) + lam (Γ.edge (Γ.secondLeg dir r)) - lam (Γ.edge r)) := by
  obtain ⟨hA, hB⟩ := hr
  rw [outflow_eq hΓ]
  unfold flow firstLeg secondLeg
  by_cases ho : dir (Γ.edge r) = r
  · simp only [if_pos ho, if_neg (hA.1 ho), if_neg (hB.1 ho), neg_smul, one_smul]
    abel
  · simp only [if_neg ho, if_pos (not_not.1 (mt hA.2 ho)), if_pos (not_not.1 (mt hB.2 ho)),
      one_smul]
    abel

omit hb in
/-- Labels balance at a root exactly when the outflow at its vertex vanishes. -/
theorem isBalancedAt_iff [DecidableEq V] (lam : E → A) {r : D} (hr : Γ.IsRoot dir r) :
    IsBalancedAt Γ dir (fun d => lam (Γ.edge d)) r ↔ outflow Γ dir lam (Γ.vert r) = 0 := by
  rw [outflow_root hΓ lam hr, IsBalancedAt]
  split_ifs <;> simp only [neg_smul, one_smul, neg_eq_zero, sub_eq_zero] <;>
    exact ⟨fun h => h.symm, fun h => h.symm⟩

omit hΓ in
/-- The three labels that a vertex state must have at a root are those of the lifted labels. -/
theorem stateLabels_eq {c : (x : E ⊕ V) → T.SiteBasis Γ x} {lam : E → A}
    (h : ∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e)) {r : D} (hr : Γ.IsRoot dir r) :
    T.stateLabels Γ dir c r = (K.proj (lam (Γ.edge (Γ.firstLeg dir r))),
      K.proj (lam (Γ.edge (Γ.secondLeg dir r))), K.proj (lam (Γ.edge r))) := by
  obtain ⟨hA, hB⟩ := id hr
  unfold stateLabels firstLeg secondLeg
  simp only [K.dartLabel_eq hb h, flow]
  by_cases ho : dir (Γ.edge r) = r
  · simp [hr, ho, hA.1 ho, hB.1 ho, ← K.proj_neg]
  · simp [ho, not_not.1 (mt hA.2 ho), not_not.1 (mt hB.2 ho), ← K.proj_neg]

omit hΓ in
/-- At a root where the lifted labels balance modulo the kernel the configuration has one state,
the state of the lifted labels. -/
theorem isStateAt_iff {c : (x : E ⊕ V) → T.SiteBasis Γ x} {lam : E → A}
    (h : ∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e)) {r : D} (hr : Γ.IsRoot dir r)
    (hbal : K.proj (lam (Γ.edge r)) = K.proj (lam (Γ.edge (Γ.firstLeg dir r)) +
      lam (Γ.edge (Γ.secondLeg dir r)))) (X : Σ a b c, T.V a b c) :
    T.IsStateAt Γ dir c r X ↔ X = K.vertexState Γ dir (fun d => lam (Γ.edge d)) r := by
  rw [IsStateAt, K.stateLabels_eq hb h hr, K.site_vertex_eq_none c]
  constructor
  · rintro ⟨hl, -⟩
    simp only [Prod.mk.injEq] at hl
    exact K.state_ext hl.1 hl.2.1 (hl.2.2.trans hbal)
  · rintro rfl
    exact ⟨by rw [hbal]; rfl, K.card_V_proj_add _ _⟩

/-- A configuration is admissible at the vertex of a root exactly when the outflow of its lifted
labels there is in the kernel. -/
theorem isAdmissibleAt_iff [DecidableEq V] {c : (x : E ⊕ V) → T.SiteBasis Γ x} {lam : E → A}
    (h : ∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e)) (v : V) :
    T.IsAdmissibleAt Γ dir c v ↔ outflow Γ dir lam v ∈ K.kernel := by
  obtain ⟨r, ⟨rfl, hr⟩, hu⟩ := IsBranching.existsUnique_isRoot hb hΓ v
  have hiff : (∃ X, T.IsStateAt Γ dir c r X) ↔ outflow Γ dir lam (Γ.vert r) ∈ K.kernel := by
    have hout : outflow Γ dir lam (Γ.vert r) ∈ K.kernel ↔
        K.proj (lam (Γ.edge r)) = K.proj (lam (Γ.edge (Γ.firstLeg dir r)) +
          lam (Γ.edge (Γ.secondLeg dir r))) := by
      rw [outflow_root hΓ lam hr, K.proj_eq_iff, ← neg_mem_iff (x := lam (Γ.edge r) - _), neg_sub]
      split_ifs <;> simp only [neg_smul, one_smul, neg_mem_iff]
    rw [hout]
    refine ⟨fun ⟨X, hX⟩ => ?_, fun hbal => ⟨_, (K.isStateAt_iff hb h hr hbal _).2 rfl⟩⟩
    obtain ⟨⟨a, b, w, ψ⟩, hX⟩ := X, hX
    rw [IsStateAt, K.stateLabels_eq hb h hr, Prod.mk.injEq, Prod.mk.injEq] at hX
    obtain ⟨⟨h₁, h₂, h₃⟩, -⟩ := hX
    dsimp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact K.eq_proj_add _ _ _ ⟨ψ⟩
  rw [← hiff]
  refine ⟨fun ha => ha r rfl (Or.inl hr), fun hx r' hr' hroot => ?_⟩
  rcases hroot with hroot | hroot
  · obtain rfl := hu r' ⟨hr', hroot⟩
    exact hx
  · exact absurd hr (hroot r rfl)

/-- A configuration that is admissible at every vertex has lifted labels that balance at every
root. -/
theorem exists_balanced_lift [Fintype V] (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (hc : ∀ v, T.IsAdmissibleAt Γ dir c v) :
    ∃ lam : E → A, (∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e)) ∧
      ∀ r, Γ.IsRoot dir r → IsBalancedAt Γ dir (fun d => lam (Γ.edge d)) r := by
  classical
  obtain ⟨lam, hlam⟩ := K.exists_lift (Γ := Γ) (dir := dir) c
  obtain ⟨δ, hδ, h0⟩ := exists_outflow_eq_zero Γ hb K.kernel lam
    fun v => (K.isAdmissibleAt_iff hb hΓ hlam v).1 (hc v)
  refine ⟨lam + δ, fun e => (hlam e).trans (K.proj_eq_iff.2 ?_),
    fun r hr => (isBalancedAt_iff hΓ (lam + δ) hr).2 (h0 _)⟩
  simpa using neg_mem (hδ e)

end LatticeConjectures.PointedLift
