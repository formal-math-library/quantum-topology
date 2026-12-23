import Canon.CombinatorialMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel

/-!
# Flows on a graph and their duality with differences of potentials

The darts of a combinatorial map carry a flow with values in an abelian group `G` when the two
darts of an edge carry opposite values and the values at each vertex sum to zero: the one-cycles
of the graph.

## Main results

* `LatticeConjectures.Flows.card_flows_mul`: `|flows| * |G|^V = |G|^(E + c)`, `c` the number of
  components of the graph.
* `LatticeConjectures.Flows.card_locallyConstant`: the functions on the vertices that are constant
  along the edges are `|G|^c` in number.
* `LatticeConjectures.Flows.exists_potential`: an antisymmetric function that pairs trivially
  with every flow under a pairing without right kernel is the difference of a potential.
* `LatticeConjectures.Flows.pairing_potential`: a difference of a potential pairs trivially.
-/

namespace LatticeConjectures.Flows

open CombinatorialMapB

variable {D V E F : Type*} [Fintype D] [DecidableEq V] (Γ : CombinatorialMapB D V E F)
  (G : Type*) [AddCommGroup G]

/-- The functions on darts that take opposite values on the two darts of an edge. -/
def antisymm : AddSubgroup (D → G) where
  carrier := {z | ∀ d, z (Γ.flip d) = -z d}
  zero_mem' := fun d => by simp
  add_mem' := fun {a b} ha hb d => by simp [ha d, hb d, add_comm]
  neg_mem' := fun {a} ha d => by simp [ha d]

/-- The sum of the values at the darts of each vertex, as a homomorphism. -/
def incidence : (D → G) →+ V → G where
  toFun z v := ∑ d, if Γ.vert d = v then z d else 0
  map_zero' := by funext v; simp
  map_add' a b := by
    funext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

/-- The flows: antisymmetric functions on darts with sum zero at every vertex. -/
def flows : AddSubgroup (D → G) :=
  antisymm Γ G ⊓ (incidence Γ G).ker

/-- The components of the graph: the classes of vertices joined by edges. -/
abbrev Component : Type _ :=
  Quot fun u w : V => ∃ d, Γ.vert d = u ∧ Γ.vert (Γ.flip d) = w

variable {G}

/-- A function is a flow exactly when it is antisymmetric and sums to zero at every vertex. -/
theorem mem_flows {z : D → G} :
    z ∈ flows Γ G ↔ (∀ d, z (Γ.flip d) = -z d) ∧
      ∀ v, (∑ d, if Γ.vert d = v then z d else 0) = 0 := by
  simp only [flows, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, funext_iff]
  exact Iff.rfl

variable {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)

omit [DecidableEq V] in
include hdir in
/-- The chosen dart of the edge of a dart is that dart or the other one. -/
theorem dir_edge (d : D) : dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d :=
  (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir _).symm

omit [DecidableEq V] in
/-- The chain with value `g` along one dart is antisymmetric. -/
theorem dartChain_mem [DecidableEq D] (d : D) (g : G) :
    Pi.single d g - Pi.single (Γ.flip d) g ∈ antisymm Γ G := fun x => by
  have h1 : Γ.flip x = d ↔ x = Γ.flip d :=
    ⟨fun h => by rw [← h, Γ.flip_flip], fun h => by rw [h, Γ.flip_flip]⟩
  have h2 : Γ.flip x = Γ.flip d ↔ x = d := Γ.flip.injective.eq_iff
  simp only [Pi.sub_apply, Pi.single_apply, h1, h2, neg_sub]

/-- The boundary of a value at one dart is that value at its vertex. -/
theorem incidence_single [DecidableEq D] (d : D) (g : G) :
    incidence Γ G (Pi.single d g) = Pi.single (Γ.vert d) g := by
  funext v
  change (∑ x, if Γ.vert x = v then (Pi.single d g : D → G) x else 0) = _
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d) fun x _ hx => by simp [hx]]
  simp [Pi.single_apply, eq_comm]

omit [DecidableEq V] in
include hdir in
/-- An antisymmetric function is given by its values on one dart of each edge. -/
theorem card_antisymm [DecidableEq D] [Fintype E] :
    Nat.card (antisymm Γ G) = Nat.card G ^ Fintype.card E := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_fun]
  refine Nat.card_congr
    { toFun := fun z e => z.1 (dir e)
      invFun := fun f => ⟨fun d => if dir (Γ.edge d) = d then f (Γ.edge d) else -f (Γ.edge d),
        fun d => ?_⟩
      left_inv := fun z => ?_
      right_inv := fun f => ?_ }
  · simp only [Γ.edge_eq_iff d (Γ.flip d) |>.2 (Or.inr rfl) |>.symm]
    rcases dir_edge Γ hdir d with h | h <;> simp [h, (Γ.flip_ne d).symm, Γ.flip_ne d]
  · refine Subtype.ext (funext fun d => ?_)
    dsimp only
    rcases dir_edge Γ hdir d with h | h
    · simp [h]
    · simp [h, Γ.flip_ne d, z.2 d]
  · funext e
    simp [hdir e]

section Pairing

variable {H K : Type*} [AddCommGroup H] [CommGroup K] (b : G → H → K)
  (hl : ∀ x y h, b (x + y) h = b x h * b y h) (hr : ∀ g x y, b g (x + y) = b g x * b g y)

omit [AddCommGroup H] in
include hl in
/-- A pairing is trivial on zero in its first argument. -/
theorem pairing_zero_left (h : H) : b 0 h = 1 := by
  simpa using hl 0 0 h

omit [AddCommGroup G] in
include hr in
/-- A pairing is trivial on zero in its second argument. -/
theorem pairing_zero_right (g : G) : b g 0 = 1 := by
  simpa using hr g 0 0

omit [AddCommGroup H] in
include hl in
/-- A pairing sends opposites in its first argument to inverses. -/
theorem pairing_neg_left (g : G) (h : H) : b (-g) h = (b g h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hl, neg_add_cancel, pairing_zero_left b hl]

omit [AddCommGroup G] in
include hr in
/-- A pairing sends opposites in its second argument to inverses. -/
theorem pairing_neg_right (g : G) (h : H) : b g (-h) = (b g h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hr, neg_add_cancel, pairing_zero_right b hr]

omit [DecidableEq V] in
include hdir hl hr in
/-- The pairing of the chain with value `g` along one dart with an antisymmetric function. -/
theorem pairing_dartChain [DecidableEq D] [Fintype E] (A : D → H)
    (hA : ∀ d, A (Γ.flip d) = -A d) (d : D) (g : G) :
    ∏ e, b ((Pi.single d g - Pi.single (Γ.flip d) g : D → G) (dir e)) (A (dir e)) = b g (A d) := by
  rw [Finset.prod_eq_single_of_mem (Γ.edge d) (Finset.mem_univ _) fun e _ he => ?_]
  · rcases dir_edge Γ hdir d with h | h
    · simp [h, (Γ.flip_ne d).symm]
    · simp [h, Γ.flip_ne d, hA, pairing_neg_left b hl, pairing_neg_right b hr]
  · have h1 : dir e ≠ d := fun h => he (by rw [← hdir e, h])
    have h2 : dir e ≠ Γ.flip d := fun h =>
      he (by rw [← hdir e, h]; exact ((Γ.edge_eq_iff d _).2 (Or.inr rfl)).symm)
    simp [h1, h2, pairing_zero_left b hl]

include hdir hl hr in
/-- Two vertices of one component are joined by chains of every value whose pairings with a fixed
antisymmetric function are given by one element. -/
theorem exists_chain [DecidableEq D] [Fintype E] (A : D → H)
    (hA : ∀ d, A (Γ.flip d) = -A d) {u w : V}
    (h : (Quot.mk _ u : Component Γ) = Quot.mk _ w) :
    ∃ a : H, ∀ g : G, ∃ z ∈ antisymm Γ G,
      incidence Γ G z = Pi.single u g - Pi.single w g ∧
        ∏ e, b (z (dir e)) (A (dir e)) = b g a := by
  classical
  rw [Quot.eq] at h
  induction h with
  | rel u w hd =>
    obtain ⟨d, rfl, rfl⟩ := hd
    exact ⟨A d, fun g => ⟨_, dartChain_mem Γ d g, by rw [map_sub,
        incidence_single, incidence_single],
      pairing_dartChain Γ hdir b hl hr A hA d g⟩⟩
  | refl u =>
    exact ⟨0, fun g => ⟨0, zero_mem _, by simp, by
      simp [pairing_zero_left b hl, pairing_zero_right b hr]⟩⟩
  | symm u w _ ih =>
    obtain ⟨a, ih⟩ := ih
    refine ⟨-a, fun g => ?_⟩
    obtain ⟨z, hz, hinc, hp⟩ := ih g
    refine ⟨-z, neg_mem hz, by rw [map_neg, hinc, neg_sub], ?_⟩
    simp [pairing_neg_left b hl, pairing_neg_right b hr, Finset.prod_inv_distrib, hp]
  | trans u v w _ _ ih₁ ih₂ =>
    obtain ⟨a₁, ih₁⟩ := ih₁
    obtain ⟨a₂, ih₂⟩ := ih₂
    refine ⟨a₁ + a₂, fun g => ?_⟩
    obtain ⟨z₁, hz₁, hi₁, hp₁⟩ := ih₁ g
    obtain ⟨z₂, hz₂, hi₂, hp₂⟩ := ih₂ g
    refine ⟨z₁ + z₂, add_mem hz₁ hz₂, by rw [map_add, hi₁, hi₂, sub_add_sub_cancel], ?_⟩
    simp [hl, hr, Finset.prod_mul_distrib, hp₁, hp₂]

include hdir hl hr in
/-- Duality: an antisymmetric function that pairs trivially with every flow, for a pairing
without right kernel, is the difference of a potential on the vertices. -/
theorem exists_potential [DecidableEq D] [Fintype E] (hb : ∀ x, (∀ g, b g x = 1) → x = 0)
    (A : D → H) (hA : ∀ d, A (Γ.flip d) = -A d)
    (h : ∀ z ∈ flows Γ G, ∏ e, b (z (dir e)) (A (dir e)) = 1) :
    ∃ c : V → H, ∀ d, A d = c (Γ.vert (Γ.flip d)) - c (Γ.vert d) := by
  have key : ∀ v, ∃ a : H, ∀ g : G, ∃ z ∈ antisymm Γ G,
      incidence Γ G z = Pi.single v g - Pi.single (Quot.mk _ v : Component Γ).out g ∧
        ∏ e, b (z (dir e)) (A (dir e)) = b g a :=
    fun v => exists_chain Γ hdir b hl hr A hA (Quot.out_eq _).symm
  choose a ha using key
  refine ⟨fun v => -a v, fun d => ?_⟩
  have hrep : (Quot.mk _ (Γ.vert d) : Component Γ).out =
      (Quot.mk _ (Γ.vert (Γ.flip d)) : Component Γ).out :=
    congrArg Quot.out (Quot.sound ⟨d, rfl, rfl⟩)
  classical
  have step : a (Γ.vert d) - A d - a (Γ.vert (Γ.flip d)) = 0 := hb _ fun g => by
    obtain ⟨z₁, hz₁, hi₁, hp₁⟩ := ha (Γ.vert d) g
    obtain ⟨z₂, hz₂, hi₂, hp₂⟩ := ha (Γ.vert (Γ.flip d)) g
    let z₀ : D → G := Pi.single d g - Pi.single (Γ.flip d) g
    have hz₀ : z₀ ∈ antisymm Γ G := dartChain_mem Γ d g
    have hi₀ : incidence Γ G z₀ =
        Pi.single (Γ.vert d) g - Pi.single (Γ.vert (Γ.flip d)) g := by
      rw [map_sub, incidence_single, incidence_single]
    have hp₀ : ∏ e, b (z₀ (dir e)) (A (dir e)) = b g (A d) :=
      pairing_dartChain Γ hdir b hl hr A hA d g
    have hflow : z₁ - z₀ - z₂ ∈ flows Γ G :=
      AddSubgroup.mem_inf.2 ⟨sub_mem (sub_mem hz₁ hz₀) hz₂, by
        rw [AddMonoidHom.mem_ker, map_sub, map_sub, hi₁, hi₀, hi₂, hrep]; abel⟩
    have := h _ hflow
    simp only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, hl, pairing_neg_left b hl,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, hp₁, hp₀, hp₂] at this
    simp only [sub_eq_add_neg, hr, pairing_neg_right b hr, this]
  rw [sub_sub, sub_eq_zero] at step
  change A d = -a _ - -a _
  rw [step]
  abel

include hdir hl hr in
/-- A difference of a potential on the vertices pairs trivially with every flow. -/
theorem pairing_potential [DecidableEq D] [DecidableEq E] [Fintype E] [Fintype V]
    {z : D → G} (hz : z ∈ flows Γ G) (c : V → H) :
    ∏ e, b (z (dir e)) (c (Γ.vert (Γ.flip (dir e))) - c (Γ.vert (dir e))) = 1 := by
  obtain ⟨hz1, hz2⟩ := (mem_flows Γ).1 hz
  let φ : H → G →+ Additive K := fun h => AddMonoidHom.mk' (fun g => Additive.ofMul (b g h))
    fun x y => congrArg Additive.ofMul (hl x y h)
  have htot : ∏ d, b (z d) (c (Γ.vert d)) = 1 := by
    rw [← Finset.prod_fiberwise Finset.univ Γ.vert]
    refine Finset.prod_eq_one fun v _ => ?_
    have hv := hz2 v
    rw [← Finset.sum_filter] at hv
    rw [Finset.prod_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]]
    exact Additive.ofMul.injective (by
      rw [ofMul_prod, ofMul_one]
      exact ((map_sum (φ (c v)) z _).symm.trans (by rw [hv, map_zero])))
  rw [← inv_eq_one, ← Finset.prod_inv_distrib]
  refine Eq.trans ?_ htot
  rw [← Finset.prod_fiberwise Finset.univ Γ.edge (fun d => b (z d) (c (Γ.vert d)))]
  refine Finset.prod_congr rfl fun e _ => ?_
  have : (Finset.univ.filter fun d => Γ.edge d = e) = {dir e, Γ.flip (dir e)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    nth_rw 1 [← hdir e]
    rw [eq_comm, Γ.edge_eq_iff]
  rw [this, Finset.prod_pair (Γ.flip_ne _).symm, hz1, pairing_neg_left b hl, sub_eq_add_neg, hr,
    pairing_neg_right b hr, mul_inv, inv_inv, mul_comm]

end Pairing

/-- The sum of a function on vertices over each component, as a homomorphism. -/
noncomputable def componentSum [Fintype V] (G : Type*) [AddCommGroup G] :
    (V → G) →+ Component Γ → G := by
  classical
  exact
    { toFun := fun h q => ∑ v, if Quot.mk _ v = q then h v else 0
      map_zero' := by funext q; simp
      map_add' := fun a b => by
        funext q
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp }

include hdir in
/-- The boundaries of antisymmetric chains are the functions on vertices with sum zero on every
component. -/
theorem map_incidence_antisymm [DecidableEq D] [Fintype V] [Fintype E] :
    (antisymm Γ G).map (incidence Γ G) = (componentSum Γ G).ker := by
  classical
  ext h
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [AddMonoidHom.mem_ker]
    funext q
    change (∑ v, if Quot.mk _ v = q then ∑ d, if Γ.vert d = v then z d else 0 else (0 : G)) = 0
    let q' : D → Component Γ := fun d => Quot.mk _ (Γ.vert d)
    have hq : ∀ d, q' (Γ.flip d) = q' d := fun d => (Quot.sound ⟨d, rfl, rfl⟩).symm
    have hsum : (∑ v, if Quot.mk _ v = q then ∑ d, if Γ.vert d = v then z d else 0 else (0 : G)) =
        ∑ d, if q' d = q then z d else 0 := by
      simp only [← Finset.sum_filter]
      rw [Finset.sum_comm' (t' := Finset.univ.filter fun d => q' d = q) (s' := fun d => {Γ.vert d})]
      · simp
      · intro v d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q']
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h2 ▸ h1⟩, fun ⟨h1, h2⟩ => ⟨h1 ▸ h2, h1.symm⟩⟩
    rw [hsum]
    refine Finset.sum_ninvolution (fun d => Γ.flip d) (fun d => ?_) (fun d _ => Γ.flip_ne d)
      (fun d => Finset.mem_univ _) fun d => Γ.flip_flip d
    rw [hq d]
    split_ifs <;> simp [hz d]
  · intro hh
    rw [AddMonoidHom.mem_ker] at hh
    have key : ∀ v, ∃ z ∈ antisymm Γ G,
        incidence Γ G z = Pi.single v (h v) - Pi.single (Quot.mk _ v : Component Γ).out (h v) :=
      fun v => by
        obtain ⟨a, ha⟩ := exists_chain Γ hdir (H := G) (K := PUnit.{1}) (G := G) (fun _ _ => 1)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) 0 (fun _ => by simp)
          ((Quot.out_eq _).symm : (Quot.mk _ v : Component Γ) = _)
        obtain ⟨z, hz, hi, -⟩ := ha (h v)
        exact ⟨z, hz, hi⟩
    choose z hz hi using key
    refine ⟨∑ v, z v, sum_mem fun v _ => hz v, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun v _ => hi v, Finset.sum_sub_distrib,
      Finset.univ_sum_single, sub_eq_self]
    funext u
    have hu : ∀ v, (Quot.mk _ v : Component Γ).out = u →
        (Quot.mk _ v : Component Γ) = Quot.mk _ u := fun v hv => by rw [← hv, Quot.out_eq]
    rw [Finset.sum_apply, Pi.zero_apply]
    by_cases hout : (Quot.mk _ u : Component Γ).out = u
    · refine Eq.trans ?_ (congrFun hh (Quot.mk _ u))
      change _ = ∑ v, if Quot.mk _ v = _ then h v else 0
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Pi.single_apply]
      refine if_congr ⟨fun hv => hu v hv.symm, fun hv => ?_⟩ rfl rfl
      rw [hv, hout]
    · refine Finset.sum_eq_zero fun v _ => Pi.single_eq_of_ne (fun hv => ?_) _
      exact hout ((congrArg Quot.out (hu v hv.symm)).symm.trans hv.symm)

include hdir in
/-- The flows of a graph: `|flows| * |G|^V = |G|^(E + c)`. -/
theorem card_flows_mul [DecidableEq D] [Fintype V] [Fintype E] :
    Nat.card (flows Γ G) * Nat.card G ^ Fintype.card V =
      Nat.card G ^ (Fintype.card E + Nat.card (Component Γ)) := by
  classical
  let f : antisymm Γ G →+ (V → G) := (incidence Γ G).comp (antisymm Γ G).subtype
  have h1 := f.ker.card_mul_index
  rw [AddSubgroup.index_ker] at h1
  have hker : Nat.card f.ker = Nat.card (flows Γ G) := Nat.card_congr
    { toFun := fun x => ⟨x.1.1, AddSubgroup.mem_inf.2 ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, (AddSubgroup.mem_inf.1 x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrange : f.range = (componentSum Γ G).ker := by
    rw [← map_incidence_antisymm Γ hdir, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have h2 := (componentSum Γ G).ker.card_mul_index
  rw [AddSubgroup.index_ker] at h2
  let := Fintype.ofFinite (Component Γ)
  have hsurj : Function.Surjective (componentSum Γ G) := fun k => by
    have hone : ∀ v g, componentSum Γ G (Pi.single v g) = Pi.single (Quot.mk _ v) g := fun v g => by
      funext q
      change (∑ x, if Quot.mk _ x = q then (Pi.single v g : V → G) x else 0) = _
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v) fun x _ hx => by simp [hx]]
      simp [Pi.single_apply, eq_comm]
    refine ⟨∑ q, Pi.single q.out (k q), ?_⟩
    simp only [map_sum, hone, Quot.out_eq, Finset.univ_sum_single]
  rw [AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top] at h2
  rw [hker, card_antisymm Γ hdir, hrange] at h1
  rw [← Nat.card_eq_fintype_card (α := V), ← Nat.card_fun, ← h2, ← mul_assoc, h1,
    Nat.card_fun, pow_add]

omit [DecidableEq V] [AddCommGroup G] in
/-- The functions on the vertices that are constant along every edge are `|G|^c` in number. -/
theorem card_locallyConstant [Finite V] :
    Nat.card {f : V → G // ∀ d, f (Γ.vert (Γ.flip d)) = f (Γ.vert d)} =
      Nat.card G ^ Nat.card (Component Γ) := by
  rw [← Nat.card_fun]
  exact Nat.card_congr
    { toFun := fun f => Quot.lift f.1 fun u w ⟨d, hu, hw⟩ => by rw [← hu, ← hw, f.2 d]
      invFun := fun f => ⟨fun v => f (Quot.mk _ v), fun d =>
        congrArg f (Quot.sound ⟨d, rfl, rfl⟩).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun q => Quot.inductionOn q fun _ => rfl }

end LatticeConjectures.Flows
