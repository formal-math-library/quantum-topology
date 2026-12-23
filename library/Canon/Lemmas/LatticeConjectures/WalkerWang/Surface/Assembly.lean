/-
The dimension of the ground space of a pointed modular model, from the count of stabilisers.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Labels
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Linking
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PlaquettePhase
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Crossing
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.JumpLift
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.States

/-!
# The ground space of a pointed modular model on a cellulation is a line

For a nondegenerate pointed theory with lifted data, suppose that every loop operator moves
lifted labels by the boundary of its plaquette and multiplies them by the phase of
`LatticeConjectures.PointedLift.plaquettePhase`. The families of classes that move no flow and
have trivial character are then the jumps of functions on the pieces, and the dimension formula
with the Euler relation of a cellulation gives a ground space of dimension one.

## Main results

* `LatticeConjectures.PointedLift.classBoundary`,
  `LatticeConjectures.PointedLift.crossingCharacter`:
  the flow and the character of a family of classes.
* `LatticeConjectures.PointedLift.toMul_plaquettePhase_add`: the cocycle law of the phases.
* `LatticeConjectures.PointedLift.finrank_groundSpace_eq_one`: the dimension is one.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

universe u

section Chains

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The points on the middle of the edge of a dart, summed sheet by sheet. -/
theorem sum_ite_mid {G : Type*} [AddCommMonoid G] (w : Γ.SidePoint mid corner → G) (d : D) :
    (∑ x : Γ.SidePoint mid corner, if x.2.1 = false ∧ x.1 = d then w x else 0) =
      ∑ top, ∑ i, w ⟨d, false, top, i⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single d]
  · rw [Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_sigma, Fintype.sum_sigma]
    simp
  · intro e _ he
    exact Finset.sum_eq_zero fun x _ => if_neg fun hx => he hx.2
  · exact fun hx => absurd (Finset.mem_univ d) hx

variable (r : V → D) (dir : E → D) {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The crossings in the upper sheet commute with homomorphisms of the values. -/
theorem map_topFluxPotential (f : A →+ B) (u : Γ.SidePoint mid corner → ℤ) (z : D → A) :
    f (topFluxPotential Γ r dir u z) = topFluxPotential Γ r dir u fun d => f (z d) := by
  simp only [topFluxPotential, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [map_pointPotential]

/-- The crossings in the upper sheet are additive in the flow. -/
theorem topFluxPotential_add (u : Γ.SidePoint mid corner → ℤ) (z w : D → A) :
    topFluxPotential Γ r dir u (z + w) =
      topFluxPotential Γ r dir u z + topFluxPotential Γ r dir u w := by
  simp only [topFluxPotential, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [pointPotential_add, smul_add]

end Chains

namespace PointedLift

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P]
  [DecidableEq P] (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})

/-- The flow of the boundary of a family of classes. -/
noncomputable def classBoundary (k : P → A ⧸ K.kernel) : Flows.flows Γ (A ⧸ K.kernel) :=
  ⟨edgeFlow Γ b.1 (L.chainBoundary b.1 k), (Flows.mem_flows Γ).2
    ⟨fun d => edgeFlow_flip Γ b.1 b.2 _ d,
      fun v => congrFun (L.outflow_chainBoundary b.1 b.2 k) v⟩⟩

/-- The character of a family of classes: the inverse monodromy of its crossings in the upper
sheet with a flow, at the roots `r`. -/
noncomputable def crossingCharacter (r : V → D) (k : P → A ⧸ K.kernel) :
    AddChar (Flows.flows Γ (A ⧸ K.kernel)) ℂ where
  toFun y := ((-∑ p, K.monodromyPairing (topFluxPotential Γ r b.1 (L.flux p) y.1) (k p)).toMul :
    Circle)
  map_zero_eq_one' := by
    simp [topFluxPotential, pointPotential, leftPotential_apply, sumBefore, sumAfter]
  map_add_eq_mul' y y' := by
    simp [topFluxPotential_add, Finset.sum_add_distrib, mul_comm]

omit [DecidableEq P] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The families of classes that move no flow and have trivial character are those whose weights
have no chain and pair trivially with every flow in the upper sheet. -/
theorem classBoundary_crossingCharacter_eq_zero_iff (r : V → D) (k : P → A ⧸ K.kernel) :
    K.classBoundary L b k = 0 ∧ K.crossingCharacter L b r k = 0 ↔
      (∀ d, ∑ top, ∑ i, curveWeight L.chord joinPoint L.start k ⟨d, false, top, i⟩ = 0) ∧
        ∀ z ∈ Flows.flows Γ (A ⧸ K.kernel), ∑ x : Γ.SidePoint L.mid L.corner,
          (if x.2.2.1 then K.monodromyPairing (pointPotential Γ r b.1 z x)
            (curveWeight L.chord joinPoint L.start k x) else 0) = 0 := by
  have h1 : K.classBoundary L b k = 0 ↔
      ∀ d, ∑ top, ∑ i, curveWeight L.chord joinPoint L.start k ⟨d, false, top, i⟩ = 0 := by
    rw [Subtype.ext_iff, funext_iff]
    refine forall_congr' fun d => ?_
    change edgeFlow Γ b.1 (L.chainBoundary b.1 k) d = 0 ↔ _
    rw [L.edgeFlow_chainBoundary b.1 b.2, neg_eq_zero, sum_ite_mid]
  have h2 : ∀ z, ∑ x : Γ.SidePoint L.mid L.corner,
      (if x.2.2.1 then K.monodromyPairing (pointPotential Γ r b.1 z x)
        (curveWeight L.chord joinPoint L.start k x) else 0) =
        -∑ p, K.monodromyPairing (topFluxPotential Γ r b.1 (L.flux p) z) (k p) := fun z => by
    simp only [topFluxPotential, map_sum, AddMonoidHom.finsetSum_apply,
      L.curveWeight_eq_neg_sum_flux, map_neg, map_zsmul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [map_zsmul]
  refine and_congr h1 ?_
  rw [AddChar.eq_zero_iff]
  simp only [h2]
  refine ⟨fun h z hz => ?_, fun h y => ?_⟩
  · have := h ⟨z, hz⟩
    change (((-∑ p, K.monodromyPairing (topFluxPotential Γ r b.1 (L.flux p) z) (k p)).toMul :
      Circle) : ℂ) = 1 at this
    rw [Circle.coe_eq_one] at this
    exact Additive.toMul.injective this
  · change (((-∑ p, K.monodromyPairing (topFluxPotential Γ r b.1 (L.flux p) y.1) (k p)).toMul :
      Circle) : ℂ) = 1
    rw [h y.1 y.2]
    rfl

omit [DecidableEq V] [DecidableEq P] in
/-- The phases of the plaquettes obey the cocycle law: the linking of two curves is the
antisymmetric part of their crossings in the upper sheet. -/
theorem toMul_plaquettePhase_add {r : V → D} (hr : ∀ v, Γ.vert (r v) = v) (σ τ : P → A)
    (z : E → A) : (K.plaquettePhase L b.1 r (σ + τ) z).toMul =
      (K.plaquettePhase L b.1 r σ (z + L.chainBoundary b.1 τ)).toMul *
        (K.plaquettePhase L b.1 r τ z).toMul := by
  classical
  rw [K.plaquettePhase_add L b.1 r b.2 (fun p q => L.fluxPotential_chainOf b.1 hr b.2.1
    (L.flux_join p) (L.flux_chord p) (L.flux_join q) (L.flux_chord q)) σ τ z, toMul_add]

/-- **The ground space of a nondegenerate pointed theory on a cellulation is a line**, given that
each loop operator acts on lifted labels by the boundary and the phase of its plaquette. -/
theorem finrank_groundSpace_eq_one (hB : B.IsNondegenerate) (hL : L.IsCellulation)
    {r : V → D} (hr : ∀ v, Γ.vert (r v) = v) (hroot : ∀ v, Γ.IsRoot b.1 (r v))
    (hcol : ∀ p (s : A) c lam, K.LiftsTo b.1 c lam →
      ∃ c', K.LiftsTo b.1 c' (lam + L.chainBoundary b.1 (Pi.single p s)) ∧
        L.loopOp T B b p (K.proj s) (EuclideanSpace.single c 1) =
          ((K.plaquettePhase L b.1 r (Pi.single p s) lam).toMul : ℂ) •
            EuclideanSpace.single c' 1) :
    Module.finrank ℂ (L.groundSpace T B b) = 1 := by
  classical
  have := K.finite_labelGroup
  let := Fintype.ofFinite (A ⧸ K.kernel)
  have hdim := K.card_pow_mul_finrank_groundSpace b L (L.chainBoundary b.1)
    (fun σ z => (K.plaquettePhase L b.1 r σ z).toMul)
    (K.toMul_plaquettePhase_add L b hr)
    hcol (K.classBoundary L b)
    (fun σ e => by
      change edgeFlow Γ b.1 _ (b.1 e) = _
      simp only [edgeFlow_apply, flow, b.2.1 e, if_true]
      exact (L.map_chainBoundary b.1 (QuotientAddGroup.mk' K.kernel) σ e).symm)
    (K.crossingCharacter L b r)
    (fun σ lam y hσ hlam hy => by
      have hvac : ∀ e, K.proj (L.chainBoundary b.1 σ e) = T.one := fun e => by
        refine K.mem_kernel.1 ((QuotientAddGroup.eq_zero_iff _).1 ?_)
        have h := congrArg (fun w : Flows.flows Γ (A ⧸ K.kernel) => w.1 (b.1 e)) hσ
        simp only [classBoundary, edgeFlow_apply, flow, b.2.1 e, if_true] at h
        exact (L.map_chainBoundary b.1 (QuotientAddGroup.mk' K.kernel) σ e).trans h
      have hyz : y.1 = fun d => ((edgeFlow Γ b.1 lam d : A) : A ⧸ K.kernel) := funext fun d => by
        rw [edgeFlow_apply]
        by_cases ho : b.1 (Γ.edge d) = d
        · rw [flow, if_pos ho, ← hy, ho]
        · have hd : Γ.flip (b.1 (Γ.edge d)) = d := by
            rw [IsBranching.dir_edge_eq_flip b.2 ho, Γ.flip_flip]
          rw [flow, if_neg ho, QuotientAddGroup.mk_neg, ← hy]
          conv_lhs => rw [← hd]
          exact ((Flows.mem_flows Γ).1 y.2).1 _
      change _ = _ * (((-∑ p, K.monodromyPairing
        (topFluxPotential Γ r b.1 (L.flux p) y.1) _).toMul : Circle) : ℂ)
      rw [← Circle.coe_mul, ← toMul_add, hyz, K.plaquettePhase_stabiliser L b.1 r b.2 hr hroot
        hlam hvac, sub_eq_add_neg]
      refine congrArg (fun a : Additive Circle => ((a.toMul : Circle) : ℂ)) ?_
      congr 2
      refine Finset.sum_congr rfl fun p _ => ?_
      exact (K.monodromyPairing_mk _ _).symm.trans (congrArg (K.monodromyPairing · _)
        (map_topFluxPotential r b.1 (QuotientAddGroup.mk' K.kernel) _ _)))
    (fun k hk hψ => by
      obtain ⟨hchain, hpair⟩ :=
        (K.classBoundary_crossingCharacter_eq_zero_iff L b r k).1 ⟨hk, hψ⟩
      obtain ⟨σ, hσ, -, hσ0⟩ := exists_chain_zero_lift QuotientAddGroup.mk_surjective
        ((mem_range_pieceJump_iff r b.1 hr b.2.1 K.monodromyPairing
          (fun x hx => K.eq_zero_of_monodromyPairing hB hx) (L.isCurveFamily.curveWeight_chord k)
          (L.isCurveFamily.curveWeight_join k)).2 ⟨hchain, hpair⟩)
              (π := QuotientAddGroup.mk' K.kernel)
      refine ⟨σ, funext hσ, ?_⟩
      rw [K.plaquettePhase_zero L b.1 r ?_, toMul_zero]
      funext e
      have h0 := L.edgeFlow_chainBoundary b.1 b.2 σ (b.1 e)
      rw [sum_ite_mid, hσ0, neg_zero] at h0
      simpa [edgeFlow_apply, flow, b.2.1 e] using h0)
  have hI := card_pairingKernel_mul (L := L) r b.1 hr b.2.1 K.monodromyPairing
    fun x hx => K.eq_zero_of_monodromyPairing hB hx
  rw [← Nat.card_congr (Equiv.subtypeEquivRight fun k =>
    K.classBoundary_crossingCharacter_eq_zero_iff L b r k)] at hI
  exact MonomialRep.finrank_eq_one_of_card Nat.card_pos (Flows.card_flows_mul Γ b.2.1) hI
    (by simpa only [Nat.card_eq_fintype_card] using hL.2) hdim

end PointedLift

end LatticeConjectures
