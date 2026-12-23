/-
The summands of the arc algebras, their products and pairings: the library and the official version.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.MergeAlong
import Canon.Lemmas.Links2.Proofs.ArcSummands.Circles
import Canon.Lemmas.Links2.Proofs.ArcSummands.StateSum

/-!
# The summands of the arc algebras

For a commutative Frobenius algebra `A` and crossingless matchings `a` and `b` the summand
`ArcAlgebra.Summand R A b a` of the arc algebra is the official one,
`Published2.ArcAlgebra.Summand`, for the bijections from plus points to minus points given by the
arcs.  The products `ArcAlgebra.mulSummand` and the pairings `ArcAlgebra.pairing` of these summands,
for the coproduct and the counit of `A`, are the official ones as well.

## Main definitions and statements

* `Published2.Links.ArcSummands.summandEquiv R A b a`: the summands.
* `Published2.Links.ArcSummands.mulSummand_summandEquiv`: the products.
* `Published2.Links.ArcSummands.pairing_summandEquiv`: the pairings.
-/

open scoped TensorProduct

open PiTensorProduct (tprod)

open ArcAlgebra (contractionComponents genus)

open Published2.ArcAlgebra (Circle Component circleSetoid)

noncomputable section

namespace Published2.Links.ArcSummands

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] {n : ℕ} (a b c : CrossinglessMatching n)

/-- The component of the contracting surface through a circle. -/
abbrev componentOf {s : Setoid (Fin (2 * n))} (C : Quotient s) :
    Quotient (contractionComponents c b a) :=
  Quotient.mk _ C.out

/-- The component through the circle of a point is the component through the point. -/
theorem componentOf_mk {s : Setoid (Fin (2 * n))} (h : s ≤ contractionComponents c b a)
    (i : Fin (2 * n)) : componentOf a b c (Quotient.mk s i) = Quotient.mk _ i :=
  Quotient.sound (h (Quotient.mk_out (s := s) i))

/-- The incoming circles of `W(c)b` lie in components. -/
theorem circles_le_left : b.circles c ≤ contractionComponents c b a :=
  Setoid.eqvGen_mono fun _ _ h => .inr h

/-- The incoming circles of `W(b)a` lie in components. -/
theorem circles_le_right : a.circles b ≤ contractionComponents c b a :=
  Setoid.eqvGen_mono fun _ _ h => h.imp_right .inl

/-- The outgoing circles lie in components. -/
theorem circles_le_out : a.circles c ≤ contractionComponents c b a :=
  Setoid.eqvGen_mono fun _ _ h => h.imp_right .inr

/-- Each component of the contracting surface has an outgoing circle. -/
theorem componentOf_mk_out (K : Quotient (contractionComponents c b a)) :
    componentOf a b c (Quotient.mk (a.circles c) K.out) = K :=
  (componentOf_mk a b c (circles_le_out a b c) K.out).trans (Quotient.out_eq K)

open scoped Classical in
/-- The product of the library on pure tensors is the value of the contracting surface. -/
theorem mulSummand_tprod (y : Quotient (b.circles c) → A) (x : Quotient (a.circles b) → A) :
    _root_.ArcAlgebra.mulSummand (Coalgebra.comul : A →ₗ[R] A ⊗[R] A) c b b a (tprod R y)
        (tprod R x) =
      FrobeniusAlgebra.stateSum R A (Sum.elim (componentOf a b c) (componentOf a b c))
        (componentOf a b c) (genus c b b a) (tprod R (Sum.elim y x)) := by
  rw [stateSum_tprod_eq_mul R A _ _ _ (fun K => Quotient.mk (a.circles c) K.out)
    (componentOf_mk_out a b c), Fintype.prod_sum_type]
  change _root_.ArcAlgebra.mergeAlong R A _ (tprod R y) *
    _root_.ArcAlgebra.mergeAlong R A _ (tprod R x) * _ = _
  rw [ArcAlgebra.mergeAlong_apply_tprod, ArcAlgebra.mergeAlong_apply_tprod]
  rfl

/-- **The summands of the arc algebras.** For crossingless matchings `a` and `b` the official
summand, for the bijections given by their arcs, is the summand `ArcAlgebra.Summand R A b a`: both
are the tensor power of `A` over the circles of `W(b)a`. -/
def summandEquiv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
    (b a : CrossinglessMatching n) :
    Published2.ArcAlgebra.Summand R A (arcs b) (arcs a) ≃ₗ[R] _root_.ArcAlgebra.Summand R A b a :=
  PiTensorProduct.reindex R (fun _ => A) (circleEquiv a b)

/-- The circles in a component. -/
theorem card_componentOf {s : Setoid (Fin (2 * n))} {C : Type*} [Fintype C] (e : C ≃ Quotient s)
    {ι : C → Component (arcs c) (arcs b) (arcs a)}
    (h : ∀ x, componentOf a b c (e x) = componentEquiv a b c (ι x))
    (k : Component (arcs c) (arcs b) (arcs a)) :
    Nat.card {x : Quotient s // Quotient.mk (contractionComponents c b a) x.out =
      componentEquiv a b c k} = Fintype.card {x // ι x = k} := by
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (e.subtypeEquiv fun x => ?_)).symm
  rw [← (componentEquiv a b c).apply_eq_iff_eq, ← h]

/-- Half of the points in a component are plus points. -/
theorem card_points (k : Component (arcs c) (arcs b) (arcs a)) :
    Nat.card {i // Quotient.mk (contractionComponents c b a) i = componentEquiv a b c k} / 2 =
      Nat.card {p // Component.mk (arcs c) (arcs b) (arcs a) p = k} := by
  have h₀ : ∀ p, componentEquiv a b c (Component.mk _ _ _ p) = Quotient.mk _ p.1 := fun _ => rfl
  have h₁ : ∀ p : Plus n, Quotient.mk (contractionComponents c b a) p.1 = componentEquiv a b c k ↔
      Component.mk (arcs c) (arcs b) (arcs a) p = k := fun p => by
    rw [← h₀, (componentEquiv a b c).apply_eq_iff_eq]
  have h₂ : ∀ i, Quotient.mk (contractionComponents c b a) (a.pair i) = Quotient.mk _ i :=
    fun i => Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))
  let f : {p // Component.mk (arcs c) (arcs b) (arcs a) p = k} ⊕
      {p // Component.mk (arcs c) (arcs b) (arcs a) p = k} →
        {i // Quotient.mk (contractionComponents c b a) i = componentEquiv a b c k} :=
    Sum.elim (fun p => ⟨p.1.1, (h₁ p.1).2 p.2⟩) fun p =>
      ⟨a.pair p.1.1, (h₂ _).trans ((h₁ p.1).2 p.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (p | p) (q | q) h
      · have h' : (f (.inl p)).1 = (f (.inl q)).1 := by rw [h]
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext h'))
      · have h' : p.1.1 = a.pair q.1.1 := congrArg Subtype.val h
        exact absurd p.1.2 (h' ▸ fun h => (even_pair_iff a _).1 h q.1.2)
      · have h' : a.pair p.1.1 = q.1.1 := congrArg Subtype.val h
        exact absurd q.1.2 (h' ▸ fun h => (even_pair_iff a _).1 h p.1.2)
      · have h' : a.pair p.1.1 = a.pair q.1.1 := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext (a.involutive.injective h')))
    · rintro ⟨i, hi⟩
      by_cases he : Even i.val
      · exact ⟨.inl ⟨⟨i, he⟩, (h₁ ⟨i, he⟩).1 hi⟩, rfl⟩
      · have he' := (even_pair_iff a i).2 he
        exact ⟨.inr ⟨⟨a.pair i, he'⟩, (h₁ ⟨a.pair i, he'⟩).1 ((h₂ i).trans hi)⟩,
          Subtype.ext (a.involutive i)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum]
  omega

/-- The components of the incoming circles of `W(c)b` correspond. -/
theorem componentOf_incoming_inl (C : Circle (arcs c) (arcs b)) :
    componentOf a b c (circleEquiv b c C) =
      componentEquiv a b c (Component.incoming _ _ _ (.inl C)) := by
  induction C using Quotient.inductionOn with | _ p =>
  exact componentOf_mk a b c (circles_le_left a b c) p

/-- The components of the incoming circles of `W(b)a` correspond. -/
theorem componentOf_incoming_inr (C : Circle (arcs b) (arcs a)) :
    componentOf a b c (circleEquiv a b C) =
      componentEquiv a b c (Component.incoming _ _ _ (.inr C)) := by
  induction C using Quotient.inductionOn with | _ p =>
  exact componentOf_mk a b c (circles_le_right a b c) p

/-- The components of the outgoing circles correspond. -/
theorem componentOf_outgoing (C : Circle (arcs c) (arcs a)) :
    componentOf a b c (circleEquiv a c C) = componentEquiv a b c (Component.outgoing _ _ _ C) := by
  induction C using Quotient.inductionOn with | _ p =>
  exact componentOf_mk a b c (circles_le_out a b c) p

/-- The genera of the components agree. -/
theorem genus_componentEquiv (k : Component (arcs c) (arcs b) (arcs a)) :
    genus c b b a (componentEquiv a b c k) =
      KhovanovArc.genusOfSaddles (Component.incoming (arcs c) (arcs b) (arcs a))
        (Component.outgoing (arcs c) (arcs b) (arcs a))
        (fun k => Nat.card {p // Component.mk (arcs c) (arcs b) (arcs a) p = k}) k := by
  rw [genus, KhovanovArc.genusOfSaddles, card_points,
    card_componentOf a b c _ (componentOf_incoming_inl a b c),
    card_componentOf a b c _ (componentOf_incoming_inr a b c),
    card_componentOf a b c _ (componentOf_outgoing a b c), ← Fintype.card_subtype,
    ← Fintype.card_subtype, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]

/-- The products agree on pure tensors. -/
theorem mulSummand_summandEquiv_tprod (y : Circle (arcs c) (arcs b) → A)
    (x : Circle (arcs b) (arcs a) → A) :
    _root_.ArcAlgebra.mulSummand (Coalgebra.comul : A →ₗ[R] A ⊗[R] A) c b b a
        (summandEquiv R A c b (tprod R y)) (summandEquiv R A b a (tprod R x)) =
      summandEquiv R A c a (Published2.ArcAlgebra.mulSummand R A (arcs c) (arcs b) (arcs a)
        (tprod R y) (tprod R x)) := by
  classical
  let s := Component.incoming (arcs c) (arcs b) (arcs a)
  let t := Component.outgoing (arcs c) (arcs b) (arcs a)
  let g := KhovanovArc.genusOfSaddles s t fun k =>
    Nat.card {p // Component.mk (arcs c) (arcs b) (arcs a) p = k}
  let e := Equiv.sumCongr (circleEquiv b c) (circleEquiv a b)
  have h₁ := LinearMap.congr_fun (FrobeniusAlgebra.reindex_comp_stateSum R A s t g
    (circleEquiv a c)) (tprod R (Sum.elim y x))
  have h₂ := LinearMap.congr_fun (FrobeniusAlgebra.stateSum_comp_reindex R A
    (Sum.elim (componentOf (s := b.circles c) a b c) (componentOf (s := a.circles b) a b c))
    (componentOf (s := a.circles c) a b c) (genus c b b a) e)
    (tprod R (Sum.elim y x))
  have h₃ := FrobeniusAlgebra.stateSum_congr R A s (fun o => t ((circleEquiv a c).symm o)) g
    (componentEquiv a b c) (genus c b b a) (genus_componentEquiv a b c)
  have h₄ : (fun i => Sum.elim (componentOf a b c) (componentOf a b c) (e i)) =
      fun i => componentEquiv a b c (s i) := by
    funext C
    rcases C with C | C
    · exact componentOf_incoming_inl a b c C
    · exact componentOf_incoming_inr a b c C
  have h₅ : componentOf a b c = fun o => componentEquiv a b c (t ((circleEquiv a c).symm o)) := by
    funext C
    rw [← componentOf_outgoing, Equiv.apply_symm_apply]
  have h₆ : PiTensorProduct.reindex R (fun _ => A) e (tprod R (Sum.elim y x)) =
      tprod R (Sum.elim (fun C => y ((circleEquiv b c).symm C))
        fun C => x ((circleEquiv a b).symm C)) := by
    rw [PiTensorProduct.reindex_tprod]
    congr 1
    funext C
    rcases C with C | C <;> rfl
  rw [Published2.ArcAlgebra.mulSummand_tprod]
  refine Eq.trans ?_ h₁.symm
  rw [← h₃, ← h₄, ← h₅, ← h₂, LinearMap.comp_apply, LinearEquiv.coe_coe, h₆, ← mulSummand_tprod,
    summandEquiv, summandEquiv, PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod]

/-- **The products of the summands.** The product `ArcAlgebra.mulSummand`, for the coproduct of `A`,
is the official one. -/
theorem mulSummand_summandEquiv (y : Published2.ArcAlgebra.Summand R A (arcs c) (arcs b))
    (x : Published2.ArcAlgebra.Summand R A (arcs b) (arcs a)) :
    _root_.ArcAlgebra.mulSummand (Coalgebra.comul : A →ₗ[R] A ⊗[R] A) c b b a
        (summandEquiv R A c b y) (summandEquiv R A b a x) =
      summandEquiv R A c a
        (Published2.ArcAlgebra.mulSummand R A (arcs c) (arcs b) (arcs a) y x) := by
  induction y using PiTensorProduct.induction_on with
  | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul_tprod r y =>
    induction x using PiTensorProduct.induction_on with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul_tprod s x =>
      simp only [map_smul, LinearMap.smul_apply, mulSummand_summandEquiv_tprod]

omit [Coalgebra R A] [FrobeniusAlgebra R A] in
open scoped Classical in
/-- The product in the arc algebra of elements of two summands that fit together. -/
theorem mul_single_single (Δ : A →ₗ[R] A ⊗[R] A) (y : _root_.ArcAlgebra.Summand R A c b)
    (x : _root_.ArcAlgebra.Summand R A b a) :
    _root_.ArcAlgebra.mul Δ (_root_.ArcAlgebra.single R A c b y)
        (_root_.ArcAlgebra.single R A b a x) =
      _root_.ArcAlgebra.single R A c a (_root_.ArcAlgebra.mulSummand Δ c b b a y x) := by
  rw [_root_.ArcAlgebra.mul, _root_.ArcAlgebra.single, DirectSum.toModule_lof,
    LinearMap.flip_apply, _root_.ArcAlgebra.single, DirectSum.toModule_lof, if_pos rfl]
  rfl

omit [Coalgebra R A] [FrobeniusAlgebra R A] in
open scoped Classical in
/-- The trace on a diagonal summand. -/
theorem trace_single (ε : A →ₗ[R] R) (x : _root_.ArcAlgebra.Summand R A b b) :
    _root_.ArcAlgebra.trace ε (_root_.ArcAlgebra.single R A b b x) =
      FrobeniusAlgebra.counitPow ε _ x := by
  rw [_root_.ArcAlgebra.trace, _root_.ArcAlgebra.single, DirectSum.toModule_lof, if_pos rfl]
  rfl

omit [Coalgebra R A] [FrobeniusAlgebra R A] in
/-- The tensor power of a linear form does not depend on the names of the factors. -/
theorem counitPow_reindex {O O' : Type*} [Fintype O] [Fintype O'] (ε : A →ₗ[R] R) (e : O ≃ O')
    (x : ⨂[R] _ : O, A) :
    FrobeniusAlgebra.counitPow ε O' (PiTensorProduct.reindex R (fun _ => A) e x) =
      FrobeniusAlgebra.counitPow ε O x := by
  induction x using PiTensorProduct.induction_on with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul_tprod r x =>
    simp only [map_smul, PiTensorProduct.reindex_tprod, FrobeniusAlgebra.counitPow_tprod]
    rw [e.symm.prod_comp fun o => ε (x o)]

/-- **The pairings of the summands.** The pairing `ArcAlgebra.pairing`, for the coproduct and the
counit of `A`, is the official one. -/
theorem pairing_summandEquiv (x : Published2.ArcAlgebra.Summand R A (arcs b) (arcs a))
    (y : Published2.ArcAlgebra.Summand R A (arcs a) (arcs b)) :
    _root_.ArcAlgebra.pairing (Coalgebra.comul : A →ₗ[R] A ⊗[R] A) Coalgebra.counit a b
        (summandEquiv R A b a x) (summandEquiv R A a b y) =
      Published2.ArcAlgebra.pairing R A (arcs b) (arcs a) x y := by
  refine (congrArg (_root_.ArcAlgebra.trace (Coalgebra.counit : A →ₗ[R] R))
    (mul_single_single R A b a b Coalgebra.comul _ _)).trans ?_
  rw [trace_single, mulSummand_summandEquiv, summandEquiv, counitPow_reindex,
    Published2.ArcAlgebra.counitPow_mulSummand]

end Published2.Links.ArcSummands
