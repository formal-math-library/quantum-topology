/-
The laws of the product between the summands of an arc algebra.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Gluing
import Canon.Lemmas.Perm.GluingGenus
import Canon.Published2.ArcAlgebra.Summand

/-!
# The laws of the product between the summands of an arc algebra

The surfaces that contract a matching and its mirror image are orientable, and gluing two of them
gives the surface that contracts two matchings, whatever the order.  So the product between the
summands of an arc algebra is associative, and the pure tensors of ones are neutral for it.
-/

open Equiv.Perm
open scoped TensorProduct

namespace Published2.ArcAlgebra

/-- The classes of a finer relation in one class of a coarser one. -/
theorem card_quotient_fiber {α : Type*} {r s : Setoid α} (h : r ≤ s) (x : α) :
    Nat.card {q : Quotient r // Quotient.map' id h q = Quotient.mk s x} =
      Nat.card (Quotient (r.comap (Subtype.val : {y // s x y} → α))) := by
  refine (Nat.card_congr (Equiv.ofBijective (fun q => Quotient.liftOn q
    (fun y => (⟨Quotient.mk r y.1, Quotient.sound (s.symm y.2)⟩ :
      {q : Quotient r // Quotient.map' id h q = Quotient.mk s x})) fun a b hab =>
        Subtype.ext (Quotient.sound hab)) ⟨?_, ?_⟩)).symm
  · intro p q hpq
    induction p using Quotient.inductionOn with | _ p =>
    induction q using Quotient.inductionOn with | _ q =>
    exact Quotient.sound (s := r.comap _) (Quotient.exact (s := r) (congrArg Subtype.val hpq))
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | _ q =>
    exact ⟨Quotient.mk _ ⟨q, s.symm (Quotient.exact (s := s) hq)⟩, rfl⟩

/-- The elements of one class. -/
theorem card_class {α : Type*} (s : Setoid α) (x : α) :
    Nat.card {p // Quotient.mk s p = Quotient.mk s x} = Nat.card {y // s x y} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => s.symm (Quotient.exact h), fun h => Quotient.sound (s.symm h)⟩)

variable {P Q : Type*} [Finite P]

omit [Finite P] in
/-- The circles of `W(a)a` contain one plus point each. -/
theorem circleSetoid_self (a : P ≃ Q) : circleSetoid a a = ⊥ :=
  Setoid.ext fun p q => by
    change SameCycle (a.trans a.symm) p q ↔ p = q
    rw [Equiv.self_trans_symm, ← Equiv.Perm.one_def, sameCycle_one]

omit [Finite P] in
/-- The circles of `W(a)b` contain the same plus points as those of `W(b)a`. -/
theorem circleSetoid_comm (b a : P ≃ Q) : circleSetoid a b = circleSetoid b a :=
  Setoid.ext fun p q => by
    change SameCycle (a.trans b.symm).symm p q ↔ SameCycle (a.trans b.symm) p q
    exact sameCycle_inv

/-- Plus points on one circle of `W(c)a` are joined by circles of `W(c)b` and `W(b)a`. -/
theorem circleSetoid_le (c b a : P ≃ Q) :
    circleSetoid c a ≤ circleSetoid c b ⊔ circleSetoid b a := by
  have h1 : (b.trans c.symm : Equiv.Perm P) * a.trans b.symm = a.trans c.symm := by ext; simp
  have h2 := sameCycle_setoid_mul_le (b.trans c.symm) (a.trans b.symm)
  rwa [h1] at h2

/-- The incoming circles join all the plus points of a component. -/
theorem componentSetoid_eq (c b a : P ≃ Q) :
    circleSetoid c b ⊔ circleSetoid b a ⊔ circleSetoid c a = circleSetoid c b ⊔ circleSetoid b a :=
  sup_eq_left.2 (circleSetoid_le c b a)

/-- The surface that contracts a matching and its mirror image is orientable. -/
theorem isSaddleCount (c b a : P ≃ Q) :
    IsSaddleCount (Component.incoming c b a) (Component.outgoing c b a)
      fun k => Nat.card {p // Component.mk c b a p = k} := by
  intro k
  obtain ⟨x, hx⟩ : ∃ x, Quotient.mk _ x = k := Quotient.exists_rep k
  have hπ : ∀ y, SameCycle.setoid (b.trans c.symm) y (b.trans c.symm y) := fun y => ⟨1, by simp⟩
  obtain ⟨g, hg⟩ := exists_gluing_genus (b.trans c.symm) (a.trans b.symm)
    (SameCycle.setoid (b.trans c.symm)) hπ x
  have h1 : (b.trans c.symm : Equiv.Perm P) * a.trans b.symm = a.trans c.symm := by ext; simp
  have h0 : SameCycle.setoid (b.trans c.symm) ⊔ SameCycle.setoid (a.trans b.symm) =
    circleSetoid c b ⊔ circleSetoid b a ⊔ circleSetoid c a := (componentSetoid_eq c b a).symm
  rw [h1, h0] at hg
  have h2 : Fintype.card {i // Component.incoming c b a i = k} = _ :=
    (Fintype.card_congr Equiv.subtypeSum).trans Fintype.card_sum
  have h3 : Fintype.card {q // Component.outgoing c b a q = k} = _ :=
    Nat.card_eq_fintype_card.symm.trans (hx ▸ card_quotient_fiber le_sup_right x)
  have h4 : Nat.card {p // Component.mk c b a p = k} = _ := hx ▸ card_class _ x
  have h5 : Fintype.card {q // Component.incoming c b a (.inl q) = k} = _ :=
    Nat.card_eq_fintype_card.symm.trans
      (hx ▸ card_quotient_fiber (le_sup_left.trans le_sup_left) x)
  have h6 : Fintype.card {q // Component.incoming c b a (.inr q) = k} = _ :=
    Nat.card_eq_fintype_card.symm.trans
      (hx ▸ card_quotient_fiber (le_sup_right.trans le_sup_left) x)
  refine ⟨g, ?_⟩
  beta_reduce
  rw [h2, h4, h3, h5, h6]
  change 2 * g + Nat.card (Quotient ((circleSetoid b a).comap _)) +
    Nat.card (Quotient ((circleSetoid c a).comap _)) +
    2 * Nat.card (Quotient ((circleSetoid c b).comap _)) = _ +
      Nat.card (Quotient ((circleSetoid c b).comap _)) + 2 at hg
  omega

section Cylinder

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] [Coalgebra k A]
  [FrobeniusAlgebra k A] {I O K X : Type*} [Fintype I] [Fintype O] [Fintype K] [Fintype X]
  [DecidableEq K] [DecidableEq O] [DecidableEq X]

/-- A cylinder has no saddles. -/
theorem isSaddleCount_id : IsSaddleCount (id : X → X) id fun _ => 0 := fun p =>
  ⟨0, by simp⟩

/-- A cylinder has genus zero. -/
theorem genusOfSaddles_id : KhovanovArc.genusOfSaddles (id : X → X) id (fun _ => 0) = 0 :=
  IsSaddleCount.genus_eq fun p => by simp

/-- The map of a surface does not depend on the names of the incoming circles. -/
theorem stateSum_tprod_of_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) {s' : I' → K} {s : I → K}
    {t : O → K} {σ : K → ℕ} {a' : I' → A} {a : I → A} (hs : ∀ i, s' i = s (e i))
    (ha : ∀ i, a' i = a (e i)) :
    FrobeniusAlgebra.stateSum k A s' t (KhovanovArc.genusOfSaddles s' t σ)
        (PiTensorProduct.tprod k a') =
      FrobeniusAlgebra.stateSum k A s t (KhovanovArc.genusOfSaddles s t σ)
        (PiTensorProduct.tprod k a) := by
  obtain rfl : s' = fun i => s (e i) := funext hs
  obtain rfl : a' = fun i => a (e i) := funext ha
  have h1 : KhovanovArc.genusOfSaddles (fun i => s (e i)) t σ = KhovanovArc.genusOfSaddles s t σ := by
    funext p
    unfold KhovanovArc.genusOfSaddles
    rw [← Fintype.card_subtype, ← Fintype.card_subtype (fun x => s x = p),
      Fintype.card_congr (e.subtypeEquiv (q := fun i => s i = p) fun i => Iff.rfl)]
  rw [h1, ← FrobeniusAlgebra.stateSum_comp_reindex, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod]
  simp

/-- The disjoint union of a surface and a cylinder. -/
theorem tmulEquiv_stateSum_left {s : I → K} {t : O → K} {σ : K → ℕ} (h : IsSaddleCount s t σ)
    (w : ⨂[k] _ : I, A) (x : ⨂[k] _ : X, A) :
    PiTensorProduct.tmulEquiv k A
        (FrobeniusAlgebra.stateSum k A s t (KhovanovArc.genusOfSaddles s t σ) w ⊗ₜ[k] x) =
      FrobeniusAlgebra.stateSum k A (Sum.map s id) (Sum.map t id)
        (KhovanovArc.genusOfSaddles (Sum.map s (id : X → X)) (Sum.map t id)
          (Sum.elim σ fun _ => 0)) (PiTensorProduct.tmulEquiv k A (w ⊗ₜ[k] x)) := by
  rw [h.genus_sumMap isSaddleCount_id, genusOfSaddles_id]
  have h1 := LinearMap.congr_fun (FrobeniusAlgebra.stateSum_sumMap k A s t
    (KhovanovArc.genusOfSaddles s t σ) (id : X → X) id 0) (w ⊗ₜ[k] x)
  rw [FrobeniusAlgebra.stateSum_of_bijective k A (id : X → X) id (Equiv.refl X)
    Function.bijective_id fun _ => rfl] at h1
  simpa using h1.symm

/-- The disjoint union of a cylinder and a surface. -/
theorem tmulEquiv_stateSum_right {s : I → K} {t : O → K} {σ : K → ℕ} (h : IsSaddleCount s t σ)
    (x : ⨂[k] _ : X, A) (w : ⨂[k] _ : I, A) :
    PiTensorProduct.tmulEquiv k A
        (x ⊗ₜ[k] FrobeniusAlgebra.stateSum k A s t (KhovanovArc.genusOfSaddles s t σ) w) =
      FrobeniusAlgebra.stateSum k A (Sum.map id s) (Sum.map id t)
        (KhovanovArc.genusOfSaddles (Sum.map (id : X → X) s) (Sum.map id t)
          (Sum.elim (fun _ => 0) σ)) (PiTensorProduct.tmulEquiv k A (x ⊗ₜ[k] w)) := by
  rw [isSaddleCount_id.genus_sumMap h, genusOfSaddles_id]
  have h1 := LinearMap.congr_fun (FrobeniusAlgebra.stateSum_sumMap k A (id : X → X) id 0 s t
    (KhovanovArc.genusOfSaddles s t σ)) (x ⊗ₜ[k] w)
  rw [FrobeniusAlgebra.stateSum_of_bijective k A (id : X → X) id (Equiv.refl X)
    Function.bijective_id fun _ => rfl] at h1
  simpa using h1.symm

end Cylinder

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- The product of two summands on pure tensors. -/
theorem mulSummand_tprod (c b a : P ≃ Q) (y : Circle c b → A) (x : Circle b a → A) :
    mulSummand R A c b a (PiTensorProduct.tprod R y) (PiTensorProduct.tprod R x) =
      FrobeniusTheory.surfaceMap R A (Component.incoming c b a) (Component.outgoing c b a)
        (KhovanovArc.genusOfSaddles (Component.incoming c b a) (Component.outgoing c b a)
          fun k => Nat.card {p // Component.mk c b a p = k})
        (PiTensorProduct.tprod R (Sum.elim y x)) :=
  congrArg (FrobeniusTheory.surfaceMap R A (Component.incoming c b a) (Component.outgoing c b a) _)
    (PiTensorProduct.tmulEquiv_apply R A y x)

section Associativity

variable (d c b a : P ≃ Q)

/-- The product of three summands on pure tensors, in one step. -/
theorem mulSummand_mulSummand_tprod (z : Circle d c → A) (y : Circle c b → A)
    (x : Circle b a → A) :
    mulSummand R A d b a (mulSummand R A d c b (PiTensorProduct.tprod R z)
        (PiTensorProduct.tprod R y)) (PiTensorProduct.tprod R x) =
      mulSummand R A d c a (PiTensorProduct.tprod R z)
        (mulSummand R A c b a (PiTensorProduct.tprod R y) (PiTensorProduct.tprod R x)) := by
  classical
  let r := circleSetoid d c ⊔ circleSetoid c b ⊔ circleSetoid b a
  let Y := Quotient r
  let : Fintype Y := @Fintype.ofFinite _ (Quotient.finite _)
  -- the maps from circles and components to the components of the whole surface
  have l₁ : circleSetoid d c ≤ r := le_sup_left.trans le_sup_left
  have l₂ : circleSetoid c b ≤ r := le_sup_right.trans le_sup_left
  have l₃ : circleSetoid b a ≤ r := le_sup_right
  have l₄ : circleSetoid d b ≤ r := (circleSetoid_le d c b).trans (sup_le l₁ l₂)
  have l₅ : circleSetoid c a ≤ r := (circleSetoid_le c b a).trans (sup_le l₂ l₃)
  have l₆ : circleSetoid d a ≤ r := (circleSetoid_le d b a).trans (sup_le l₄ l₃)
  have hl := stateSum_comp_points R A (I := (Circle d c ⊕ Circle c b) ⊕ Circle b a)
    (O := Circle d a) (x₁ := Component.mk d c b) (x₂ := Circle.mk b a) (x₃ := Component.mk d b a)
    (e₁ := Circle.mk d b) (e₂ := Circle.mk b a) (y := (Quotient.mk r : P → Y))
    Quotient.mk_surjective Quotient.mk_surjective Quotient.mk_surjective Quotient.mk_surjective
    Quotient.mk_surjective Quotient.mk_surjective (f₁ := Component.outgoing d c b) (f₂ := id)
    (f₃ := Component.incoming d b a) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (h₁ := Quotient.map' id (sup_le (sup_le l₁ l₂) l₄)) (h₂ := Quotient.map' id l₃)
    (h₃ := Quotient.map' id (sup_le (sup_le l₄ l₃) l₆)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (s := Sum.map (Component.incoming d c b) id) (t := Component.outgoing d b a)
    (m₁ := 1) (m₂ := 0) (fun u v huv => (sup_le
        (fun _ _ h => .rel _ _ (.inl (Quotient.sound (s := _ ⊔ _) (Setoid.le_def.1 le_sup_left h))))
        (fun _ _ h => .rel _ _ (.inr (.inl (Quotient.sound h)))) :
        r ≤ Relation.EqvGen.setoid _) (Quotient.exact huv))
    (by simpa using (isSaddleCount d c b).sumMap isSaddleCount_id) (isSaddleCount d b a)
  have hr := stateSum_comp_points R A (I := Circle d c ⊕ Circle c b ⊕ Circle b a)
    (O := Circle d a) (x₁ := Circle.mk d c) (x₂ := Component.mk c b a) (x₃ := Component.mk d c a)
    (e₁ := Circle.mk d c) (e₂ := Circle.mk c a) (y := (Quotient.mk r : P → Y))
    Quotient.mk_surjective Quotient.mk_surjective Quotient.mk_surjective Quotient.mk_surjective
    Quotient.mk_surjective Quotient.mk_surjective (f₁ := id) (f₂ := Component.outgoing c b a)
    (f₃ := Component.incoming d c a) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (h₁ := Quotient.map' id l₁) (h₂ := Quotient.map' id (sup_le (sup_le l₂ l₃) l₅))
    (h₃ := Quotient.map' id (sup_le (sup_le l₁ l₅) l₆)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (s := Sum.map id (Component.incoming c b a)) (t := Component.outgoing d c a)
    (m₁ := 0) (m₂ := 1) (fun u v huv => (sup_le (sup_le
        (fun _ _ h => .rel _ _ (.inl (Quotient.sound h)))
        (fun _ _ h => .rel _ _ (.inr (.inl (Quotient.sound (s := _ ⊔ _)
          (Setoid.le_def.1 (le_sup_left.trans le_sup_left) h))))))
        (fun _ _ h => .rel _ _ (.inr (.inl (Quotient.sound (s := _ ⊔ _)
          (Setoid.le_def.1 (le_sup_right.trans le_sup_left) h))))) :
        r ≤ Relation.EqvGen.setoid _) (Quotient.exact huv))
    (by simpa using isSaddleCount_id.sumMap (isSaddleCount c b a)) (isSaddleCount d c a)
  simp only [one_mul, zero_mul] at hl hr
  have hl' := LinearMap.congr_fun hl
    (PiTensorProduct.tmulEquiv R A (PiTensorProduct.tmulEquiv R A
      (PiTensorProduct.tprod R z ⊗ₜ[R] PiTensorProduct.tprod R y) ⊗ₜ[R] PiTensorProduct.tprod R x))
  have hr' := LinearMap.congr_fun hr
    (PiTensorProduct.tmulEquiv R A (PiTensorProduct.tprod R z ⊗ₜ[R] PiTensorProduct.tmulEquiv R A
      (PiTensorProduct.tprod R y ⊗ₜ[R] PiTensorProduct.tprod R x)))
  rw [LinearMap.comp_apply, ← tmulEquiv_stateSum_left R A (isSaddleCount d c b)] at hl'
  rw [LinearMap.comp_apply, ← tmulEquiv_stateSum_right R A (isSaddleCount c b a)] at hr'
  refine hl'.trans (Eq.trans ?_ hr'.symm)
  rw [PiTensorProduct.tmulEquiv_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.tmulEquiv_apply, PiTensorProduct.tmulEquiv_apply]
  have ht : (fun o => Quotient.map' id (sup_le (sup_le l₄ l₃) l₆) (Component.outgoing d b a o) :
      Circle d a → Y) =
        fun o => Quotient.map' id (sup_le (sup_le l₁ l₅) l₆) (Component.outgoing d c a o) := by
    funext o
    induction o using Quotient.inductionOn with | _ o => rfl
  rw [ht]
  refine stateSum_tprod_of_equiv R A (Equiv.sumAssoc (Circle d c) (Circle c b) (Circle b a)) ?_ ?_
  · rintro ((i | i) | i) <;> induction i using Quotient.inductionOn with | _ i => rfl
  · rintro ((i | i) | i) <;> rfl

/-- **Associativity.** The two ways to contract two matchings give the same product. -/
theorem mulSummand_mulSummand (z : Summand R A d c) (y : Summand R A c b) (x : Summand R A b a) :
    mulSummand R A d b a (mulSummand R A d c b z y) x =
      mulSummand R A d c a z (mulSummand R A c b a y x) := by
  induction z using PiTensorProduct.induction_on with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul_tprod r z =>
    induction y using PiTensorProduct.induction_on with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | smul_tprod s y =>
      induction x using PiTensorProduct.induction_on with
      | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | smul_tprod t x =>
        simp only [map_smul, LinearMap.smul_apply, mulSummand_mulSummand_tprod]

end Associativity

section Unit

/-- Circles filled with discs: the map of a surface on ones in the second group of circles. -/
theorem stateSum_elim_one {I J O K : Type*} [Fintype I] [Fintype J] [Fintype O] [Fintype K]
    [DecidableEq O] [DecidableEq K] (s : I ⊕ J → K) (t : O → K) (g : K → ℕ) (x : I → A) :
    FrobeniusAlgebra.stateSum R A s t g (PiTensorProduct.tprod R (Sum.elim x 1)) =
      FrobeniusAlgebra.stateSum R A (fun i => s (.inl i)) t g (PiTensorProduct.tprod R x) := by
  rw [FrobeniusAlgebra.stateSum_tprod R A _ _ (FrobeniusAlgebra.sum_choose_tmul_eq_comul_one R A),
    FrobeniusAlgebra.stateSum_tprod R A _ _ (FrobeniusAlgebra.sum_choose_tmul_eq_comul_one R A)]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold FrobeniusAlgebra.cospanForm
  simp [Finset.prod_filter, Fintype.prod_sum_type]

/-- Circles filled with discs: the map of a surface on ones in the first group of circles. -/
theorem stateSum_one_elim {I J O K : Type*} [Fintype I] [Fintype J] [Fintype O] [Fintype K]
    [DecidableEq O] [DecidableEq K] (s : J ⊕ I → K) (t : O → K) (g : K → ℕ) (x : I → A) :
    FrobeniusAlgebra.stateSum R A s t g (PiTensorProduct.tprod R (Sum.elim 1 x)) =
      FrobeniusAlgebra.stateSum R A (fun i => s (.inr i)) t g (PiTensorProduct.tprod R x) := by
  rw [FrobeniusAlgebra.stateSum_tprod R A _ _ (FrobeniusAlgebra.sum_choose_tmul_eq_comul_one R A),
    FrobeniusAlgebra.stateSum_tprod R A _ _ (FrobeniusAlgebra.sum_choose_tmul_eq_comul_one R A)]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold FrobeniusAlgebra.cospanForm
  simp [Finset.prod_filter, Fintype.prod_sum_type]

omit [Finite P] in
/-- The circles of `W(a)a` are the arcs of `a` with their mirror images. -/
theorem bijective_circleMk_self (a : P ≃ Q) : Function.Bijective (Circle.mk a a) :=
  ⟨fun p q h => by
    have h1 : circleSetoid a a p q := Quotient.exact h
    rwa [circleSetoid_self] at h1, Quotient.mk_surjective⟩

/-- Two relations with the same classes. -/
theorem bijective_map'_id {α : Type*} {r s : Setoid α} (h : r ≤ s) (h' : s ≤ r) :
    Function.Bijective (Quotient.map' id h : Quotient r → Quotient s) := by
  refine ⟨fun p q hpq => ?_, fun q => ?_⟩
  · induction p using Quotient.inductionOn with | _ p =>
    induction q using Quotient.inductionOn with | _ q =>
    exact Quotient.sound (h' (Quotient.exact hpq))
  · induction q using Quotient.inductionOn with | _ q => exact ⟨Quotient.mk _ q, rfl⟩

omit [Finite P] in
/-- Contracting `a W(a)` on the right does not join circles. -/
theorem bijective_outgoing_right (c a : P ≃ Q) :
    Function.Bijective (Component.outgoing c a a) :=
  bijective_map'_id le_sup_right (by rw [circleSetoid_self, sup_bot_eq, sup_idem])

omit [Finite P] in
/-- Contracting `c W(c)` on the left does not join circles. -/
theorem bijective_outgoing_left (c a : P ≃ Q) :
    Function.Bijective (Component.outgoing c c a) :=
  bijective_map'_id le_sup_right (by rw [circleSetoid_self, bot_sup_eq, sup_idem])

/-- The fibres of a bijection. -/
theorem card_fiber_of_bijective {α β : Type*} [Fintype α] [DecidableEq β] {f : α → β}
    (hf : f.Bijective) (k : β) : Fintype.card {i // f i = k} = 1 := by
  obtain ⟨i, hi, h⟩ := hf.existsUnique k
  exact Fintype.card_eq_one_iff.2 ⟨⟨i, hi⟩, fun j => Subtype.ext (h j j.2)⟩

/-- Contracting `a W(a)` on the right is a planar surface. -/
theorem genus_right (c a : P ≃ Q) :
    KhovanovArc.genusOfSaddles (Component.incoming c a a) (Component.outgoing c a a)
      (fun k => Nat.card {p // Component.mk c a a p = k}) = 0 := by
  refine IsSaddleCount.genus_eq fun k => ?_
  have h1 := Fintype.card_congr
    (Equiv.subtypeSum (p := fun i => Component.incoming c a a i = k))
  have h2 : Fintype.card {i // Component.incoming c a a (.inl i) = k} = 1 :=
    card_fiber_of_bijective (bijective_outgoing_right c a) k
  have h3 : Fintype.card {o // Component.outgoing c a a o = k} = 1 :=
    card_fiber_of_bijective (bijective_outgoing_right c a) k
  have h4 : Fintype.card {i // Component.incoming c a a (.inr i) = k} =
      Nat.card {p // Component.mk c a a p = k} := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ((Equiv.ofBijective _ (bijective_circleMk_self a)).subtypeEquiv
      fun p => Iff.rfl)).symm
  rw [h1, Fintype.card_sum, h2, h3, h4, Pi.zero_apply]
  ring

/-- The pure tensor of ones of `W(a)a` is neutral on the right. -/
theorem mulSummand_one (c a : P ≃ Q) (x : Summand R A c a) : mulSummand R A c a a x 1 = x := by
  induction x using PiTensorProduct.induction_on with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul_tprod r x =>
    rw [map_smul, LinearMap.smul_apply]
    congr 1
    have h1 : mulSummand R A c a a (PiTensorProduct.tprod R x) 1 = _ :=
      (mulSummand_tprod R A c a a x 1).trans (stateSum_elim_one R A _ _ _ _)
    rw [h1, genus_right, FrobeniusAlgebra.stateSum_of_bijective R A
      (fun i => Component.incoming c a a (.inl i)) _ (Equiv.refl _) (bijective_outgoing_right c a)
      fun i => rfl]
    simp

/-- Contracting `c W(c)` on the left is a planar surface. -/
theorem genus_left (c a : P ≃ Q) :
    KhovanovArc.genusOfSaddles (Component.incoming c c a) (Component.outgoing c c a)
      (fun k => Nat.card {p // Component.mk c c a p = k}) = 0 := by
  refine IsSaddleCount.genus_eq fun k => ?_
  have h1 := Fintype.card_congr
    (Equiv.subtypeSum (p := fun i => Component.incoming c c a i = k))
  have h2 : Fintype.card {i // Component.incoming c c a (.inr i) = k} = 1 :=
    card_fiber_of_bijective (bijective_outgoing_left c a) k
  have h3 : Fintype.card {o // Component.outgoing c c a o = k} = 1 :=
    card_fiber_of_bijective (bijective_outgoing_left c a) k
  have h4 : Fintype.card {i // Component.incoming c c a (.inl i) = k} =
      Nat.card {p // Component.mk c c a p = k} := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ((Equiv.ofBijective _ (bijective_circleMk_self c)).subtypeEquiv
      fun p => Iff.rfl)).symm
  rw [h1, Fintype.card_sum, h2, h3, h4, Pi.zero_apply]
  ring

/-- The pure tensor of ones of `W(c)c` is neutral on the left. -/
theorem one_mulSummand (c a : P ≃ Q) (x : Summand R A c a) : mulSummand R A c c a 1 x = x := by
  induction x using PiTensorProduct.induction_on with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul_tprod r x =>
    rw [map_smul]
    congr 1
    have h1 : mulSummand R A c c a 1 (PiTensorProduct.tprod R x) = _ :=
      (mulSummand_tprod R A c c a 1 x).trans (stateSum_one_elim R A _ _ _ _)
    rw [h1, genus_left, FrobeniusAlgebra.stateSum_of_bijective R A
      (fun i => Component.incoming c c a (.inr i)) _ (Equiv.refl _) (bijective_outgoing_left c a)
      fun i => rfl]
    simp

end Unit

section Pairing

/-- A product over the components of a surface with two incoming circles each. -/
theorem prod_sum_elim {I J K M N : Type*} [CommMonoid M] [CommMonoid N] [Fintype I] [Fintype J]
    [Fintype K] [DecidableEq K] {ι : I ⊕ J → K} (hI : Function.Bijective fun i => ι (.inl i))
    (hJ : Function.Bijective fun j => ι (.inr j)) (e : I ≃ J)
    (he : ∀ i, ι (.inr (e i)) = ι (.inl i)) (x : I → M) (y : J → M) (F : M → N) :
    ∏ k, F (∏ i with ι i = k, Sum.elim x y i) = ∏ i, F (x i * y (e i)) := by
  classical
  refine ((Equiv.ofBijective _ hI).prod_comp _).symm.trans
    (Finset.prod_congr rfl fun i _ => congrArg _ ?_)
  have h1 : ∀ j, ι (.inr j) = ι (.inl i) ↔ j = e i := fun j => he i ▸ hJ.1.eq_iff
  have h2 : ∀ j, ι (.inl j) = ι (.inl i) ↔ j = i := fun j => hI.1.eq_iff
  simp [Finset.prod_filter, Fintype.prod_sum_type, h1, h2]

/-- The mirror image of a circle of `W(b)a`, a circle of `W(a)b`. -/
def Circle.mirror (b a : P ≃ Q) : Circle b a ≃ Circle a b :=
  Quotient.congrRight fun p q => by rw [circleSetoid_comm b a]

omit [Finite P] in
/-- There is one annulus through each circle of `W(b)a`. -/
theorem bijective_annulus_inl (b a : P ≃ Q) :
    Function.Bijective fun i => Annulus.incoming b a (.inl i) :=
  bijective_map'_id le_sup_left (by rw [circleSetoid_comm b a, sup_idem])

omit [Finite P] in
/-- There is one annulus through each circle of `W(a)b`. -/
theorem bijective_annulus_inr (b a : P ≃ Q) :
    Function.Bijective fun i => Annulus.incoming b a (.inr i) :=
  bijective_map'_id le_sup_right (by rw [circleSetoid_comm b a, sup_idem])

/-- The pairing of two pure tensors is the product over the circles. -/
theorem pairing_tprod (b a : P ≃ Q) (x : Circle b a → A) (y : Circle a b → A) :
    pairing R A b a (PiTensorProduct.tprod R x) (PiTensorProduct.tprod R y) =
      ∏ C, Coalgebra.counit (R := R) (x C * y (Circle.mirror b a C)) := by
  have h1 : pairing R A b a (PiTensorProduct.tprod R x) (PiTensorProduct.tprod R y) =
      PiTensorProduct.isEmptyEquiv Empty (FrobeniusTheory.surfaceMap R A
        (Annulus.incoming b a) (Empty.elim : Empty → Annulus b a) 0
          (PiTensorProduct.tprod R (Sum.elim x y))) :=
    congrArg (fun T => PiTensorProduct.isEmptyEquiv Empty (FrobeniusTheory.surfaceMap R A
      (Annulus.incoming b a) (Empty.elim : Empty → Annulus b a) 0 T))
      (PiTensorProduct.tmulEquiv_apply R A x y)
  rw [h1, FrobeniusTheory.surfaceMap, FrobeniusAlgebra.stateSum_tprod R A _ _
    (FrobeniusAlgebra.sum_choose_tmul_eq_comul_one R A), Fintype.sum_unique, map_smul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]
  refine Eq.trans (Finset.prod_congr rfl fun k _ => congrArg _ ?_) (prod_sum_elim
    (bijective_annulus_inl b a) (bijective_annulus_inr b a) (Circle.mirror b a)
    (fun C => ?_) x y Coalgebra.counit)
  · rw [Pi.zero_apply, pow_zero, one_mul]
    exact (congrArg _ (Finset.prod_eq_one fun o => o.elim)).trans (mul_one _)
  · induction C using Quotient.inductionOn with | _ p => rfl

omit [Finite P] in
/-- The surface from `W(b)a` and `W(a)b` has one component through each circle of `W(b)a`. -/
theorem bijective_incoming_inl (b a : P ≃ Q) :
    Function.Bijective fun i => Component.incoming b a b (.inl i) :=
  bijective_map'_id (le_sup_left.trans le_sup_left)
    (by rw [circleSetoid_comm b a, circleSetoid_self, sup_bot_eq, sup_idem])

omit [Finite P] in
/-- The surface from `W(b)a` and `W(a)b` has one component through each circle of `W(a)b`. -/
theorem bijective_incoming_inr (b a : P ≃ Q) :
    Function.Bijective fun i => Component.incoming b a b (.inr i) :=
  bijective_map'_id (le_sup_right.trans le_sup_left)
    (by rw [circleSetoid_comm b a, circleSetoid_self, sup_bot_eq, sup_idem])

/-- The surface from `W(b)a` and `W(a)b` is planar. -/
theorem genus_mirror (b a : P ≃ Q) :
    KhovanovArc.genusOfSaddles (Component.incoming b a b) (Component.outgoing b a b)
      (fun k => Nat.card {p // Component.mk b a b p = k}) = 0 := by
  refine IsSaddleCount.genus_eq fun k => ?_
  have h1 := Fintype.card_congr
    (Equiv.subtypeSum (p := fun i => Component.incoming b a b i = k))
  have h2 : Fintype.card {i // Component.incoming b a b (.inl i) = k} = 1 :=
    card_fiber_of_bijective (bijective_incoming_inl b a) k
  have h3 : Fintype.card {i // Component.incoming b a b (.inr i) = k} = 1 :=
    card_fiber_of_bijective (bijective_incoming_inr b a) k
  have h4 : Fintype.card {o // Component.outgoing b a b o = k} =
      Nat.card {p // Component.mk b a b p = k} := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ((Equiv.ofBijective _ (bijective_circleMk_self b)).subtypeEquiv
      fun p => Iff.rfl)).symm
  rw [h1, Fintype.card_sum, h2, h3, h4, Pi.zero_apply]
  ring

/-- **The pairing.** The trace of the product of two elements, on `W(b)a` and on its mirror image,
is their pairing. -/
theorem counitPow_mulSummand (b a : P ≃ Q) (x : Summand R A b a) (y : Summand R A a b) :
    FrobeniusAlgebra.counitPow (Coalgebra.counit : A →ₗ[R] R) _ (mulSummand R A b a b x y) =
      pairing R A b a x y := by
  induction x using PiTensorProduct.induction_on with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul_tprod r x =>
    induction y using PiTensorProduct.induction_on with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul_tprod s y =>
      simp only [map_smul, LinearMap.smul_apply]
      congr 2
      rw [pairing_tprod, mulSummand_tprod, ← one_mul (FrobeniusTheory.surfaceMap _ _ _ _ _ _),
        genus_mirror]
      refine (FrobeniusAlgebra.counitPow_mul_stateSum R A _ _ _ _ _).trans ?_
      refine Eq.trans (Finset.prod_congr rfl fun k _ => congrArg _ ?_) (prod_sum_elim
        (bijective_incoming_inl b a) (bijective_incoming_inr b a) (Circle.mirror b a)
        (fun C => ?_) x y Coalgebra.counit)
      · simp
      · induction C using Quotient.inductionOn with | _ p => rfl

end Pairing

end Published2.ArcAlgebra
