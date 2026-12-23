/-
Homeomorphisms extend over attached handles of index one below the dimension.
-/
import Canon.Lemmas.HandleAttachment.SideExtension
import Canon.Published2.HandleAttachment.Basic

/-!
# Homeomorphisms of spaces with handles

A homeomorphism of two compact spaces that carries the attaching regions of handles
`D^k × [-1, 1]`, `k ≥ 2`, onto each other, with their ends, extends to the spaces with the handles
attached.  No parametrisation of the attaching regions has to be respected.

## Main results

* `Published2.HandleAttachment.IsAttachment.exists_homeomorph`: the extension.
* `Published2.HandleAttachment.image_newBoundary`: it carries the new boundary to the new boundary.
-/

open Metric Set Topology

namespace Published2.HandleAttachment.IsAttachment

variable {V : Type*} [NormedAddCommGroup V] {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {n : ℕ} {φ : Fin n → sphere (0 : V) 1 × closedBall (0 : ℝ) 1 → B} {b : B → X}
  {η : Fin n → closedBall (0 : V) 1 × closedBall (0 : ℝ) 1 → X} {N : Set B}

/-- A point of the space and a point of a handle are the same when they are glued. -/
private theorem base_eq_handle_iff (h : IsAttachment φ b η N) {z : B} {i : Fin n}
    {p : closedBall (0 : V) 1 × closedBall (0 : ℝ) 1} : b z = η i p ↔
      ∃ s : sphere (0 : V) 1 × closedBall (0 : ℝ) 1,
        (⟨s.1, sphere_subset_closedBall s.1.2⟩, s.2) = p ∧ φ i s = z := by
  constructor
  · intro hz
    exact ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 (h.norm_eq_one i p z hz.symm)⟩, p.2), rfl,
      h.isClosedEmbedding_base.injective ((h.glue i _ _).symm.trans hz.symm)⟩
  · rintro ⟨s, rfl, rfl⟩
    exact (h.glue i s.1 s.2).symm

/-- Points of the handles are the same only in the same handle. -/
private theorem handle_eq_handle (h : IsAttachment φ b η N) {i j : Fin n}
    {p q : closedBall (0 : V) 1 × closedBall (0 : ℝ) 1} : η i p = η j q ↔ i = j ∧ p = q := by
  constructor
  · intro hpq
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_iff_forall_ne.1 (h.disjoint hij) ⟨p, rfl⟩ ⟨q, rfl⟩ hpq
    exact ⟨rfl, (h.isClosedEmbedding_handle i).injective hpq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The space with the handles is a quotient of the sum of the pieces. -/
private theorem isQuotientMap_elim [ProperSpace V] [CompactSpace B] [T2Space X]
    (h : IsAttachment φ b η N) : IsQuotientMap (Sum.elim b fun a : Fin n × _ => η a.1 a.2) := by
  have hc : Continuous (Sum.elim b fun a : Fin n × _ => η a.1 a.2) :=
    h.isClosedEmbedding_base.continuous.sumElim
      (continuous_prod_of_discrete_left.2 fun i => (h.isClosedEmbedding_handle i).continuous)
  refine hc.isClosedMap.isQuotientMap hc fun x => ?_
  rcases h.union.ge (mem_univ x) with ⟨z, rfl⟩ | hx
  · exact ⟨Sum.inl z, rfl⟩
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
    exact ⟨Sum.inr (i, p), rfl⟩

variable [NormedSpace ℝ V] {B' X' : Type*} [TopologicalSpace B'] [TopologicalSpace X'] {n' : ℕ}
  {φ' : Fin n' → sphere (0 : V) 1 × closedBall (0 : ℝ) 1 → B'} {b' : B' → X'}
  {η' : Fin n' → closedBall (0 : V) 1 × closedBall (0 : ℝ) 1 → X'} {N' : Set B'}

/-- **Extension over handles.**  A homeomorphism `Θ` that carries the attaching regions of the
handles onto each other, with their ends, extends to the spaces with the handles attached. -/
theorem exists_homeomorph [ProperSpace V] (hV : 1 < Module.rank ℝ V) [CompactSpace B]
    [CompactSpace B'] [T2Space X] [T2Space X'] (h : IsAttachment φ b η N)
    (h' : IsAttachment φ' b' η' N') (Θ : B ≃ₜ B') (e : Fin n ≃ Fin n')
    (f : Fin n → sphere (0 : V) 1 × closedBall (0 : ℝ) 1 ≃ₜ
      sphere (0 : V) 1 × closedBall (0 : ℝ) 1)
    (hf : ∀ i p, ‖((f i p).2 : ℝ)‖ = 1 ↔ ‖(p.2 : ℝ)‖ = 1)
    (hΘ : ∀ i p, Θ (φ i p) = φ' (e i) (f i p)) :
    ∃ Ψ : X ≃ₜ X', (∀ z, Ψ (b z) = b' (Θ z)) ∧
      ∀ i, Ψ '' (η i '' {p | ‖(p.2 : ℝ)‖ = 1}) = η' (e i) '' {p | ‖(p.2 : ℝ)‖ = 1} := by
  choose F hF hF1 using fun i => exists_homeomorph_extend hV (f i) (hf i)
  let G : Fin n × (closedBall (0 : V) 1 × closedBall (0 : ℝ) 1) ≃ₜ
      Fin n' × (closedBall (0 : V) 1 × closedBall (0 : ℝ) 1) :=
    { toFun := fun a => (e a.1, F a.1 a.2)
      invFun := fun a => (e.symm a.1, (F (e.symm a.1)).symm a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
        (continuous_const.prodMk (F i).continuous : Continuous fun p => (e i, F i p))
      continuous_invFun := continuous_prod_of_discrete_left.2 fun i =>
        (continuous_const.prodMk (F (e.symm i)).symm.continuous :
          Continuous fun p => (e.symm i, (F (e.symm i)).symm p)) }
  have hmix : ∀ z i p, b z = η i p ↔ b' (Θ z) = η' (e i) (F i p) := fun z i p => by
    rw [h.base_eq_handle_iff, h'.base_eq_handle_iff]
    constructor
    · rintro ⟨s, rfl, rfl⟩
      exact ⟨f i s, (hF i s).symm, (hΘ i s).symm⟩
    · rintro ⟨s, hs, hz⟩
      refine ⟨(f i).symm s, (F i).injective ?_, Θ.injective ?_⟩
      · rw [hF, (f i).apply_symm_apply, hs]
      · rw [hΘ, (f i).apply_symm_apply, hz]
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_isQuotientMap h.isQuotientMap_elim h'.isQuotientMap_elim
    (Θ.sumCongr G) (by
      rintro (z | ⟨i, p⟩) (w | ⟨j, q⟩)
      · exact h.isClosedEmbedding_base.injective.eq_iff.trans
          (Θ.injective.eq_iff.symm.trans h'.isClosedEmbedding_base.injective.eq_iff.symm)
      · exact hmix z j q
      · exact eq_comm.trans ((hmix w i p).trans eq_comm)
      · refine h.handle_eq_handle.trans (Iff.trans ?_ h'.handle_eq_handle.symm)
        exact Prod.mk_inj.symm.trans (G.injective.eq_iff.symm.trans Prod.mk_inj))
  refine ⟨Ψ, fun z => hΨ (Sum.inl z), fun i => ?_⟩
  have hi : ∀ p, Ψ (η i p) = η' (e i) (F i p) := fun p => hΨ (Sum.inr (i, p))
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨F i p, (hF1 i p).2 hp, (hi p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, ⟨(F i).symm p, (hF1 i _).1 ?_, rfl⟩, ?_⟩
    · rwa [(F i).apply_symm_apply]
    · rw [hi, (F i).apply_symm_apply]

end Published2.HandleAttachment.IsAttachment

namespace Published2.HandleAttachment

/-- A homeomorphism that carries the space, the attaching regions and the free parts of the handles
onto each other carries the new boundary to the new boundary. -/
theorem image_newBoundary {V : Type*} [NormedAddCommGroup V] {B B' X X' : Type*} {n n' : ℕ}
    {φ : Fin n → sphere (0 : V) 1 × closedBall (0 : ℝ) 1 → B} {b : B → X}
    {η : Fin n → closedBall (0 : V) 1 × closedBall (0 : ℝ) 1 → X} {N : Set B}
    {φ' : Fin n' → sphere (0 : V) 1 × closedBall (0 : ℝ) 1 → B'} {b' : B' → X'}
    {η' : Fin n' → closedBall (0 : V) 1 × closedBall (0 : ℝ) 1 → X'} {N' : Set B'}
    {Ψ : X → X'} {Θ : B → B'} (hΘi : Function.Injective Θ) (hΨ : ∀ z, Ψ (b z) = b' (Θ z))
    (hN : Θ '' N = N') (e : Fin n ≃ Fin n')
    (f : Fin n → sphere (0 : V) 1 × closedBall (0 : ℝ) 1 ≃
      sphere (0 : V) 1 × closedBall (0 : ℝ) 1)
    (hf : ∀ i p, ‖((f i p).2 : ℝ)‖ = 1 ↔ ‖(p.2 : ℝ)‖ = 1)
    (hΘ : ∀ i p, Θ (φ i p) = φ' (e i) (f i p))
    (hη : ∀ i, Ψ '' (η i '' {p | ‖(p.2 : ℝ)‖ = 1}) = η' (e i) '' {p | ‖(p.2 : ℝ)‖ = 1}) :
    Ψ '' newBoundary φ b η N = newBoundary φ' b' η' N' := by
  have hlt : ∀ s : closedBall (0 : ℝ) 1, ‖(s : ℝ)‖ < 1 ↔ ¬ ‖(s : ℝ)‖ = 1 := fun s =>
    ⟨ne_of_lt, (mem_closedBall_zero_iff.1 s.2).lt_of_ne⟩
  have h1 : ∀ i, Θ '' (φ i '' {p | ‖(p.2 : ℝ)‖ < 1}) = φ' (e i) '' {p | ‖(p.2 : ℝ)‖ < 1} := by
    intro i
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨f i p, (hlt _).2 fun h => (hlt _).1 hp ((hf i p).1 h), (hΘ i p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ⟨(f i).symm p, (hlt _).2 fun h => (hlt _).1 hp ?_, rfl⟩, ?_⟩
      · simpa using (hf i _).2 h
      · rw [hΘ, (f i).apply_symm_apply]
  have h2 : Ψ '' (b '' (N \ ⋃ i, φ i '' {p | ‖(p.2 : ℝ)‖ < 1})) =
      b' '' (N' \ ⋃ i, φ' i '' {p | ‖(p.2 : ℝ)‖ < 1}) := by
    rw [← hN, ← e.surjective.iUnion_comp]
    simp_rw [← h1]
    rw [← image_iUnion, ← image_sdiff hΘi, image_image, image_image]
    exact image_congr fun z _ => hΨ z
  rw [newBoundary, newBoundary, image_union, h2, image_iUnion]
  simp_rw [hη]
  rw [e.surjective.iUnion_comp fun i => η' i '' {p | ‖(p.2 : ℝ)‖ = 1}]

end Published2.HandleAttachment
