import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-!
# Gluing two spaces along an open subset
-/

open Set Topology

universe u

namespace FurtherTheory

variable {A B W : Type u}

open Classical in
/-- The points of two spaces with those of `W` identified. -/
noncomputable def normalForm (i : W → A) (j : W → B) : A ⊕ B → A ⊕ B :=
  Sum.elim (fun x => if h : ∃ w, i w = x then .inr (j h.choose) else .inl x) .inr

theorem normalForm_left {i : W → A} {j : W → B} (hi : Function.Injective i) (w : W) :
    normalForm i j (.inl (i w)) = .inr (j w) := by
  have h : ∃ w', i w' = i w := ⟨w, rfl⟩
  exact (dif_pos h).trans (congrArg (fun w => Sum.inr (j w)) (hi h.choose_spec))

/-- Two Hausdorff spaces with a common open subset lie as open subsets in a Hausdorff space, where
they intersect in this subset, if its points form a closed subset of the product. -/
theorem exists_pushout [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W] [T2Space A]
    [T2Space B] [SecondCountableTopology A] [SecondCountableTopology B] {i : W → A} {j : W → B}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (h : IsClosed (range fun w => (i w, j w))) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (a : A → X) (b : B → X), T2Space X ∧
      SecondCountableTopology X ∧ IsOpenEmbedding a ∧ IsOpenEmbedding b ∧
        range a ∪ range b = univ ∧ ∀ x y, a x = b y ↔ ∃ w, i w = x ∧ j w = y := by
  let s : Setoid (A ⊕ B) := Setoid.ker (normalForm i j)
  let a : A → Quotient s := fun x => ⟦.inl x⟧
  let b : B → Quotient s := fun x => ⟦.inr x⟧
  have hab : ∀ x y, a x = b y ↔ ∃ w, i w = x ∧ j w = y := fun x y => by
    refine Quotient.eq.trans ⟨fun h => ?_, ?_⟩
    · by_cases hx : ∃ w, i w = x
      · obtain ⟨w, rfl⟩ := hx
        exact ⟨w, rfl, Sum.inr_injective ((normalForm_left hi.injective w).symm.trans h)⟩
      · exact absurd ((dif_neg hx).symm.trans h) Sum.inl_ne_inr
    · rintro ⟨w, rfl, rfl⟩
      exact normalForm_left hi.injective w
  have hb : Function.Injective b := fun y y' h => Sum.inr_injective (Quotient.eq.1 h)
  have ha : Function.Injective a := fun x x' h => by
    by_cases hx : ∃ w, i w = x
    · obtain ⟨w, rfl⟩ := hx
      obtain ⟨w', rfl, hw⟩ := (hab x' (j w)).1 (h.symm.trans ((hab _ _).2 ⟨w, rfl, rfl⟩))
      rw [hj.injective hw]
    · by_cases hx' : ∃ w, i w = x'
      · obtain ⟨w, rfl⟩ := hx'
        exact absurd (((hab x (j w)).1 (h.trans ((hab _ _).2 ⟨w, rfl, rfl⟩))).imp fun _ h => h.1) hx
      · exact Sum.inl_injective ((dif_neg hx).symm.trans ((Quotient.eq.1 h).trans (dif_neg hx')))
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  have hao : IsOpenMap a := fun O hO => hq.isOpen_preimage.1 <| isOpen_sum_iff.2
    ⟨(preimage_image_eq O ha).symm ▸ hO, by
      have e : Sum.inr ⁻¹' (Quotient.mk s ⁻¹' (a '' O)) = j '' (i ⁻¹' O) := by
        ext y
        constructor
        · rintro ⟨x, hx, e⟩
          obtain ⟨w, rfl, rfl⟩ := (hab x y).1 e
          exact ⟨w, hx, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨i w, hw, (hab _ _).2 ⟨w, rfl, rfl⟩⟩
      exact e ▸ hj.isOpenMap _ (hO.preimage hi.continuous)⟩
  have hbo : IsOpenMap b := fun O hO => hq.isOpen_preimage.1 <| isOpen_sum_iff.2 ⟨by
      have e : Sum.inl ⁻¹' (Quotient.mk s ⁻¹' (b '' O)) = i '' (j ⁻¹' O) := by
        ext x
        constructor
        · rintro ⟨y, hy, e⟩
          obtain ⟨w, rfl, rfl⟩ := (hab x y).1 e.symm
          exact ⟨w, hy, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨j w, hw, ((hab _ _).2 ⟨w, rfl, rfl⟩).symm⟩
      exact e ▸ hi.isOpenMap _ (hO.preimage hj.continuous), (preimage_image_eq O hb).symm ▸ hO⟩
  have hac : Continuous a := hq.continuous.comp continuous_inl
  have hbc : Continuous b := hq.continuous.comp continuous_inr
  have hcov : ∀ x, x ∈ range a ∪ range b := fun x => by
    obtain ⟨x | y, rfl⟩ := hq.surjective x
    exacts [.inl ⟨x, rfl⟩, .inr ⟨y, rfl⟩]
  have hsep : ∀ x y, a x ≠ b y → ∃ u v, IsOpen u ∧ IsOpen v ∧ a x ∈ u ∧ b y ∈ v ∧ Disjoint u v :=
    fun x y hxy => by
      obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 h.isOpen_compl x y fun ⟨w, hw⟩ =>
        hxy ((hab x y).2 ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩)
      refine ⟨a '' u, b '' v, hao u hu, hbo v hv, ⟨x, hxu, rfl⟩, ⟨y, hyv, rfl⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', e⟩
      obtain ⟨w, rfl, rfl⟩ := (hab x' y').1 e.symm
      exact huv (mk_mem_prod hx' hy') ⟨w, rfl⟩
  have hT2 : ∀ {C : Type u} [TopologicalSpace C] [T2Space C] {c : C → Quotient s}, IsOpenMap c →
      Function.Injective c → ∀ x y, c x ≠ c y →
        ∃ u v, IsOpen u ∧ IsOpen v ∧ c x ∈ u ∧ c y ∈ v ∧ Disjoint u v := fun hc hc' x y hxy => by
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (ne_of_apply_ne _ hxy)
    exact ⟨_, _, hc u hu, hc v hv, ⟨x, hxu, rfl⟩, ⟨y, hyv, rfl⟩, (disjoint_image_iff hc').2 huv⟩
  refine ⟨Quotient s, inferInstance, a, b, ⟨fun x y hxy => ?_⟩,
    hq.secondCountableTopology (isOpenMap_sum.2 ⟨hao, hbo⟩),
    .of_continuous_injective_isOpenMap hac ha hao, .of_continuous_injective_isOpenMap hbc hb hbo,
    eq_univ_of_forall hcov, hab⟩
  rcases hcov x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hcov y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact hT2 hao ha x y hxy
  · exact hsep x y hxy
  · obtain ⟨u, v, hu, hv, hx, hy, huv⟩ := hsep y x hxy.symm
    exact ⟨v, u, hv, hu, hy, hx, huv.symm⟩
  · exact hT2 hbo hb x y hxy

end FurtherTheory
