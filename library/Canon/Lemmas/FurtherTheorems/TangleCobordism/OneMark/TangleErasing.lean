import Canon.Lemmas.FurtherTheorems.TangleCobordism.MorseMap
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Morphism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Crossings
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleArc

/-!
# The maps that erase a mark of a tangle diagram

There is one map of the complexes of two marked tangle diagrams that erases a given mark.  It is a
morphism of complexes of factorizations.

## Main results

* `FurtherTheorems.TangleCobordism.ErasedArc.isErasing_erase`: there is a map that erases the mark.
* `FurtherTheorems.TangleCobordism.ErasedArc.eq_erase`: there is only one.
* `FurtherTheorems.TangleCobordism.ErasedArc.isInsideMap_erase`: it is a morphism.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {N M : MarkedCode ε}

/-- An exchange of basis elements of a factor changes a basis element there, up to a sign. -/
theorem exists_replaceGen_single (r : N.Position) (γ : N.Index n) (y : FactorGen n (N.kind r)) :
    ∃ s : ℤ, (y = γ r → s = 1) ∧ N.replaceGen n r (γ r) y (Finsupp.single γ 1) =
      s • Finsupp.single (Function.update γ r y) 1 := by
  refine ⟨_, fun h => ?_, (Finsupp.linearCombination_single _ _ _).trans
    ((one_smul _ _).trans (if_pos rfl))⟩
  rw [h, CharTwo.add_self_eq_zero, sub_self, zero_mul, zero_mul]
  rfl

/-- Two maps of chains are equal when they agree on one basis element and this is kept by
polynomials and by exchanges of basis elements that start from that element. -/
theorem chain_hom_ext_of_replaceGen {A : Type} [AddCommGroup A] [Module ℚ A]
    {f g : N.Chain n →ₗ[ℚ] A} (β : N.Index n)
    (h₀ : f (Finsupp.single β 1) = g (Finsupp.single β 1))
    (h₁ : ∀ (q : MvPolynomial N.Mark ℚ) v, f v = g v → f (q • v) = g (q • v))
    (h₂ : ∀ r y, y ≠ β r → ∀ v, f v = g v →
      f (N.replaceGen n r (β r) y v) = g (N.replaceGen n r (β r) y v)) : f = g := by
  classical
  have key : ∀ (T : Finset N.Position) (γ : N.Index n), (∀ r ∉ T, γ r = β r) →
      f (Finsupp.single γ 1) = g (Finsupp.single γ 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro γ hγ
      rwa [funext fun r => hγ r (Finset.notMem_empty r)]
    | insert r T hr ih =>
      intro γ hγ
      by_cases h : γ r = β r
      · exact ih γ fun s hs => by
          rcases eq_or_ne s r with rfl | hsr
          · exact h
          · exact hγ s fun h' => (Finset.mem_insert.1 h').elim hsr hs
      · have e : N.replaceGen n r (β r) (γ r) (N.replaceGen n r (γ r) (β r) (Finsupp.single γ 1)) =
            Finsupp.single γ 1 := by
          obtain ⟨s, hs, e⟩ := exists_replaceGen_single r γ (γ r)
          rw [replaceGen_replaceGen, e, hs rfl, one_smul, Function.update_eq_self]
        obtain ⟨s, -, e'⟩ := exists_replaceGen_single r γ (β r)
        rw [← e]
        refine h₂ r _ h _ ?_
        rw [e', map_zsmul, map_zsmul, ih _ fun s hs => ?_]
        rcases eq_or_ne s r with rfl | hsr
        · exact Function.update_self ..
        · rw [Function.update_of_ne hsr]
          exact hγ s fun h' => (Finset.mem_insert.1 h').elim hsr hs
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single γ q =>
    rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single]
    exact h₁ q _ (key Finset.univ γ fun r hr => absurd (Finset.mem_univ r) hr)

namespace ErasedArc

variable (E : ErasedArc N M)

include E in
/-- The numbers of crossings of the two diagrams are equal. -/
theorem numCrossings_eq : (N.code.numCrossings : ZMod 2) = M.code.numCrossings := by
  rw [← sum_isLeft_kind, ← sum_isLeft_kind, ← E.factor.symm.sum_comp, Fintype.sum_sum_type]
  simp [E.factor_symm_inl, E.kind_symm]

/-- The basis elements `1` after the change. -/
theorem isBase_index {γ : M.Index n} (h : M.IsBase n γ) : N.IsBase n (E.index γ) := by
  have key : ∀ {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (x : FactorGen n k'),
      IsBaseGen n k' x → IsBaseGen n k ((Equiv.cast (congrArg (FactorGen n) e)).symm x) := by
    rintro k _ rfl x hx
    exact hx
  rw [isBase_iff, ← E.factor.symm.forall_congr_right, Sum.forall]
  refine ⟨fun _ => ?_, fun r => ?_⟩
  · rw [E.factor_symm_inl]
    exact E.index_arc γ
  · rw [index_factor]
    exact key (E.kind_factor_symm (.inr r)) _ (isBase_iff.1 h r)

/-- The erasing map of a basis element with `1` on the arc. -/
theorem erase_single_index (γ₀ : M.Index n) :
    E.erase γ₀ (Finsupp.single (E.index γ₀) 1) = Finsupp.single γ₀ 1 := by
  classical
  refine Finsupp.ext fun γ => ?_
  rw [erase_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : γ₀ = γ
  · subst h
    rw [if_pos rfl, if_pos rfl, sign_self, map_one, one_smul]
  · rw [if_neg h, if_neg fun e => h (E.index_injective e), map_zero, smul_zero]

/-- The erasing map is the identity of the factors that are kept. -/
theorem isIdentityAt_erase (γ₀ : M.Index n) (r : M.Position) :
    IsIdentityAt n 0 0 (E.erase γ₀) (E.factor.symm (.inr r)) r := by
  intro e x y v
  have key : ∀ {k k' : Bool ⊕ (Unit ⊕ Unit)} (e e' : k = k') (x : FactorGen n k'),
      (e ▸ (Equiv.cast (congrArg (FactorGen n) e')).symm x : FactorGen n k') = x := by
    rintro k _ rfl _ x
    rfl
  obtain ⟨x, rfl⟩ := (E.genEquiv n (.inr r)).symm.surjective x
  obtain ⟨y, rfl⟩ := (E.genEquiv n (.inr r)).symm.surjective y
  rw [erase_replaceGen, zero_mul, zero_mul]
  refine Eq.trans ?_ (one_smul ℤ _).symm
  exact congrArg₂ (fun x y => M.replaceGen n r x y (E.erase γ₀ v))
    (key e (E.kind_factor_symm (.inr r)) x).symm (key e (E.kind_factor_symm (.inr r)) y).symm

/-- **Uniqueness**: a map that erases the mark is the map above. -/
theorem eq_erase {R : N.Mark → M.Mark → Prop} (hR : ∀ x, R x (E.mark x))
    (hN : ∀ r : N.Position, N.ends r ≠ []) {γ₀ : M.Index n}
    (hγ₀ : M.IsBase n γ₀) {f : N.Chain n →ₗ[ℚ] M.Chain n} (hX : IsLinearOver R n f)
    (hi : ∀ r s, r ≠ .inr (.inl E.arc) → AreOutside R r s → IsIdentityAt n 0 0 f r s)
    (hu : ∀ v, f (N.arcUp n E.arc v) = 0)
    (hb : ∀ γ γ', N.IsBase n γ → M.IsBase n γ' → f (Finsupp.single γ 1) = Finsupp.single γ' 1) :
    f = E.erase γ₀ := by
  refine chain_hom_ext_of_replaceGen (E.index γ₀) ?_ (fun q v h => ?_) fun r y hy v h => ?_
  · rw [hb _ _ (E.isBase_index hγ₀) hγ₀, erase_single_index]
  · rw [erase_smul, ← h]
    have e := map_rename_smul (f := f) (x := id) (y := E.mark) (fun x v => hX _ _ (hR x) v) q v
    rwa [MvPolynomial.rename_id_apply] at e
  · by_cases hr : r = .inr (.inl E.arc)
    · subst hr
      rw [E.index_arc] at hy ⊢
      obtain rfl := (by decide : ∀ y : Fin 2, y ≠ 0 → y = 1) y hy
      exact (hu v).trans (E.erase_arcUp γ₀ v).symm
    · obtain ⟨q, rfl⟩ := E.factor.symm.surjective r
      rcases q with _ | s
      · exact absurd E.factor_symm_inl hr
      · have hs : AreOutside R (E.factor.symm (.inr s)) s := by
          rw [AreOutside, E.ends_eq, List.forall₂_map_right_iff]
          exact ⟨hN _, List.forall₂_same.2 fun x _ => hR x⟩
        rw [hi _ _ hr hs (E.kind_symm s), E.isIdentityAt_erase γ₀ s (E.kind_symm s), h]

/-- Erasing a mark is a morphism, linear over all marks but the end `y` of the arc. -/
theorem isInsideMap_erase (h : ∀ r s : M.Position, M.ends r = M.ends s → r = s) (γ₀ : M.Index n)
    {y : N.Mark} (hy : y = (N.arcs.get E.arc).1 ∨ y = (N.arcs.get E.arc).2) :
    IsInsideMap (fun z x => z ≠ y ∧ E.mark z = x) n 0 0 (E.erase γ₀) := by
  rw [IsInsideMap, zero_add, E.numCrossings_eq, CharTwo.add_self_eq_zero]
  refine ⟨⟨?_, fun r s hs => ?_⟩, E.isHomogeneous_erase γ₀, fun v => ?_, 0,
    ⟨fun _ _ _ v => by simp, fun _ _ _ _ _ _ v => by simp⟩,
    fun _ _ _ _ _ => hasTridegree_zero _ _ _, fun v => ?_⟩
  · rintro z _ ⟨-, rfl⟩ v
    rw [erase_smul, MvPolynomial.rename_X]
  · obtain ⟨h₁, h₂⟩ := (List.forall₂_and_left _ _).1 hs.2
    rw [← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq] at h₂
    obtain ⟨_ | t, rfl⟩ := E.factor.symm.surjective r
    · rw [E.factor_symm_inl] at h₁
      rcases hy with rfl | rfl
      exacts [absurd rfl (h₁ _ (.head _)), absurd rfl (h₁ _ (.tail _ (.head _)))]
    · obtain rfl := h _ _ ((E.ends_eq t).trans h₂)
      exact E.isIdentityAt_erase γ₀ t
  · rw [E.erase_factorDifferential]
    exact (one_smul ℤ _).symm
  · rw [E.erase_edgeDifferential, sub_self]
    simp

/-- Erasing a mark is a morphism of complexes of factorizations. -/
theorem isMorphism_erase (γ₀ : M.Index n) : IsMorphism 0 0 (E.erase γ₀) where
  linear p v := by
    rw [erase_smul, MvPolynomial.rename_X, E.mark_boundaryMark]
  homogeneous := E.isHomogeneous_erase γ₀
  factor v := by
    rw [E.erase_factorDifferential]
    exact (one_smul ℤ _).symm
  edge := ⟨0, fun p v => by simp, fun _ _ _ _ _ => hasTridegree_zero _ _ _, fun v => by
    rw [E.erase_edgeDifferential, sub_self]
    simp⟩

/-- **Existence**: the map above erases the mark. -/
theorem isErasing_erase {R : N.Mark → M.Mark → Prop} (hR : ∀ x y, R x y ↔ E.mark x = y)
    (hN : ∀ r : N.Position, N.ends r ≠ []) (hM : ∀ r : M.Position, M.ends r ≠ [])
    (h : ∀ r s : M.Position, M.ends r = M.ends s → r = s) {γ₀ : M.Index n}
    (hγ₀ : M.IsBase n γ₀) : IsErasing R n (E.erase γ₀) := by
  refine ⟨fun x y hxy v => ?_, E.arc, E.ends_ne, ⟨_, (hR _ _).2 rfl, (hR _ _).2 E.mark_ends.symm⟩,
    fun r s hr hs => ?_, E.erase_arcUp γ₀, fun γ γ' hγ hγ' => ?_⟩
  · rw [erase_smul, MvPolynomial.rename_X, (hR x y).1 hxy]
  · obtain ⟨q, rfl⟩ := E.factor.symm.surjective r
    rcases q with _ | r
    · exact absurd E.factor_symm_inl hr
    · obtain rfl : r = s := h _ _ (by
        rw [E.ends_eq, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
        exact hs.2.imp fun x y => (hR x y).1)
      exact E.isIdentityAt_erase γ₀ r
  · obtain rfl := (existsUnique_isBaseGen fun r => kind_ne_of_ends_ne_nil M (hM r)).unique
      (isBase_iff.1 hγ') (isBase_iff.1 hγ₀)
    obtain rfl := (existsUnique_isBaseGen fun r => kind_ne_of_ends_ne_nil N (hN r)).unique
      (isBase_iff.1 hγ) (isBase_iff.1 (E.isBase_index hγ'))
    exact E.erase_single_index γ'

end ErasedArc

end FurtherTheorems.TangleCobordism
