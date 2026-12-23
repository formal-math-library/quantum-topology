import Canon.Lemmas.LanglandsStatement.ExtDegeneration
import Canon.Lemmas.LanglandsStatement.Semipurity.Stratification
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The critical degree

Let extensions in one degree out of extensions by zero be, near each point of which a subset of a
locally closed `Z` is the closure, at most lines, and none where the dimension is less than `e`.
Then out of the extension by zero from `Z` they form a space
of dimension at most the number of generic points of `e`-dimensional parts of `Z`: restriction to
an open piece is injective when the extensions out of the rest vanish, and in general has its
kernel covered by them.

## Main results

* `Semipurity.injective_extPrecomp`: restriction to an open piece.
* `Semipurity.exists_finrank_ext_le_card`: the bound by top-dimensional parts.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology DerivedGeometry
  ClassicalLanglands LanglandsStatement

noncomputable section

namespace Semipurity

/-- In an exact sequence of vector spaces the middle one is at most as large as the others
together. -/
theorem _root_.Module.finite_and_finrank_le_of_exact {K V₁ V V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V] [Module K V] [AddCommGroup V₂] [Module K V₂]
    [Module.Finite K V₁] [Module.Finite K V₂] {G : V₁ →ₗ[K] V} {F : V →ₗ[K] V₂}
    (h : Function.Exact G F) :
    Module.Finite K V ∧
      Module.finrank K V ≤ Module.finrank K V₂ + Module.finrank K V₁ := by
  have hker : LinearMap.ker F = LinearMap.range G := LinearMap.exact_iff.1 h
  have : Module.Finite K (LinearMap.ker F) := by rw [hker]; infer_instance
  have : Module.Finite K (V ⧸ LinearMap.ker F) := Module.Finite.equiv F.quotKerEquivRange.symm
  have : Module.Finite K V := Module.Finite.of_submodule_quotient (LinearMap.ker F)
  refine ⟨this, ?_⟩
  rw [← F.finrank_range_add_finrank_ker, hker]
  exact add_le_add (Submodule.finrank_le _) (LinearMap.finrank_range_le G)

section Restriction

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] [Linear k (SheafOfModules.{u} R)]
  {M N : SheafOfModules.{u} R} {Z O : Set T}

/-- Extensions out of an extension by zero restrict to an open piece with kernel covered by those
out of the complement. -/
theorem exists_exact_extPrecomp (hZ : IsLocallyClosed Z) (hO : IsOpen O)
    (hY : IsLocallyClosed (O ∩ Z)) (hR : IsLocallyClosed (Z \ O)) (M N : SheafOfModules.{u} R)
    (b : ℕ) :
    ∃ (f : (extendByZero hY).obj M ⟶ (extendByZero hZ).obj M)
      (g : (extendByZero hZ).obj M ⟶ (extendByZero hR).obj M), IsCanonical f ∧ IsCanonical g ∧
        Function.Exact (extPrecomp (k := k) g N b) (extPrecomp (k := k) f N b) := by
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hY hZ Set.inter_subset_right hO rfl M
  obtain ⟨g, hg⟩ := exists_isCanonical_of_closed hZ hR Set.sdiff_subset hO.isClosed_compl
    (Set.inter_comm _ _) M
  have hd : Disjoint (O ∩ Z) (Z \ O) := Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1
  have hS := shortExact_of_isCanonical hf hg hd
    (by rw [Set.inter_comm]; exact Set.inter_union_sdiff Z O)
  refine ⟨f, g, hf, hg, fun α => ⟨fun hα => Ext.contravariant_sequence_exact₂ hS N α hα, ?_⟩⟩
  rintro ⟨β, rfl⟩
  simp [extPrecomp, comp_eq_zero_of_disjoint hd]

/-- Restriction to an open piece is injective when extensions out of the rest vanish. -/
theorem injective_extPrecomp (hZ : IsLocallyClosed Z) (hO : IsOpen O)
    {hY : IsLocallyClosed (O ∩ Z)} (hR : IsLocallyClosed (Z \ O)) {b : ℕ}
    [Subsingleton (Ext.{u} ((extendByZero hR).obj M) N b)]
    {f : (extendByZero hY).obj M ⟶ (extendByZero hZ).obj M} (hf : IsCanonical f) :
    Function.Injective (extPrecomp (k := k) f N b) := by
  obtain ⟨f', g, hf', -, hex⟩ := exists_exact_extPrecomp (k := k) hZ hO hY hR M N b
  rw [hf.eq hf', injective_iff_map_eq_zero]
  intro α hα
  obtain ⟨β, rfl⟩ := (hex α).1 hα
  rw [Subsingleton.elim β 0, map_zero]

end Restriction

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {R : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] [Linear k (SheafOfModules.{u} R)]

/-- **The critical degree.** If near each point of which a subset of `Z` is the closure the
extensions in degree `b` are at most a line, and none unless its trace has dimension at least
`d`, their dimension is at most the number of points of `Z` whose closure in `Z` has dimension at
least `d`. -/
theorem exists_finrank_ext_le_card [NoetherianSpace X.left]
    {Z : Set X.left} (M N : SheafOfModules.{u} R) {b d : ℕ} (hZ : IsLocallyClosed Z)
    (hstep : ∀ Z' ⊆ Z, ∀ η ∈ Z', ∀ W : Set X.left, IsOpen W → η ∈ W →
      W ∩ Z' = W ∩ closure {η} → ∃ O : Set X.left, IsOpen O ∧ η ∈ O ∧ O ⊆ W ∧
        ∀ hY : IsLocallyClosed (O ∩ Z'),
          Module.Finite k (Ext.{u} ((extendByZero hY).obj M) N b) ∧
          Module.finrank k (Ext.{u} ((extendByZero hY).obj M) N b) ≤ 1 ∧
          ((d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(O ∩ Z') ∨
            Subsingleton (Ext.{u} ((extendByZero hY).obj M) N b))) :
    ∃ s : Finset X.left,
      (∀ η ∈ s, η ∈ Z ∧ (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Z ∩ closure {η})) ∧
      Module.Finite k (Ext.{u} ((extendByZero hZ).obj M) N b) ∧
        Module.finrank k (Ext.{u} ((extendByZero hZ).obj M) N b) ≤ s.card := by
  classical
  refine induction_on_generic_points
    (P := fun Z' => ∀ hZ' : IsLocallyClosed Z', Z' ⊆ Z → ∃ s : Finset X.left,
      (∀ η ∈ s, η ∈ Z' ∧ (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Z ∩ closure {η})) ∧
      Module.Finite k (Ext.{u} ((extendByZero hZ').obj M) N b) ∧
        Module.finrank k (Ext.{u} ((extendByZero hZ').obj M) N b) ≤ s.card)
    ?_ ?_ ?_ hZ hZ subset_rfl
  · intro h₀ _
    have : Subsingleton (Ext.{u} ((extendByZero h₀).obj M) N b) :=
      subsingleton_of_forall_eq 0 fun α => by
        rw [← Ext.mk₀_id_comp α, (isZero_extendByZero_of_empty h₀ rfl M).eq_of_src (𝟙 _) 0,
          Ext.mk₀_zero, Ext.zero_comp]
    exact ⟨∅, by simp, inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  · intro Z' O hZ' hO hopen hclosed _ hsub
    have hY : IsLocallyClosed (O ∩ Z') := hO.isLocallyClosed.inter hZ'
    have hR : IsLocallyClosed (Z' \ O) := hZ'.inter hO.isClosed_compl.isLocallyClosed
    obtain ⟨f, g, -, -, hex⟩ := exists_exact_extPrecomp (k := k) hZ' hO hY hR M N b
    obtain ⟨s₁, hs₁, hfin₁, hle₁⟩ := hopen hY (Set.inter_subset_right.trans hsub)
    obtain ⟨s₂, hs₂, hfin₂, hle₂⟩ := hclosed hR (Set.sdiff_subset.trans hsub)
    have hdisj : Disjoint s₁ s₂ :=
      Finset.disjoint_left.2 fun η h₁ h₂ => (hs₂ η h₂).1.2 (hs₁ η h₁).1.1
    obtain ⟨hfin, hle⟩ := Module.finite_and_finrank_le_of_exact hex
    refine ⟨s₁ ∪ s₂, fun η hη => ?_, hfin, ?_⟩
    · rcases Finset.mem_union.1 hη with h | h
      · exact ⟨(hs₁ η h).1.2, (hs₁ η h).2⟩
      · exact ⟨(hs₂ η h).1.1, (hs₂ η h).2⟩
    · rw [Finset.card_union_of_disjoint hdisj]
      omega
  · intro Z' hsub η hη W hW hηW hWZ
    obtain ⟨O, hO, hηO, hOW, h⟩ := hstep Z' hsub η hη W hW hηW hWZ
    refine ⟨O, hO, hηO, fun hY _ => ?_⟩
    obtain ⟨hfin, hle, hd | hzero⟩ := h hY
    · refine ⟨{η}, fun η' h' => ?_, hfin, by simpa using hle⟩
      rw [Finset.mem_singleton] at h'
      subst h'
      refine ⟨⟨hηO, hη⟩, hd.trans (IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le⟩
      exact fun x hx => ⟨hsub hx.2, (hWZ.subset ⟨hOW hx.1, hx.2⟩).2⟩
    · exact ⟨∅, by simp, hfin, by simp [Module.finrank_zero_of_subsingleton]⟩

end Semipurity
