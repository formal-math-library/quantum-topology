import Canon.Lemmas.LanglandsTheory.Translations.StepOperation
import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Mathlib.RingTheory.LocalRing.Module

/-!
# Roots on chains of successive steps over a local algebra

The runs of successive steps at one label are intervals.  Over a local algebra the relative
determinant of each is free, and generators at the single steps have composites at all runs as
composing is associative: the unit line, squaring to these, is a root of every run.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_rootedPoint_of_steps`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

section Runs

variable {p : ℕ}

/-- A step precedes only later ones. -/
theorem lt_of_transGen_stepsOperation {a b : Fin (p + 1)}
    (h : Relation.TransGen (Precedes (stepsOperation.{u} p)) a b) : a < b := by
  induction h with
  | single h => obtain ⟨_, -, -, h⟩ := h; exact h
  | tail _ h ih => obtain ⟨_, -, -, h⟩ := h; exact ih.trans h

/-- In a split all steps of the first run precede those of the second. -/
theorem lt_of_isSplit {D₁ D₂ D₃ : RootSet (stepsOperation.{u} p)} (h : RootSet.IsSplit D₁ D₂ D₃)
    {a b : Fin (p + 1)} (ha : a ∈ D₁.carrier) (hb : b ∈ D₂.carrier) : a < b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact hab
  · exact absurd hb (Set.disjoint_left.1 h.disjoint (hab ▸ ha))
  · exact absurd (Translations.precedes_stepsOperation hab) (h.not_precedes ha hb)

/-- A split has runs with fewer steps. -/
theorem ncard_of_isSplit {D₁ D₂ D₃ : RootSet (stepsOperation.{u} p)}
    (h : RootSet.IsSplit D₁ D₂ D₃) :
    D₁.carrier.ncard + D₂.carrier.ncard = D₃.carrier.ncard ∧
      0 < D₁.carrier.ncard ∧ 0 < D₂.carrier.ncard :=
  ⟨(Set.ncard_union_eq h.disjoint (Set.toFinite _) (Set.toFinite _)).symm.trans
      (congrArg Set.ncard h.union_eq), (Set.ncard_pos (Set.toFinite _)).2 D₁.nonempty,
    (Set.ncard_pos (Set.toFinite _)).2 D₂.nonempty⟩

/-- A run of more than one step splits off its first step, and in one way. -/
theorem exists_split_first (D : RootSet (stepsOperation.{u} p)) (hD : 1 < D.carrier.ncard) :
    ∃ S T : RootSet (stepsOperation.{u} p), RootSet.IsSplit S T D ∧ S.carrier.ncard = 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image D.carrier id (Set.toFinite _) D.nonempty
  let S : RootSet (stepsOperation.{u} p) :=
    ⟨{a}, Set.singleton_subset_iff.2 (D.subset_heckeInputs ha), Set.singleton_nonempty _,
      fun {x y c} (hx : x = a) (hy : y = a) h₁ h₂ => by
        subst hx hy
        exact absurd ((lt_of_transGen_stepsOperation h₁).trans (lt_of_transGen_stepsOperation h₂))
          (lt_irrefl _)⟩
  let T : RootSet (stepsOperation.{u} p) :=
    ⟨D.carrier \ {a}, Set.sdiff_subset.trans D.subset_heckeInputs,
      (Set.one_lt_ncard_iff_nontrivial.1 hD).exists_ne a,
      fun {x y c} hx hy h₁ h₂ => ⟨D.mem_of_between hx.1 hy.1 h₁ h₂, fun (hc : c = a) =>
        absurd (lt_of_transGen_stepsOperation h₁) (hc ▸ not_lt.2 (hmin x hx.1))⟩⟩
  exact ⟨S, T, ⟨Set.union_sdiff_cancel (Set.singleton_subset_iff.2 ha),
    Set.disjoint_sdiff_right, fun {x y} (hx : x = a) hy h => absurd
      (lt_of_transGen_stepsOperation (.single h)) (hx ▸ not_lt.2 (hmin y hy.1))⟩,
    Set.ncard_singleton a⟩

/-- The splits that split off one step at the start agree. -/
theorem split_first_unique {S T S' T' D : RootSet (stepsOperation.{u} p)}
    (h : RootSet.IsSplit S T D) (hS : S.carrier.ncard = 1) (h' : RootSet.IsSplit S' T' D)
    (hS' : S'.carrier.ncard = 1) : S = S' ∧ T = T' := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hS
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.1 hS'
  have hab : a = b := by
    by_contra hne
    have ha' : a ∈ T'.carrier := (h'.mem_or_mem (h.subset_left (ha ▸ rfl))).resolve_left
      fun e => hne (Set.eq_of_mem_singleton (hb ▸ e))
    have hb' : b ∈ T.carrier := (h.mem_or_mem (h'.subset_left (hb ▸ rfl))).resolve_left
      fun e => hne (Set.eq_of_mem_singleton (ha ▸ e)).symm
    exact lt_asymm (lt_of_isSplit h (ha ▸ rfl) hb') (lt_of_isSplit h' (hb ▸ rfl) ha')
  have e : S = S' := RootSet.ext (by rw [ha, hb, hab])
  subst e
  refine ⟨rfl, RootSet.ext ?_⟩
  rw [← Set.union_sdiff_cancel_left (s := S.carrier) h.disjoint.le_bot, h.union_eq,
    ← h'.union_eq, Set.union_sdiff_cancel_left h'.disjoint.le_bot]

end Runs

/-- Elements of lines indexed by the runs, chosen at single steps, have composites at all runs. -/
theorem exists_compositeFamily {p : ℕ} {R : Type u} [CommRing R]
    {M : RootSet (stepsOperation.{u} p) → Type u} [∀ D, AddCommGroup (M D)] [∀ D, Module R (M D)]
    (c : ∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ → M D₁ ⊗[R] M D₂ ≃ₗ[R] M D₃)
    (hassoc : ∀ {D₁ D₂ D₃ D₁₂ D₂₃ D} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
      (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
      (h' : RootSet.IsSplit D₁ D₂₃ D) x y z,
      c h (c h₁₂ (x ⊗ₜ y) ⊗ₜ z) = c h' (x ⊗ₜ c h₂₃ (y ⊗ₜ z)))
    (e₀ : ∀ D, R ≃ₗ[R] M D) :
    ∃ e : ∀ D, R ≃ₗ[R] M D, ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃),
      c h (e D₁ 1 ⊗ₜ e D₂ 1) = e D₃ 1 := by
  classical
  suffices key : ∀ n, ∃ e : ∀ D, R ≃ₗ[R] M D, ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃),
      D₃.carrier.ncard ≤ n → c h (e D₁ 1 ⊗ₜ e D₂ 1) = e D₃ 1 by
    obtain ⟨e, he⟩ := key (p + 1)
    exact ⟨e, fun h => he h ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans
      (by rw [Set.ncard_univ, Nat.card_fin]))⟩
  intro n
  induction n with
  | zero =>
    exact ⟨e₀, fun {_ _ D₃} h hn => absurd hn
      (not_le.2 ((Set.ncard_pos (Set.toFinite _)).2 D₃.nonempty))⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨e, fun h hn => absurd hn (by have := ncard_of_isSplit h; omega)⟩
    have hnew : ∀ D : RootSet (stepsOperation.{u} p), ∃ f : R ≃ₗ[R] M D,
        (D.carrier.ncard ≠ n + 1 → f = e D) ∧ ∀ {S T} (h : RootSet.IsSplit S T D),
          D.carrier.ncard = n + 1 → S.carrier.ncard = 1 → f 1 = c h (e S 1 ⊗ₜ e T 1) := by
      intro D
      by_cases hD : D.carrier.ncard = n + 1
      · obtain ⟨S, T, h, hS⟩ := exists_split_first D (by omega)
        refine ⟨(TensorProduct.lid R R).symm.trans ((TensorProduct.congr (e S) (e T)).trans (c h)),
          fun h' => absurd hD h', fun {S' T'} h' _ hS' => ?_⟩
        obtain ⟨rfl, rfl⟩ := split_first_unique h hS h' hS'
        rfl
      · exact ⟨e D, fun _ => rfl, fun _ h' => absurd h' hD⟩
    choose e' he₁ he₂ using hnew
    refine ⟨e', fun {D₁ D₂ D₃} h h₃ => ?_⟩
    obtain ⟨hsum, h₁, h₂⟩ := ncard_of_isSplit h
    rw [he₁ D₁ (by omega), he₁ D₂ (by omega)]
    by_cases hD : D₃.carrier.ncard = n + 1
    swap
    · rw [he₁ D₃ hD]
      exact he h (by omega)
    by_cases hone : D₁.carrier.ncard = 1
    · exact (he₂ D₃ h hD hone).symm
    obtain ⟨S, T, hST, hS⟩ := exists_split_first D₁ (by omega)
    have hlt : ∀ {x y : Fin (p + 1)}, x ∈ T.carrier → y ∈ D₂.carrier → x < y := fun hx hy =>
      lt_of_isSplit h (hST.subset_right hx) hy
    let U : RootSet (stepsOperation.{u} p) :=
      { carrier := T.carrier ∪ D₂.carrier
        subset_heckeInputs := Set.union_subset T.subset_heckeInputs D₂.subset_heckeInputs
        nonempty := T.nonempty.inl
        mem_of_between := fun {x y z} hx hy h₁' h₂' => by
          have hx₃ : x ∈ D₃.carrier := hx.elim (fun e => h.subset_left (hST.subset_right e))
            (fun e => h.subset_right e)
          have hy₃ : y ∈ D₃.carrier := hy.elim (fun e => h.subset_left (hST.subset_right e))
            (fun e => h.subset_right e)
          rcases h.mem_or_mem (D₃.mem_of_between hx₃ hy₃ h₁' h₂') with hz | hz
          · refine Or.inl ((hST.mem_or_mem hz).resolve_left fun hzS => ?_)
            have hzx : z < x := hx.elim (fun e => lt_of_isSplit hST hzS e)
              (fun e => lt_of_isSplit h hz e)
            exact lt_asymm hzx (lt_of_transGen_stepsOperation h₁')
          · exact Or.inr hz }
    have hTU : RootSet.IsSplit T D₂ U := ⟨rfl, h.disjoint.mono_left hST.subset_right,
      fun hx hy => h.not_precedes (hST.subset_right hx) hy⟩
    have hSU : RootSet.IsSplit S U D₃ := ⟨by
        rw [← h.union_eq, ← hST.union_eq, Set.union_assoc],
      Set.disjoint_union_right.2 ⟨hST.disjoint, h.disjoint.mono_left hST.subset_left⟩,
      fun {x y} hx hy => hy.elim (hST.not_precedes hx)
        (h.not_precedes (hST.subset_left hx))⟩
    obtain ⟨hST', -, -⟩ := ncard_of_isSplit hST
    obtain ⟨hTU', -, -⟩ := ncard_of_isSplit hTU
    rw [he₂ D₃ hSU hD hS, ← he hST (by omega), ← he hTU (by omega)]
    exact hassoc hST h hTU hSU _ _ _

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **A chain of successive steps over a local algebra has roots**, when relative determinants of
runs are invertible and compose bijectively and associatively. -/
theorem exists_rootedPoint_of_steps
    (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hassoc : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
      {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
      (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
      (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
      P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
        P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
    {p : ℕ} (C : ChainPoint.{u, u + 1} X (hopfGroup k H)) (hC : C.operation = stepsOperation p)
    [IsLocalRing C.algebra] :
    ∃ Y : RootedChainPoint.{u, u + 1} k H X, Y.chain = C := by
  obtain ⟨ρ, R, pts, hd, t, r, hr, ht⟩ := C
  obtain rfl : ρ = stepsOperation p := hC
  let C : ChainPoint.{u, u + 1} X (hopfGroup k H) := ⟨stepsOperation p, R, pts, hd, t, r, hr, ht⟩
  choose m hm hm' using fun {D₁ D₂ D₃ : RootSet C.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) => hmul C h
  let c := fun {D₁ D₂ D₃ : RootSet C.operation} (h : RootSet.IsSplit D₁ D₂ D₃) =>
    LinearEquiv.ofBijective (m h) (hm h)
  obtain ⟨e, he⟩ := exists_compositeFamily (R := C.algebra) (M := fun D => C.RunDet D) c
    (fun h₁₂ h h₂₃ h' x y z => (hm' h' _ _ _).1
      (hassoc C h₁₂ h h₂₃ h' ((hm' h₁₂ x y _).2 rfl) ((hm' h _ z _).2 rfl)
        ((hm' h₂₃ y z _).2 rfl)))
    fun D =>
      have := hinv C D
      (Module.Invertible.free_iff_linearEquiv.1
        (Module.free_of_flat_of_isLocalRing : Module.Free C.algebra (C.RunDet D))).some.symm
  have hsq : ∀ D (x y : C.algebra),
      ((TensorProduct.lid C.algebra C.algebra).trans (e D)) (x ⊗ₜ y) = (x * y) • e D 1 :=
    fun D x y => by rw [← map_smul, smul_eq_mul, mul_one]; rfl
  have hsm : ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃) (x₁ y₁ x₂ y₂ : C.algebra),
      ((TensorProduct.lid C.algebra C.algebra).trans (e D₃)) ((x₁ * x₂) ⊗ₜ (y₁ * y₂)) =
        m h (((TensorProduct.lid C.algebra C.algebra).trans (e D₁)) (x₁ ⊗ₜ y₁) ⊗ₜ
          ((TensorProduct.lid C.algebra C.algebra).trans (e D₂)) (x₂ ⊗ₜ y₂)) := by
    intro D₁ D₂ D₃ h x₁ y₁ x₂ y₂
    rw [hsq, hsq, hsq, ← he h, TensorProduct.smul_tmul_smul, map_smul, mul_mul_mul_comm]
    rfl
  exact ⟨{
    chain := C
    root := fun _ => ModuleCat.of C.algebra C.algebra
    invertible := fun _ => inferInstanceAs (Module.Invertible C.algebra C.algebra)
    square := fun D => ((TensorProduct.lid C.algebra C.algebra).trans (e D)).toLinearMap
    square_bijective := fun D => ((TensorProduct.lid C.algebra C.algebra).trans (e D)).bijective
    mul := fun _ => (TensorProduct.lid C.algebra C.algebra).toLinearMap
    mul_bijective := fun _ => (TensorProduct.lid C.algebra C.algebra).bijective
    square_mul := fun h x₁ y₁ x₂ y₂ => (hm' h _ _ _).2 (hsm h x₁ y₁ x₂ y₂)
    mul_mul := fun _ _ _ _ (x : C.algebra) y z => mul_assoc x y z
    mul_swap := fun {D₁ D₂ D₃} h h' => absurd
      (lt_of_isSplit h D₁.nonempty.some_mem D₂.nonempty.some_mem)
      (lt_asymm (lt_of_isSplit h' D₂.nonempty.some_mem D₁.nonempty.some_mem)) }, rfl⟩

end LanglandsTheory.UnitAssociative

end
