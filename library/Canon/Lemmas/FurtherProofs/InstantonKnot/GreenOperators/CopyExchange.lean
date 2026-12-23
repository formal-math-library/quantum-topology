/-
Complex structures which exchange two copies of strips beside other values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
import Canon.Lemmas.Analysis.EndomorphismShortcuts

/-!
# The exchange of two copies

Two copies of functions on a strip stand beside other values, for which the time runs backwards.
Complex structures which exchange parts of the two strips, and parts of the other values, give a
complex structure on both copies. It depends continuously on a parameter if its parts do so.

## Main definition

* `FurtherProofs.InstantonKnot.copiesExchange`: the exchange of two copies.

## Main results

* `FurtherProofs.InstantonKnot.isCopiesStructure_copiesExchange`: **the complex structure.**
* `FurtherProofs.InstantonKnot.exists_areCopiesStructures_copiesExchange`: families.
-/

open ContinuousLinearMap (adjoint)
open WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

section Pairs

variable {X H₃ H₄ H₅ H₆ : Type*} [TopologicalSpace X] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄] [NormedAddCommGroup H₅]
  [InnerProductSpace ℝ H₅] [NormedAddCommGroup H₆] [InnerProductSpace ℝ H₆]

/-- Operators on pairs depend continuously on their entries. -/
private theorem continuous_blockTerm {a : X → H₃ →L[ℝ] H₅} {b : X → H₄ →L[ℝ] H₅}
    {c : X → H₃ →L[ℝ] H₆} {d : X → H₄ →L[ℝ] H₆} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => blockTerm (a x) (b x) (c x) (d x) := by
  let i : WithLp 2 (H₃ × H₄) →L[ℝ] H₃ × H₄ := prodContinuousLinearEquiv 2 ℝ H₃ H₄
  let j : H₅ × H₆ →L[ℝ] WithLp 2 (H₅ × H₆) := (prodContinuousLinearEquiv 2 ℝ H₅ H₆).symm
  have h1 (x) : blockTerm (a x) (b x) (c x) (d x) =
      j ∘L .inl ℝ H₅ H₆ ∘L (a x ∘L .fst ℝ H₃ H₄ + b x ∘L .snd ℝ H₃ H₄) ∘L i +
        j ∘L .inr ℝ H₅ H₆ ∘L (c x ∘L .fst ℝ H₃ H₄ + d x ∘L .snd ℝ H₃ H₄) ∘L i := by
    refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact (add_zero _).symm
    · exact (zero_add _).symm
  simp only [h1]
  fun_prop

variable {S₁ S₂ S₃ S₄ : X → Type*} [∀ x, NormedAddCommGroup (S₁ x)]
  [∀ x, InnerProductSpace ℝ (S₁ x)] [∀ x, NormedAddCommGroup (S₂ x)]
  [∀ x, InnerProductSpace ℝ (S₂ x)] [∀ x, NormedAddCommGroup (S₃ x)]
  [∀ x, InnerProductSpace ℝ (S₃ x)] [∀ x, NormedAddCommGroup (S₄ x)]
  [∀ x, InnerProductSpace ℝ (S₄ x)] {A : ∀ x, S₁ x ≃L[ℝ] H₃} {B : ∀ x, S₂ x ≃L[ℝ] H₄}
  {A' : ∀ x, S₃ x ≃L[ℝ] H₅} {B' : ∀ x, S₄ x ≃L[ℝ] H₆}

/-- **Operators on pairs** in isomorphic spaces depend continuously on their entries. -/
theorem continuous_arrowCongr_blockTerm {a : ∀ x, S₁ x →L[ℝ] S₃ x} {b : ∀ x, S₂ x →L[ℝ] S₃ x}
    {c : ∀ x, S₁ x →L[ℝ] S₄ x} {d : ∀ x, S₂ x →L[ℝ] S₄ x}
    (ha : Continuous fun x => (A x).arrowCongr (A' x) (a x))
    (hb : Continuous fun x => (B x).arrowCongr (A' x) (b x))
    (hc : Continuous fun x => (A x).arrowCongr (B' x) (c x))
    (hd : Continuous fun x => (B x).arrowCongr (B' x) (d x)) :
    Continuous fun x => (pairEquiv (A x) (B x)).arrowCongr (pairEquiv (A' x) (B' x))
      (blockTerm (a x) (b x) (c x) (d x)) :=
  (continuous_blockTerm ha hb hc hd).congr fun x =>
    (arrowCongr_blockTerm (A x) (B x) (A' x) (B' x) (a x) (b x) (c x) (d x)).symm

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂]

private theorem continuous_summand (w : H₁ →L[ℝ] H₂) {e : ∀ x, S₁ x →L[ℝ] S₃ x}
    (h : Continuous fun x => (A x).arrowCongr (A' x) (e x)) :
    Continuous fun x => (pairEquiv (.refl ℝ H₁) (A x)).arrowCongr (pairEquiv (.refl ℝ H₂) (A' x))
      (blockTerm w 0 0 (e x)) :=
  continuous_arrowCongr_blockTerm (S₁ := fun _ => H₁) (S₃ := fun _ => H₂) continuous_const
    (continuous_const.congr fun _ => (map_zero _).symm)
    (continuous_const.congr fun _ => (map_zero _).symm) h

end Pairs

section Copies

variable {H S H' S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] {w w₀ : H →L[ℝ] H} {w' w₀' : H' →L[ℝ] H'} {a a₀ : H →L[ℝ] H'}
  {a₀' : H' →L[ℝ] H} {k k₀ : S →L[ℝ] S} {k' k₀' : S' →L[ℝ] S'} {e e₀ : S →L[ℝ] S'}
  {e₀' : S' →L[ℝ] S} {R : PathOperator H} {R' : PathOperator H'} {G : PathOperator S}
  {G' : PathOperator S'}

/-- Two copies of strips beside other values are exchanged: the functions on the strips by `w`, `w'`
and `a`, and the other values by `k`, `k'` and `e`. -/
def copiesExchange (w : H →L[ℝ] H) (w' : H' →L[ℝ] H') (a : H →L[ℝ] H') (k : S →L[ℝ] S)
    (k' : S' →L[ℝ] S') (e : S →L[ℝ] S') : Copies H S H' S' →L[ℝ] Copies H S H' S' :=
  exchange (blockTerm w 0 0 k) (blockTerm w' 0 0 k') (blockTerm a 0 0 e)

omit [CompleteSpace H] [CompleteSpace S] in
private theorem termSum_eq_blockTerm (β : H →L[ℝ] H) (β' : S →L[ℝ] S) :
    termSum β β' = blockTerm β 0 0 β' :=
  ContinuousLinearMap.ext fun _ => ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)

omit [CompleteSpace H] [CompleteSpace S] in
private theorem hasCommutator_zero : HasCommutator R G 0 0 := fun f => by
  have h1 (f : SquarePaths H) : (0 : H →L[ℝ] S).compLpL 2 MeasureTheory.volume f = 0 := by
    simpa using add_compLpL_apply (0 : H →L[ℝ] S) 0 f
  simp [h1]

private theorem adjoint_diagonal (a : H →L[ℝ] H') (e : S →L[ℝ] S') :
    adjoint (blockTerm a 0 0 e) = blockTerm (adjoint a) 0 0 (adjoint e) := by
  rw [adjoint_blockTerm, map_zero, map_zero]

/-- **The exchange of two copies** is a complex structure. -/
theorem isCopiesStructure_copiesExchange (hw : IsExchange w w' a) (hk : IsExchange k k' e)
    (hw₀ : HasCommutator R R w w₀) (hw₀' : HasCommutator R' R' w' w₀')
    (ha₀ : HasCommutator R R' a a₀) (ha₀' : HasCommutator R' R (adjoint a) a₀')
    (hk₀ : HasCommutator G G k k₀) (hk₀' : HasCommutator G' G' k' k₀')
    (he₀ : HasCommutator G G' e e₀) (he₀' : HasCommutator G' G (adjoint e) e₀') :
    IsCopiesStructure R G R' G' (copiesExchange w w' a k k' e)
      (blockTerm (blockTerm w₀ 0 0 k₀) (-blockTerm a₀' 0 0 e₀') (blockTerm a₀ 0 0 e₀)
        (blockTerm w₀' 0 0 k₀')) := by
  have h1 := hw.sum hk
  refine ⟨h1.comp_self, h1.adjoint_exchange, ?_, HasCommutator.exchange
    (hw₀.blockTerm hasCommutator_zero hasCommutator_zero hk₀)
    (hw₀'.blockTerm hasCommutator_zero hasCommutator_zero hk₀')
    (ha₀.blockTerm hasCommutator_zero hasCommutator_zero he₀)
    (adjoint_diagonal a e ▸ ha₀'.blockTerm hasCommutator_zero hasCommutator_zero he₀')⟩
  change copiesExchange w w' a k k' e ∘L _ = _ ∘L copiesExchange w w' a k k' e
  simp only [copiesExchange, exchange, adjoint_diagonal, termSum_eq_blockTerm, blockTerm_comp,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    add_zero, zero_add, neg_zero]

end Copies

section Families

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] {W : Type*}
  [TopologicalSpace W] {S S' : W → Type*} [∀ v, NormedAddCommGroup (S v)]
  [∀ v, InnerProductSpace ℝ (S v)] [∀ v, CompleteSpace (S v)] [∀ v, NormedAddCommGroup (S' v)]
  [∀ v, InnerProductSpace ℝ (S' v)] [∀ v, CompleteSpace (S' v)] {A : ∀ v, S v ≃L[ℝ] K}
  {A' : ∀ v, S' v ≃L[ℝ] K'} {R : PathOperator H} {R' : PathOperator H'}
  {G : ∀ v, PathOperator (S v)} {G' : ∀ v, PathOperator (S' v)} {w w₀ : H →L[ℝ] H}
  {w' w₀' : H' →L[ℝ] H'} {a a₀ : H →L[ℝ] H'} {a₀' : H' →L[ℝ] H} {k : ∀ v, S v →L[ℝ] S v}
  {k' : ∀ v, S' v →L[ℝ] S' v} {e : ∀ v, S v →L[ℝ] S' v} {e' : ∀ v, S' v →L[ℝ] S v}

/-- **The exchange of two copies** over a family of operators, for which the time runs backwards. If
its commutators with these operators depend continuously on the parameter, then so does its
commutator with the operators on the copies. -/
theorem exists_areCopiesStructures_copiesExchange (hw : IsExchange w w' a)
    (hw₀ : HasCommutator R R w w₀) (hw₀' : HasCommutator R' R' w' w₀')
    (ha₀ : HasCommutator R R' a a₀) (ha₀' : HasCommutator R' R (adjoint a) a₀')
    (hk : ∀ v, IsExchange (k v) (k' v) (e v)) (he : ∀ v, adjoint (e v) = e' v)
    (ck : Continuous fun v => (A v).arrowCongr (A v) (k v))
    (ck' : Continuous fun v => (A' v).arrowCongr (A' v) (k' v))
    (ce : Continuous fun v => (A v).arrowCongr (A' v) (e v))
    (ce' : Continuous fun v => (A' v).arrowCongr (A v) (e' v))
    (hk₀ : ∃ x : ∀ v, S v →L[ℝ] S v, (∀ v, HasCommutator (G v) (G v) (k v) (x v)) ∧
      Continuous fun v => (A v).arrowCongr (A v) (x v))
    (hk₀' : ∃ x : ∀ v, S' v →L[ℝ] S' v, (∀ v, HasCommutator (G' v) (G' v) (k' v) (x v)) ∧
      Continuous fun v => (A' v).arrowCongr (A' v) (x v))
    (he₀ : ∃ x : ∀ v, S v →L[ℝ] S' v, (∀ v, HasCommutator (G v) (G' v) (e v) (x v)) ∧
      Continuous fun v => (A v).arrowCongr (A' v) (x v))
    (he₀' : ∃ x : ∀ v, S' v →L[ℝ] S v, (∀ v, HasCommutator (G' v) (G v) (e' v) (x v)) ∧
      Continuous fun v => (A' v).arrowCongr (A v) (x v)) :
    ∃ C, AreCopiesStructures A A' R (fun v => -G v) R' (fun v => -G' v)
      (fun v => copiesExchange w w' a (k v) (k' v) (e v)) C := by
  by_contra hG
  obtain ⟨k₀, hk₀, ck₀⟩ := hk₀
  obtain ⟨k₀', hk₀', ck₀'⟩ := hk₀'
  obtain ⟨e₀, he₀, ce₀⟩ := he₀
  obtain ⟨e₀', he₀', ce₀'⟩ := he₀'
  obtain rfl : (fun v => adjoint (e v)) = e' := funext he
  refine hG ?_
  refine ⟨_, fun v => isCopiesStructure_copiesExchange hw (hk v) hw₀ hw₀' ha₀ ha₀' (hk₀ v).neg_left
    (hk₀' v).neg_left (he₀ v).neg_left (he₀' v).neg_left, ?_, ?_⟩
  · exact continuous_arrowCongr_blockTerm (continuous_summand w ck)
      ((continuous_summand (adjoint a) ce').neg.congr fun v => by
        rw [adjoint_diagonal, map_neg]
        rfl) (continuous_summand a ce) (continuous_summand w' ck')
  · exact continuous_arrowCongr_blockTerm
      (continuous_summand w₀ (ck₀.neg.congr fun v => (map_neg _ _).symm))
      ((continuous_summand a₀' (ce₀'.neg.congr fun v => (map_neg _ _).symm)).neg.congr fun v =>
        (map_neg _ _).symm)
      (continuous_summand a₀ (ce₀.neg.congr fun v => (map_neg _ _).symm))
      (continuous_summand w₀' (ck₀'.neg.congr fun v => (map_neg _ _).symm))

end Families

end FurtherProofs.InstantonKnot
