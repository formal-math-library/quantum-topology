/-
Signs of operators on two copies of strips beside other values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ClosedWays
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairedSpaces

/-!
# Signs for two copies

Two copies of functions on a strip stand beside other values, for which the time has another unit or
runs backwards.  A complex structure respects the strips, but not the copies.  If the other values
belong to the points of a simply connected space, then there are signs of the operators over the
line which agree with the complex signs and do not jump.

## Main definitions

* `FurtherProofs.InstantonKnot.IsCopiesStructure R G R' G' J C`: complex structures on two copies.
* `FurtherProofs.InstantonKnot.AreCopiesStructures A A' R G R' G' J C`: they depend continuously
  on a parameter.
* `FurtherProofs.InstantonKnot.AreCopiesSigns A A' hσ R G R' G' J C f`: signs for all parameters.

## Main result

* `FurtherProofs.InstantonKnot.AreCopiesStructures.exists_areCopiesSigns`: **signs for two
  copies**.
-/

open MeasureTheory
open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Single

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : PathOperator H)

private theorem operatorEquiv_refl : operatorEquiv (.refl ℝ H) R = R := by
  have h1 (f : SquarePaths H) : pathEquiv (.refl ℝ H) f = f := Lp.ext (coeFn_pathEquiv _ f)
  refine ContinuousLinearMap.ext fun f => ?_
  have h2 := operatorEquiv_apply_pathEquiv (.refl ℝ H) (R := R) f
  rwa [h1, h1] at h2

private theorem isInvertible_greenOperator_zero : (greenOperator R (.const ℝ 0)).IsInvertible := by
  have h1 : greenOperator R (.const ℝ 0) = .id ℝ (SquarePaths H) := by
    change _ + FloerAnalysis.fibreMul volume 2 0 ∘L R = _
    rw [map_zero, ContinuousLinearMap.zero_comp, add_zero]
  exact ⟨.refl ℝ _, h1.symm⟩

end Single

section Copies

variable {H S H' S' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K']

variable (H S H' S') in
/-- Two copies of functions on strips beside other values. -/
abbrev Copies : Type _ := WithLp 2 (WithLp 2 (H × S) × WithLp 2 (H' × S'))

variable (H H') in
/-- The values which do not belong to the strips are carried to other spaces. -/
abbrev copiesEquiv (A : S ≃L[ℝ] K) (A' : S' ≃L[ℝ] K') : Copies H S H' S' ≃L[ℝ] Copies H K H' K' :=
  pairEquiv (pairEquiv (.refl ℝ H) A) (pairEquiv (.refl ℝ H') A')

/-- The Green operators on two copies. -/
abbrev copiesGreen (R : PathOperator H) (G : PathOperator S) (R' : PathOperator H')
    (G' : PathOperator S') : PathOperator (Copies H S H' S') :=
  greenSum (greenSum R G) (greenSum R' G')

variable [CompleteSpace H] [CompleteSpace S] [CompleteSpace H'] [CompleteSpace S']

/-- A complex structure `J` on two copies of strips beside other values.  It respects the strips,
and it commutes with the equations up to the term `C`. -/
structure IsCopiesStructure (R : PathOperator H) (G : PathOperator S) (R' : PathOperator H')
    (G' : PathOperator S') (J C : Copies H S H' S' →L[ℝ] Copies H S H' S') : Prop where
  comp_self : J ∘L J = -.id ℝ _
  adjoint_eq : adjoint J = -J
  commute : Commute J (termSum (termSum (.id ℝ H) 0) (termSum (.id ℝ H') 0))
  hasCommutator : HasCommutator (copiesGreen R G R' G') (copiesGreen R G R' G') J C

variable {a b : ℝ} {R : PathOperator H} {G : PathOperator S} {R' : PathOperator H'}
  {G' : PathOperator S'}

theorem IsCopiesStructure.isComplexFor {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'}
    (h : IsCopiesStructure R G R' G' J C) (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R)
    (hG : IsStatic b G) (hR' : IsStatic a R') (hG' : IsStatic b G') :
    IsComplexFor (copiesGreen R G R' G') J C :=
  h.hasCommutator.isComplexFor
    (injective_greenSum (injective_greenSum (hR.injective ha) (hG.injective hb))
      (injective_greenSum (hR'.injective ha) (hG'.injective hb)))
    (denseRange_greenSum (denseRange_greenSum (hR.denseRange ha) (hG.denseRange hb))
      (denseRange_greenSum (hR'.denseRange ha) (hG'.denseRange hb))) h.comp_self

end Copies

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] {W : Type*}
  [TopologicalSpace W] {S S' : W → Type*} [∀ w, NormedAddCommGroup (S w)]
  [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)] [∀ w, NormedAddCommGroup (S' w)]
  [∀ w, InnerProductSpace ℝ (S' w)] [∀ w, CompleteSpace (S' w)]

/-- Complex structures on two copies which depend continuously on a parameter.  The values which do
not belong to the strips are in spaces which are isomorphic to one space. -/
structure AreCopiesStructures (A : ∀ w, S w ≃L[ℝ] K) (A' : ∀ w, S' w ≃L[ℝ] K')
    (R : PathOperator H) (G : ∀ w, PathOperator (S w)) (R' : PathOperator H')
    (G' : ∀ w, PathOperator (S' w))
    (J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)) : Prop where
  isCopiesStructure (w : W) : IsCopiesStructure R (G w) R' (G' w) (J w) (C w)
  continuous_structure : Continuous fun w => (copiesEquiv H H' (A w) (A' w)).arrowCongr
    (copiesEquiv H H' (A w) (A' w)) (J w)
  continuous_term : Continuous fun w => (copiesEquiv H H' (A w) (A' w)).arrowCongr
    (copiesEquiv H H' (A w) (A' w)) (C w)

/-- Signs of the operators on two copies for all parameters, which agree with the complex signs and
do not jump. -/
abbrev AreCopiesSigns (A : ∀ w, S w ≃L[ℝ] K) (A' : ∀ w, S' w ≃L[ℝ] K') {σ : ℝ} (hσ : σ * σ = 1)
    (R : PathOperator H) (G : ∀ w, PathOperator (S w)) (R' : PathOperator H')
    (G' : ∀ w, PathOperator (S' w))
    (J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w))
    (f : ∀ w, (unitInterval → Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)) →
      BorderFunction (SquarePaths (Copies H (S w) H' (S' w)))
        (SquarePaths (Copies H (S w) H' (S' w)))) : Prop :=
  AreLinearSignsOver (fun w => copiesEquiv H H' (A w) (A' w)) hσ
    (fun w => copiesGreen R (G w) R' (G' w)) J C (fun _ => 0) f

/-- **Signs for two copies** over a simply connected space. -/
theorem AreCopiesStructures.exists_areCopiesSigns [CompleteSpace K] [CompleteSpace K']
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {A : ∀ w, S w ≃L[ℝ] K}
    {A' : ∀ w, S' w ≃L[ℝ] K'} {R : PathOperator H} {G : ∀ w, PathOperator (S w)}
    {R' : PathOperator H'} {G' : ∀ w, PathOperator (S' w)}
    {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}
    (hJ : AreCopiesStructures A A' R G R' G' J C) {σ : ℝ} (hσ : σ * σ = 1) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hR : IsStatic a R) (hG : ∀ w, IsStatic b (G w)) (hR' : IsStatic a R')
    (hG' : ∀ w, IsStatic b (G' w)) (hGc : Continuous fun w => operatorEquiv (A w) (G w))
    (hGc' : Continuous fun w => operatorEquiv (A' w) (G' w)) :
    ∃ f, AreCopiesSigns A A' hσ R G R' G' J C f := by
  have h1 := continuous_greenSum (continuous_greenSum (continuous_const (y := R)) hGc)
    (continuous_greenSum (continuous_const (y := R')) hGc')
  have h2 (w) := hJ.isCopiesStructure w
  refine exists_areLinearSigns (fun w => copiesEquiv H H' (A w) (A' w)) (h1.congr fun w => ?_)
    (fun w => (hR.isGreen.sum (hG w).isGreen).sum (hR'.isGreen.sum (hG' w).isGreen))
    hJ.continuous_structure hJ.continuous_term (continuous_const.congr fun w => (map_zero _).symm)
    (fun w => (h2 w).isComplexFor ha hb hR (hG w) hR' (hG' w))
    (fun w => isInvertible_greenOperator_zero _)
    fun w => exists_isInvertible_linear_sum ha hb hR (hG w) hR' (hG' w) (h2 w).comp_self
      (h2 w).adjoint_eq (h2 w).commute (h2 w).hasCommutator
  rw [operatorEquiv_greenSum, operatorEquiv_greenSum, operatorEquiv_greenSum, operatorEquiv_refl,
    operatorEquiv_refl]

end FurtherProofs.InstantonKnot
