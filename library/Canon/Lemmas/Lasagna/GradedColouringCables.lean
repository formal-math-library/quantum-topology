/-
Permutations and pairs of parallels in the lasagna algebra of colourings in every bidegree.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringCap
import Canon.Lemmas.FloerLinks.CabledHomology.PermBraids
import Canon.Lemmas.Lasagna.GradedColourings
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree
import Canon.Lemmas.Lasagna.WeightedColouring.Dots
import Canon.Lemmas.StatementNotions.PairInsertion.Colours
import Canon.Lemmas.StatementNotions.StrandPermutation.TwoColourMaps

/-!
# Cables in the lasagna algebra of colourings in every bidegree

A class of a cable is a function of the colours of its parallels.  With two colours each permutation
of the parallels acts by one map, which moves colours.  A dotted annulus gives its two new parallels
one colour, with weights of sum `1`.

## Main results

* `Lasagna.gradedColourings_permutation`: the maps of the permutations.
* `Lasagna.gradedColourings_pairInsertion`: the maps of the dotted annuli.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology StatementNotions FloerLinks FloerLinks.ColouringTheory

noncomputable section

namespace Lasagna

open ShiftedTheory

variable {R : Type} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A diagram with one input ball acts by the sum over colourings. -/
theorem colourSum_unit {C : Type} [Finite C] {K K' : SphereLink}
    (E : Diagram (fun _ : Unit => K) K') (d : ℤ × ℤ) (v : LocallyConstant K.carrier C → R) :
    colourSum E (fun _ => d) (fun _ => v) = stateSum E fun _ => v :=
  (colourSum_apply E _ _).trans (if_pos fun _ _ _ _ => Subsingleton.elim _ _)

variable (R T) in
/-- The map of a permutation of the parallels on functions of their colours. -/
def moveColours (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))) :
    Module.End R (LocallyConstant (cable T k).carrier ℤˣ → R) where
  toFun v e := ((TwoColours.backSign (colours T e) *
    TwoColours.backSign (TwoColours.move σ (colours T e)) : ℤˣ) : ℤ) •
      v ((colours T).symm (TwoColours.move σ (colours T e)))
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' r _ := funext fun _ => (smul_comm r _ _).symm

/-- It is that of the theory of colourings in bidegree `0`. -/
theorem values_act (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)))
    (v : (colouringTheory ℤˣ R).space (cable T k) 0) :
    values ℤˣ R (cable T k) 0 (TwoColours.act R T σ 0 v) =
      moveColours R T σ (values ℤˣ R (cable T k) 0 v) :=
  funext fun _ => map_zsmul (ConstantTheory.coefficient R 0) _ _

/-- Functions of colours as classes of bidegree `0`. -/
theorem exists_values_eq (v : LocallyConstant (cable T k).carrier ℤˣ → R) :
    ∃ x : (colouringTheory ℤˣ R).space (cable T k) 0, values ℤˣ R (cable T k) 0 x = v :=
  ⟨fun e => ConstantTheory.scalar R 0 (v e),
    funext fun e => ConstantTheory.coefficient_scalar R (v e)⟩

/-- The identity keeps colours. -/
theorem moveColours_one :
    moveColours R T (1 : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))) = 1 :=
      LinearMap.ext fun v => by
  obtain ⟨x, rfl⟩ := exists_values_eq v
  rw [← values_act, TwoColours.act_one]
  rfl

/-- The maps by which a cobordism acts. -/
theorem eq_stateSum_of_actsBy {C : Type} [Finite C] {K : SphereLink}
    {E : Diagram (fun _ : Unit => K) K} {f : ∀ d, Module.End R ((gradedColourings C R N).space K d)}
    (hf : ActsBy (gradedColourings C R N) E f) (d : ℤ × ℤ) (v : LocallyConstant K.carrier C → R) :
    f d v = stateSum E fun _ => v :=
  (eq_of_of_copies_eq (hf d v)).1.symm.trans (colourSum_unit E d v)

/-- The action is one. -/
theorem moveColours_mul (σ τ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))) :
    moveColours R T (σ * τ) = moveColours R T σ * moveColours R T τ := LinearMap.ext fun v => by
  obtain ⟨x, rfl⟩ := exists_values_eq v
  rw [← values_act, TwoColours.act_mul, Module.End.mul_apply, ← values_act, ← values_act]
  rfl

/-- The sum over the colourings of a braid cobordism. -/
theorem stateSum_isBraid {b : CableBraid k} {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : E.IsBraid T b) (v : LocallyConstant (cable T k).carrier ℤˣ → R) :
    (stateSum E fun _ => v) =
      moveColours R T (fun i => Equiv.sumCongr (b.perm i).1 (b.perm i).2) v := by
  obtain ⟨x, rfl⟩ := exists_values_eq v
  exact ((values_evaluation E (fun _ => 0) fun _ => x).symm.trans (values_eq_of_of_eq
    (of_evaluate_braid hE 0 x))).trans ((congrArg (values ℤˣ R (cable T _) 0)
      (TwoColours.act_keep T b.perm 0 x).symm).trans (values_act _ x))

/-- **A permutation of the parallels acts by moving colours.** -/
theorem gradedColourings_permutation {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))}
    {f : ∀ d, Module.End R ((gradedColourings ℤˣ R N).space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory (gradedColourings ℤˣ R N) T σ f) (d : ℤ × ℤ) :
    f d = moveColours R T σ := by
  induction hf using IsStrandPermutation.InTheory.induction with
  | braid b E f hE hf =>
    exact LinearMap.ext fun v => (eq_stateSum_of_actsBy hf d v).trans (stateSum_isBraid hE v)
  | exchange i E f hE hf =>
    refine LinearMap.ext fun v => (congrArg (v - ·) (eq_stateSum_of_actsBy hf d v)).trans ?_
    obtain ⟨x, rfl⟩ := exists_values_eq v
    have h := (values_evaluation E (fun _ => 0) fun _ => x).symm.trans (values_eq_of_of_eq
      (TwoColours.of_evaluate_capCup (TwoColours.isExchange_mulSingle _ i) hE 0 x))
    exact (congrArg (values ℤˣ R (cable T _) 0 x - ·) (h.trans (map_sub _ _ _))).trans
      ((sub_sub_cancel _ _).trans (values_act _ x))
  | mul _ _ h₁ h₂ =>
    rw [moveColours_mul, ← h₁, ← h₂]
    rfl

/-- Permutations that keep the directions act. -/
theorem exists_permutation_gradedColourings (N : ℕ) (T : Knot.Tube L) (τ : CablePerm k) :
    ∃ f, IsStrandPermutation.InTheory (gradedColourings ℤˣ R N) T
      (fun i => Equiv.sumCongr (τ i).1 (τ i).2) f := by
  obtain ⟨b, E, hE, rfl⟩ := CabledHomology.exists_isBraid_perm T τ
  refine ⟨fun _ => moveColours R T fun i => Equiv.sumCongr (b.perm i).1 (b.perm i).2,
    .braid hE fun d v => ?_⟩
  have hd : (E.surface.degree N fun _ : Unit => d) = d := by
    simp [Surface.degree, hE.eulerCharacteristic_eq, Prod.mk_zero_zero]
  rw [hd]
  exact congrArg (DirectSum.of (fun _ : ℤ × ℤ => LocallyConstant (cable T k).carrier ℤˣ → R) d)
    ((colourSum_unit E d v).trans (stateSum_isBraid hE v))

/-- The dots are the functions with the sum `1` over the constant colourings. -/
theorem isDot_gradedColourings_iff {C : Type} [Fintype C]
    {x : (gradedColourings C R N).space roundUnknot (0, (N : ℤ) - 1)} :
    (gradedColourings C R N).IsDot x ↔
      ∑ y, (x : LocallyConstant roundUnknot.carrier C → R) (LocallyConstant.const _ y) = 1 := by
  have hE : ∀ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink, E.IsCap → ∀ c,
      colourSum E (fun _ => (0, (N : ℤ) - 1)) (fun _ => x) c =
        ∑ y, (x : LocallyConstant roundUnknot.carrier C → R) (LocallyConstant.const _ y) :=
    fun E hE c => by
      have := hE.connectedSpace
      exact (congrFun (colourSum_unit E _ _) c).trans (stateSum_of_connectedSpace E _ c)
  have hZ : ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      Z.surface.carrier = ∅ → ∀ c, colourSum (C := C) (R := R) Z (fun e => e.elim)
        (fun e => e.elim) c = 1 := fun Z hZ c => by
    have : IsEmpty Z.surface.carrier := Set.isEmpty_coe_sort.2 hZ
    exact (congrFun ((colourSum_apply Z _ _).trans (if_pos fun e => e.elim)) c).trans
      (stateSum_of_isEmpty Z _ c)
  constructor
  · intro h
    obtain ⟨E, hcap, -⟩ := CapDiagram.exists_cap
    obtain ⟨_⟩ := nonempty_unique_colouring (C := C) emptySphereLink.carrier
    have h' := (eq_of_of_copies_eq (h E hcap Diagram.noBalls Diagram.noBalls_carrier)).1
    exact (hE E hcap default).symm.trans ((congrFun h' default).trans (hZ _ rfl default))
  · intro h E hcap Z hempty
    have := Set.isEmpty_coe_sort.2 hempty
    have hd : (E.surface.degree N fun _ : Unit => ((0 : ℤ), (N : ℤ) - 1)) =
        Z.surface.degree N fun e : Empty => (e.elim : ℤ × ℤ) := by
      simp [Surface.degree, hcap.eulerCharacteristic_eq_one, eulerCharacteristic_of_isEmpty]
    rw [hd]
    exact congrArg (DirectSum.of (fun _ : ℤ × ℤ => LocallyConstant _ C → R) _)
      (funext fun c => (hE E hcap c).trans (h.trans (hZ Z hempty c).symm))

/-- **A dotted annulus gives the two new parallels one colour**, with a weight for each colour, and
the weights have the sum `1`. -/
theorem gradedColourings_pairInsertion {C : Type} [Fintype C] [DecidableEq C] {i : Fin m}
    {ψ : ∀ d, (gradedColourings C R N).space (cable T k) d →ₗ[R]
      (gradedColourings C R N).space (cable T (addPair k i)) (d + (0, 2 * ((N : ℤ) - 1)))}
    (hψ : IsPairInsertion.InTheory (gradedColourings C R N) T i ψ) :
    ∃ x : C → R, ∑ y, x y = 1 ∧ ∀ d v e, ψ d v e =
      if colours T e (Strand.born k i true) = colours T e (Strand.born k i false) then
        x (colours T e (Strand.born k i true)) *
          v ((colours T).symm fun a => colours T e (Strand.old i a)) else 0 := by
  obtain ⟨E, x, hx, h⟩ := hψ
  refine ⟨fun y => x (LocallyConstant.const _ y), isDot_gradedColourings_iff.1 hx.1,
    fun d v e => ?_⟩
  have hone : AtMostOneOdd fun b : Option Unit => b.elim ((0 : ℤ), (N : ℤ) - 1) fun _ => d := by
    rintro (_ | _) (_ | _) ha hb
    exacts [rfl, absurd ha (by simp), absurd hb (by simp), rfl]
  have h' := (eq_of_of_copies_eq (h d v)).1
  refine (congrFun h' e).symm.trans ?_
  refine (congrFun ((colourSum_apply E _ _).trans (if_pos hone)) e).trans ?_
  exact stateSum_dottedAnnulus hx.2 _ e

variable (R T k) in
/-- The sum of the values of a function of the colours of the parallels. -/
def colourTotal (C : Type) [Fintype C] : (LocallyConstant (cable T k).carrier C → R) →ₗ[R] R :=
  ∑ χ : Strand k → C, LinearMap.proj ((colours T).symm χ)

theorem colourTotal_apply {C : Type} [Fintype C] (v : LocallyConstant (cable T k).carrier C → R) :
    colourTotal R T k C v = ∑ χ : Strand k → C, v ((colours T).symm χ) := by
  simp [colourTotal, LinearMap.sum_apply]

/-- Permutations that keep the directions keep the sum. -/
theorem colourTotal_moveColours (τ : CablePerm k) (v : LocallyConstant (cable T k).carrier ℤˣ → R) :
    colourTotal R T k ℤˣ (moveColours R T (fun i => Equiv.sumCongr (τ i).1 (τ i).2) v) =
      colourTotal R T k ℤˣ v := by
  rw [colourTotal_apply, colourTotal_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr τ.onStrands.symm (Equiv.refl ℤˣ)) _ _ fun χ => ?_
  show ((TwoColours.backSign (colours T ((colours T).symm χ)) *
    TwoColours.backSign (TwoColours.move _ (colours T ((colours T).symm χ))) : ℤˣ) : ℤ) •
      v ((colours T).symm (TwoColours.move _ (colours T ((colours T).symm χ)))) = _
  rw [Equiv.apply_symm_apply, TwoColours.move_keep, TwoColours.backSign_keep, Int.units_mul_self,
    Units.val_one, one_smul]
  rfl

/-- Permutations that keep the directions keep the sum. -/
theorem colourTotal_permutation {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))}
    (hσ : σ ∈ Subgroup.pi Set.univ fun i =>
      (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range)
    {f : ∀ d, Module.End R ((gradedColourings ℤˣ R N).space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory (gradedColourings ℤˣ R N) T σ f) (d : ℤ × ℤ)
    (v : (gradedColourings ℤˣ R N).space (cable T k) d) :
    colourTotal R T k ℤˣ (f d v) = colourTotal R T k ℤˣ v := by
  choose τ hτ using fun i => hσ i (Set.mem_univ i)
  obtain rfl : σ = fun i => Equiv.sumCongr (τ i).1 (τ i).2 := funext fun i => (hτ i).symm
  rw [gradedColourings_permutation hf]
  exact colourTotal_moveColours τ v

/-- Permutations that keep the directions fix constant functions. -/
theorem permutation_const {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))}
    (hσ : σ ∈ Subgroup.pi Set.univ fun i =>
      (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range)
    {f : ∀ d, Module.End R ((gradedColourings ℤˣ R N).space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory (gradedColourings ℤˣ R N) T σ f) (d : ℤ × ℤ) (a : R) :
    f d (fun _ => a) = fun _ => a := by
  choose τ hτ using fun i => hσ i (Set.mem_univ i)
  obtain rfl : σ = fun i => Equiv.sumCongr (τ i).1 (τ i).2 := funext fun i => (hτ i).symm
  rw [gradedColourings_permutation hf]
  refine funext fun e => ?_
  show ((TwoColours.backSign (colours T e) *
    TwoColours.backSign (TwoColours.move _ (colours T e)) : ℤˣ) : ℤ) • a = a
  rw [TwoColours.move_keep, TwoColours.backSign_keep, Int.units_mul_self, Units.val_one, one_smul]

/-- If a multiple of a class is the sum of the images of another class under these permutations, the
sums of the values agree, and so do the bidegrees if the sums are not zero. -/
theorem nsmul_colourTotal_eq {n : ℕ} {d d' : ℤ × ℤ}
    {x : (gradedColourings ℤˣ R N).space (cable T k) d}
    {y : (gradedColourings ℤˣ R N).space (cable T k) d'}
    {f : (Subgroup.pi Set.univ fun i =>
        (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range : Subgroup _) →
      ∀ d, Module.End R ((gradedColourings ℤˣ R N).space (cable T k) d)}
    (hf : ∀ σ, IsStrandPermutation.InTheory (gradedColourings ℤˣ R N) T σ.1 (f σ))
    (h : n • DirectSum.of (fun d => (gradedColourings ℤˣ R N).space (cable T k) d) d' y =
      ∑ᶠ σ, DirectSum.of (fun d => (gradedColourings ℤˣ R N).space (cable T k) d) d (f σ d x)) :
    n • colourTotal R T k ℤˣ y = Nat.card (Subgroup.pi Set.univ fun i =>
        (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range : Subgroup _) •
      colourTotal R T k ℤˣ x ∧ (n • colourTotal R T k ℤˣ y ≠ 0 → d' = d) := by
  have := Fintype.ofFinite (Subgroup.pi Set.univ fun i =>
    (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range : Subgroup _)
  rw [finsum_eq_sum_of_fintype, ← map_nsmul, ← map_sum] at h
  obtain ⟨h, hd⟩ := eq_of_of_copies_eq (M := LocallyConstant (cable T k).carrier ℤˣ → R) h
  have hy : n • colourTotal R T k ℤˣ y = colourTotal R T k ℤˣ (∑ σ, f σ d x) :=
    (map_nsmul (colourTotal R T k ℤˣ) n y).symm.trans (congrArg _ h)
  refine ⟨hy.trans ((map_sum (colourTotal R T k ℤˣ) _ _).trans ?_), fun h₀ => hd fun hx => h₀ ?_⟩
  · rw [Finset.sum_congr rfl fun σ _ => colourTotal_permutation σ.2 (hf σ) d x, Finset.sum_const,
      Finset.card_univ, Nat.card_eq_fintype_card]
  · exact hy.trans ((congrArg _ hx).trans (map_zero _))

/-- Dotted annuli keep the sum. -/
theorem colourTotal_pairInsertion {C : Type} [Fintype C] [DecidableEq C] {i : Fin m}
    {ψ : ∀ d, (gradedColourings C R N).space (cable T k) d →ₗ[R]
      (gradedColourings C R N).space (cable T (addPair k i)) (d + (0, 2 * ((N : ℤ) - 1)))}
    (hψ : IsPairInsertion.InTheory (gradedColourings C R N) T i ψ) (d : ℤ × ℤ)
    (v : (gradedColourings C R N).space (cable T k) d) :
    colourTotal R T (addPair k i) C (ψ d v) = colourTotal R T k C v := by
  obtain ⟨x, hx, h⟩ := gradedColourings_pairInsertion hψ
  refine (colourTotal_apply _).trans (Eq.trans ?_ ((congrArg₂ (· * ·) hx
    (colourTotal_apply v).symm).trans (one_mul _)))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Fintype.sum_of_injective (fun p : C × (Strand k → C) => extendColours i p.1 p.2)
    (fun p q h => ?_) _ _ (fun χ hχ => ?_) fun p => ?_).symm
  · refine Prod.ext ?_ (funext fun a => ?_)
    · simpa using congrFun h (Strand.born k i true)
    · simpa using congrFun h (Strand.old i a)
  · rw [h, Equiv.apply_symm_apply, if_neg fun h => hχ ⟨(_, _), extendColours_eq h⟩]
  · rw [h, Equiv.apply_symm_apply]
    simp only [extendColours_born, extendColours_old, if_pos]

end Lasagna

end
