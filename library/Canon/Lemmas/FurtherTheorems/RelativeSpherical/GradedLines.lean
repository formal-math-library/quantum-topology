/-
Lines indexed by the integers, with degrees in another group, and the conditions of relative
spherical categories.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.BasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.RelativeModular.SmallSet
import Canon.RelativeModular.Spherical.TrivalentAmbidextrous

/-!
# Degrees of the lines indexed by the integers

The lines `FurtherTheory.IntegerLines.Line` are given degrees by a function `p` of the integers. The
lines of the degrees outside a set have basic data, and the objects of these degrees are direct sums
of them. For the pivotal character `n ↦ (-1) ^ n` the multiples of the signs are
trivalent-ambidextrous.

## Main results

* `FurtherTheorems.RelativeSpherical.exists_basicData_line`,
  `FurtherTheorems.RelativeSpherical.exists_family_line`: the lines of these degrees as a family.
* `FurtherTheorems.RelativeSpherical.isTrivalentAmbidextrous_sign`: the signs on a class of lines.
-/

namespace FurtherTheorems.RelativeSpherical

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FurtherTheory
open FurtherTheory.IntegerLines
open scoped Pointwise

/-- The set `{0}` of integers is small and symmetric. -/
theorem isSmallSymmetric_singleton_zero : RelativeModular.IsSmallSymmetric ({0} : Set ℤ) := by
  refine ⟨by simp, fun s h => Set.infinite_univ (α := ℤ) ?_⟩
  rw [← h]
  exact s.finite_toSet.biUnion fun g _ => (Set.finite_singleton 0).vadd_set

/-- The lines of the degrees outside a set `X` have basic data when their duals are among them, and
every object of such a degree is the direct sum of itself. -/
theorem exists_basicData_line {G : Type*} (p : ℤ → G) {X : Set G} (a : ℚˣ)
    (hp : ∀ g, g ∉ X → {n | p n = g}.Finite) (hneg : ∀ n, p n ∉ X → p (-n) ∉ X)
    {A : ObjectProperty Line} (hA : ∀ n, p n ∉ X → A (line n)) :
    letI := pivotal a
    ∃ (I : Type) (V : I → Line), (∀ i, A (V i)) ∧ Nonempty (BasicData ℚ V) ∧
      ∀ g, g ∉ X → {i | p (V i).deg = g}.Finite ∧ ∀ W : Line, p W.deg = g →
        ∃ (n : ℕ) (s : Fin n → {i | p (V i).deg = g}) (b : Bicone fun q => V (s q)),
          b.pt = W ∧ Nonempty b.IsBilimit := by
  let _ := pivotal a
  refine ⟨{n // p n ∉ X}, fun i => line i.1, fun i => hA _ i.2,
    (nonempty_basicData_iff (fun _ => Pointed.isSimple _)
      (fun i j hij f => Pointed.eq_zero_of_deg_ne f fun h => hij (Subtype.ext h))
      fun i => ⟨⟨-i.1, hneg _ i.2⟩, ⟨Pointed.isoOfUnit 1 (neg_neg i.1).symm⟩⟩).2 fun i ⟨e⟩ => ?_,
    fun g hg => ⟨(hp g hg).preimage Subtype.val_injective.injOn, fun W hW => ?_⟩⟩
  · have h0 : i.1 = -i.1 := Pointed.deg_eq_of_iso e
    refine ⟨Pointed.isoOfUnit 1 h0, (familyIso_iff _ _).2 (Pointed.hom_ext ?_)⟩
    simp [show i.1 = 0 by omega]
  · obtain ⟨b, hb, hl⟩ := Pointed.exists_bicone_self W
    exact ⟨1, fun _ => ⟨⟨W.deg, hW ▸ hg⟩, hW⟩, b, hb, hl⟩

/-- Without the basic data: these lines have no non-zero morphisms between different ones. -/
theorem exists_family_line {G : Type*} (p : ℤ → G) {X : Set G} (a : ℚˣ)
    (hp : ∀ g, g ∉ X → {n | p n = g}.Finite) (hneg : ∀ n, p n ∉ X → p (-n) ∉ X)
    {A : ObjectProperty Line} (hA : ∀ n, p n ∉ X → A (line n)) :
    ∃ (I : Type) (V : I → Line), (∀ i, A (V i)) ∧ (∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) ∧
      ∀ g, g ∉ X → {i | p (V i).deg = g}.Finite ∧ ∀ W : Line, p W.deg = g →
        ∃ (n : ℕ) (s : Fin n → {i | p (V i).deg = g}) (b : Bicone fun q => V (s q)),
          b.pt = W ∧ Nonempty b.IsBilimit :=
  let _ := pivotal a
  let ⟨I, V, hV, ⟨D⟩, hI⟩ := exists_basicData_line p a hp hneg hA
  ⟨I, V, hV, D.hom_eq_zero, hI⟩

/-- For the pivotal character `n ↦ (-1) ^ n` a class of lines that is closed under duals forms a
trivalent-ambidextrous pair with the multiples of the signs. -/
theorem isTrivalentAmbidextrous_sign {A : ObjectProperty Line} {d : Line → ℚ} (c : ℚ)
    (hA : ∀ V, A V → A (Vᘁ : Line)) (hd : ∀ V, A V → d V = c * (-1) ^ V.deg) :
    letI := pivotal (-1)
    IsTrivalentAmbidextrous ℚ A d := by
  let _ := pivotal (-1)
  refine ⟨fun V _ => Pointed.isSimple V, hA,
    fun V hV => by rw [hd V hV, hd _ (hA V hV)]; simp [inv_neg_one_zpow],
    fun V W hV hW e => by rw [hd V hV, hd W hW, Pointed.deg_eq_of_iso e],
    fun V W S hV hW hS f g a b c' ha hb hc => ?_⟩
  rw [hd V hV, hd W hW, hd S hS, ← scalar_eq_of_eq_smul ha, ← scalar_eq_of_eq_smul hb,
    ← scalar_eq_of_eq_smul hc, scalar_partialTracePlus, scalar_partialTraceMinus,
    Pointed.scalar_comp, Pointed.scalar_comp]
  by_cases h : V.deg + W.deg = S.deg
  · rw [← h, zpow_add₀ (by norm_num)]
    constructor
    · simp
      ring
    · simp [inv_neg_one_zpow]
      ring
  · simp [Pointed.scalar_eq_zero f h]

end FurtherTheorems.RelativeSpherical
