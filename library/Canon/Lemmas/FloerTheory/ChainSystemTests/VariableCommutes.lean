/-
The variable of the Floer complex at a vertex commutes with the differential.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The variable commutes with the differential at a vertex

Discs have non-negative multiplicity at the basepoint and a diagram has finitely many generators.
So `U ∂ = ∂ U` on the complexes of the hat and `+` flavours at every vertex, and on the other two
wherever each pair of generators has counts in finitely many multiplicities.

## Main results

* `FloerTheory.ChainSystemTests.finite_spinGenerators`: finitely many generators.
* `FloerTheory.ChainSystemTests.chainU_comm`: `U ∂ = ∂ U` where the sums are finite.
* `FloerTheory.ChainSystemTests.chainU_comm_of_bddBelow`: `U ∂ = ∂ U` for hat and `+`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.ChainSystemTests

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ} {c : G → G → ℤ → R}

open Classical in
/-- A coordinate of `U` on a chain. -/
private theorem lowerLevel_coord (v : G × L →₀ R) (x : G) (k : L) :
    lowerLevel R G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) - 1 = k
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he, sub_add_cancel]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) + 1 = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) + 1 ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) + 1, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) + 1 = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L => (p.2 : ℤ)) h').symm
      · simp

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_coord [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- The levels of a flavour have no gaps. -/
private theorem ordConnected_levels (f : Flavour) {a b m : ℤ} (ha : a ∈ f.levels)
    (hb : b ∈ f.levels) (h₁ : a ≤ m) (h₂ : m ≤ b) : m ∈ f.levels := by
  cases f <;> first
    | exact Set.OrdConnected.out ‹_› ha hb ⟨h₁, h₂⟩
    | (simp [Flavour.levels] at ha hb ⊢ <;> omega)
    | grind

open Classical in
/-- `U` commutes with the differential when no count has negative multiplicity. -/
private theorem lowerLevel_comm [Finite G] (f : Flavour)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hfin : ∀ x y, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧ c x y (i - k) ≠ 0}.Finite) :
    lowerLevel R G f.levels * levelDifferential c f.levels =
      levelDifferential c f.levels * lowerLevel R G f.levels := by
  refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
  obtain ⟨x, i⟩ := p
  obtain ⟨y, k⟩ := q
  change lowerLevel R G f.levels (levelDifferential c f.levels (Finsupp.single (x, i) r)) (y, k) =
    levelDifferential c f.levels (lowerLevel R G f.levels (Finsupp.single (x, i) r)) (y, k)
  have hU : lowerLevel R G f.levels (Finsupp.single (x, i) r) =
      if h : (i : ℤ) - 1 ∈ f.levels then Finsupp.single (x, ⟨(i : ℤ) - 1, h⟩) r else 0 := by
    simp only [lowerLevel, Finsupp.linearCombination_single]
    split_ifs <;> simp
  rw [lowerLevel_coord, hU]
  by_cases hk : (k : ℤ) + 1 ∈ f.levels
  · by_cases hi : (i : ℤ) - 1 ∈ f.levels
    · rw [dif_pos hk, dif_pos hi, levelDifferential_coord hfin, levelDifferential_coord hfin]
      have e : (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k := by ring
      change r * c x y ((i : ℤ) - ((k : ℤ) + 1)) = r * c x y ((i : ℤ) - 1 - k)
      rw [e]
    · rw [dif_pos hk, dif_neg hi, map_zero, Finsupp.zero_apply, levelDifferential_coord hfin]
      have e : c x y ((i : ℤ) - ((k : ℤ) + 1)) = 0 := hneg x y _ (by
        by_contra h
        exact hi (ordConnected_levels f k.2 i.2 (by omega) (by omega)))
      change r * c x y ((i : ℤ) - ((k : ℤ) + 1)) = 0
      rw [e, mul_zero]
  · by_cases hi : (i : ℤ) - 1 ∈ f.levels
    · rw [dif_neg hk, dif_pos hi, levelDifferential_coord hfin]
      have e : c x y ((i : ℤ) - 1 - k) = 0 := hneg x y _ (by
        by_contra h
        exact hk (ordConnected_levels f k.2 i.2 (by omega) (by omega)))
      change 0 = r * c x y ((i : ℤ) - 1 - k)
      rw [e, mul_zero]
    · rw [dif_neg hk, dif_neg hi, map_zero, Finsupp.zero_apply]

end Levels

variable {X : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (n : FloerVertex X f s)

/-- A vertex has finitely many generators. -/
theorem finite_spinGenerators : Finite (n.diagram.spinGenerators s) := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses n.diagram.isDiagram
    (a := n.diagram.lower) (b := n.diagram.upper) fun _ _ => ⟨rfl, rfl⟩
  have : Finite n.diagram.Generator := (finite_generators ha hb hab).to_subtype
  exact Subtype.finite

/-- Where the counts of each pair of generators lie in finitely many multiplicities, the variable
commutes with the differential. -/
theorem chainU_comm
    (hfin : ∀ x y : n.diagram.spinGenerators s, {k : ℤ | levelCount SymmetricProductSpace.mk
      (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint n.path
        x.1.1 y.1.1 k ≠ 0}.Finite) :
    n.chainU * n.chainDifferential = n.chainDifferential * n.chainU :=
  have := finite_spinGenerators n
  have hneg : ∀ (x y : n.diagram.spinGenerators s) (k : ℤ), k < 0 →
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 y.1.1 k = 0 := fun _ _ _ hk => if_pos hk
  (lowerLevel_comm f hneg fun x y i _ =>
    ((hfin x y).image fun m => i - m).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩ :)

/-- On levels bounded below, those of the hat and `+` flavours, the variable commutes with the
differential at every vertex. -/
theorem chainU_comm_of_bddBelow (hf : BddBelow f.levels) :
    n.chainU * n.chainDifferential = n.chainDifferential * n.chainU :=
  have := finite_spinGenerators n
  have hneg : ∀ (x y : n.diagram.spinGenerators s) (k : ℤ), k < 0 →
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 y.1.1 k = 0 := fun _ _ _ hk => if_pos hk
  (lowerLevel_comm f hneg fun x y i _ => by
    obtain ⟨m, hm⟩ := hf
    refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
    by_contra h
    exact hk.2 (hneg x y _ (by omega)) :)

end FloerTheory.ChainSystemTests

end
