/-
The discs of a path up to translation and their number.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.HeegaardFloer.BigonModuli

/-!
# Discs up to translation

The number of discs of index one of each multiplicity is the number of orbits of a set of maps.  A
bijection of two sets of maps of the disc that commutes with translations gives one of their orbits.

## Main definitions

* `FurtherProofs.NeckTriangles.orbits`: the maps of a set up to translation.
* `FurtherProofs.NeckTriangles.levelDiscs`: the discs of index one and given multiplicity.

## Main results

* `FurtherProofs.NeckTriangles.bijOn_orbits`: bijections.
* `FurtherProofs.NeckTriangles.count_eq_ncard_orbits`: the count.
-/

open Set Metric HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis

section Maps

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- The maps of a set up to translation. -/
def orbits (M : Set C(closedBall (0 : ℂ) 1, X)) : Set (Set C(closedBall (0 : ℂ) 1, X)) :=
  (fun u => {v | IsTranslate u v}) '' M

/-- **A bijection of maps that commutes with translations** gives one of the orbits. -/
theorem bijOn_orbits {M : Set C(closedBall (0 : ℂ) 1, X)} {M' : Set C(closedBall (0 : ℂ) 1, X')}
    {F : C(closedBall (0 : ℂ) 1, X) → C(closedBall (0 : ℂ) 1, X')} (hF : BijOn F M M')
    (hM : ∀ u ∈ M, ∀ (c : ℝ) (hc : |c| < 1), u.comp (diskTranslation c hc) ∈ M ∧
      F (u.comp (diskTranslation c hc)) = (F u).comp (diskTranslation c hc)) :
    BijOn (image F) (orbits M) (orbits M') := by
  have himage : ∀ u ∈ M, F '' {v | IsTranslate u v} = {v | IsTranslate (F u) v} := fun u hu => by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hw.exists_eq_comp_diskTranslation
      exact (hM u hu c hc).2 ▸ isTranslate_comp_diskTranslation _ hc
    · intro hv
      obtain ⟨c, hc, rfl⟩ := hv.exists_eq_comp_diskTranslation
      exact ⟨_, isTranslate_comp_diskTranslation u hc, (hM u hu c hc).2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro - ⟨u, hu, rfl⟩
    exact ⟨F u, hF.mapsTo hu, (himage u hu).symm⟩
  · rintro - ⟨u, hu, rfl⟩ - ⟨u', hu', rfl⟩ he
    obtain ⟨w, hw, hwu⟩ := he.subset ⟨u, IsTranslate.refl u, rfl⟩
    obtain ⟨c, hc, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation hw
    rw [hF.injOn (hM u' hu' c hc).1 hu hwu] at hw
    exact IsTranslate.setOf_eq hw
  · rintro - ⟨u', hu', rfl⟩
    obtain ⟨u, hu, rfl⟩ := hF.surjOn hu'
    exact ⟨_, ⟨u, hu, rfl⟩, himage u hu⟩

end Maps

variable {N : ℕ} {D : MultiDiagram N} {i j : Fin N}

/-- The discs of a path of index one with multiplicity `n` at the point `a`. -/
def levelDiscs (P : D.PathOn) (a : D.Surface) (x y : D.Generator i j) (n : ℤ) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  {u | ∃ φ : D.DiscClass x y, (IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
    IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) a φ n) ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        x.1 y.1 φ}

variable {P : D.PathOn} {a : D.Surface} {x y : D.Generator i j} {n : ℤ}

/-- The discs of one multiplicity, as pairs of a class and an orbit, are these orbits. -/
theorem nonempty_levelDisc_equiv :
    Nonempty (DiscLevels.LevelDisc (D.curve i) (D.curve j) a P x y n ≃
      orbits (levelDiscs P a x y n)) := by
  obtain ⟨e⟩ := Stab.nonempty_sigma_equiv (J := P) fun φ : D.DiscClass x y =>
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) a φ n
  refine ⟨(Equiv.trans ?_ e).trans (Equiv.setCongr ?_)⟩
  · exact {
      toFun := fun t => ⟨⟨t.1.1.1, t.1.1.2, t.2⟩, t.1.2⟩
      invFun := fun t => ⟨⟨⟨t.1.1, t.1.2.1⟩, t.2⟩, t.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · ext O
    constructor
    · rintro ⟨φ, hφ, u, hu, rfl⟩
      exact ⟨u, ⟨φ, hφ, hu⟩, rfl⟩
    · rintro ⟨u, ⟨φ, hφ, hu⟩, rfl⟩
      exact ⟨φ, hφ, u, hu, rfl⟩

/-- **The count of discs** of index one and one multiplicity is the number of their orbits. -/
theorem count_eq_ncard_orbits (hij : i ≠ j) (ha : ∀ i k, a ∉ range (D.curve i k)) (hn : 0 ≤ n)
    (hfin : (orbits (levelDiscs P a x y n)).Finite) :
    DiscLevels.count (D.curve i) (D.curve j) a P x y n =
      ((orbits (levelDiscs P a x y n)).ncard : ZMod 2) := by
  obtain ⟨e⟩ := nonempty_levelDisc_equiv (P := P) (a := a) (x := x) (y := y) (n := n)
  have := hfin.to_subtype
  rw [DiscLevels.levelCount_eq_natCard (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.transverse i j hij) (fun h => ?_) hn (Finite.of_equiv _ e.symm), Nat.card_congr e]
  · rfl
  · rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [ha i k hk, ha j k hk]

end FurtherProofs.NeckTriangles

end
