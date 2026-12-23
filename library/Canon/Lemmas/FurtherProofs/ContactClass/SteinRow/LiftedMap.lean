/-
Values of a map of hat homology modulo two that is the reduction of one over the integers.
-/
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.FloerTheory.TriangleEdges.CornerCycle
import Canon.Lemmas.FloerTheory.TriangleEdges.LevelCommute
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology

/-!
# Maps of hat homology that lift to the integers

When the coefficients of a map of hat complexes modulo two are the reductions of those of a chain
map over the integers, the map of homology carries reductions of classes to reductions.

## Main results

* `FurtherProofs.ContactClass.exists_isModTwoReduction_map`: the values are reductions.
* `FurtherProofs.ContactClass.convolve_restrict`: chain maps on some of the generators.
-/

open HeegaardFloer FloerAnalysis ContactCurves.CobordismReduction
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {c₂ : G → G → ℤ → ZMod 2} {c₂' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ℤ}
  {f₂ : G → G' → ℤ → ZMod 2}

omit [Finite G] in
/-- On the hat complex reduction commutes with maps whose coefficients reduce. -/
theorem mapTwo_levelMap_hat (hf : ∀ x y, (f x y 0 : ZMod 2) = f₂ x y 0)
    (v : G × Flavour.hat.levels →₀ ℤ) :
    mapTwo _ (levelMap f Flavour.hat.levels v) = levelMap f₂ Flavour.hat.levels (mapTwo _ v) := by
  have hs : ∀ {R : Type} [CommRing R] (d : G → G' → ℤ → R),
      FlavourLevels.IsSummable d Flavour.hat.levels := fun _ _ _ _ _ =>
    (Set.finite_singleton (0 : ℤ)).subset fun k hk => hk.1
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have h0 : (i : ℤ) - k = 0 := by
      rw [show (i : ℤ) = 0 from i.2, show (k : ℤ) = 0 from k.2, sub_zero]
    simp [FlavourLevels.levelMap_single_apply (hs f), FlavourLevels.levelMap_single_apply (hs f₂),
      h0, hf]

/-- **The values of a map that lifts are reductions.**  Let a map of hat homology modulo two be
induced by coefficients that are the reductions of those of a chain map over the integers.  Then it
carries the reduction of a class to the reduction of a class. -/
theorem exists_isModTwoReduction_map (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hcomm : FlavourLevels.convolve c f = FlavourLevels.convolve f c')
    (hf : ∀ x y, (f x y 0 : ZMod 2) = f₂ x y 0)
    {m : levelHomology c₂ Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology c₂' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f₂ Flavour.hat.levels) m)
    {a : levelHomology c Flavour.hat.levels} {g : levelHomology c₂ Flavour.hat.levels}
    (h : IsModTwoReduction a g) :
    ∃ b : levelHomology c' Flavour.hat.levels, IsModTwoReduction b (m g) := by
  obtain ⟨hd, hU⟩ := FloerTheory.TriangleEdges.levelMap_commute Flavour.hat hc hneg hc'
    (fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)) hcomm
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology hd hU
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, rfl⟩ := h
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  obtain rfl : w = mapTwo _ v := hvw
  obtain ⟨hfv, -⟩ := hm'.2.2 v hv
  obtain ⟨hfw, e⟩ := hm.2.2 _ hw
  refine ⟨Submodule.Quotient.mk ⟨_, hfv⟩, ⟨_, hfv⟩, ⟨_, hfw⟩, rfl, ?_, e.symm⟩
  simp only [LinearEquiv.symm_apply_apply]
  exact (mapTwo_levelMap_hat hf v).symm

/-- A chain map restricts to a set of generators that the first differential keeps, and is carried
by a bijection of the second generators. -/
theorem convolve_restrict {R A B B' : Type*} [CommRing R] {c : A → A → ℤ → R} {c' : B → B → ℤ → R}
    {f : A → B → ℤ → R} (h : FlavourLevels.convolve c f = FlavourLevels.convolve f c') {G : Set A}
    (hG : ∀ x ∈ G, ∀ y ∉ G, ∀ n, c x y n = 0) (E : B' ≃ B) :
    FlavourLevels.convolve (fun x y : G => c x y)
        (fun (x : G) (y : (Set.univ : Set B')) => f x (E y)) =
      FlavourLevels.convolve (fun (x : G) (y : (Set.univ : Set B')) => f x (E y))
        fun x y : (Set.univ : Set B') => c' (E x) (E y) := by
  funext x y n
  refine (FloerTheory.TriangleEdges.convolve_subtype (a := fun x : G => c x)
    (b := fun q (y : (Set.univ : Set B')) => f q (E y)) x y
    (fun q hq => Or.inl (hG x x.2 q hq)) n).symm.trans ?_
  exact (congrFun (congrFun (congrFun h x.1) (E y)) n).trans
    (finsum_comp_equiv ((Equiv.Set.univ B').trans E)).symm

end FurtherProofs.ContactClass

end
