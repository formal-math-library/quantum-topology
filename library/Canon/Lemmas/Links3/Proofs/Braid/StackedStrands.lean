import Canon.Braid.PlaneBraid
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStrands

/-!
# Stacked strands and stacked braids

Some proofs give the strands of a braid by their two coordinates as functions of the level
(`Canon.IsStrands`) and run through two systems of strands one after the other
(`Canon.stackStrand`). The official braids `Braid.PlaneBraid` are subsets of `ℂ × [0, 1]`, and
`Braid.PlaneBraid.stack` puts one on top of the other. Every system of strands sweeps out a braid,
and the stacked strands sweep out the stacked braid.

## Main results

* `Published3.Links.StackedStrands.isStrandFamily`
* `Published3.Links.StackedStrands.ofStrands_stackStrand`
-/

noncomputable section

open Set unitInterval

namespace Published3.Links.StackedStrands

variable {m : ℕ} {π π' : Equiv.Perm (Fin m)} {x y x' y' : Fin m → ℝ → ℝ}

/-- The moving points of the plane with the coordinates `x i` and `y i`. -/
def planeStrand (x y : Fin m → ℝ → ℝ) (i : Fin m) (t : I) : ℂ := ⟨x i t, y i t⟩

/-- Strands in the sense of `Canon.IsStrands` are the strands of a geometric braid. -/
theorem isStrandFamily (h : Canon.IsStrands π x y) : Braid.IsStrandFamily (planeStrand x y) := by
  obtain ⟨η, hη, he⟩ := h.ends
  have h0 : ∀ i, planeStrand x y i 0 = ((i : ℕ) : ℂ) + 1 := fun i => by
    obtain ⟨e, e'⟩ := (he i 0).1 hη
    exact Complex.ext (by simpa [planeStrand] using e) (by simpa [planeStrand] using e')
  have h1 : ∀ i, planeStrand x y i 1 = ((π i : ℕ) : ℂ) + 1 := fun i => by
    obtain ⟨e, e'⟩ := (he i 1).2 (by linarith)
    exact Complex.ext (by simpa [planeStrand] using e) (by simpa [planeStrand] using e')
  refine ⟨fun i => ?_, fun t i j hij => ?_, ?_, ?_⟩
  · have e : planeStrand x y i = fun t : I => ((x i t : ℝ) : ℂ) + (y i t : ℝ) * Complex.I :=
      funext fun t => Complex.ext (by simp [planeStrand]) (by simp [planeStrand])
    have hx := (h.contDiff i).1.continuous
    have hy := (h.contDiff i).2.continuous
    rw [e]
    fun_prop
  · by_contra hne
    rcases h.apart i j hne t t.2 with hn | hn
    exacts [hn (congrArg Complex.re hij), hn (congrArg Complex.im hij)]
  · simp only [h0, Braid.braidEnds]
  · simp only [h1, Braid.braidEnds]
    exact π.surjective.range_comp fun k : Fin m => ((k : ℕ) : ℂ) + 1

/-- **Stacking.** The strands of two systems run through one after the other are the strands of a
braid, and this braid is the first one with the second on top of it. -/
theorem ofStrands_stackStrand (h : Canon.IsStrands π x y) (h' : Canon.IsStrands π' x' y') :
    ∃ hs : Braid.IsStrandFamily (planeStrand (Canon.stackStrand π x x') (Canon.stackStrand π y y')),
      Braid.PlaneBraid.ofStrands hs =
        (Braid.PlaneBraid.ofStrands (isStrandFamily h)).stack
          (Braid.PlaneBraid.ofStrands (isStrandFamily h')) := by
  obtain ⟨η, hη, he⟩ := h.ends
  obtain ⟨η', hη', he'⟩ := h'.ends
  have hπ : ∀ i, planeStrand x y i 1 = planeStrand x' y' (π i) 0 := fun i => by
    obtain ⟨e, f⟩ := (he i 1).2 (by linarith)
    obtain ⟨e', f'⟩ := (he' (π i) 0).1 hη'
    exact Complex.ext (by simp [planeStrand, e, e']) (by simp [planeStrand, f, f'])
  have key : planeStrand (Canon.stackStrand π x x') (Canon.stackStrand π y y') = fun i =>
      ⇑(Braid.PlaneBraid.joinStrands (isStrandFamily h) (isStrandFamily h') π hπ i) := by
    funext i t
    refine Eq.trans ?_ (Path.trans_apply _ _ t).symm
    simp only [planeStrand, Canon.stackStrand]
    split_ifs <;> rfl
  exact ⟨key ▸ Braid.PlaneBraid.isStrandFamily_join _ _ π hπ, by
    rw [Braid.PlaneBraid.stack_ofStrands _ _ π hπ]
    exact Braid.PlaneBraid.ext (congrArg Braid.strandGraph key)⟩

end Published3.Links.StackedStrands
