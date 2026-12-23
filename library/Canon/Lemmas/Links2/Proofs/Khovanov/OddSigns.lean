/-
Signs on the cube of circles of a diagram that make its faces anticommute.
-/
import Canon.Lemmas.Khovanov.Odd.OrsComparison

/-!
# Anticommuting signs of the odd Khovanov cube

The proofs on odd Khovanov homology write the chain groups of a cube of circles as subspaces of one
exterior algebra on points, and call a system of edge signs odd, `KhovanovOdd.IsOddSign`, when every
face of the cube anticommutes there.  The official condition for a diagram,
`OddKhovanov.IsAnticommuting`, is stated for the exterior algebras on the circles.

The edge maps of the two descriptions differ by a sign on every edge, `OddKhovanov.IsEdgeUnit`, and
such signs exist for every diagram (`OddKhovanov.exists_isEdgeUnit`).

## Main results

* `isOddSign_iff_isAnticommuting`: for the cube of circles of a diagram code, a system of signs is
  odd exactly when, corrected by these signs, it makes every face anticommute.
* `exists_forall_isOddSign_iff_isAnticommuting`: one correction serves for all systems of signs.
-/

namespace Published2.Links.OddSigns

open Diagram ExteriorAlgebra KhovanovB KhovanovOdd OddKhovanov Function

variable {D : PD} {k : D.Crossing → ZMod 4} {a : Arrows D} {κ : OddKhovanov.Edge D → ℤˣ}

/-- **For the cube of circles of a diagram code the odd systems of signs are the anticommuting
ones**, once they are corrected by the signs `κ` that relate the two forms of the edge maps. -/
theorem isOddSign_iff_isAnticommuting (hκ : IsEdgeUnit k a κ) (ε : D.State → D.Crossing → ℤˣ) :
    IsOddSign ℤ D.circleOf (tailMark D k) (headMark D k) ε ↔
      IsAnticommuting a fun e => ε e.source e.crossing * κ e := by
  have hκ2 : ∀ e, κ e * κ e = 1 := fun e => Int.units_mul_self _
  constructor
  · intro hε f
    have hinj : Injective (orsChain (D := D) ℤ) := fun x y hxy =>
      funext fun s => orsEmbed_injective s (congrFun hxy s)
    refine LinearMap.ext fun x => hinj ?_
    have key := hε f.source f.fst f.snd f.fst_ne_snd f.source_fst f.source_snd
      (orsChain ℤ x f.source) ((range_orsEmbed (R := ℤ) f.source).le ⟨x f.source, rfl⟩)
    have hT : f.edge₄.target = f.edge₂.target := update_comm f.fst_ne_snd.symm _ _ _
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Face.path,
      Face.path', LinearMap.comp_apply, map_add, map_zsmul, map_zero, hκ.orsChain_edgeHom]
    rw [hT]
    simp only [show f.edge₂.source = f.edge₁.target from rfl,
      show f.edge₄.source = f.edge₃.target from rfl, Pi.single_eq_same, map_zsmul, smul_smul,
      ← Pi.single_smul, ← Pi.single_add]
    refine (congrArg _ (Eq.trans ?_ key)).trans (Pi.single_zero _)
    have hu : ∀ e e' : OddKhovanov.Edge D, ∀ s t : ℤˣ,
        ((s * κ e * (t * κ e') : ℤˣ) : ℤ) * ((κ e' : ℤ) * (κ e : ℤ)) = ((s * t : ℤˣ) : ℤ) := by
      intro e e' s t
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      calc s * κ e * (t * κ e') * (κ e' * κ e) = s * t * (κ e * κ e) * (κ e' * κ e') := by
            simp only [mul_comm, mul_left_comm]
        _ = s * t := by rw [hκ2, hκ2, mul_one, mul_one]
    simp only [hu]
    rfl
  · intro h v c c' hne hc hc' ω hω
    have key := hκ.isOddSign (R := ℤ) h v c c' hne hc hc' ω hω
    have hb : update v c true c' = false := by rw [update_of_ne hne.symm, hc']
    have ha : update v c' true c = false := by rw [update_of_ne hne, hc]
    simpa only [cubeSign, hc, hc', hb, ha, dite_true, Pi.mul_apply, mul_assoc, hκ2, mul_one]
      using key

variable (k a) in
/-- For every diagram code there is one correction of signs that turns the odd systems of signs
into the anticommuting ones. -/
theorem exists_forall_isOddSign_iff_isAnticommuting :
    ∃ κ : OddKhovanov.Edge D → ℤˣ, ∀ ε : D.State → D.Crossing → ℤˣ,
      IsOddSign ℤ D.circleOf (tailMark D k) (headMark D k) ε ↔
        IsAnticommuting a fun e => ε e.source e.crossing * κ e :=
  (exists_isEdgeUnit (k := k) a).imp fun _ hκ ε => isOddSign_iff_isAnticommuting hκ ε

end Published2.Links.OddSigns
