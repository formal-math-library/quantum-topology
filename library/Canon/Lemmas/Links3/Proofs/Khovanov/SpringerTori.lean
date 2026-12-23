import Canon.Lemmas.Khovanov.SpringerFibre.Bridge
import Canon.Published3.Khovanov.SpringerTori

/-!
# The points of a flag of the Springer fibre, read in the opposite order

The proofs on the `(n, n)` Springer fibre describe a flag by `2 n` lines of `ℂ²`, read from the top
of the flag to the bottom; the official homeomorphisms read them from the bottom to the top. So a
flag has the same points in both, in opposite order. Both then apply the antipodal map at every
second place, beginning with the second one, so that the sequences in Khovanov's space differ by
the opposite order and the antipodal map.

## Main results

* `Published3.Links.SpringerTori.exists_homeomorph_antipodalTori`: the spaces of antipodal points.
* `Published3.Links.SpringerTori.antidiagonalHomeomorph_apply`: from antipodal pairs to equal pairs.
* `Published3.Links.SpringerTori.springerAntidiagonalHomeomorph_apply`: the points of a flag.
* `Published3.Links.SpringerTori.springerDiagonalHomeomorph_apply`: its points in Khovanov's space.
-/

namespace Published3.Links.SpringerTori

open Khovanov Khovanov.SpringerFibre KhovanovArc

variable {n : ℕ}

/-- The sequences of lines of `ℂ²` that are orthogonal in the pairs of some crossingless matching
are homeomorphic to the sequences of points of the unit sphere of `ℝ³` that are antipodal in these
pairs, by the homeomorphism of the two spheres in each of the `2 n` places. -/
theorem exists_homeomorph_antipodalTori (n : ℕ) :
    ∃ h : AntipodalTori n ≃ₜ sphereAntidiagonals n,
      ∀ x i, (h x).1 i = lineHomeomorphSphere (x.1 i) := by
  refine ⟨(Homeomorph.piCongrRight fun _ => lineHomeomorphSphere).subtype fun x => ?_,
    fun _ _ => rfl⟩
  rw [← Matching.equivCrossingless.exists_congr_right]
  simp only [sphereAntidiagonals, matchingAntidiagonal, Set.mem_iUnion]
  refine exists_congr fun a => forall_congr' fun i => ?_
  simp only [Homeomorph.piCongrRight_apply, ← lineHomeomorphSphere_perp]
  exact lineHomeomorphSphere.injective.eq_iff.symm

/-- The homeomorphisms from antipodal pairs to equal pairs agree: both apply the antipodal map at
every second place, beginning with the second one. -/
theorem antidiagonalHomeomorph_apply (x : AntipodalTori n) (y : sphereAntidiagonals n)
    (h : ∀ i, y.1 i = lineHomeomorphSphere (x.1 i)) (i : Fin (2 * n)) :
    (antidiagonalHomeomorph n y).1 i =
      lineHomeomorphSphere ((antipodalHomeomorphDiagonal n x).1 i) := by
  show (if Even (i : ℕ) then Homeomorph.refl _ else Homeomorph.neg _) (y.1 i) =
    lineHomeomorphSphere (if (i : ℕ) % 2 = 0 then x.1 i else perp (x.1 i))
  by_cases hi : Even (i : ℕ)
  · rw [if_pos hi, if_pos (Nat.even_iff.1 hi), h]
    rfl
  · rw [if_neg hi, if_neg fun e => hi (Nat.even_iff.2 e), lineHomeomorphSphere_perp,
      h]
    rfl

/-- Lines that are orthogonal in the pairs of some crossingless matching are so in opposite
order. -/
theorem exists_matching_rev (x : AntipodalTori n) :
    ∃ a : Matching n, ∀ i, (x.1 ∘ Fin.rev) (a.partner i) = perp ((x.1 ∘ Fin.rev) i) := by
  have h := (matched_ofFn_iff x.1).2 x.2
  rw [← cancels_iff_matched perp_involutive] at h
  have h' := Cancels.reverse perp_involutive h
  have e : (List.ofFn x.1).reverse = List.ofFn (x.1 ∘ Fin.rev) :=
    List.ext_getElem (by simp) fun i _ _ => by
      simp [List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm 1 i]
  rw [e, cancels_iff_matched perp_involutive, matched_ofFn_iff] at h'
  exact Matching.equivCrossingless.exists_congr_right.2 h'

/-- The official lines of the flag that belongs to a sequence of lines in the proofs are these lines
in opposite order. -/
theorem lineAt_symm_homeomorphAntipodal (x : AntipodalTori n) (i : Fin (2 * n)) :
    lineAt ((homeomorphStepFlag n).symm (homeomorphAntipodal n x)) i =
      x.1 i.rev := by
  have h : (homeomorphStepFlag n).symm (homeomorphAntipodal n x) =
      ofLines (exists_matching_rev x) := by
    refine SpringerFlag.ext (funext fun k => ?_)
    show (flag (2 * n) (word x.1 (min k (2 * n)) _)).comap (pad n (2 * n)) =
      (flag (2 * n) (lineWord (x.1 ∘ Fin.rev) k)).comap (pad n (2 * n))
    refine congrArg (fun w => (flag (2 * n) w).comap (pad n (2 * n))) ?_
    refine List.ext_getElem (by simp [word, lineWord]) fun j h₁ h₂ => ?_
    rw [length_lineWord] at h₂
    simp only [word, lineWord, List.getElem_ofFn, List.getElem_reverse, List.length_take,
      List.length_ofFn, List.getElem_take, Function.comp_apply]
    refine congrArg x.1 (Fin.ext ?_)
    simp only [Fin.val_rev]
    omega
  rw [h]
  exact Line.ext (lines_ofLines _ i)

/-- **The points of a flag.**  The flag that belongs to a sequence of lines in the proofs has these
lines, as points of the sphere, in opposite order. -/
theorem springerAntidiagonalHomeomorph_apply (x : AntipodalTori n) (i : Fin (2 * n)) :
    (springerAntidiagonalHomeomorph n
      ((homeomorphStepFlag n).symm (homeomorphAntipodal n x))).1 i =
      lineHomeomorphSphere (x.1 i.rev) := by
  have h : ∀ V, (springerAntidiagonalHomeomorph n V).1 i =
      lineHomeomorphSphere (lineAt V i) := fun _ => rfl
  rw [h, lineAt_symm_homeomorphAntipodal]

/-- **The points of a flag in Khovanov's space** are antipodal to the points of the proofs in
opposite order. -/
theorem springerDiagonalHomeomorph_apply (F : StepFlag n) (i : Fin (2 * n)) :
    (springerDiagonalHomeomorph n ((homeomorphStepFlag n).symm F)).1 i =
      -lineHomeomorphSphere ((homeomorphDiagonal n F).1 i.rev) := by
  obtain ⟨x, rfl⟩ := (homeomorphAntipodal n).surjective F
  have h : (homeomorphDiagonal n (homeomorphAntipodal n x)).1 = twist x.1 :=
    congrArg (fun y => (antipodalHomeomorphDiagonal n y).1)
      ((homeomorphAntipodal n).symm_apply_apply x)
  have e := springerAntidiagonalHomeomorph_apply x i
  rw [h]
  show (if Even (i : ℕ) then Homeomorph.refl _ else Homeomorph.neg _)
    ((springerAntidiagonalHomeomorph n
      ((homeomorphStepFlag n).symm (homeomorphAntipodal n x))).1 i) =
    -lineHomeomorphSphere (if (i.rev : ℕ) % 2 = 0 then x.1 i.rev else perp (x.1 i.rev))
  rw [e]
  have hr : (i.rev : ℕ) % 2 = 0 ↔ ¬ Even (i : ℕ) := by
    rw [Fin.val_rev, Nat.even_iff]
    omega
  by_cases hi : Even (i : ℕ)
  · rw [if_pos hi, if_neg fun h => hr.1 h hi, lineHomeomorphSphere_perp, neg_neg]
    rfl
  · rw [if_neg hi, if_pos (hr.2 hi)]
    rfl

/-- The same for the homeomorphism from the flags themselves. -/
theorem springerDiagonalHomeomorph_eq_homeomorphTori (V : SpringerFibre (twoBlockNilpotent n))
    (i : Fin (2 * n)) : (springerDiagonalHomeomorph n V).1 i =
      -lineHomeomorphSphere ((homeomorphTori n V).1 i.rev) := by
  obtain ⟨F, rfl⟩ := (homeomorphStepFlag n).symm.surjective V
  rw [springerDiagonalHomeomorph_apply, homeomorphTori, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]

end Published3.Links.SpringerTori
