/-
The two directions of the line.
-/
import Canon.Lemmas.FurtherTheorems.TorusFrames.Turn

/-!
# The two directions of the line

A closed 1-morphism can be read in both directions of the line.  If the frames do not see the
orientation of one of the circles, then turning half around in the plane of this circle and the
line compares the two, so that one invertible value gives the other.

## Main results

* `FurtherTheorems.TorusFrames.Framing.isInvertible_of_invHor`: one direction is enough.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open scoped ContDiff unitInterval Real

namespace FurtherTheorems.TorusFrames

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} {hn : n = Fintype.card κ + 1}

/-- **One direction of the line is enough** for frames that do not see the orientation of the circle
`j`. -/
theorem Framing.isInvertible_of_invHor (hC : IsSymmetricMonoidalComplete C)
    {ℓ : Framing F E (κ → Circle) (Speeds κ)} {j : κ}
    (hℓ : ∀ z w, ℓ.total (update z j (z j)⁻¹) w = ℓ.total z w) {s : CircleLine κ → ℝ}
    (hs : ContDiff ℝ ∞ s) {m e : ℝ} (hm : m ≠ 0) {J : Cuts 1 0} (hJ : Between s J)
    (hf : (ℓ.str hn).Fits (fun v => ![s v, affineFun m e v.2]) J)
    (h : InvHor C Z ((ℓ.str hn).cell _ (contDiff_pair hs (contDiff_affineFun.comp contDiff_snd)) J
      hf)) : ℓ.IsInvertible Z hn := by
  refine axisInvertible_of_exists hC _ rfl fun m' hm' => ?_
  rcases (mul_ne_zero hm' hm).lt_or_gt with hmm | hmm
  · -- half a turn in the plane of the circle and the line
    let ℓ' : Framing F E (κ → Circle) (Speeds κ) := ℓ.pull continuous_id
      (A := fun _ => turn (Pi.single j 1) (Circle.exp π)) continuous_const
      fun _ => injective_turn (single_dotProduct_single j) _
    have hh : ℓ.Homotopic ℓ' := ℓ.homotopic_pull continuous_id
      (A := fun q : (κ → Circle) × I => turn (Pi.single j 1) (Circle.exp (q.2 * π)))
      (continuous_turn continuous_const (Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).mul continuous_const)))
      (fun _ => injective_turn (single_dotProduct_single j) _)
      (fun z w => by simp [turn_one]) fun z w => by
        show ℓ.total z (turn _ (Circle.exp π) w) = _
        simp
    have hg : ContDiff ℝ ∞ (conjCoords j) := (conjCoords j).toContinuousLinearMap.contDiff
    have hs' : ContDiff ℝ ∞ fun v : CircleLine κ => s (conjCoords j v.1, -1 * v.2) :=
      hs.comp ((hg.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    have hJ' : Between (fun v : CircleLine κ => s (conjCoords j v.1, -1 * v.2)) J := fun v hv =>
      hJ _ ⟨conjCoords_mem hv.1, mem_univ _⟩
    have hf' := fits_affine (ℓ'.str hn) rfl hs' (e := e)
      (mul_ne_zero hm (neg_ne_zero.2 one_ne_zero)) hJ'
    have hstr : ∀ (v u : CircleLine κ) (hv : v ∈ (ℓ'.str hn).carrier)
        (hu : u ∈ tangentSpace (ℓ'.str hn).carrier v)
        (hv' : ((conjCoords j v.1, -1 * v.2) : CircleLine κ) ∈ (ℓ.str hn).carrier)
        (hu' : ((fderiv ℝ (conjCoords j) v.1 u.1, -1 * u.2) : CircleLine κ) ∈
          tangentSpace (ℓ.str hn).carrier (conjCoords j v.1, -1 * v.2)),
        (ℓ.str hn).total ⟨_, hv'⟩ ⟨_, hu'⟩ = (ℓ'.str hn).total ⟨v, hv⟩ ⟨u, hu⟩ := by
      intro v u hv hu hv' hu'
      refine (congrArg (ℓ.total (toCircles (conjCoords_mem hv.1))) ?_).trans
        ((congrArg (fun z => ℓ.total z _) (toCircles_conjCoords hv.1)).trans (hℓ _ _))
      show lieSpeed (conjCoords j v.1, -1 * v.2) (fderiv ℝ (conjCoords j) v.1 u.1, -1 * u.2) =
        turn (Pi.single j 1) (Circle.exp π) (lieSpeed v u)
      rw [fderiv_conjCoords, lieSpeed_conjCoords j v.1 u.1 (-1 * v.2) (-1 * u.2)]
      refine Prod.ext (funext fun k => ?_) ?_
      · by_cases hk : k = j
        · subst hk
          simp [turn_apply, lieSpeed]
          ring
        · simp [turn_apply, lieSpeed, hk]
      · simp [turn_apply, lieSpeed]
    obtain ⟨_, key⟩ := exists_piZero_mk_cell_eq rfl rfl hg hg (fun z hz => conjCoords_mem hz)
      (fun z hz => conjCoords_mem hz) (fun z _ => conjCoords_conjCoords j z)
      (fun z _ => conjCoords_conjCoords j z) (neg_ne_zero.2 one_ne_zero) hstr hs' hs
      (fun _ _ => rfl) hf'
    exact ⟨_, hs', m * -1, e, J, fits_str ℓ hf', by linarith, hJ',
      (invHor_congr hC ((hh.piZero_mk_cell_eq _ _).trans key)).2 h⟩
  · exact ⟨s, hs, m, e, J, hf, hmm, hJ, h⟩

end FurtherTheorems.TorusFrames
