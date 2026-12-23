import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.MeridianPair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeCone
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeUniqueIsotopy

/-!
# The meridian of an unknot

A component of a link and its meridian form, up to isotopy, a link that does not depend on the
tube, as long as the tube preserves orientation.  So an unknot with a meridian added is, in the
3-sphere, isotopic to the complex Hopf link.

## Main results

* `FurtherProofs.DInvariant.Knot.Tube.isotopicB_meridianPair_of_preservesOrientation`:
  independence of the tube. -/

open scoped Manifold ContDiff

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

/-- Two links with two components that have the same first component and whose second components
are isotopic off the first one are isotopic. -/
theorem Link.isotopicB_of_isotopicOff_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P Q : Link (𝓡 3) M 2} {D D' : Link (𝓡 3) M 1}
    {S : Set M} (h0 : ∀ t, Q 0 t = P 0 t) (hD : ∀ t, D 0 t = P 1 t) (hD' : ∀ t, D' 0 t = Q 1 t)
    (h : D.IsotopicOff S D') (hS : Set.range (P 0) ⊆ S) : P.IsotopicB Q := by
  obtain ⟨F, hF, hF0, hF1, hoff⟩ := h
  have hne : ∀ u s t, P 0 s ≠ F u 0 t := fun u s t he => hoff u 0 t (hS ⟨s, he⟩)
  let G : ℝ → Link (𝓡 3) M 2 := fun u =>
    { isManifold := P.isManifold
      t2Space := P.t2Space
      toFun := fun j => if j = 0 then P 0 else F u 0
      contMDiff' := fun j => by
        split_ifs
        exacts [P.contMDiff 0, (F u).contMDiff 0]
      periodic' := fun j => by
        split_ifs
        exacts [P.periodic 0, (F u).periodic 0]
      mfderiv_ne_zero' := fun j t => by
        by_cases hj : j = 0
        · rw [if_pos hj]; exact P.mfderiv_ne_zero 0 t
        · rw [if_neg hj]; exact (F u).mfderiv_ne_zero 0 t
      injective' := fun j j' s t he => by
        by_cases hj : j = 0 <;> by_cases hj' : j' = 0
        · rw [if_pos hj, if_pos hj'] at he
          exact ⟨hj.trans hj'.symm, (P.injective he).2⟩
        · rw [if_pos hj, if_neg hj'] at he
          exact absurd he (hne u s t)
        · rw [if_neg hj, if_pos hj'] at he
          exact absurd he.symm (hne u t s)
        · rw [if_neg hj, if_neg hj'] at he
          exact ⟨by omega, ((F u).injective he).2⟩ }
  refine ⟨G, fun j => ?_, Link.ext fun j t => ?_, Link.ext fun j t => ?_⟩
  · revert j
    exact Fin.forall_fin_two.2 ⟨(P.contMDiff 0).comp contMDiff_snd, hF 0⟩
  · revert j
    refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
    change F 0 0 t = P 1 t
    rw [hF0, hD]
  · revert j
    refine Fin.forall_fin_two.2 ⟨(h0 t).symm, ?_⟩
    change F 1 0 t = Q 1 t
    rw [hF1, hD']

/-- **The meridian pair does not depend on the tube**, for tubes that preserve orientation. -/
theorem Tube.isotopicB_meridianPair_of_preservesOrientation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M} (A B : Tube L)
    (hA : A.PreservesOrientation o) (hB : B.PreservesOrientation o) (i : Fin n) :
    (B.meridianPair i).IsotopicB (A.meridianPair i) := by
  obtain ⟨S, G, k, ε, -, hG, hAG, hε, -, key⟩ := A.exists_twist_isotopicOff B i
  have hε' : ε = true := hε.2 fun t => coreDet_pos_of_preservesOrientation hA hB i hG hAG t
  subst hε'
  have hc : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), Complex.exp (t * Complex.I)) :=
    contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  obtain ⟨D', hD', hoff⟩ := key _ hc (B.meridian i) fun t => rfl
  refine Link.isotopicB_of_isotopicOff_range (P := B.meridianPair i) (Q := A.meridianPair i)
    (fun t => rfl) (fun t => rfl) (fun t => ?_) hoff fun x hx => ⟨hx, fun t ht => ?_⟩
  · rw [hD']
    simp
  · exact absurd ht (Complex.exp_ne_zero _)

end FurtherProofs.DInvariant.Knot

end
