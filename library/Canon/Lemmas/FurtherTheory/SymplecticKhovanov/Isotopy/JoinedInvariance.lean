import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Invariance
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.DataShift
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.JoinedImage

/-!
# Floer cohomology of joined data

Data for two braids have the same Floer cohomology if their Lagrangian submanifolds are joined over
a motion of the points by which their loops are conjugate.  For then the images of these
submanifolds are joined over the same motion.

## Main definitions and results

* `SeidelSmith.IsJoinedTo D D'`: the pairs of submanifolds of two data are joined.
* `SeidelSmith.isJoinedTo_of_homotopic`
* `SeidelSmith.IsJoinedTo.nonempty_cohomology_equiv`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov KhovanovStudies.SymplecticKhovanov SeidelSmith.Transport
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {β β' : BraidGroup n} {D : InvariantData n β} {D' : InvariantData n β'}

/-- The submanifolds of two data, and their images, are joined over one motion of the points. -/
def IsJoinedTo (D : InvariantData n β) (D' : InvariantData n β') : Prop :=
  ∃ (c : ℝ → Fin (2 * n) → ℂ) (m : ℤ), ContDiff ℝ ∞ c ∧ (∀ r ∈ Icc (0 : ℝ) 1, Injective (c r)) ∧
    fibre n (c 0) = fibre n (fun k => (D.points k : ℂ)) ∧
    fibre n (c 1) = fibre n (fun k => (D'.points k : ℂ)) ∧
    AreJoined (fibreVolume n) (fun r => fibre n (c r)) D.lagrangian D.grading D'.lagrangian
      (fun y => D'.grading y + m) ∧
    AreJoined (fibreVolume n) (fun r => fibre n (c r))
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading
      ((fun x => D'.transport x (1 + D'.rescaling)) '' D'.lagrangian)
      fun y => D'.imageGrading y + m

open CategoryTheory in
/-- A path after the reverse of another one. -/
theorem homotopic_symm_trans {X : Type*} [TopologicalSpace X] {x y z : X} {p : Path x y}
    {p₀ : Path y z} {p₁ : Path x z} (H : (p.trans p₀).Homotopic p₁) :
    (p.symm.trans p₁).Homotopic p₀ := by
  let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk p
  let P₀ : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := Path.Homotopic.Quotient.mk p₀
  let P₁ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk z := Path.Homotopic.Quotient.mk p₁
  have h : P ≫ P₀ = P₁ := Path.Homotopic.Quotient.eq.2 H
  have h' : Groupoid.inv P ≫ P₁ = P₀ := by simp [← h]
  exact Path.Homotopic.Quotient.eq.1 h'

/-- Fibres over one configuration. -/
theorem fibre_eq_of_isConfigurationOf {x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ}
    {μ ν : Fin (2 * n) → ℂ} (hμ : IsConfigurationOf μ x) (hν : IsConfigurationOf ν x) :
    fibre n μ = fibre n ν := by
  obtain ⟨e, rfl⟩ := exists_perm_of_isConfigurationOf hμ hν
  exact fibre_comp_perm ν e

/-- Data are joined if their submanifolds are, over a motion by which their loops are conjugate. -/
theorem isJoinedTo_of_homotopic (hn : 1 ≤ n) {c : ℝ → Fin (2 * n) → ℂ} (hc : ContDiff ℝ ∞ c)
    {x x' : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p : Path x x} {p' : Path x' x'}
    {q : Path x x'} (hp : HasTrace D.loop p) (hp' : HasTrace D'.loop p') (hq : HasTrace c q)
    (H : (p.trans q).Homotopic (q.trans p')) {m : ℤ}
    (hL : AreJoined (fibreVolume n) (fun r => fibre n (c r)) D.lagrangian D.grading D'.lagrangian
      fun y => D'.grading y + m) : IsJoinedTo D D' := by
  have h : JoinedAlong q D.lagrangian D.grading D'.lagrangian fun y => D'.grading y + m :=
    ⟨c, q, hc, hq, .refl q, hL⟩
  exact ⟨c, m, hc, fun r hr => (hq ⟨r, hr⟩).1,
    fibre_eq_of_isConfigurationOf (by simpa using hq 0) (isConfigurationOf_points D hp),
    fibre_eq_of_isConfigurationOf (by simpa using hq 1) (isConfigurationOf_points D' hp'), hL,
    ((joinedAlong_image hn D hp).symm.trans (h.trans
      (joinedAlong_image hn (shiftData D' m) hp'))).areJoined hn hc hq (homotopic_symm_trans H).symm⟩

/-- **Joined data have the same cohomology.** -/
theorem IsJoinedTo.nonempty_cohomology_equiv (hn : 1 ≤ n) (h : IsJoinedTo D D') (k : ℤ) :
    Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2] D'.floer.cohomology k) := by
  obtain ⟨c, m, hc, hi, h0, h1, h₀, h₁⟩ := h
  simp only [← level_fibreEquation hn (c _)] at h0 h1 h₀ h₁
  exact (nonempty_cohomology_equiv_of_areJoined (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) (finrank_slice_eq_add n) hc hi h₀ h₁ h0 h1 D.floer
    (shiftFloer D'.floer m) k).map2 LinearEquiv.trans (cohomology_shiftFloer D'.floer m k)

end SeidelSmith
