/-
Discs are regular if their linearised equation is onto in weighted spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PieceProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RegularProblems
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTargets

/-!
# Regular discs and closed pieces

A disc with motions of all its ends is a closed piece.  Its linearised equation in the spaces with a
small weight is Fredholm, and the disc is regular if this equation is onto with the motions as added
unknowns.

## Main results

* `KnotContact.IsDisc.exists_isRegular_of_isOnto`: the discs of any tame target.
* `KnotContact.LinkDisc.exists_isRegular_of_isOnto`,
  `KnotContact.Cobordism.Disc.exists_isRegular_of_isOnto`: the official discs.
-/

open Set
open scoped ContDiff
open ScaledHalfPlane (operator)

noncomputable section

namespace KnotContact

open Compactness (punctured Target)
open Gluing (MarkedDisc endWeight discMotion endField bump)

variable {k : ℕ} {x : Fin k → ℝ} {F : FramedTarget} {u : ℂ → Phase} {r : Vec} {ρ : ℝ}
  {L : Set Phase} {κ : Option (Fin k) → ℝ} {T : Target}

/-- Discs have radii for the motions of their punctures. -/
theorem exists_isSpread (hx : Function.Injective x) (T : Target) (u : ℂ → Phase) :
    ∃ ρ, (⟨T, x, u, ρ, nofun⟩ : MarkedDisc k 0).IsSpread := by
  let M := ∑ i, |x i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  have hc := FramedTarget.cutoffRadius_pos hx
  refine ⟨min (FramedTarget.cutoffRadius x) (M + 3)⁻¹, lt_min hc (by positivity),
    fun i j hij => ?_, fun i => ?_, nofun⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_lt
      (FramedTarget.four_mul_cutoffRadius_lt hx i j hij)
  · have h1 : |x i| ≤ M := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 : (M + 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h3 := min_le_right (FramedTarget.cutoffRadius x) (M + 3)⁻¹
    have h4 : M + 3 ≤ (min (FramedTarget.cutoffRadius x) (M + 3)⁻¹)⁻¹ :=
      (le_inv_comm₀ (by positivity) (lt_min hc (by positivity))).2 h3
    dsimp only
    linarith

section Motions

variable {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}

/-- The linearised equation of a sum of an admitted section and of a variation at a puncture. -/
private theorem IsDisc.dbarOperator_mem_imageSpace (hu : IsDisc L F.acs x u top ends)
    (hF : F.IsComplex) {V : ℂ → Vec} {c : ℝ} {i : Fin (k * 2)}
    (hs : V - c • F.endVariation x u i ∈ (F.problem x u r).sections) :
    dbarOperator x (F.potential u) V ∈ (F.problem x u r).imageSpace := by
  have h1 := hu.contDiffOn_endVariation hF i
  have h2 : ContDiffOn ℝ ∞ (c • F.endVariation x u i) (puncturedHalf x) := contDiffOn_const.smul h1
  rw [← sub_add_cancel V (c • F.endVariation x u i), dbarOperator_add (x := x) hs.2.1 h2,
    dbarOperator_smul h1]
  exact add_mem (DiscProblem.operator_mem_imageSpace hs)
    (Submodule.smul_mem _ c (DiscProblem.image_mem_imageSpace (P := F.problem x u r) i))

/-- **Motions of the punctures.**  The right-hand sides that the motions of a disc add to its
linearised equation are ones that the official equation takes. -/
theorem FramedTarget.HasEndSpeeds.exists_discMotion (h : F.HasEndSpeeds x u r κ)
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex)
    (hρ : (⟨T, x, u, ρ, nofun⟩ : MarkedDisc k 0).IsSpread) (j : Fin k × Fin 2 ⊕ Unit) :
    ∃ ψ : ℂ → Vec, (ψ ∈ discTargets x ∧ ψ ∈ (F.problem x u r).imageSpace) ∧
      ∀ z ∈ puncturedHalf x,
        ψ z = (Complex.I * ((discMotion x ρ ρ⁻¹).part z (Pi.single j 1)).1 -
          ((discMotion x ρ ρ⁻¹).part z (Pi.single j 1)).2) •
            (F.frame (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I) := by
  have h0 : 0 < ρ := hρ.radius_pos
  have hx : ∀ i, |x i| + 2 * ρ < ρ⁻¹ := hρ.abs_lt
  have hm := Gluing.isMotion_discMotion h0 hρ.apart (inv_pos.2 h0) hx
  have hX : ∀ j, ContDiff ℝ ∞ (Sum.elim (endField x ρ)
      (fun (_ : Unit) z => (1 - bump 0 ρ⁻¹ z) • z) j) := by
    rintro (j | j)
    · exact Gluing.contDiff_endField h0 j
    · exact (contDiff_const.sub (Gluing.contDiff_bump (inv_pos.2 h0))).smul contDiff_id
  refine ⟨_, ⟨(discTargetSpace x).neg_mem (hu.dbarOperator_ofFields_mem hF hm hX j),
    neg_mem ?_⟩, fun z hz => ?_⟩
  · rcases j with ⟨i, l⟩ | j
    · obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact hu.dbarOperator_mem_imageSpace hF (h.shift_mem hu hF h0 hρ.apart i)
      · exact hu.dbarOperator_mem_imageSpace hF (h.dilation_mem hu hF h0 hρ.apart i)
    · exact DiscProblem.operator_mem_imageSpace (P := F.problem x u r)
        (h.top_mem hu hF (inv_pos.2 h0) fun i => by linarith [hx i]).1
  · rw [Pi.neg_apply, hu.dbarOperator_ofFields hF hm
      (fun j => (hX j).differentiable (by simp)) j hz, neg_neg]
    rfl

end Motions

/-- **Regularity in weighted spaces.**  A disc of a tame target is regular if its linearised
equation in the spaces with a small weight is onto with the motions of its ends; it is Fredholm in
any case. -/
theorem IsDisc.exists_isRegular_of_isOnto {U : Option (Fin k) → ℂ → Phase}
    (hu : IsDisc L F.acs x u (U none) fun i => U (some i)) (hU : ∀ e, IsCylinderMap (U e) (κ e))
    (hF : F.IsTame L) (hJ : ∀ y : Phase, y.2 ≠ 0 → IsTamed (F.acs y)) (hs : F.HasEndSpeeds x u r κ)
    {m : ℤ} (hm : (F.problem x u r).HasIndex m) {N : Phase → Phase} (hN : IsRetraction L N)
    (hL : ∀ y ∈ L, (fderiv ℝ N y).ker = (F.boundary y).range) (hT : EqOn T.acs F.acs punctured) :
    ∃ ρ, let E : MarkedDisc k 0 := ⟨T, x, u, ρ, nofun⟩
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        let P := E.closedPiece.operator N (endWeight E.marks δ δ)
        (operator P.marks P.weight P.boundary P.term).IsFredholm ∧
          (P.IsOnto → (F.problem x u r).IsRegular) := by
  obtain ⟨ρ, hρ⟩ := exists_isSpread hu.strictMono.injective T u
  let E : MarkedDisc k 0 := ⟨T, x, u, ρ, nofun⟩
  have hX : (F.problem x u r).IsMarkedBy E.marks := ⟨E.isMarking, fun a =>
    MarkedDisc.ofReal_mem_marks.trans (exists_congr fun i => eq_comm)⟩
  choose ψ hψ hψ' using hs.exists_discMotion hu hF.toIsComplex hρ
  have hp : ∃ C, ∀ z ∈ upperHalf \ E.marks, ScaledHalfPlane.scale E.marks z *
      ‖F.potential u z‖ ≤ C := by
    obtain ⟨-, -, Φ, S, n, hΦ, -, -⟩ := id hm
    exact hΦ.exists_norm_potential_le hX
  obtain ⟨δ₀, hδ₀, h⟩ := hm.exists_isRegular hX
  refine ⟨ρ, hρ, δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight E.isMarking δ δ
  obtain ⟨h1, h2⟩ := hu.isFredholm_isOnto_linearised_iff hU hs.ne_zero hF hJ hN hL hT hX hp hw
    E.closedPiece.motion (fun j z hz => hψ' j z (hX.sdiff_eq ▸ hz)) E.form E.form
  exact ⟨h1.1 (h δ hδ).1, fun ho => (h δ hδ).2 hψ (h2.2 ho)⟩

/-- **Regularity in weighted spaces.**  A disc of a link is regular if its linearised equation in
the spaces with a small weight is onto with the motions of its ends; it is a Fredholm operator in
any case. -/
theorem LinkDisc.exists_isRegular_of_isOnto {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J) (h : HasMorseLinkChords K p)
    {N : Phase → Phase} (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) {T : Target}
    (hJ : EqOn T.acs J punctured) :
    ∃ ρ, let E : MarkedDisc D.arity 0 := ⟨T, D.puncture, D.toFun, ρ, nofun⟩
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        let P := E.closedPiece.operator N (endWeight E.marks δ δ)
        (operator P.marks P.weight P.boundary P.term).IsFredholm ∧ (P.IsOnto → D.IsRegular) :=
  IsDisc.exists_isRegular_of_isOnto (F := linkTarget K p J)
    (U := fun e => e.elim (D.top.cylinder false) fun i => (D.chord i).cylinder (D.isPositive i))
    D.isDisc (by rintro (_ | i); exacts [D.top.isCylinderMap _, (D.chord i).isCylinderMap _])
    (isTame_linkTarget D.cylindrical h.notMem) (fun _ => D.cylindrical.isTamed)
    (D.hasEndSpeeds h.notMem) (D.hasIndex h) hN (fun _ => hN.ker_fderiv_eq h.notMem) hJ

/-- The same for a disc of a cobordism. -/
theorem Cobordism.Disc.exists_isRegular_of_isOnto {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)
    (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    {N : Phase → Phase} (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) {T : Target}
    (hJ : EqOn T.acs C.acs punctured) :
    ∃ ρ, let E : MarkedDisc D.arity 0 := ⟨T, D.puncture, D.toFun, ρ, nofun⟩
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        let P := E.closedPiece.operator N (endWeight E.marks δ δ)
        (operator P.marks P.weight P.boundary P.term).IsFredholm ∧
          (P.IsOnto → D.problem.IsRegular) := by
  obtain ⟨V₀⟩ := nonempty_linkField h₀.notMem
  refine IsDisc.exists_isRegular_of_isOnto (F := C.target)
    (U := fun e => e.elim (C.upperCylinder D.top false) fun i =>
      (D.chord i).elim (LinkChord.cylinder · false) (C.upperCylinder · true))
    D.isDisc ?_ (C.isTame_target hC hJ₀ hJ₁ h₀.notMem) (fun _ => C.isTamed)
    (D.hasEndSpeeds hC hJ₀ hJ₁ h₀.notMem) (D.hasIndex hC hJ₀ hJ₁ h₀ h₁) hN (fun y hy => ?_) hJ
  · have hE := D.hasInvariantEnds hC hJ₀ hJ₁ h₀.notMem
    rintro (_ | i)
    exacts [hE.isCylinderMap_top, hE.isCylinderMap i]
  · rw [hN.ker_fderiv_eq h₀.notMem hy]
    exact SetLike.coe_injective ((V₀.range_linkFrame hy).trans (C.range_boundary V₀ hC hy).symm)

end KnotContact

end
