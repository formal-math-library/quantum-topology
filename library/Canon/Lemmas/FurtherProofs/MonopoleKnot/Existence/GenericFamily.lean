/-
Generic tame perturbations have no obstructions along trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Slices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.BasePaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineCokernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineDetection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineFredholm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineObstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineSlice

/-!
# Generic families of perturbations

In a family of tame perturbations which keeps the monopoles of a set `C`, generic perturbations have
no obstruction along a trajectory between monopoles of `C` where the family detects them.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isGδ_forall_isObstruction`: the theorem.
-/

open scoped Manifold ContDiff
open Function Manifold MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b : ℝ → MonopoleFloer.Field D.Slice} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily D.isLocalFrameOn D.field E}
  {Ψ : E × D.spinc.pairs.secondJets → D.spinc.targets.jets}

variable (Q q C b Ψ) in
/-- Some trajectory of the perturbation `s.1` is the zero `s.2` of the equations near `b`, there is an
obstruction along it, and the family detects obstructions along it.  The index is less than `k`. -/
private def IsObstructed (k : ℕ) (s : E × D.spinc.pairs.secondJets) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, ∃ z v B κ, IsFlowLine D.isLocalFrameOn D.field (q + Q.map s.1) x y z ∧
    D.IsGaugedPath b z s.2 v ∧ D.IsBoundedSection v ∧ D.IsFixingMap (D.pathEquiv (0, b) + v) B ∧
    (fderiv ℝ (fun J => Ψ (s.1, J)) s.2 + B).toLinearMap.index < k ∧
    Q.Detects (q + Q.map s.1) z ∧ IsObstruction D.isLocalFrameOn D.field (q + Q.map s.1) z κ ∧ κ ≠ 0

variable [CompleteSpace E] [SecondCountableTopology E] (hq : IsTame D.isLocalFrameOn D.field q)
  (hqC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field q x ∧
    MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame x))
  (hC : Q.VanishesOn C)
include hq hqC hC

private theorem exists_isGδ_not_isObstructed (hb : IsBasePath C b) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨ' : ∀ ε, D.IsEquationMap b (q + Q.map ε) fun J => Ψ (ε, J)) (k : ℕ) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ s : E × D.spinc.pairs.secondJets, s.1 ∈ G →
      ¬ IsObstructed q C b Q Ψ k s := by
  refine (MetricBundle.exists_isGδ_of_slices hΨ (A := {s | IsObstructed q C b Q Ψ k s}) k ?_).imp
    fun G hG => ⟨hG.1, hG.2.1, fun s hs hA => hG.2.2 s hA hs⟩
  rintro s ⟨x, hx, y, hy, z, v, B, κ, hz, h, hv, hB, hi, hd, hκ, hκ0⟩
  have hq' (ε : E) := isTame_add D.contMDiff_field D.field_ne_zero hq (Q.isTame ε)
  have hqC' := hC.isMonopole_add hq hqC
  have hs (ε : E) : ContDiff ℝ ∞ fun J => Ψ (ε, J) := hΨ.comp (contDiff_const.prodMk contDiff_id)
  have h1 := exists_slice (fun x hx => (hqC x hx).1.spinor_ne_zero) hb h.isSecondJet hv
  obtain ⟨K, δ, hδ, h1⟩ := h1
  have h2 := exists_isRegularRestriction (hq' s.1) (hqC' _) hb h.isSecondJet hv (hs _) (hΨ' _) hB
  obtain ⟨L, hL, hL'⟩ := h2
  refine ⟨(hΨ' s.1).apply_eq_zero (hq' _) hz h, B, hL'.isFredholm hL, hi,
    hd.surjective h.isSecondJet hΨ hΨ' hL hL' fun f hf => exists_isObstruction (hq' _)
      (hqC' _ x hx) (hqC' _ y hy) hz h (hs _) (hΨ' _) hB hf, K, δ, hδ, fun s' hA hs' => ?_⟩
  obtain ⟨x', hx', y', hy', z', v', -, κ', hz', h', -, -, -, -, hκ', hκ0'⟩ := hA
  have h3 := h1 _ _ (h'.isSecondJet.sub h.isSecondJet) hs'
  obtain ⟨J, w, hJ, hle, hfix, heq⟩ := h3
  have h4 := h'.add h hJ heq
  exact ⟨J, hle, (hΨ' s'.1).apply_eq_zero (hq' _) hz' h4, hB.apply_eq_zero hJ hfix,
    not_surjective (hq' _) hz' h4 (hs _) (hΨ' _) hB hκ' hκ0'⟩

/-- **Generic perturbations have no obstructions** along trajectories where they are detected. -/
theorem exists_isGδ_forall_isObstruction
    (hCg : ∀ x ∈ C, ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x ∈ C)
    {R : Finset (MonopoleFloer.Field D.Slice)} (hR : ∀ x ∈ C, ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice,
      x = gaugeField D.isLocalFrameOn D.field g r) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ ε ∈ G, ∀ x ∈ C, ∀ y ∈ C, ∀ z,
      IsFlowLine D.isLocalFrameOn D.field (q + Q.map ε) x y z → Q.Detects (q + Q.map ε) z →
        ∀ κ, IsObstruction D.isLocalFrameOn D.field (q + Q.map ε) z κ → κ = 0 := by
  obtain ⟨P, hP, hPb, hPz⟩ := D.exists_isBasePath hCg hR
  have := hP.to_subtype
  choose Ψ hΨ hΨ' using fun b : P =>
    exists_isEquationMap Q hq (fun x hx => (hqC x hx).1) hC (hPb b b.2)
  choose G hG hGd hGA using fun (b : P) k =>
    exists_isGδ_not_isObstructed hq hqC hC (hPb b b.2) (hΨ b) (hΨ' b) k
  refine ⟨⋂ b, ⋂ k, G b k, .iInter fun b => .iInter fun k => hG b k,
    dense_iInter_of_Gδ (fun b => .iInter fun k => hG b k) fun b =>
      dense_iInter_of_Gδ (hG b) (hGd b), fun ε hε x hx y hy z hz hd κ hκ => ?_⟩
  by_contra hκ0
  obtain ⟨b, hb, J, v, h, hv⟩ := hPz _ (isTame_add D.contMDiff_field D.field_ne_zero hq (Q.isTame ε))
    (hC.isMonopole_add hq hqC ε) x hx y hy z hz
  obtain ⟨B, hB⟩ := exists_isFixingMap (hPb b hb) hv
  obtain ⟨k, hk⟩ := exists_nat_gt (fderiv ℝ (fun J => Ψ ⟨b, hb⟩ (ε, J)) J + B).toLinearMap.index
  exact hGA ⟨b, hb⟩ k (ε, J) (mem_iInter.1 (mem_iInter.1 hε ⟨b, hb⟩) k)
    ⟨x, hx, y, hy, z, v, B, κ, hz, h, hv, hB, hk, hd, hκ, hκ0⟩

end FurtherProofs.MonopoleKnot.SliceDatum
