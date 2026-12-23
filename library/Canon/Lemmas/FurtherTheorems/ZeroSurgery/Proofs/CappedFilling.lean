/-
The filled first piece in a fibred zero surgery.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CapGerm
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibredCollars

/-!
# The filled first piece in a fibred zero surgery

The exterior of a knot cut along a surface of least genus is filled, in the zero surgery, to the
complement of the capped surface. If the surgery fibres over the circle and the genus is positive,
this complement is a product: its germs along the capped surface are onto.

## Main results

* `FurtherTheorems.ZeroSurgery.eventually_exists_isFilling`
-/

noncomputable section

open Set Filter Metric Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {K : Canon.Knot} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {o : Canon.ManifoldOrientation (𝓡 3) M} {σ : Circle × ℂ → M} {ψ : SphereThree → M} {Φ : M → ℂ}
  {H : M → ℝ}

/-- **The filled first piece.** In a fibred zero surgery on a knot of positive genus the exterior
cut along a surface of least genus has a filling with classes outside whose germs are onto. -/
theorem eventually_exists_isFilling (hC : IsCappedExterior F τ E φ o σ ψ Φ H) {g : ℕ}
    (hg : K.1.HasSeifertGenus g) (hg0 : 0 < g) (hF : F.HasGenus g)
    (hM : IsZeroSurgery K.1.sphereImage M) (hfib : Manifold3.IsFibredOverCircle M) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : Piece SphereThree, P.height = E.cutHeight φ ε →
      (∀ x ∈ P.edge, (0 < P.sign x ↔ 0 < E.cutSign φ x) ∧
        (P.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P.filled = P.sutures →
        ∃ Q : Piece M, IsFilling ψ (fun s => σ (Circle.exp (2 * π * s), 0)) P Q ∧
          Q.HasClassOutside ∧ IsGermOnto Q.height Q.sign := by
  have := hC.connectedSpace
  obtain ⟨W, hW, hs, hf, hΦ⟩ := hC.exists_piece
  have hq (y : M) : 1 / 4 ≤ W.height y := by
    rw [hW]
    exact quarter_le_capProfile (hC.neg_one_le_height y)
  have hpos (y : M) : 0 < W.height y := by linarith [hq y]
  -- the capped surface
  let G : IsCircleSheet Φ := ⟨hC.contMDiff_map, hC.norm_eq_one, fun _ => hC.regular⟩
  have hlev : W.sheet Φ = {y | Φ y = 1} := ext fun y => and_iff_right (hpos y).le
  have hcomp : {y | 0 < W.height y} \ W.sheet Φ = {y | Φ y = 1}ᶜ := by
    rw [hlev]
    exact ext fun y => and_iff_right (hpos y)
  have hS := hC.isSurfaceOfType_level hF
  filter_upwards [hC.exterior.eventually_exists_firstPiece,
    hΦ.eventually_isConnected_cut (hcomp ▸ hC.isConnected_compl_level),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 300 by norm_num)]
    with ε ⟨P₁, _, hP₁, hs₁, _, ⟨w, hw, hw', hsut⟩, _⟩ ⟨hadm, hcon⟩ hε P hP hsP hfP
  have hedge : P.edge = P₁.edge := by simp only [Piece.edge, hP, hP₁]
  have hsut' : P.sutures = range fun z => toSphereThree (τ (z, w)) := by
    rw [← hsut]
    exact ext fun x => ⟨fun hx => ⟨hedge.le hx.1, (hs₁ x (hedge.le hx.1)).2.2
      ((hsP x hx.1).2.1 hx.2)⟩, fun hx => ⟨hedge.ge hx.1, (hsP x (hedge.ge hx.1)).2.2
        ((hs₁ x hx.1).2.1 hx.2)⟩⟩
  obtain ⟨y₀, hy₀⟩ := hcon.nonempty
  obtain ⟨Q, hQ, hQs⟩ := hΦ.exists_isChildOfWidth hadm hy₀
  rw [hcon.isPreconnected.connectedComponentIn hy₀] at hQs
  have hcut (y : M) :
      W.cutHeight Φ ε y = Complex.normSq (Φ y - 1) * Sutured.capProfile (H y) - ε := by
    rw [cutHeight, hW]
    rfl
  refine ⟨Q, hC.isFilling hε.1 hε.2 hP hsP hfP hw hw' hsut' ?_ ?_ ?_ fun y hy => ?_, ?_,
    isGermOnto_of_collars hΦ hq hs hadm (by linarith [hε.2]) hQ hQs G.toCircle (fun _ => rfl)
      (eventually_isGroupoidOnto_collars hg hg0 hM hfib G hS hC.isConnected_compl_level)⟩
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨z, -, hz | hz⟩ := (hQ.2.2.2.2 y (Q.filled_subset hy)).1 hy
    exacts [hf.le hz, (hpos z).ne' hz.1.1]
  · rw [hQs]
    exact ext fun y => by rw [mem_ofPred, mem_ofPred, hcut, sub_nonneg]
  · rw [hQ.edge_eq, hQs]
    refine ext fun y => (and_iff_right_of_imp fun h => ?_).trans ?_
    · exact ge_of_eq h
    · rw [mem_ofPred, mem_ofPred, hcut, sub_eq_zero]
  · have hσ : W.cutSign Φ y = -(W.height y * (Φ y).im) := by simp [cutSign, hs]
    have h1 := (hQ.2.2.2.1 y hy).1
    have h2 : Q.sign y < 0 ↔ W.cutSign Φ y < 0 := by
      rw [← not_le, ← not_le]
      exact not_congr (and_congr_right_iff.1 (Set.ext_iff.1 hQ.rPlus_eq y) hy)
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [hσ, ← mul_neg, mul_pos_iff_of_pos_left (hpos y), neg_pos]
    · rw [hσ, neg_lt_zero, mul_pos_iff_of_pos_left (hpos y)]
  · have hW' : W.HasClassOutside := fun y hy => absurd hy (hpos y).not_ge
    refine hW'.child hΦ ⟨ε, hQ⟩ fun x hx => .inr ?_
    have := hS.connectedSpace
    have hpre : IsPreconnected (W.sheet Φ) :=
      hlev ▸ isPreconnected_iff_preconnectedSpace.2 this.toPreconnectedSpace
    rw [hpre.connectedComponentIn hx, hlev]
    convert Chartwise.carriesClass_preimage_one G.toCircle fun ⟨θ, hθ⟩ =>
      hC.not_exists_lift ⟨θ, fun y => congrArg _ (hθ y)⟩ using 1
    exact ext fun y => G.toCircle_eq_one_iff.symm

end FurtherTheorems.ZeroSurgery

end
