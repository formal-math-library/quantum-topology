/-
A loose graph braid without twists and framing defects is straightened to an exact one.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.ArcMoves
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Move

/-!
# Straightening a loose graph braid

If no arc is twisted and no framing has a defect, all arcs are straightened at once by an isotopy
of space with compact support off the link and the coupons.  The tube and the surgery map follow
it and the graph braid becomes exact.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_isExact_of_twist_eq_zero`: the straightening.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.GraphBraid

open Exact Braid Braid.ClosedBraid IsotopyExtension

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : GraphBraid P)

/-- **One isotopy for all arcs.** -/
theorem exists_straightening (hQ : Q.IsLoose) (ht : ∀ a, Q.HasTwist a 0) :
    ∃ H, IsMoveIn Q.restSetᶜ H ∧
      ∀ a, ∀ q ∈ box, H 1 (Q.arc a q) = drawnArc Q.word (Q.slot a) (Q.turns a) q := by
  choose S M E hS hM hE hq using fun a => Q.exists_arcMoves hQ (ht a)
  have hsub : ∀ A B : Set (EuclideanSpace ℝ (Fin 3)), (Q.restSet ∪ A ∪ B)ᶜ ⊆ Q.restSetᶜ :=
    fun A B => compl_subset_compl.2 (subset_union_left.trans subset_union_left)
  have hoA : ∀ i j, i ≠ j → Q.arc i '' box ⊆ Q.otherArcs j := fun i j hij y hy => by
    simp only [otherArcs, mem_iUnion]
    exact ⟨i, hij, hy⟩
  have hoD : ∀ i j, i ≠ j →
      drawnArc Q.word (Q.slot i) (Q.turns i) '' box ⊆ Q.otherDrawn j := fun i j hij y hy => by
    simp only [otherDrawn, mem_iUnion]
    exact ⟨i, hij, hy⟩
  have fixS : ∀ i j, i ≠ j → ∀ y ∈ Q.arc i '' box, S j 1 y = y := fun i j hij y hy =>
    (hS j).eq_self (fun h => h (Or.inr (hoA i j hij hy))) 1
  have fixM : ∀ i j, i ≠ j → ∀ y,
      y ∈ Q.arc i '' box ∨ y ∈ drawnArc Q.word (Q.slot i) (Q.turns i) '' box → M j 1 y = y :=
    fun i j hij y hy => (hM j).eq_self (fun h => h (hy.elim
      (fun hy => Or.inl (Or.inr (hoA i j hij hy))) fun hy => Or.inr (hoD i j hij hy))) 1
  have fixE : ∀ i j, i ≠ j → ∀ y ∈ drawnArc Q.word (Q.slot i) (Q.turns i) '' box, E j 1 y = y :=
    fun i j hij y hy => (hE j).eq_self (fun h => h (Or.inr (hoD i j hij hy))) 1
  obtain ⟨HS, hHS, hHS1, -⟩ := exists_isMoveIn_together (Φ := S) (O := Q.restSetᶜ)
    (fun a => (hS a).mono (compl_subset_compl.2 subset_union_left))
    (X := fun a => Q.arc a '' box) (by
      rintro i j hij _ ⟨q, hq', rfl⟩
      exact ⟨fixS i j hij _ (mem_image_of_mem _ hq'), fixS i j hij _ (hq i q hq').1⟩)
  obtain ⟨HM, hHM, hHM1, -⟩ := exists_isMoveIn_together (Φ := M) (O := Q.restSetᶜ)
    (fun a => (hM a).mono (hsub _ _))
    (X := fun a => (fun q => S a 1 (Q.arc a q)) '' box) (by
      rintro i j hij _ ⟨q, hq', rfl⟩
      exact ⟨fixM i j hij _ (Or.inl (hq i q hq').1), fixM i j hij _ (Or.inr (hq i q hq').2.1)⟩)
  obtain ⟨HE, hHE, hHE1, -⟩ := exists_isMoveIn_together (Φ := E) (O := Q.restSetᶜ)
    (fun a => (hE a).mono (compl_subset_compl.2 subset_union_left))
    (X := fun a => (fun q => M a 1 (S a 1 (Q.arc a q))) '' box) (by
      rintro i j hij _ ⟨q, hq', rfl⟩
      refine ⟨fixE i j hij _ (hq i q hq').2.1, fixE i j hij _ ?_⟩
      show E i 1 (M i 1 (S i 1 (Q.arc i q))) ∈ _
      rw [(hq i q hq').2.2]
      exact mem_image_of_mem _ hq')
  refine ⟨_, (hHS.comp hHM).comp hHE, fun a q hq' => ?_⟩
  show HE 1 (HM 1 (HS 1 (Q.arc a q))) = _
  rw [hHS1 a _ (mem_image_of_mem _ hq'), hHM1 a _ ⟨q, hq', rfl⟩, hHE1 a _ ⟨q, hq', rfl⟩,
    (hq a q hq').2.2]

/-- **The straightening.**  Without twists and defects a loose graph braid becomes exact. -/
theorem exists_isExact_of_twist_eq_zero (hQ : Q.IsLoose) (ht : ∀ a, Q.HasTwist a 0)
    (hf : ∀ c, Q.framingDefect c = 0) : ∃ Q' : GraphBraid P, Q'.IsExact := by
  obtain ⟨H, hH, hHa⟩ := Q.exists_straightening hQ ht
  obtain ⟨hiso, K, hK, hKR, hKid⟩ := hH
  obtain ⟨D, hD⟩ := Orbifold.exists_diffeomorph_of_isotopy hiso
  have hDK : ∀ y, y ∉ K → D y = y := fun y hy => (hD y).trans (hKid 1 y hy)
  have hDo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) D := by
    refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y => ?_
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [show (D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = H 1 from funext hD]
    exact hiso.det_pos 1 y
  have hLfix : ∀ c t, D (Q.link c t) = Q.link c t := fun c t =>
    hDK _ fun h => hKR h (Or.inl (mem_iUnion.2 ⟨c, mem_range_self t⟩))
  set Ξ := Knot.stereoExtendDiffeo D hK hDK with hΞdef
  have hΞo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ :=
    preserves_stereoExtendDiffeo hK hDK hDo
  let T' : Knot.Tube Q.link.toSphere := (Q.tube.mapDiffeo Ξ).copy _ fun i t => by
    show Knot.stereoInv (Q.link i t) = Ξ (Knot.stereoInv (Q.link i t))
    rw [hΞdef, Knot.stereoExtendDiffeo_apply, Knot.stereoExtend_stereoInv, hLfix]
  have hlk : ∀ c, (T'.corePair c).sphereLinkingNumber 0 1 =
      (Q.tube.corePair c).sphereLinkingNumber 0 1 := fun c => by
    rw [show T'.corePair c = (Q.tube.corePair c).mapDiffeo Ξ from Knot.Link.ext fun j t => rfl,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Ξ hΞo]
  have hσ : ∀ y, (Q.surgery ∘ Ξ.symm) (Knot.stereoInv (D y)) = Q.surgery (Knot.stereoInv y) :=
    fun y => by
      rw [comp_apply, ← Knot.stereoExtend_stereoInv D,
        ← Knot.stereoExtendDiffeo_apply D hK hDK, Diffeomorph.symm_apply_apply]
  have hoffC : ∀ c, ∀ᶠ q in 𝓝ˢ box,
      drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q ∉ K := fun c =>
    eventually_nhdsSet_iff_forall.2 fun q hq =>
      (hK.isClosed.isOpen_compl.preimage (Q.continuous_drawnCoupon _ _)).mem_nhds fun h =>
        hKR h (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
  let Q' : GraphBraid P := { Q with
    tube := T'
    surgery := Q.surgery ∘ Ξ.symm
    isSurgeryMap := DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm Q.isSurgeryMap _
      hΞo.diffeomorph_symm hΞo T' fun _ _ => rfl
    coupon_eq := fun c => by
      filter_upwards [Q.coupon_eq c, hoffC c] with q hq hqK
      refine ⟨hq.1, ?_⟩
      conv_rhs => rw [← hDK _ hqK, hσ]
      exact hq.2
    arc := fun a => D ∘ Q.arc a
    isSpaceBox_arc := fun a => (Q.isSpaceBox_arc a).comp hDo
    arc_eq := fun a => by
      filter_upwards [Q.arc_eq a] with q hq
      exact ⟨fun i t e => hq.1 i t (D.injective ((hLfix i t).trans e)),
        hq.2.trans (hσ _).symm⟩ }
  exact ⟨Q', fun c => (hlk c).trans (isExact_framing hf c),
    fun a q hq => (hD _).trans (hHa a q hq)⟩

end FieldTheoryResults.SurgeryHQFT.GraphBraid

end
