/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Signs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Near
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Paths
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Sign
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Strand

/-!
# The state sum of a coloured graph without one coupon

A coupon with one slot is erased, and its morphism is composed with that of the coupon next to it.
The state sum of the exterior stays.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value_without`: the state sum without the coupon.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} {D : Fin P.graph.coupons}
  {e : Bool} {h : P.graph.IsErasable D e} {g : C(↥h.erase.supportᶜ, X)}
  {u : h.erase.Colouring (Crossing.structure' hγ.anchor cr) φ g}
  {V : HQFT.Cobordism.{0} 2} {Δ : UprightGraph V} {j : V.W → P.space.W}
  {E : P.graph.toUpright.Refinement Δ j} {hD : D ∉ range E.coupon} {g₀ : C(↥Δ.supportᶜ, X)}
  {hg₀ : UprightGraph.Refinement.Agree j (P.graph.uprightMap P.map) g₀}
  {u₀ : Δ.Colouring φ g₀ (Crossing.structure' hγ.anchor cr)}
  {κ : E.ColouringIso hg₀ P.colouring.toUpright u₀}
  {hg : UprightGraph.Refinement.Agree id (P.graph.uprightMap P.map) (h.erase.uprightMap g)}
  {hg₁ : UprightGraph.Refinement.Agree j (h.erase.uprightMap g) g₀}
  (hu : u.toUpright = h.colouring hg E hD hg₁ κ)

include hu

omit [IsAdditiveSpherical k C] in
/-- The old strands keep their degrees. -/
theorem degree_oldStrand : (fun r => P.colouring.degree (h.oldStrand r)) = u.degree :=
  funext fun r => (P.colouring.degree_mk _).symm.trans
    ((h.refinement.degree_trans_arcClass hg φ (h.arc_oldStrand r) _).symm.trans
      ((congrArg (fun w => UprightGraph.degree φ (w.track r)) hu).symm.trans (u.degree_mk r)))

omit [IsAdditiveSpherical k C] in
/-- The paths to the base point at the corners stay. -/
theorem homotopic_cornerPath (hg' : ∀ q, P.map q = g (h.offErase q)) (v : h.erase.Corner) :
    (u.cornerPath v).Homotopic ((P.colouring.cornerPath (h.oldCorner v)).cast
      ((congrArg g (Subtype.ext (h.corner_oldCorner v).symm)).trans (hg' _).symm) rfl) :=
  h.homotopic_cornerPath hg' hg P.colouring u
    (fun r => congrArg (fun w : h.erase.toUpright.Colouring φ (h.erase.uprightMap g) _ =>
      w.track r) hu)
    (fun c => congrArg (fun w : h.erase.toUpright.Colouring φ (h.erase.uprightMap g) _ =>
      w.couponTrack c) hu) v

omit hu [IsAdditiveSpherical k C] in
variable (u) in
include u in
/-- **The collar at a squeezed coupon** is oriented as the manifold. -/
theorem isLocalCycleAt_collar {K : P.graph.Squeeze D} {T : Type}
    {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (g q) x}
    {hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W} {N : (P.erased h f η).Model}
    (F : (P.insertion K h η hf).Filling N) (hE : (P.erased h f η).IsRegular)
    {z : slotPattern.Space} (hz : F.place z ∉ F.tube.rim) :
    Manifold.IsLocalCycleAt P.space.orientation.toOrientation
      (AlgebraicTopology.singularChainPush 3 F.place (slotPattern.collarSystem id).chain)
        (F.place z) := by
  obtain ⟨A, -⟩ := hE.exists_system φ
  obtain ⟨a, ha, haf⟩ := A.exists_faceMapping_eq hE.isProper (.inl (h.changed 0))
  have key : A.system.outgoing a = (decide ((0 : ℕ) < 2) != !e) :=
    outgoing_cellFace (P.without h u) (f := f) (η := η) A h.slot.1 (!e) h.slot.2 0 ha haf
  refine F.isLocalCycleAt A hE ha haf (key.trans ?_) hz
  cases e <;> rfl

omit hu in
theorem homotopic_cast_left {a b c : X} {p q : Path a b} (h : p.Homotopic q) (hc : c = a) :
    (p.cast hc rfl).Homotopic (q.cast hc rfl) := by
  subst hc
  exact h

open scoped Classical in
/-- **The state sum without one coupon.** -/
theorem value_without [Nonempty R.Label] (hq : categoryDim k (R.S 1) ≠ 0)
    (he : cond e (P.colouring.inElem (P.graph.keep D h.slot.1) h.slot.2)
        (P.colouring.outElem (P.graph.keep D h.slot.1) h.slot.2) =
      cond e (P.colouring.outElem D ⟨0, P.graph.size_pos D⟩)
        (P.colouring.inElem D ⟨0, P.graph.size_pos D⟩))
    {Q : P.Splits R} {Q₁ : (P.without h u).Splits R}
    (hQ : ∀ r hr hr', Q ⟨h.oldStrand r, hr⟩ ≍ Q₁ ⟨r, hr'⟩) {n : P.CutSlits R}
    {n₁ : (P.without h u).CutSlits R} (hn : ∀ r hr hr', n (h.oldStrand r) hr ≍ n₁ r hr')
    {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)}
    (hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {η₀ : ∀ q, Path (P.map q) x}
    {η : ∀ q, Path (g q) x} (hP : (P.region f η₀).IsRegular)
    (hE : ((P.without h u).region f η).IsRegular) (hg' : ∀ q, P.map q = g (h.offErase q))
    (h₀ : ∀ v, (η₀ ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (P.colouring.cornerPath v))
    (h₁ : ∀ v, (η ⟨h.erase.corner v, h.erase.corner_mem v⟩).Homotopic (u.cornerPath v))
    (hη : ∀ t l (q : ↥P.graph.supportᶜ), q.1 = f t (stdSimplex.vertex l) →
      (η (h.offErase q)).Homotopic ((η₀ q).cast (hg' q).symm rfl))
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly f Φ) :
    (P.without h u).value Q₁ n₁ f η Φ = P.value Q n f η₀ Φ := by
  obtain ⟨K⟩ := P.graph.nonempty_squeeze h.size_eq
  obtain ⟨η', hway, hstay⟩ := K.exists_path h hg' η₀ η
  have hE' : (P.erased h f η').IsRegular :=
    show (((P.without h u).region f η).withMap h.erase.support g η').IsRegular from
      hE.withMap hE.graph_inter_subset hE.vertex_notMem
  have hS := P.isRegular_squeezed K h η' hP
  have hway' : ∀ i l, (η₀ ⟨_, hP.vertex_notMem i l⟩).Homotopic
    ((((K.way h (h.offErase ⟨_, hP.vertex_notMem i l⟩)).map g.continuous).trans
      (η' _)).cast (hg' _) rfl) := fun i l => hway _
  have hΨ : (P.region f η₀).IsWeight R fun χ s => Φ χ s * P.weight Q n χ s :=
    fun χ χ' s s' hχ hs => congrArg₂ (· * ·)
      (hΦ (fun t => hχ (.inr t)) fun t => hs (.inr t)) (P.isWeight_weight n _ η₀ hχ hs)
  obtain ⟨N⟩ := hE'.nonempty_model
  obtain ⟨F⟩ := (P.insertion K h η' hf).nonempty_filling N hE'
  obtain ⟨T', hT'⟩ := hS.exists_system φ
  choose d hd using fun i m => hE'.exists_isSideDegree φ i m
  obtain ⟨M, hM, hM₁, hM'⟩ := P.exists_slits_eq h u (CutGraph.IsErasable.colour_eq hu)
    (degree_oldStrand hu) hQ hn
  have he' : cond (!e) (P.colouring.outElem (P.graph.keep D h.slot.1) h.slot.2)
      (P.colouring.inElem (P.graph.keep D h.slot.1) h.slot.2) =
      cond e (P.colouring.outElem D ⟨0, P.graph.size_pos D⟩)
        (P.colouring.inElem D ⟨0, P.graph.size_pos D⟩) := (Bool.cond_not ..).trans he
  have hup := P.isSideDegree_upperSlit hP.isProper h₀ (P.graph.keep D h.slot.1) (!e) h.slot.2
  rw [show P.graph.strand (P.graph.sideArc (P.graph.keep D h.slot.1) (!e) h.slot.2) (!e) =
    P.graph.legStrand e (P.graph.first D) from Eq.trans (by cases e <;> rfl) h.legStrand_slot]
    at hup
  refine Eq.trans ?_ ((F.sum_eq hE' hS hγ hq T' hT' (fun z hz => ?_) hd (Ψ₀ := fun χ s =>
    Φ χ s * (P.without h u).weight Q₁ n₁ χ s) ?_ ?_).symm.trans
      (P.sum_squeezed K h η' hP hg' hway' hγ hq hΨ))
  · have key : ∀ (v : ↥P.graph.supportᶜ) (q : ↥h.erase.supportᶜ) (hv : q = h.offErase v),
        (∀ t, K.map t v = v) →
        (η' q).Homotopic ((η₀ v).cast ((congrArg g hv).trans (hg' v).symm) rfl) := by
      rintro v _ rfl
      exact hstay v
    refine value_eq_of_homotopic (P := P.without h u) (η := η') hE' hq (fun v => ?_)
      (fun q t l hq => ?_) hΦ
    · refine (key ⟨_, P.graph.corner_mem (h.oldCorner v)⟩ _
        (Subtype.ext (h.corner_oldCorner v).symm) fun t => ?_).trans
          ((homotopic_cast_left (h₀ (h.oldCorner v)) _).trans
            ((homotopic_cornerPath hu hg' v).symm.trans (h₁ v).symm))
      exact (congrArg (K.map t) (h.corner_oldCorner v)).trans
        ((K.map_corner h t v).trans (h.corner_oldCorner v).symm)
    · have hv : f t (stdSimplex.vertex l) ∈ P.graph.supportᶜ := hP.vertex_notMem (.inr t) l
      obtain rfl : q = h.offErase ⟨_, hv⟩ := Subtype.ext hq
      exact (key ⟨_, hv⟩ _ rfl fun s => K.map_boundary s (hf t _)).trans (hη t l ⟨_, hv⟩ rfl).symm
  · exact isLocalCycleAt_collar u F hE' hz
  · exact fun χ χ' s s' hχ hs => hΨ hχ hs
  · intro χ s hlabel hstate c hχ hs
    refine P.norm_mul_local h K u F (CutGraph.IsErasable.colour_eq hu) ?_ hM hM' hE' hΦ c hχ _
      fun κ₁ hz => ?_
    · refine fun c hc => CutGraph.IsErasable.inputs_eq hu fun i hi => hc ?_
      exact (P.graph.keep D).injective (Subtype.ext (congrArg Sigma.fst
        (P.graph.toUpright.injective_leg (!e) (hi.trans h.legStrand_slot.symm))))
    · refine norm_mul_nearWeight F hE' hu hq he (hM κ₁) ?_ ?_ c ?_ ?_ ?_ hχ hs hz
      · exact (Finset.sum_congr rfl fun κ _ => by rw [hM₁]; rfl).trans (Q ⟨_, _⟩).sum_p_q
      · exact tubeDeg_bottom hP hg' hway' (P.isSideDegree_leg hP.isProper h₀ D e _)
          (he' ▸ P.isSideDegree_leg hP.isProper h₀ (P.graph.keep D h.slot.1) (!e) h.slot.2)
      · exact fun i l => tubeDeg_changed hE' hT' (hd _ l)
      · exact fun κ => (congrArg (fun m => m.hi.1) (hM₁ κ₁ κ)).trans
          (((Q ⟨_, _⟩).deg_hi κ).trans (tubeDeg_nearCell hP hg' hway' (o := false) (b := !e)
            (by simp) hup).symm)
      · exact tubeDeg_nearCell hP hg' hway' (o := false) (b := !e) (by simp)
          (he' ▸ P.isSideDegree_cut hP.isProper h₀ (P.graph.keep D h.slot.1) (!e) h.slot.2)

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
