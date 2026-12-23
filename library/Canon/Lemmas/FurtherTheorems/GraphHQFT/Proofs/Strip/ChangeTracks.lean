/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeTracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnionWithEmpty
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Paths
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move

/-!
# Other tracks in a choice for the matrix

The tracks of the strata in a choice for the matrix of a coloured cobordism may be replaced by any
others.  Then the paths to the base point at the copies of the strata follow the new tracks, and the
colours change by the elements of the group between both.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.withTracks`: the choice with other tracks.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.turnTracks`: how the colours change.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.exists_sum_withTracks`: the state sum for other
  tracks.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT (Region)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

namespace GGraph

variable {P : GGraph X x} {p q : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
  (δ : P.Track q (.inr c)) (top : Bool) (i : Fin (P.graph.legs c top).length)

/-- The detour between two tracks of a coupon leads from one track of an arc on it to the other. -/
theorem trans_symm_leg :
    Path.Homotopic.Quotient.trans (γ.trans δ.symm) (leg δ top i) = leg γ top i :=
  (trans_leg (p := p) (q := q) _ δ top i).trans (congrArg (leg · top i) (trans_symm_trans γ δ))

theorem elem_leg_trans_symm :
    elem φ (p := p) (q := q) ((leg γ top i).trans (leg δ top i).symm) =
      elem φ (p := p) (q := q) (γ.trans δ.symm) :=
  congrArg (elem φ) (MappedGraph.eq_trans_symm (trans_symm_leg γ δ top i)).symm

end GGraph

namespace ColouredXGraph

variable {P : ColouredXGraph S φ} {p q q' : P.Point} {r : Fin P.graph.arcs}
  {ρ : P.Track q (.inl r)} {δ : P.Track q' (.inl r)} {ε : P.Track p (.inl r)} {m : G}

/-- The isomorphisms of the colours along tracks of an arc are composed. -/
theorem iso_trans_passIso {β : P.Detour q q'} (hβ : β.trans δ = ρ) {g : G}
    (hg : GGraph.elem φ β = g) (h : g * passDegree ε δ = m) :
    S.action.compIso h (P.colouring.iso β δ ρ hβ g hg) (passIso ε δ) =
      P.colouring.iso (ρ.trans ε.symm) ε ρ (trans_symm_trans_track ε ρ) m (by
        obtain rfl := MappedGraph.eq_trans_symm hβ
        rw [← h, ← hg]
        exact (GGraph.elem_trans_symm_mul φ _ _ _).symm) :=
  P.colouring.compIso_iso _ _ _ _ _ _ _

theorem passIso_end {U : γ.GCentre} (j : U ≅ P.colouring.colour ρ)
    (h₁ : passDegree δ ρ * passDegree ε δ = m) (h₂ : 1 * passDegree ε ρ = m) :
    S.action.compIso h₁ (j ≪≫ passIso δ ρ) (passIso ε δ) =
      S.action.compIso h₂ (S.action.oneIso rfl U) (j ≪≫ passIso ε ρ) := by
  obtain rfl : passDegree ε ρ = m := (one_mul _).symm.trans h₂
  rw [S.action.oneIso_compIso, S.action.iso_trans_compIso]
  exact congrArg (j ≪≫ ·) (iso_trans_passIso _ _ _)

end ColouredXGraph

namespace ColouredCobordism.Choice

section

variable {M N : ColouredSurface S φ} {P : ColouredCobordism M N} {a : Frame M} {b : Frame N}
  (d : P.Choice a b) (t : P.TrackSystem)

/-- The tracks of a choice. -/
def tracks : P.TrackSystem :=
  fun e => ⟨d.point e, d.track e⟩

/-- There are paths to the base point that follow given tracks. -/
theorem exists_path_track : ∃ η : ∀ q, Path (d.map.1.1 q) x,
    (∀ e, Path.Homotopic.Quotient.mk (η (P.graph.copy e)) = (GGraph.image d.map (t e).2).symm) ∧
      ∀ w ∉ range P.graph.copy, η w = d.path w := by
  classical
  choose δ hδ using fun e =>
    Path.Homotopic.Quotient.mk_surjective (GGraph.image d.map (t e).2).symm
  refine ⟨fun w => if h : w ∈ range P.graph.copy then
    (δ h.choose).cast (congrArg d.map.1.1 h.choose_spec.symm) rfl else d.path w, fun e => ?_,
      fun w hw => dif_neg hw⟩
  have h : P.graph.copy e ∈ range P.graph.copy := mem_range_self e
  refine (congrArg Path.Homotopic.Quotient.mk (dif_pos h)).trans ?_
  have key : ∀ e' (h : P.graph.copy e' = P.graph.copy e), Path.Homotopic.Quotient.mk
      ((δ e').cast (congrArg d.map.1.1 h.symm) rfl) = (GGraph.image d.map (t e).2).symm := by
    intro e' h
    obtain rfl := P.graph.copy_injective h
    exact hδ e'
  exact key _ h.choose_spec

variable {d t} {η : ∀ q, Path (d.map.1.1 q) x} (hη : ∀ e,
    Path.Homotopic.Quotient.mk (η (P.graph.copy e)) = (GGraph.image d.map (t e).2).symm)
  (h : ∀ w ∉ range P.graph.copy, η w = d.path w)

/-- **A choice with other tracks** and with paths that follow them. -/
def withTracks : P.Choice a b :=
  { d with
    path := η
    source := { d.source with
      path_eq := fun m w e t => by
        rw [h w fun ⟨c, hc⟩ => P.graph.copy_notMem_boundary c (hc ▸ e ▸ P.source.mem_boundary _)]
        exact d.source.path_eq m w e t }
    target := { d.target with
      path_eq := fun m w e t => by
        rw [h w fun ⟨c, hc⟩ => P.graph.copy_notMem_boundary c (hc ▸ e ▸ P.target.mem_boundary _)]
        exact d.target.path_eq m w e t }
    point := fun e => (t e).1
    track := fun e => (t e).2
    path_copy := hη }

/-- **The colours along the old tracks** are those along the new ones, changed by the elements
between both. -/
def turnTracks : (withTracks hη h).gdress.Turn d.gdress (f := id) (g := id)
    P.graph.legs_eq_map_id .inr (GGraph.between φ d.tracks t) fun _ => 1 where
  endOf_eq h := by rcases h <;> rfl
  mid _ r hr := by
    subst hr
    exact ColouredXGraph.passIso (t (.inl r)).2 (d.track (.inl r))
  near
    | .inl l => P.colouring.iso _ (GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2)
        (GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2) (GGraph.trans_symm_leg _ _ _ _) _ rfl
    | .inr _ => S.action.oneIso rfl _
  degree_eq h := by
    rcases h with l | m | n
    · exact (GGraph.elem_trans_symm_mul φ _ _ _).trans ((congrArg (· * _)
        (GGraph.elem_leg_trans_symm _ _ _ _).symm).trans (GGraph.elem_trans_symm_mul φ _ _ _)).symm
    · exact (GGraph.elem_trans_symm_mul φ _ _ _).trans (one_mul _).symm
    · exact (GGraph.elem_trans_symm_mul φ _ _ _).trans (one_mul _).symm
  iso_comp h := by
    rcases h with l | m | n
    · exact (ColouredXGraph.iso_trans_passIso _ _ _).trans
        (ColouredXGraph.iso_trans_passIso _ _ _).symm
    · exact ColouredXGraph.passIso_end _ _ _
    · exact ColouredXGraph.passIso_end _ _ _
  hom_comp c := P.colouring.hom_natural _ (t (.inr c)).2 (d.track (.inr c))
    (GGraph.trans_symm_trans _ _) _ rfl

include hη h in
/-- The paths that follow the new tracks differ from the old ones by loops with the elements between
the tracks. -/
theorem exists_loop : ∃ l : ↥P.graph.supportᶜ → Path x x,
    (∀ e, φ (.mk (l (P.graph.copy e))) = GGraph.between φ d.tracks t e) ∧
      (∀ q, (∀ e, q ≠ P.graph.copy e) → l q = .refl x) ∧
        ∀ q, ((d.path q).trans (l q)).Homotopic (η q) := by
  classical
  let l : ↥P.graph.supportᶜ → Path x x := fun q =>
    if ∃ e, q = P.graph.copy e then (d.path q).symm.trans (η q) else .refl x
  refine ⟨l, fun e => ?_, fun q hq => if_neg fun ⟨e, he⟩ => hq e he, fun q => ?_⟩
  · rw [show l (P.graph.copy e) = _ from if_pos ⟨e, rfl⟩]
    refine (GGraph.elem_of_differsBy (h := d.map) ⟨rfl, congrArg (fun t =>
      φ (.op (FundamentalGroup.fromPath t))) ?_⟩).symm
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (GGraph.image d.map (d.track e))
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, ← hη, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, d.path_copy, tracks, ← hδ, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  · by_cases hq : ∃ e, q = P.graph.copy e
    · rw [show l q = _ from if_pos hq]
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    · rw [show l q = _ from if_neg hq, h q fun ⟨e, he⟩ => hq ⟨e, he.symm⟩]
      exact ⟨.transRefl _⟩

end

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] {T : PointedEilenbergMacLaneOne G X x}
  {M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism M N} {a : Frame M}
  {b : Frame N} {hS : IsGCentreConstruction γ S} {R : Reps k γ} [Nonempty R.Label]
  (hR : IsStandard hS R) (hP : P.graph.IsTied) (ha : P.source.Fits a) (hb : P.target.Fits b)
  (d : P.Choice a b)

omit [Nonempty R.Label] in
/-- The weight of a dress with that of the states on the frames. -/
theorem isWeight_frozen_mul (E : Dress (Grading.GCentre.forget γ) P.graph P.tip) (j : b.State R)
    (i : a.State R) : d.region.IsWeight R fun χ s =>
      d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
        E.weight d.rises (Sum.elim (fun _ => false) fun _ => true)
          (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d.sheet χ s := by
  simp only [mul_assoc]
  exact .frozen_mul _ _ (.frozen_mul _ _ fun _ _ _ _ hχ hs =>
    E.weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c))

include hR hP ha hb

/-- **The state sum for other tracks**: the paths at the copies of the strata are changed by loops,
and the colours by the inverses of their elements. -/
theorem exists_sum_withTracks (t : P.TrackSystem) : ∃ (d' : P.Choice a b) (u : P.graph.Stratum → G)
    (l : ↥P.graph.supportᶜ → Path x x), d'.tracks = t ∧ d'.strips = d.strips ∧
      d'.rises = d.rises ∧ (∀ e, T.fundamentalGroupEquiv (.mk (l (P.graph.copy e))) = (u e)⁻¹) ∧
        (∀ q, (∀ e, q ≠ P.graph.copy e) → l q = .refl x) ∧ ∀ (j : b.State R) (i : a.State R),
      (d'.region.sum T.fundamentalGroupEquiv R fun χ s =>
        d'.region.frozen (.inr ∘ .inr) j.1 χ s * d'.region.frozen (.inr ∘ .inl) i.1 χ s *
          (d'.dress hS).weight d'.rises (Sum.elim (fun _ => false) fun _ => true)
            (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d'.sheet χ s) =
      (d.region.withMap d.region.graph d.map.1.1 fun q => (d.path q).trans (l q)).sum
        T.fundamentalGroupEquiv R fun χ s =>
          d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
            ((d.gdress.gauge u).toDress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true)
              (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d.sheet χ s := by
  obtain ⟨η, hη, h⟩ := d.exists_path_track t
  obtain ⟨l, hl, hl', hl''⟩ := exists_loop hη h
  refine ⟨withTracks hη h, fun e => (GGraph.between _ d.tracks t e)⁻¹, l, rfl, rfl, rfl,
    fun e => (hl e).trans (inv_inv _).symm, hl', fun j i => ?_⟩
  refine Eq.trans (congrArg ((withTracks hη h).region.sum T.fundamentalGroupEquiv R)
    (funext₂ fun χ s => congrArg (HMul.hMul _) ?_)) (Region.sum_withPath
      (P := d.region.withMap d.region.graph d.map.1.1 fun q => (d.path q).trans (l q)) (η := η)
        ((d.isRegular_region hP ha hb).withMap ?_ ?_) hR.isGFusion hR.categoryDim_ne_zero ?_ ?_)
  · rw [← (withTracks hη h).toDress_gdress hS]
    have := M.finite_marks.to_subtype
    have := N.finite_marks.to_subtype
    exact ((turnTracks hη h).toIso hS (fun _ => ⟨rfl, (Iso.refl_trans _).symm⟩) fun _ =>
      inv_mul_cancel _).weight_eq P.bijective_endOf hR.isGFusion R _ _ (fun _ => rfl)
        (fun _ _ => rfl) fun _ => rfl
  · exact (d.isRegular_region hP ha hb).graph_inter_subset
  · exact (d.isRegular_region hP ha hb).vertex_notMem
  · exact fun q _ _ _ => hl'' q
  · exact isWeight_frozen_mul d _ j i

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
