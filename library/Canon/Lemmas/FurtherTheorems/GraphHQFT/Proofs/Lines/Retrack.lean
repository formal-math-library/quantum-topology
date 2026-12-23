/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Recolour
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.BordismComp

/-!
# Refinements with the tracks of the graph

A refinement without new coupons gets the tracks of the graph if its colours are replaced by
isomorphic ones.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.exists_iso`: a colouring has any other tracks.
* `FurtherTheorems.GraphHQFT.CutBordism.exists_recolour`: a refinement without new coupons gets the
  tracks of the graph.
-/

open Set Function CategoryTheory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open UprightGraph.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

namespace UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  {F : Γ'.Refinement Γ j} {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)

theorem arcClass_refl_comp (r : Γ'.Arc) :
    ((refl Γ').comp F).arcClass (r' := r) hg rfl = F.arcClass hg rfl :=
  (arcClass_trans agree_refl hg hg rfl rfl).symm.trans ((congrArg
    (Path.Homotopic.Quotient.trans · _) (arcClass_refl r)).trans
      (Path.Homotopic.Quotient.refl_trans _))

theorem couponClass_refl_comp (c : Γ.Coupon) :
    ((refl Γ').comp F).couponClass hg c = F.couponClass hg c :=
  (couponClass_trans agree_refl hg hg c).symm.trans ((congrArg
    (Path.Homotopic.Quotient.trans · _) (couponClass_refl _)).trans
      (Path.Homotopic.Quotient.refl_trans _))

end UprightGraph.Refinement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A colouring has any other tracks**, up to an isomorphism of the colours. -/
theorem CutGraph.Colouring.exists_iso {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}
    {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g)
    (ρ : ∀ r, Path.Homotopic.Quotient x (Γ.uprightMap g (Γ.toUpright.front r 1)))
    (τ : ∀ c, Path.Homotopic.Quotient x
      (Γ.uprightMap g (Γ.toUpright.couponFront c (unitHalf, unitHalf)))) :
    ∃ u' : Γ.Colouring S φ g, u'.toUpright.track = ρ ∧ u'.toUpright.couponTrack = τ ∧
      Nonempty ((UprightGraph.Refinement.refl Γ.toUpright).ColouringIso agree_refl u'.toUpright
        u.toUpright) := by
  let F := UprightGraph.Refinement.refl Γ.toUpright
  obtain ⟨u', h⟩ := exists_toUpright_eq (F.colouring agree_refl u.toUpright ρ τ fun _ => Iso.refl _)
  exact ⟨u', h ▸ rfl, h ▸ rfl, h ▸ ⟨F.colouringIso agree_refl u.toUpright ρ τ fun _ => Iso.refl _⟩⟩

namespace CutBordism

variable {M N : LabelledSurface S φ} {B B' : CutBordism M N} (F : B'.upright.Refinement B.upright)

/-- The tracks of cut strands are the same. -/
theorem track_trans_arcClass (r : B'.graph.Strand) (h : r.1.1 ∈ B'.graph.cut) :
    (B'.upright.colouring.track r).trans (F.refines.arcClass F.agree rfl) =
      B.upright.colouring.track (F.refines.arc r) := by
  obtain ⟨i, rfl⟩ : ∃ i, B'.strandAt i = r := ⟨_, B'.strandAt_mark r h⟩
  have key : ∀ {r : B.graph.Strand} (hr : F.refines.arc (B'.strandAt i) = r), r = B.strandAt i →
      (B'.upright.colouring.track (B'.strandAt i)).trans (F.refines.arcClass F.agree hr) =
        B.upright.colouring.track r := by
    rintro _ hr rfl
    exact (congrArg (Path.Homotopic.Quotient.trans · _) (B'.markTrack_trans i).symm).trans
      ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans ((congrArg _
        (UprightCobordism.tileClass_trans F.refines F.place_eq F.agree i)).trans
          (B.markTrack_trans i)))
  exact key rfl (UprightCobordism.arc_arcAt F.refines F.place_eq i)

/-- **A refinement without new coupons** gets the tracks of the graph. -/
theorem exists_recolour (hR : Surjective F.refines.coupon) :
    ∃ (u : B'.graph.Colouring S φ B'.map) (E : _) (h : _)
      (G : (B'.recolour u E h).upright.Refinement B.upright), Surjective G.refines.coupon ∧
      (∀ r, ((B'.recolour u E h).upright.colouring.track r).trans (G.refines.arcClass G.agree rfl) =
        B.upright.colouring.track (G.refines.arc r)) ∧
      ∀ c, ((B'.recolour u E h).upright.colouring.couponTrack (G.refines.coupon c)).trans
        (G.refines.couponClass G.agree c) = B.upright.colouring.couponTrack c := by
  have key : ∀ {y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient z y),
      (p.trans q.symm).trans q = p := fun p q => by simp [Path.Homotopic.Quotient.trans_assoc]
  have key' : ∀ {y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      (p.trans q).trans q.symm = p := fun p q => by simp [Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨τ, hτ, -⟩ := F.refines.injective_coupon.exists_extend
    (P := fun c => Path.Homotopic.Quotient x
      (B'.upright.map (B'.upright.graph.couponFront c (unitHalf, unitHalf))))
    (fun c => (B.upright.colouring.couponTrack c).trans (F.refines.couponClass F.agree c).symm)
    fun c hc => (hc (hR c)).elim
  obtain ⟨u, h₁, h₂, ⟨E⟩⟩ := B'.colouring.exists_iso (fun r => (B.upright.colouring.track
    (F.refines.arc r)).trans (F.refines.arcClass F.agree rfl).symm) τ
  have h r (hr : r.1.1 ∈ B'.graph.cut) : (u.strandTrack r).Homotopic (B'.colouring.strandTrack r) :=
    Path.Homotopic.Quotient.eq.1 ((congrFun h₁ r).trans ((congrArg
      (Path.Homotopic.Quotient.trans · _) (track_trans_arcClass F r hr).symm).trans (key' _ _)))
  refine ⟨u, E, h, (B'.recolourRefinement u E h).comp F, hR, fun r => ?_, fun c => ?_⟩
  · refine (congrArg (Path.Homotopic.Quotient.trans _) (arcClass_refl_comp F.agree r)).trans ?_
    exact (congrArg (Path.Homotopic.Quotient.trans · _) (congrFun h₁ r)).trans (key _ _)
  · refine (congrArg (Path.Homotopic.Quotient.trans _) (couponClass_refl_comp F.agree c)).trans ?_
    exact (congrArg (Path.Homotopic.Quotient.trans · _) ((congrFun h₂ _).trans (hτ c))).trans
      (key _ _)

end CutBordism

end FurtherTheorems.GraphHQFT

end
