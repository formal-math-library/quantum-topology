/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Choice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Moved
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.OfUpright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Retrack
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Tracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Coupons
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cancel

/-!
# Tracks and splittings of the strands of a refinement

The strands of a graph with cut arcs that refines an upright graph have tracks and splittings of
their colours.  Along the arcs of the upright graph these are other tracks of the arcs, and
splittings of the colours of the arcs, moved along these tracks.  Refinements on the same lines with
the same tracks and splittings along the arcs have the same matrices.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.ArcData`: a track along an arc and a splitting.
* `FurtherTheorems.GraphHQFT.CutBordism.arcData`: those of a strand of a refinement.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.matOf_eq_of_arcData`: refinements on the same lines.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

theorem UprightGraph.Refinement.degree_trans_arcClass {V W : HQFT.Cobordism.{0} 2}
    {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W} (F : Γ'.Refinement Γ j)
    {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)
    (φ : FundamentalGroup.Concat X x ≃* G) {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r)
    (ρ : Path.Homotopic.Quotient x (g' (Γ'.front r' 1))) :
    degree φ (ρ.trans (F.arcClass hg hr)) = degree φ ρ := by
  rw [F.degree_eq hg φ hr ρ (ρ.trans (F.arcClass hg hr)), arcElem, between, quot_self, one_mul,
    inv_one, mul_one]

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

section Split

variable {a a' a'' : G} {A A' A'' : γ.GCentre}

theorem _root_.FurtherProofs.HQFTComparison.ColourSplit.ofIso_refl (D : ColourSplit R a A)
    (h : a = a) : D.ofIso h (Iso.refl A) = D := by
  cases D
  simp [ColourSplit.ofIso]

theorem _root_.FurtherProofs.HQFTComparison.ColourSplit.ofIso_ofIso (D : ColourSplit R a'' A'')
    (h : a = a') (h' : a' = a'') (θ : A ≅ A') (θ' : A' ≅ A'') :
    (D.ofIso h' θ').ofIso h θ = D.ofIso (h.trans h') (θ ≪≫ θ') := by
  unfold ColourSplit.ofIso
  congr 1
  exacts [funext fun l => (Category.assoc _ _ _).symm, funext fun l => Category.assoc _ _ _]

/-- Splittings of two colours that give the same splitting of a third one are the same. -/
theorem split_eq_of_compIso (T : GroupAction G γ.GCentre) {I : Type*} {q d : I → G} {i j : I}
    {d₁ d₂ : G} {U₁ U₂ U : γ.GCentre} (ha : a = 1) (h : a * q j = q i) (f : U₁ ≅ (T.F a).obj U₂)
    (θ : U₂ ≅ (T.F (q j)).obj U) {σ₁ : ColourSplit R d₁ U₁} {σ₂ : ColourSplit R d₂ U₂}
    {e₁ : d i = d₁} {e₂ : d j = d₂} (H : (⟨i, σ₁.ofIso e₁ (T.compIso h f θ).symm⟩ :
      Σ i, ColourSplit R (d i) ((T.F (q i)).obj U)) = ⟨j, σ₂.ofIso e₂ θ.symm⟩) (e : d₂ = d₁) :
    σ₂ = σ₁.ofIso e (f ≪≫ (T.isoId ha).app U₂).symm := by
  obtain rfl : i = j := congrArg Sigma.fst H
  have H := eq_of_heq (Sigma.mk.inj_iff.1 H).2
  subst ha
  rw [T.one_compIso] at H
  have H := congrArg (fun σ => σ.ofIso e₂.symm θ) H
  rw [ColourSplit.ofIso_ofIso, ColourSplit.ofIso_ofIso, Iso.self_symm_id,
    ColourSplit.ofIso_refl] at H
  rw [← H]
  congr 1
  ext
  simp [GroupAction.isoId, GroupAction.congrIso]

end Split

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ}

variable (R) in
/-- **A track along an arc** with a splitting of the colour of the arc, moved along this track. -/
abbrev UprightBordism.ArcData (P : UprightBordism M N) (r : P.graph.Arc) :=
  Σ ρ : Path.Homotopic.Quotient x (P.map (P.graph.front r 1)), ColourSplit R
    (UprightGraph.degree φ ρ) (((Crossing.structure' hγ.anchor cr).action.F
      (quot φ ρ (P.colouring.track r))).obj (P.colouring.colour r))

namespace CutBordism

variable {B : CutBordism M N} {P : UprightBordism M N}

/-- **The track and the splitting of a strand** of a refinement, along the arc on which it runs. -/
def arcData (F : B.upright.Refinement P) (σ : B.Splits R)
    (s : {s : B.graph.Strand // s.1.1 ∉ B.graph.cut}) {r : P.graph.Arc}
    (h : F.refines.arc s.1 = r) : P.ArcData R r :=
  ⟨(B.upright.colouring.track s.1).trans (F.refines.arcClass F.agree h),
    (σ s).ofIso ((F.refines.degree_trans_arcClass F.agree φ h _).trans
      (B.colouring.degree_mk s.1)) (F.refines.arcIso F.agree F.colouringIso.iso h).symm⟩

variable {B' B₁ B₂ : CutBordism M N} {f : Frame M R} {g : Frame N R}

/-- There are choices with given splittings. -/
theorem exists_choice [PathConnectedSpace X] (B : CutBordism M N) (f : Frame M R) (g : Frame N R)
    (σ : B.Splits R) : ∃ D : B.Choice f g, D.split = σ := by
  choose η h₀ h₁ h₂ using B.exists_path f g
  exact ⟨⟨σ, η, fun m h => h₀ _ m rfl, fun m h => h₁ _ m rfl, fun v => h₂ _ v rfl⟩, rfl⟩

open UprightGraph.Refinement

section Strands

variable (F : B'.upright.Refinement B.upright) (hR : Surjective F.refines.coupon)
  (h₁ : ∀ r, (B'.upright.colouring.track r).trans (F.refines.arcClass F.agree rfl) =
    B.upright.colouring.track (F.refines.arc r))

include hR in
/-- **A refinement without new coupons and with the same tracks of the strands** has the same
matrices, for splittings that correspond. -/
theorem matOf_eq_of_strandTrack [Nonempty R.Label] [IsAlgClosed k] [PathConnectedSpace X]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {D : B.Choice f g} {D' : B'.Choice f g}
    (h : ∀ r' r (hr : F.refines.arc r'.1 = r.1), ∃ e, D.split r = (D'.split r').ofIso e
      (strandIso (Γ := B.graph) (Δ := B'.graph) F.colouringIso h₁ hr).symm) :
    B'.matOf D' = B.matOf D := by
  have key : ∀ {y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient z y),
      (p.trans q.symm).trans q = p := fun p q => by simp [Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨τ, hτ, -⟩ := F.refines.injective_coupon.exists_extend
    (P := fun c => Path.Homotopic.Quotient x
      (B'.upright.map (B'.upright.graph.couponFront c (unitHalf, unitHalf))))
    (fun c => (B.upright.colouring.couponTrack c).trans (F.refines.couponClass F.agree c).symm)
    fun c hc => (hc (hR c)).elim
  choose T hT using fun c => Path.Homotopic.Quotient.mk_surjective (τ c)
  let F' : (B'.withCouponTracks T).upright.Refinement B.upright :=
    (B'.recolourRefinement _ _ _).comp F
  have h₁' : ∀ r, ((B'.withCouponTracks T).upright.colouring.track r).trans
      (F'.refines.arcClass F'.agree rfl) = B.upright.colouring.track (F'.refines.arc r) := fun r =>
    (congrArg (Path.Homotopic.Quotient.trans _) (arcClass_refl_comp F.agree r)).trans (h₁ r)
  have h₂' : ∀ c, ((B'.withCouponTracks T).upright.colouring.couponTrack
      (F'.refines.coupon c)).trans (F'.refines.couponClass F'.agree c) =
        B.upright.colouring.couponTrack c := fun c =>
    (congrArg (Path.Homotopic.Quotient.trans _) (couponClass_refl_comp F.agree c)).trans
      ((congrArg (Path.Homotopic.Quotient.trans · _) ((hT _).trans (hτ c))).trans (key _ _))
  obtain ⟨D'', hD⟩ := (B'.withCouponTracks T).exists_choice f g D'.split
  rw [← B'.matOf_withCouponTracks T hdim hD]
  refine matOf_eq_of_track F' hR h₁' h₂' hdim (funext fun r => ?_)
  have hr := arc_part_strand (Γ := B.graph) (Δ := B'.graph) hR r.1
  have hs : strandIso (Γ := B.graph) (Δ := B'.graph) F'.colouringIso h₁' hr =
      strandIso (Γ := B.graph) (Δ := B'.graph) F.colouringIso h₁ hr :=
    (congrArg (· ≪≫ _) (arcIso_comp agree_refl F.agree F'.agree
      (B'.colouring.couponTracksIso T).iso F.colouringIso.iso rfl hr)).trans
        (((Crossing.structure' hγ.anchor cr).action.compIso_trans_isoId
          (arcElem_refl (Γ := B'.graph.toUpright) (g := B'.graph.uprightMap B'.map) φ _) _ _ _ _
            _).trans ((congrArg (· ≪≫ _) (Iso.symm_self_id _)).trans (Iso.refl_trans _)))
  obtain ⟨e, he⟩ := h ((F.refines.part hR).whole r) r hr
  refine he.trans (Eq.trans ?_ (congrArg (fun σ : B'.Splits R =>
    (σ ((F.refines.part hR).whole r)).ofIso e (strandIso (Γ := B.graph) (Δ := B'.graph)
      F'.colouringIso h₁' hr).symm) hD).symm)
  exact congrArg (fun θ => ColourSplit.ofIso e (Iso.symm θ) _) hs.symm

end Strands

/-- **Refinements on the same lines** with the same tracks and splittings along the arcs have the
same matrices. -/
theorem matOf_eq_of_arcData [Nonempty R.Label] [IsAlgClosed k] [PathConnectedSpace X]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (F₁ : B₁.upright.Refinement P)
    (F₂ : B₂.upright.Refinement P) {θ : B₂.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B₁.space.W}
    (hθ : B₂.space.orientation.IsPreserving B₁.space.orientation θ)
    (hR : ∀ v, θ (F₂.toDiffeomorph v) = F₁.toDiffeomorph v)
    (F : B₁.graph.toUpright.Refinement B₂.graph.toUpright θ) (hF : Surjective F.coupon)
    {D₁ : B₁.Choice f g} {D₂ : B₂.Choice f g}
    (h : ∀ s₁ s₂ (_ : F.arc s₁.1 = s₂.1) r h₁ h₂,
      arcData F₁ D₁.split s₁ (r := r) h₁ = arcData F₂ D₂.split s₂ h₂) :
    B₁.matOf D₁ = B₂.matOf D₂ := by
  obtain ⟨K, rfl, rfl⟩ := F₁.exists_cancel F₂ θ hθ hR F
  obtain rfl := Subsingleton.elim F K.refines
  have h₁ : ∀ s, (B₁.upright.colouring.track s).trans (K.refines.arcClass K.agree rfl) =
      B₂.upright.colouring.track (K.refines.arc s) := fun s => by
    by_cases hs : s.1.1 ∈ B₁.graph.cut
    · exact track_trans_arcClass K s hs
    · have H := congrArg Sigma.fst
        (h ⟨s, hs⟩ ⟨_, mt (K.refines.mem_cut_arc_iff hF).1 hs⟩ rfl _ rfl rfl)
      refine trans_right_cancel (γ := F₂.refines.arcClass F₂.agree rfl) ?_
      exact ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans
        (congrArg _ (arcClass_trans K.agree F₂.agree (K.comp F₂).agree rfl rfl))).trans H
  refine matOf_eq_of_strandTrack K hF h₁ hdim fun r' r hr => ?_
  have e : B₂.colouring.degree r.1 = B₁.colouring.degree r'.1 :=
    (B₂.colouring.degree_mk r.1).symm.trans ((congrArg (UprightGraph.degree φ)
      (track_trans (Γ := B₂.graph) (Δ := B₁.graph) h₁ hr)).symm.trans
        ((K.refines.degree_trans_arcClass K.agree φ hr _).trans (B₁.colouring.degree_mk r'.1)))
  have e₁ := ((K.comp F₂).refines.degree_trans_arcClass (K.comp F₂).agree φ
    (congrArg F₂.refines.arc hr) _).trans (B₁.colouring.degree_mk r'.1)
  refine ⟨e, split_eq_of_compIso (Crossing.structure' hγ.anchor cr).action
    (q := fun ρ => quot φ ρ (P.colouring.track (F₂.refines.arc r.1)))
    (d := UprightGraph.degree φ) (arcElem_eq_one (Γ := B₂.graph) (Δ := B₁.graph) h₁ hr)
    (arcElem_mul K.agree F₂.agree (K.comp F₂).agree φ hr rfl _ _ _)
    (K.refines.arcIso K.agree K.colouringIso.iso hr)
    (F₂.refines.arcIso F₂.agree F₂.colouringIso.iso rfl)
    (e₁ := e₁) (Eq.trans ?_ (h r' r hr _ (congrArg F₂.refines.arc hr) rfl)) e⟩
  exact Sigma.ext rfl (heq_of_eq (congrArg (fun θ => (D₁.split r').ofIso e₁ (Iso.symm θ))
    (arcIso_comp K.agree F₂.agree (K.comp F₂).agree K.colouringIso.iso F₂.colouringIso.iso hr
      rfl).symm))

/-- **A refinement gets any given tracks and splittings along the arcs.** -/
theorem exists_recolour_arcData [PathConnectedSpace X] (F : B.upright.Refinement P) (f : Frame M R)
    (g : Frame N R) (δ : ∀ s : {s : B.graph.Strand // s.1.1 ∉ B.graph.cut},
      P.ArcData R (F.refines.arc s.1)) :
    ∃ (u : B.graph.Colouring _ φ B.map) (E : _) (h : _) (D : (B.recolour u E h).Choice f g),
      ∀ s, arcData ((B.recolourRefinement u E h).comp F) D.split s rfl = δ s := by
  have key : ∀ {y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient z y),
      (p.trans q.symm).trans q = p := fun p q => by simp [Path.Homotopic.Quotient.trans_assoc]
  classical
  obtain ⟨u, h₁, -, ⟨E⟩⟩ := B.colouring.exists_iso (fun s => if hs : s.1.1 ∈ B.graph.cut then
    B.upright.colouring.track s else (δ ⟨s, hs⟩).1.trans (F.refines.arcClass F.agree rfl).symm)
      B.upright.colouring.couponTrack
  have h r (hr : r.1.1 ∈ B.graph.cut) : (u.strandTrack r).Homotopic (B.colouring.strandTrack r) :=
    Path.Homotopic.Quotient.eq.1 ((congrFun h₁ r).trans (dif_pos hr))
  let F' := (B.recolourRefinement u E h).comp F
  have hρ s : (δ s).1 = ((B.recolour u E h).upright.colouring.track s.1).trans
      (F'.refines.arcClass F'.agree rfl) :=
    ((congrArg (Path.Homotopic.Quotient.trans _) (arcClass_refl_comp F.agree s.1)).trans
      ((congrArg (Path.Homotopic.Quotient.trans · _) ((congrFun h₁ s.1).trans
        (dif_neg s.2))).trans (key _ _))).symm
  have key₁ : ∀ {r} (d : P.ArcData R r) {ρ} (_ : d.1 = ρ), ∃ σ, d = ⟨ρ, σ⟩ := by
    rintro r d _ rfl
    exact ⟨_, rfl⟩
  choose σ hσ using fun s => key₁ (δ s) (hρ s)
  obtain ⟨D, hD⟩ := (B.recolour u E h).exists_choice f g fun s => (σ s).ofIso
    ((F'.refines.degree_trans_arcClass F'.agree φ rfl _).trans
      ((B.recolour u E h).colouring.degree_mk s.1)).symm
    (F'.refines.arcIso F'.agree F'.colouringIso.iso rfl)
  have key₂ : ∀ {a a' : G} {A A' : γ.GCentre} (σ : ColourSplit R a A) (h : a' = a) (θ : A' ≅ A),
      (σ.ofIso h θ).ofIso h.symm θ.symm = σ := fun σ h θ => by
    rw [ColourSplit.ofIso_ofIso, Iso.symm_self_id, ColourSplit.ofIso_refl]
  refine ⟨u, E, h, D, fun s => Eq.trans ?_ (hσ s).symm⟩
  exact Sigma.ext rfl (heq_of_eq ((congrArg (fun τ : (B.recolour u E h).Splits R =>
    (τ s).ofIso _ (F'.refines.arcIso F'.agree F'.colouringIso.iso rfl).symm) hD).trans
      (key₂ _ _ _)))

end CutBordism

end FurtherTheorems.GraphHQFT

end
