/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Erase.Exists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Erase.Matrix
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Choice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Common
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Common
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Inserted

/-!
# The matrix of a coloured graph between surfaces

The matrix of a coloured graph with cut arcs between surfaces depends on the coloured upright graph
that it refines alone, not on the refinement, nor on the splittings of its colours.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.matOf_eq_of_refinement`: two refinements of a coloured graph
  have the same matrix.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- An arc below an uncut strand of a refinement without new coupons is attached at both ends. -/
theorem UprightGraph.Refinement.mem_range_leg {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}
    {Δ : UprightGraph V} {j : V.W → W.W} (F : Γ.toUpright.Refinement Δ j) (hF : Surjective F.coupon)
    {s : Γ.Strand} (hs : s.1.1 ∉ Γ.cut) (top : Bool) : F.arc s ∈ range (Δ.leg top) := by
  obtain ⟨⟨c, i⟩, rfl⟩ := (Γ.exists_legStrand_iff (e := !top)).2 fun h => (hs h).elim
  obtain ⟨c, rfl⟩ := hF c
  rw [Bool.not_not]
  exact ⟨_, (F.arc_leg top c i).symm⟩

namespace CutBordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C] {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {P : UprightBordism M N}
  {B B' B₁ B₂ : CutBordism M N} {f : Frame M R} {g : Frame N R}

theorem arcData_eq_of_surjective {F : B.upright.Refinement P} (hF : Surjective F.refines.coupon)
    (σ : B.Splits R) {r : P.graph.Arc} (s s' h h') :
    arcData F σ s (r := r) h = arcData F σ s' h' := by
  obtain rfl : s = s' := Subtype.ext ((F.refines.bijective_arc hF B.graph.isTied_toUpright).1
    (h.trans h'.symm))
  rfl

variable [Nonempty R.Label] [PathConnectedSpace X]
  (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)

include hdim

/-- A refinement of a graph each of whose arcs meets a coupon has the matrix of one without new
coupons. -/
theorem exists_surjective (hP : P.graph.IsTied) (F : B.upright.Refinement P) (D : B.Choice f g) :
    ∃ (B₁ : CutBordism M N) (F₁ : B₁.upright.Refinement P) (D₁ : B₁.Choice f g),
      Surjective F₁.refines.coupon ∧ B₁.matOf D₁ = B.matOf D := by
  obtain ⟨n, hn⟩ : ∃ n, B.graph.coupons = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hF : Surjective F.refines.coupon
    · exact ⟨B, F, D, hF, rfl⟩
    · obtain ⟨c, hc⟩ := not_forall.1 hF
      obtain ⟨e, he⟩ := UprightCobordism.Cutting.exists_isErasable hP F.cutting (c := c) hc
      obtain ⟨B₁, F₁, D₁, h, hlt, -⟩ := F.exists_erased he hc hdim D
      obtain ⟨B₂, F₂, D₂, hF₂, h₂⟩ := ih _ (hn ▸ hlt) F₁ D₁ rfl
      exact ⟨B₂, F₂, D₂, hF₂, h₂.trans h⟩

variable [IsAlgClosed k]

theorem matOf_eq_of_surjective {F₁ : B₁.upright.Refinement P} (h₁ : Surjective F₁.refines.coupon)
    {F₂ : B₂.upright.Refinement P} (h₂ : Surjective F₂.refines.coupon) {D₁ : B₁.Choice f g}
    {D₂ : B₂.Choice f g} (h : ∀ s₁ s₂ r e₁ e₂,
      arcData F₁ D₁.split s₁ (r := r) e₁ = arcData F₂ D₂.split s₂ e₂) :
    B₁.matOf D₁ = B₂.matOf D₂ := by
  let θ : B₂.upright.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B₁.upright.space.W :=
    F₂.toDiffeomorph.symm.trans F₁.toDiffeomorph
  have hθ : B₂.upright.space.orientation.IsPreserving B₁.upright.space.orientation θ :=
    F₁.isPreserving.comp (F₂.isPreserving.symm (by simp) _)
      (F₁.toDiffeomorph.mdifferentiable (by simp)) (F₂.toDiffeomorph.symm.mdifferentiable (by simp))
  have hv : ∀ v, θ (F₂.toDiffeomorph v) = F₁.toDiffeomorph v := fun v =>
    congrArg F₁.toDiffeomorph (F₂.toDiffeomorph.symm_apply_apply v)
  let F : B₁.upright.graph.Refinement B₂.upright.graph θ :=
    F₁.refines.comp (F₂.refines.symm h₂ B₂.graph.isTied_toUpright)
  have key : ∀ {j} (E : B₁.upright.graph.Refinement P.graph j), j = F₁.toDiffeomorph →
      Surjective E.coupon := by
    rintro _ E rfl
    rwa [Subsingleton.elim E F₁.refines]
  have hF : Surjective F.coupon := Surjective.of_comp (key (F.comp F₂.refines) (funext hv))
  exact matOf_eq_of_arcData hdim F₁ F₂ (θ := θ) hθ hv F hF fun s₁ s₂ _ r e₁ e₂ => h s₁ s₂ r e₁ e₂

/-- Refinements without new coupons have the same matrix if their tracks and splittings are the same
along the arcs outside a finite set. -/
theorem matOf_eq_of_notMem (hP : P.graph.IsTied) (A : Finset P.graph.Arc) :
    ∀ {B₁ B₂ : CutBordism M N} {F₁ : B₁.upright.Refinement P} {F₂ : B₂.upright.Refinement P}
      (_ : Surjective F₁.refines.coupon) (_ : Surjective F₂.refines.coupon) {D₁ : B₁.Choice f g}
      {D₂ : B₂.Choice f g} (_ : ∀ s₁ s₂ r e₁ e₂, r ∉ A →
        arcData F₁ D₁.split s₁ (r := r) e₁ = arcData F₂ D₂.split s₂ e₂),
      B₁.matOf D₁ = B₂.matOf D₂ := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact fun h₁ h₂ _ _ h => matOf_eq_of_surjective hdim h₁ h₂ fun s₁ s₂ r e₁ e₂ =>
      h s₁ s₂ r e₁ e₂ (Finset.notMem_empty r)
  | insert r A _ ih =>
    intro B₁ B₂ F₁ F₂ h₁ h₂ D₁ D₂ h
    by_cases hr : ∃ s₁ : {s : B₁.graph.Strand // s.1.1 ∉ B₁.graph.cut},
      ∃ s₂ : {s : B₂.graph.Strand // s.1.1 ∉ B₂.graph.cut},
        F₁.refines.arc s₁.1 = r ∧ F₂.refines.arc s₂.1 = r
    swap
    · refine ih h₁ h₂ fun s₁ s₂ r' e₁ e₂ hr' => h s₁ s₂ r' e₁ e₂ fun h' => ?_
      obtain rfl | h' := Finset.mem_insert.1 h'
      exacts [hr ⟨s₁, s₂, e₁, e₂⟩, hr' h']
    obtain ⟨s₁, s₂, e₁, e₂⟩ := hr
    obtain ⟨D, c, hc, he, ht⟩ := P.toUprightCobordism.exists_inserted hP (r := r) fun top =>
      e₁ ▸ F₁.refines.mem_range_leg h₁ s₁.2 top
    obtain ⟨D, rfl⟩ := P.exists_toCutting_eq D
    obtain ⟨D₀⟩ := D.bordism.nonempty_choice f g hdim
    have hδ : ∀ s : {s : D.graph.Strand // s.1.1 ∉ D.graph.cut},
        ∃ d : P.ArcData R (D.refinement.refines.arc s.1),
          (s.1 = D.graph.legStrand true (D.graph.first c) →
            ∀ s' h', d = arcData F₂ D₂.split s' h') ∧
          (s.1 ≠ D.graph.legStrand true (D.graph.first c) →
            (∀ s' h', d = arcData F₁ D₁.split s' h') ∧
            (D.refinement.refines.arc s.1 ∉ insert r A →
              ∀ s' h', d = arcData F₂ D₂.split s' h')) := fun s => by
      by_cases hs : s.1 = D.graph.legStrand true (D.graph.first c)
      · exact ⟨arcData F₂ D₂.split s₂ (e₂.trans ((ht s.1).2 ⟨true, hs.symm⟩).symm),
          fun _ _ _ => arcData_eq_of_surjective h₂ _ _ _ _ _, fun h' => (h' hs).elim⟩
      by_cases hs₁ : ∃ s' : {s : B₁.graph.Strand // s.1.1 ∉ B₁.graph.cut},
        F₁.refines.arc s'.1 = D.refinement.refines.arc s.1
      · obtain ⟨s', e'⟩ := hs₁
        exact ⟨arcData F₁ D₁.split s' e', fun h' => (hs h').elim, fun _ =>
          ⟨fun _ _ => arcData_eq_of_surjective h₁ _ _ _ _ _, fun hA s'' e'' =>
            h s' s'' _ e' e'' hA⟩⟩
      by_cases hs₂ : ∃ s' : {s : B₂.graph.Strand // s.1.1 ∉ B₂.graph.cut},
        F₂.refines.arc s'.1 = D.refinement.refines.arc s.1
      · obtain ⟨s', e'⟩ := hs₂
        exact ⟨arcData F₂ D₂.split s' e', fun h' => (hs h').elim, fun _ =>
          ⟨fun s'' e'' => (hs₁ ⟨s'', e''⟩).elim, fun _ _ _ =>
            arcData_eq_of_surjective h₂ _ _ _ _ _⟩⟩
      · exact ⟨arcData D.refinement D₀.split s rfl, fun h' => (hs h').elim, fun _ =>
          ⟨fun s'' e'' => (hs₁ ⟨s'', e''⟩).elim, fun _ s'' e'' => (hs₂ ⟨s'', e''⟩).elim⟩⟩
    choose δ hδ₂ hδ₁ using hδ
    obtain ⟨u, E, h', D', hD'⟩ := exists_recolour_arcData D.refinement f g δ
    let F' := (D.bordism.recolourRefinement u E h').comp D.refinement
    have hc' : c ∉ range F'.refines.coupon := fun h' => hc.le h' rfl
    obtain ⟨C₁, K₁, E₁, hE₁, -, hK₁, hd₁⟩ := F'.exists_erased (he true) hc' hdim D'
    obtain ⟨C₂, K₂, E₂, hE₂, -, hK₂, hd₂⟩ := F'.exists_erased (he false) hc' hdim D'
    refine (matOf_eq_of_surjective hdim h₁ (hK₁ hc) ?_).trans
      (hE₁.trans (hE₂.symm.trans (ih (hK₂ hc) h₂ ?_)))
    · intro s₁' s' r' e₁' e'
      obtain ⟨s, hs, hne, hd⟩ := hd₁ s' r' e'
      subst hs
      exact ((hδ₁ s hne).1 s₁' e₁').symm.trans ((hD' s).symm.trans hd.symm)
    · intro s' s₂' r' e' e₂' hr'
      obtain ⟨s, hs, hne, hd⟩ := hd₂ s' r' e'
      subst hs
      refine hd.trans ((hD' s).trans ?_)
      by_cases hst : s.1 = D.graph.legStrand true (D.graph.first c)
      · exact hδ₂ s hst s₂' e₂'
      · refine (hδ₁ s hst).2 (fun hA => ?_) s₂' e₂'
        obtain hA | hA := Finset.mem_insert.1 hA
        · obtain ⟨e, hes⟩ := (ht s.1).1 hA
          cases e
          exacts [hne hes.symm, hst hes.symm]
        · exact hr' hA

/-- **The matrix of a coloured graph between surfaces** is the same for all its refinements with cut
arcs and all splittings of their colours. -/
theorem matOf_eq_of_refinement (F : B.upright.Refinement P) (F' : B'.upright.Refinement P)
    (D : B.Choice f g) (D' : B'.Choice f g) : B'.matOf D' = B.matOf D := by
  have key : ∀ {P : UprightBordism M N} (_ : P.graph.IsTied) {B B' : CutBordism M N}
      (_ : B.upright.Refinement P) (_ : B'.upright.Refinement P) (D : B.Choice f g)
      (D' : B'.Choice f g), B'.matOf D' = B.matOf D := by
    intro P hP B B' F F' D D'
    obtain ⟨B₁, F₁, D₁, h₁, e₁⟩ := exists_surjective hdim hP F D
    obtain ⟨B₂, F₂, D₂, h₂, e₂⟩ := exists_surjective hdim hP F' D'
    have := Fintype.ofFinite P.graph.Arc
    exact e₂.symm.trans ((matOf_eq_of_notMem hdim hP Finset.univ h₂ h₁ fun _ _ r _ _ hr =>
      (hr (Finset.mem_univ r)).elim).trans e₁)
  have h := eq_of_refinement (fun B => B.matOf (B.nonempty_choice f g hdim).some)
    (fun hP F F' => key hP F F' _ _) F F'
  exact (key B'.graph.isTied_toUpright (.refl _) (.refl _) _ D').trans
    (h.trans (key B.graph.isTied_toUpright (.refl _) (.refl _) D _))

end CutBordism

end FurtherTheorems.GraphHQFT

end
