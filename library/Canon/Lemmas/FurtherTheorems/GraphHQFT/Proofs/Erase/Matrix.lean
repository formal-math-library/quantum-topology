/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Erase.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Composite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Erased
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Strand

/-!
# The matrix of a graph without an inserted coupon

A coloured graph with cut arcs between surfaces refines an upright graph.  When an inserted coupon
is erased, its matrix stays, and so do the tracks and splittings of the other strands.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.matOf_erased`: the matrix, if the tracks of the
  erased coupon and the coupon next to it fit together.
* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.exists_erased`: the matrix in general.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C] {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {B : CutBordism M N}
  {P : UprightBordism M N} {f : Frame M R} {g : Frame N R}

/-- A path that differs from a given class by a given element of the group. -/
theorem exists_quot_eq {y : X} (a : G) (τ : Path.Homotopic.Quotient x y) :
    ∃ p : Path x y, quot φ (.mk p) τ = a := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective
    ((FundamentalGroup.toPath (φ.symm a).unop).trans τ)
  refine ⟨p, ?_⟩
  rw [hp, quot, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  exact φ.apply_symm_apply a

/-- Composition with the isomorphism of an element that is the unit. -/
theorem compIso_isoId_symm_heq {D : Type*} [Category D] [MonoidalCategory D] (T : GroupAction G D)
    {a b c : G} {U V : D} (ha : a = 1) (h : a * b = c) (f : U ≅ (T.F b).obj V) :
    T.compIso h ((T.isoId ha).app U).symm f ≍ f := by
  subst ha
  obtain rfl : b = c := (one_mul b).symm.trans h
  refine heq_of_eq (Eq.trans ?_ (T.unitIso_compIso h f))
  congr 1
  ext
  simp [GroupAction.isoId, GroupAction.congrIso]

namespace CutBordism

theorem Choice.path_eq_inl (D : B.Choice f g) (m : M.Off) : ∀ (q : ↥B.graph.supportᶜ)
    (h : B.place (.inl m.1) = q), (D.path q).Homotopic ((f.path m).cast (B.map_eq_inl h) rfl)
  | ⟨_, hq⟩, rfl => D.path_inl m hq

theorem Choice.path_eq_inr (D : B.Choice f g) (m : N.Off) : ∀ (q : ↥B.graph.supportᶜ)
    (h : B.place (.inr m.1) = q), (D.path q).Homotopic ((g.path m).cast (B.map_eq_inr h) rfl)
  | ⟨_, hq⟩, rfl => D.path_inr m hq

/-- Strands of two refinements with the same track, colour and splitting. -/
theorem arcData_eq {B B' : CutBordism M N} {F : B.upright.Refinement P}
    {F' : B'.upright.Refinement P} {σ : B.Splits R} {σ' : B'.Splits R}
    {s : {s : B.graph.Strand // s.1.1 ∉ B.graph.cut}}
    {s' : {s : B'.graph.Strand // s.1.1 ∉ B'.graph.cut}} {r : P.graph.Arc}
    {h : F.refines.arc s.1 = r} {h' : F'.refines.arc s'.1 = r}
    (hρ : (B.upright.colouring.track s.1).trans (F.refines.arcClass F.agree h) =
      (B'.upright.colouring.track s'.1).trans (F'.refines.arcClass F'.agree h'))
    (hd : B.colouring.degree s.1 = B'.colouring.degree s'.1)
    (hV : B.colouring.colour s.1 = B'.colouring.colour s'.1) (hσ : σ s ≍ σ' s')
    (hθ : F.refines.arcIso F.agree F.colouringIso.iso h ≍
      F'.refines.arcIso F'.agree F'.colouringIso.iso h') :
    arcData F σ s h = arcData F' σ' s' h' := by
  have key : ∀ {I : Type v'} (d : I → G) (V : I → γ.GCentre) {i j : I} (_ : i = j) {a b : G}
      {A A' : γ.GCentre} (_ : a = b) (_ : A = A') {σ : ColourSplit R a A} {τ : ColourSplit R b A'}
      (_ : σ ≍ τ) {θ : A ≅ V i} {η : A' ≅ V j} (_ : θ ≍ η) {e : d i = a} {e' : d j = b},
      (⟨i, σ.ofIso e θ.symm⟩ : Σ i, ColourSplit R (d i) (V i)) = ⟨j, τ.ofIso e' η.symm⟩ := by
    rintro I d V i _ rfl a _ A _ rfl rfl σ _ ⟨⟩ θ _ ⟨⟩ e e'
    rfl
  exact key (UprightGraph.degree φ) (fun ρ => ((Crossing.structure' hγ.anchor cr).action.F
    (quot φ ρ (P.colouring.track r))).obj (P.colouring.colour r)) hρ hd hV hσ hθ

open UprightGraph.Refinement in
/-- Other tracks of the coupons do not change the tracks and splittings of the strands. -/
theorem arcData_withCouponTracks (F : B.upright.Refinement P)
    (T : ∀ c, Path x (B.map (B.graph.couponBase c))) (σ : B.Splits R)
    (s : {s : B.graph.Strand // s.1.1 ∉ B.graph.cut}) {r : P.graph.Arc}
    (h : F.refines.arc s.1 = r) (F' : (B.withCouponTracks T).upright.Refinement P)
    (hF : F' = (B.recolourRefinement _ _ _).comp F) (h' : F'.refines.arc s.1 = r) :
    arcData F' σ s h' = arcData F σ s h := by
  subst hF h
  refine arcData_eq ?_ rfl rfl HEq.rfl ?_
  · exact congrArg (Path.Homotopic.Quotient.trans _) (arcClass_refl_comp F.agree s.1)
  · refine (heq_of_eq (UprightGraph.Refinement.arcIso_comp agree_refl F.agree _
      (B.colouring.couponTracksIso T).iso F.colouringIso.iso rfl rfl)).trans ?_
    exact compIso_isoId_symm_heq _ _ _ _

/-- The strands of the graph without an inserted coupon keep their tracks and splittings. -/
theorem arcData_erased (F : B.upright.Refinement P) {D : Fin B.graph.coupons} {e : Bool}
    (h : B.graph.IsErasable D e) (hD : D ∉ range F.refines.coupon) {σ : B.Splits R}
    {σ₁ : (F.erased h hD).bordism.Splits R} {s₁ : {s : h.erase.Strand // s.1.1 ∉ h.erase.cut}}
    {hs : (h.oldStrand s₁.1).1.1 ∉ B.graph.cut} (hσ : σ ⟨h.oldStrand s₁.1, hs⟩ ≍ σ₁ s₁)
    {r : P.graph.Arc} (hr : F.refines.arc (h.oldStrand s₁.1) = r)
    (hr₁ : (F.erased h hD).refinement.refines.arc s₁.1 = r) :
    arcData (F.erased h hD).refinement σ₁ s₁ hr₁ = arcData F σ ⟨h.oldStrand s₁.1, hs⟩ hr := by
  subst hr
  refine arcData_eq ?_ (congrFun (ColouredCutGraph.degree_oldStrand (P := B.toColouredCutGraph)
    (h := h) (F.colouring_erased h hD)) s₁.1).symm rfl hσ.symm ?_
  · change ((B.upright.colouring.track (h.oldStrand s₁.1)).trans (h.refinement.arcClass
      (F.agree_erase h hD) (h.arc_oldStrand s₁.1))).trans _ = _
    refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg _ ?_)
    refine (UprightGraph.Refinement.arcClass_trans (F.agree_erase h hD)
      (F.cutting.erase h hD).agree F.agree (h.arc_oldStrand s₁.1) hr₁).trans ?_
    exact UprightGraph.Refinement.arcClass_unique _ F.refines F.agree _ rfl
  · have key : ∀ {a b : G} (hab : a = b) {Y Z : γ.GCentre}
        (f : Y ≅ ((Crossing.structure' hγ.anchor cr).action.F a).obj Z),
        f ≪≫ ((Crossing.structure' hγ.anchor cr).action.congrIso hab).app Z ≍ f := by
      rintro a _ rfl Y Z f
      refine heq_of_eq ?_
      ext
      simp [GroupAction.congrIso]
    exact key _ (F.colouringIso.iso (h.oldStrand s₁.1))

end CutBordism

namespace UprightBordism.Refinement

variable [Nonempty R.Label] (F : B.upright.Refinement P) {D : Fin B.graph.coupons} {e : Bool}
  (h : B.graph.IsErasable D e) (hD : D ∉ range F.refines.coupon)

/-- **The matrix of a graph without an inserted coupon.** -/
theorem matOf_erased (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hu : cond (!e) (B.colouring.outElem (B.graph.keep D h.slot.1) h.slot.2)
        (B.colouring.inElem (B.graph.keep D h.slot.1) h.slot.2) =
      cond e (B.colouring.outElem D (B.graph.first D).2)
        (B.colouring.inElem D (B.graph.first D).2)) {D₀ : B.Choice f g}
    {D₁ : (F.erased h hD).bordism.Choice f g}
    (hs : ∀ r hr hr', D₀.split ⟨h.oldStrand r, hr⟩ ≍ D₁.split ⟨r, hr'⟩) :
    (F.erased h hD).bordism.matOf D₁ = B.matOf D₀ := by
  ext j i
  let _ := Fintype.ofFinite f.Tri
  let B₁ := (F.erased h hD).bordism
  have hp : B₁.place = B.place := ContinuousMap.ext F.place_eq
  have h₀ : B₁.inTri f = B.inTri f :=
    funext fun t => congrArg (ContinuousMap.comp · (.comp _ (f.tri t))) hp
  have h₁ : B₁.outTri g = B.outTri g :=
    funext fun t => congrArg (ContinuousMap.comp · (.comp _ (g.tri t))) hp
  have hE := B₁.isRegular_region f g D₁.path
  rw [h₀, h₁] at hE
  refine (congrArg₂ (fun a b => B₁.entry D₁.split (B₁.slits i.2 j.2) a b D₁.path j.1 i.1)
    h₀ h₁).trans (congrArg (i.1.norm * ·) ?_)
  refine ColouredCutGraph.value_without (P := B.toColouredCutGraph) (h := h)
    (F.colouring_erased h hD) hdim ((Bool.cond_not ..).symm.trans hu)
    hs (fun r hr hr' => ?_) (f := Sum.elim (B.inTri f) (B.outTri g))
    (by rintro (t | t) q; exacts [B.mem_boundary _, B.mem_boundary _])
    (B.isRegular_region f g D₀.path) hE
    (fun q => F.agree_erase h hD ⟨q, fun hq => q.2 (B.graph.support_toUpright.le hq)⟩
      ⟨q, fun hq => (h.offErase q).2 (h.erase.support_toUpright.le hq)⟩ rfl)
    D₀.path_corner D₁.path_corner ?_ (by
      intro χ χ' s s' hχ hs
      exact congrArg₂ (· * ·)
        (Region.frozen_eq _ _ _ (fun t => hχ (.inr t)) fun t => hs (.inr t))
        (Region.frozen_eq _ _ _ (fun t => hχ (.inl t)) fun t => hs (.inl t)))
  · rw [B.slits_eq _ _ rfl, B₁.slits_eq _ _ (F.mark_erased h hD rfl hr'), F.isoAt_erased h hD rfl]
    rfl
  · rintro (t | t) l q hq
    · exact (D₁.path_eq_inl (f.off t (stdSimplex.vertex l)) (h.offErase q)
        ((F.place_eq _).trans hq.symm)).trans
          ((D₀.path_eq_inl (f.off t (stdSimplex.vertex l)) q hq.symm).symm.pathCast _ _)
    · exact (D₁.path_eq_inr (g.off t (stdSimplex.vertex l)) (h.offErase q)
        ((F.place_eq _).trans hq.symm)).trans
          ((D₀.path_eq_inr (g.off t (stdSimplex.vertex l)) q hq.symm).symm.pathCast _ _)

include h hD in
/-- **A graph without an inserted coupon** has the same matrix, and its strands have the tracks and
splittings of strands of the graph. -/
theorem exists_erased [PathConnectedSpace X] (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (D₀ : B.Choice f g) : ∃ (B₁ : CutBordism M N) (F₁ : B₁.upright.Refinement P)
      (D₁ : B₁.Choice f g), B₁.matOf D₁ = B.matOf D₀ ∧ B₁.graph.coupons < B.graph.coupons ∧
        (range F.refines.coupon = {D}ᶜ → Surjective F₁.refines.coupon) ∧
        ∀ s₁ r (h₁ : F₁.refines.arc s₁.1 = r), ∃ s h₀, s.1 ≠ B.graph.legStrand e (B.graph.first D) ∧
          CutBordism.arcData F₁ D₁.split s₁ h₁ = CutBordism.arcData F D₀.split s h₀ := by
  classical
  obtain ⟨p, hp⟩ := exists_quot_eq (φ := φ) (cond (!e)
      (B.colouring.outElem (B.graph.keep D h.slot.1) h.slot.2)
      (B.colouring.inElem (B.graph.keep D h.slot.1) h.slot.2) *
    (cond e (B.colouring.outElem D (B.graph.first D).2)
      (B.colouring.inElem D (B.graph.first D).2))⁻¹) (.mk (B.colouring.couponTrack D))
  obtain ⟨T, hT, hT'⟩ : ∃ T : ∀ c, Path x (B.map (B.graph.couponBase c)), T D = p ∧
      ∀ c ≠ D, T c = B.colouring.couponTrack c :=
    ⟨Function.update B.colouring.couponTrack D p, Function.update_self .., fun c hc =>
      Function.update_of_ne hc ..⟩
  let F' : (B.withCouponTracks T).upright.Refinement P := (B.recolourRefinement _ _ _).comp F
  obtain ⟨D₀', h₀⟩ := (B.withCouponTracks T).exists_choice f g D₀.split
  obtain ⟨D₁, h₁⟩ := (F'.erased h hD).bordism.exists_choice f g fun r => (D₀.split ⟨h.oldStrand r.1,
    (h.oldStrand_mem_cut_iff r.1).not.2 r.2⟩).ofIso
      (congrFun (ColouredCutGraph.degree_oldStrand
        (P := (B.withCouponTracks T).toColouredCutGraph) (h := h)
        (F'.colouring_erased h hD)) r.1).symm (Iso.refl _)
  have hs : ∀ r hr hr', D₀'.split ⟨h.oldStrand r, hr⟩ ≍ D₁.split ⟨r, hr'⟩ := fun r hr hr' => by
    rw [h₀, h₁]
    have key : ∀ {a b : G} {A : γ.GCentre} (σ : ColourSplit R a A) (h : b = a),
        σ ≍ σ.ofIso h (Iso.refl A) := by
      rintro a _ A σ rfl
      exact heq_of_eq (σ.ofIso_refl rfl).symm
    exact key _ _
  refine ⟨_, (F'.erased h hD).refinement, D₁, (F'.matOf_erased h hD hdim ?_ hs).trans
    (B.matOf_withCouponTracks T hdim h₀), ?_, fun hF c => ?_, fun s₁ r hr => ?_⟩
  · have key : ∀ {a b u v s t : G} (_ : b = cond (!e) u v * (cond e s t)⁻¹) (_ : a = 1),
        cond (!e) (a * u) (a * v) = cond e (b * s) (b * t) := by
      rintro _ _ u v s t rfl rfl
      cases e <;> simp
    exact key ((congrArg (fun q => quot φ (.mk q) _) hT).trans hp)
      ((congrArg (fun q => quot φ (.mk q) _) (hT' _ (B.graph.keep D _).2)).trans (quot_self φ _))
  · exact Nat.sub_lt (Fin.pos D) one_pos
  · obtain ⟨c', hc'⟩ := hF.ge (B.graph.keep D c).2
    exact ⟨c', (B.graph.keep D).symm_apply_eq.2 (Subtype.ext hc')⟩
  · have hs₁ := (h.oldStrand_mem_cut_iff s₁.1).not.2 s₁.2
    refine ⟨⟨h.oldStrand s₁.1, hs₁⟩, hr, h.oldStrand_ne _,
      (CutBordism.arcData_erased F' h hD (hs _ hs₁ s₁.2) hr hr).trans ?_⟩
    rw [h₀]
    exact CutBordism.arcData_withCouponTracks F T D₀.split ⟨h.oldStrand s₁.1, hs₁⟩ hr F' rfl hr

end UprightBordism.Refinement

end FurtherTheorems.GraphHQFT

end
