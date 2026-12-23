/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingImage
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Embedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.IsoId
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Iso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso

/-!
# Colourings of graphs on the same lines

Let an upright graph refine another one without new coupons and with the same tracks.  Then its
colouring is that of the other graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.partIso`: the isomorphism of the colourings.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.tracksAgree`: the tracks go along.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Δ : CutGraph W}
  {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)}
  {g' : C(↥Δ.supportᶜ, X)}

theorem eq_cast_of_trans_along {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K]
    {κ : C(K, X)} {s : K} {y z : X} (hy : κ s = y) (hz : κ s = z) {p : Path.Homotopic.Quotient x y}
    {q : Path.Homotopic.Quotient x z} (h : p.trans (along κ hy hz) = q) :
    p = q.cast rfl (hy.symm.trans hz) := by
  subst hy hz
  rw [along_self, Path.Homotopic.Quotient.trans_refl] at h
  simpa using h

namespace UprightGraph.Refinement

variable {f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W} {R : Δ.toUpright.Refinement Γ.toUpright f}
  (hR : Surjective R.coupon)

/-- The strand of the refinement on a strand. -/
theorem arc_part_strand (r : Γ.Strand) : R.arc ((R.part hR).strand r) = r :=
  (R.arc_strand hR _ _).trans (Γ.strand_val r)

include hR in
variable (R) in
/-- Points off the graph are off the refinement. -/
theorem map_notMem {w : V.W} (hw : w ∉ Γ.support) : f w ∉ Δ.support := by
  rw [← CutGraph.support_toUpright] at hw ⊢
  rintro (h | h) <;> obtain ⟨r, q, hq, h⟩ := mem_iUnion.1 h
  · obtain ⟨c, rfl⟩ := hR r
    have hb : q ∈ FieldTheoryResults.SurgeryHQFT.box := ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩
    exact hw (.inl (mem_iUnion.2 ⟨c, q, hq, f.injective ((R.coupon_eq c hb).symm.trans h)⟩))
  · have hb : q ∈ FieldTheoryResults.SurgeryHQFT.box :=
      ⟨by rw [hq.1]; norm_num, hq.2.1, by rw [hq.2.2]; norm_num⟩
    obtain ⟨t, ht, e⟩ := R.arc_eq r q hb
    exact hw (.inr (mem_iUnion.2
      ⟨_, (q.1, t, q.2.2), ⟨hq.1, ht, hq.2.2⟩, f.injective (e.symm.trans h)⟩))

variable {hg : Agree f (Δ.uprightMap g') (Γ.uprightMap g)} {v : Δ.Colouring S φ g'}
  {u : Γ.Colouring S φ g} (K : R.ColouringIso hg v.toUpright u.toUpright)
  (h₁ : ∀ r, (v.toUpright.track r).trans (R.arcClass hg rfl) = u.toUpright.track (R.arc r))
  (h₂ : ∀ c, (v.toUpright.couponTrack (R.coupon c)).trans (R.couponClass hg c) =
    u.toUpright.couponTrack c)

include h₁ in
theorem track_trans {r' : Δ.Strand} {r : Γ.Strand} (hr : R.arc r' = r) :
    (v.toUpright.track r').trans (R.arcClass hg hr) = u.toUpright.track r := by
  subst hr
  exact h₁ r'

include h₁ in
theorem arcElem_eq_one {r' : Δ.Strand} {r : Γ.Strand} (hr : R.arc r' = r) :
    R.arcElem hg φ hr (v.toUpright.track r') (u.toUpright.track r) = 1 :=
  (congrArg (quot φ · _) (track_trans h₁ hr)).trans (quot_self φ _)

include h₂ in
theorem couponElem_eq_one (c) : R.couponElem hg φ (v.toUpright.couponTrack (R.coupon c))
    (u.toUpright.couponTrack c) = 1 :=
  (congrArg (quot φ · _) (h₂ c)).trans (quot_self φ _)

/-- The isomorphism of the colours of a strand and of the strand on which it runs. -/
def strandIso {r' : Δ.Strand} {r : Γ.Strand} (hr : R.arc r' = r) : v.colour r' ≅ u.colour r :=
  R.arcIso hg K.iso hr ≪≫ (S.action.isoId (arcElem_eq_one h₁ hr)).app (u.colour r)

theorem strandIso_congr {r' r'' : Δ.Strand} {r : Γ.Strand} (h : r' = r'') (hr : R.arc r' = r)
    (hr' : R.arc r'' = r) :
    strandIso K h₁ hr = eqToIso (congrArg v.colour h) ≪≫ strandIso K h₁ hr' := by
  subst h
  simp

variable (hf : V.orientation.IsPreserving W.orientation f)

include hg in
theorem map_offMap (w : ↥Γ.supportᶜ) :
    g' ((R.embedding hR hf).offMap (fun _ => R.map_notMem hR) w) = g w :=
  hg ⟨f w, fun h => R.map_notMem hR w.2 (Δ.support_toUpright.subset h)⟩
    ⟨w, fun h => w.2 (Γ.support_toUpright.subset h)⟩ rfl

include h₁ h₂ in
/-- **The tracks agree.** -/
theorem tracksAgree : (R.embedding hR hf).TracksAgree (fun _ => R.map_notMem hR)
    (map_offMap hR (hg := hg) hf) u v := by
  refine CutGraph.Embedding.tracksAgree (fun c => ⟨_, eq_cast_of_trans_along _ _ (h₂ c)⟩)
    fun r => ?_
  have hr := R.arc_part_strand hR r
  have hc := ((R.embedding hR hf).exists_map_thick r CutGraph.Embedding.base_mem).choose_spec
  let κ := (Γ.uprightMap g).comp (Γ.toUpright.front r)
  let κ' := (Δ.uprightMap g').comp (Δ.toUpright.front ((R.part hR).strand r))
  have hθ : ∀ t, κ' t = κ (R.height _ t) := fun t => (R.map_front_eq hg hr t).symm
  have ht : R.height _ ⟨_, hc.1⟩ = 1 :=
    R.eq_height (hc.2.symm.trans (congrArg (fun r => f (Γ.thick r (1 / 2, 1, 1))) hr.symm))
  refine ⟨⟨_, hc.1⟩, (hθ _).trans (congrArg κ ht), hc.2, ?_⟩
  have h := (along_comp (R.height _) hθ (s := ⟨_, hc.1⟩) (t := 1)
    ((hθ _).trans (congrArg κ ht)) rfl).trans (along_congr ht rfl _ _)
  rw [← track_trans h₁ hr, Path.Homotopic.Quotient.trans_assoc]
  refine (Path.Homotopic.Quotient.trans_refl _).symm.trans (congrArg _ (Eq.symm ?_))
  exact (congrArg _ h).trans ((along_trans _ _ _).trans (along_self _ _))

theorem baseIso_trans (c : Γ.toUpright.Coupon) (b : Bool) :
    (tracksAgree hR h₁ h₂ hf).baseIso (fun r => (strandIso K h₁ (arc_part_strand hR r)).symm) c b ≪≫
      R.baseIso hg K.iso c b ≪≫ (S.action.isoId (couponElem_eq_one h₂ c)).app _ = Iso.refl _ := by
  have key : ∀ {a b : G} (h : a = b) (h' : b = a) {X Y Y' : C} (s : Y ≅ X) (e : Y = Y')
      (t : Y' ≅ X), s = eqToIso e ≪≫ t →
        ((S.action.congrIso h).app X ≪≫ (S.action.F b).mapIso (s.symm ≪≫ eqToIso e)) ≪≫
          (S.action.F b).mapIso t ≪≫ (S.action.congrIso h').app X = Iso.refl _ := by
    rintro a _ rfl _ X Y _ _ rfl t rfl
    ext
    simp [GroupAction.congrIso]
  refine (congrArg _ (tensorIso_trans_app (S.action.isoId (couponElem_eq_one h₂ c)) (R.size_eq c)
    _)).trans ((tensorIso_trans _ _ _ _ _).trans (Eq.trans ?_ (tensorIso_refl _)))
  refine congrArg (tensorIso _ _) (funext fun i => ?_)
  refine (congrArg (_ ≪≫ ·) (S.action.moveIso_trans_isoId (arcElem_eq_one h₁ _) _ _
    ((tracksAgree hR h₁ h₂ hf).elem_eq b c i).symm _)).trans (key _ _ _ _ _ ?_)
  exact strandIso_congr K h₁ ((R.part hR).strand_legStrand b ⟨c, i⟩) _ _

/-- **The colouring of a graph on the same lines**, if its tracks are the same. -/
def partIso : (R.part hR).ColouringIso u v :=
  (tracksAgree hR h₁ h₂ hf).colouringIso (fun r => (strandIso K h₁ (arc_part_strand hR r)).symm)
    fun c => by
      have h := comp_trans_app_hom (S.action.isoId (couponElem_eq_one h₂ c)) (K.hom_comp c)
      have key : ∀ {A A' B B' : C} {b₀ : A ≅ B} {b₁ : A' ≅ B'} {t₀ : B ≅ A} {t₁ : B' ≅ A'}
          {m : B ⟶ B'} {n : A ⟶ A'}, b₀ ≪≫ t₀ = Iso.refl _ → b₁ ≪≫ t₁ = Iso.refl _ →
            m ≫ t₁.hom = t₀.hom ≫ n → n ≫ b₁.hom = b₀.hom ≫ m := by
        intro A A' B B' b₀ b₁ t₀ t₁ m n h₀ h₁ h
        have h₀ := congrArg Iso.hom h₀
        have h₁ := congrArg Iso.hom h₁
        rw [Iso.trans_hom, Iso.refl_hom] at h₀ h₁
        rw [← cancel_mono t₁.hom, Category.assoc, h₁, Category.assoc, h, reassoc_of% h₀,
          Category.comp_id]
      exact key (baseIso_trans hR K h₁ h₂ hf c false) (baseIso_trans hR K h₁ h₂ hf c true) h

end UprightGraph.Refinement

end FurtherTheorems.GraphHQFT

end
