/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Iso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso

/-!
# The colours of embedded graphs that refine upright graphs

Two graphs with cut arcs, one embedded in the other, refine upright graphs that are embedded in the
same way.  The colours of the refinements are those of the upright graphs, and those of the upright
graphs agree.  Together this gives the colours of the embedded graph with cut arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.Refines`: an embedding of graphs with cut arcs is that
  of the upright graphs which they refine.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.TracksAgree.strandIso`: the isomorphism of the colours
  of a strand.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.TracksAgree.colouringIsoOfRefines`: the isomorphism of
  the colourings.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.TracksAgree.compIso_strandIso`: the isomorphisms of the
  colours make up a commutative square.
* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.refines_toCut`: the case of the graphs with cut
  arcs that two upright graphs are.
-/

open Set CategoryTheory TensorCat FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph.Embedding

variable {V V' W W' : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Υ : UprightGraph W}
  {A : CutGraph V'} {B : CutGraph W'} {F : Γ.Embedding Υ} {F' : A.Embedding B} {j₀ : V.W → V'.W}
  {j₁ : W.W → W'.W} {R₀ : A.toUpright.Refinement Γ j₀} {R₁ : B.toUpright.Refinement Υ j₁}

variable (F F' R₀ R₁) in
/-- The embedding `F'` of graphs with cut arcs is the embedding `F` of the upright graphs which they
refine. -/
structure Refines : Prop where
  map_comp : ∀ v, F'.map (j₀ v) = j₁ (F.map v)
  arc_strand : ∀ r, R₁.arc (F'.strand r) = F.arc (R₀.arc r)
  coupon_coupon : ∀ c, F'.coupon (R₀.coupon c) = R₁.coupon (F.coupon c)
  notMem_range : ∀ c ∉ range R₀.coupon, F'.coupon c ∉ range R₁.coupon

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥Γ.supportᶜ, X)} {h : C(↥Υ.supportᶜ, X)} {g₀ : C(↥A.supportᶜ, X)} {g₁ : C(↥B.supportᶜ, X)}
  {hs : ∀ v ∉ A.support, F'.map v ∉ B.support}
  {hg' : ∀ v, g₁ (F'.offMap hs v) = g₀ v} {u₀ : A.Colouring S φ g₀} {u₁ : B.Colouring S φ g₁}

/-- The classes of tracks that go along. -/
theorem TracksAgree.exists_track_eq (hu : F'.TracksAgree hs hg' u₀ u₁) (r : A.Strand) :
    ∃ t hy, F'.map (A.strandBase r) = B.thick (F'.strand r) (1 / 2, (t : I), 1) ∧
      u₁.toUpright.track (F'.strand r) = (u₀.toUpright.track r).trans (along
        ((B.uprightMap g₁).comp (B.toUpright.front (F'.strand r))) (s := t) (t := 1) hy rfl) := by
  obtain rfl : g₀ = g₁.comp (F'.offMap hs) := ContinuousMap.ext fun v => (hg' v).symm
  obtain ⟨t, ht, h⟩ := F'.exists_map_thick r base_mem
  have hy : ((B.uprightMap g₁).comp (B.toUpright.front (F'.strand r))) ⟨t, ht⟩ =
      g₁ (F'.offMap hs (A.strandBase r)) := by
    obtain ⟨_, e⟩ := exists_uprightMap_eq (g := g₁) (B.toUpright.front (F'.strand r) ⟨t, ht⟩) h.symm
    exact e
  exact ⟨⟨t, ht⟩, hy, h, (Path.Homotopic.Quotient.eq.2 (hu.strand r)).trans
    (congrArg (Path.Homotopic.Quotient.trans (.mk (u₀.strandTrack r))) (mk_strandLine h hy rfl))⟩

variable (hF : Refines F F' R₀ R₁) (hg : UprightGraph.Refinement.Agree F.map h g)
  (hR₀ : UprightGraph.Refinement.Agree j₀ (A.uprightMap g₀) g)
  (hR₁ : UprightGraph.Refinement.Agree j₁ (B.uprightMap g₁) h)
  (hu : F'.TracksAgree hs hg' u₀ u₁)

include hu hF in
/-- The elements at an arc. -/
theorem TracksAgree.arcElem_mul {r : A.Strand} {s : B.Strand} (hrs : F'.strand r = s) {q : Γ.Arc}
    (hq : R₀.arc r = q) {p : Υ.Arc} (hp : F.arc q = p) (hps : R₁.arc s = p)
    (ρ : Path.Homotopic.Quotient x (h (Υ.front p 1)))
    (ρ' : Path.Homotopic.Quotient x (g (Γ.front q 1))) :
    R₁.arcElem hR₁ φ hps (u₁.toUpright.track s) ρ * F.arcElem hg φ hp ρ ρ' =
      R₀.arcElem hR₀ φ hq (u₀.toUpright.track r) ρ' := by
  subst hrs hq hp
  obtain ⟨t, hy, ht, e⟩ := hu.exists_track_eq r
  have e₁ := along_comp (κ := h.comp (Υ.front (F.arc (R₀.arc r))))
    (κ' := (B.uprightMap g₁).comp (B.toUpright.front (F'.strand r))) (R₁.height (F'.strand r))
    (fun s => (R₁.map_front_eq hR₁ (hF.arc_strand r) s).symm) (s := t) (t := 1) hy rfl
  have e₀ := along_comp (κ := h.comp (Υ.front (F.arc (R₀.arc r))))
    (κ' := g.comp (Γ.front (R₀.arc r))) (F.height (R₀.arc r))
    (fun s => (F.map_front_eq hg rfl s).symm) (s := R₀.height r 1) (t := 1)
    (R₀.map_front_eq hR₀ rfl 1) rfl
  have hh : R₁.height (F'.strand r) t = F.height (R₀.arc r) (R₀.height r 1) :=
    R₁.eq_height (ht.symm.trans ((congrArg F'.map (R₀.front_eq r 1)).trans ((hF.map_comp _).trans
      (congrArg j₁ ((F.front_eq _ _).trans
        (congrArg (fun r => (Υ.front r _ : W.W)) (hF.arc_strand r).symm))))))
  refine (between_mul φ _ _ _ _ _).trans ?_
  rw [e]
  refine (congrArg (quot φ · ρ') (Path.Homotopic.Quotient.trans_assoc _ _ _)).trans ?_
  refine congrArg (fun q => quot φ (Path.Homotopic.Quotient.trans _ q) ρ') ?_
  rw [e₁]
  refine (congrArg (Path.Homotopic.Quotient.trans _) (along_trans _ _ _)).trans
    ((along_trans _ _ _).trans (Eq.trans ?_ e₀.symm))
  exact along_congr hh rfl _ _

include hu hF in
/-- The elements at a coupon. -/
theorem TracksAgree.couponElem_mul (c : Γ.Coupon)
    (τ : Path.Homotopic.Quotient x (h (Υ.couponFront (F.coupon c) (unitHalf, unitHalf))))
    (τ' : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) :
    R₁.couponElem hR₁ φ (u₁.toUpright.couponTrack (R₁.coupon (F.coupon c))) τ *
      F.couponElem hg φ τ τ' =
        R₀.couponElem hR₀ φ (u₀.toUpright.couponTrack (R₀.coupon c)) τ' := by
  obtain ⟨hy, e⟩ : ∃ hy, u₁.toUpright.couponTrack (R₁.coupon (F.coupon c)) =
      (u₀.toUpright.couponTrack (R₀.coupon c)).cast rfl hy := by
    rw [← hF.coupon_coupon c]
    exact ⟨_, Path.Homotopic.Quotient.eq.2 (hu.coupon _)⟩
  have key : ∀ {y y' : X} {κ : C(I × I, X)} {s t : I × I} (α : Path.Homotopic.Quotient x y)
      (hy : y' = y) {z : X} (β : Path.Homotopic.Quotient x z) (h₁ : κ s = y') (h₂ : κ s = y)
      (hz : κ t = z), between φ (α.cast rfl hy) (along κ h₁ hz) β =
        between φ α (along κ h₂ hz) β := by
    rintro y _ κ s t α rfl z β h₁ h₂ hz
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  have e₀ := along_comp (κ := h.comp (Υ.couponFront (F.coupon c)))
    (κ' := g.comp (Γ.couponFront c)) (.id _) (fun p => (F.map_couponFront_eq hg c p).symm)
    (s := (unitHalf, unitHalf)) (t := (unitHalf, unitHalf)) (R₀.map_couponFront_eq hR₀ c _) rfl
  refine (between_mul φ _ _ _ _ _).trans
    ((congrArg (between φ _ · τ') (along_trans _ _ _)).trans ?_)
  rw [e]
  exact (key _ hy τ' _ _ _).trans (congrArg (between φ _ · τ') e₀.symm)

variable {v : Υ.Colouring φ h S} {u : Γ.Colouring φ g S} (E : F.ColouringIso hg v u)
  (K₀ : R₀.ColouringIso hR₀ u₀.toUpright u) (K₁ : R₁.ColouringIso hR₁ u₁.toUpright v)

namespace TracksAgree

/-- The isomorphism of the colours of a strand. -/
def strandIso (r : A.Strand) : u₀.colour r ≅ u₁.colour (F'.strand r) :=
  K₀.iso r ≪≫ (S.action.compIso (hu.arcElem_mul hF hg hR₀ hR₁ rfl rfl rfl (hF.arc_strand r) _ _)
    (R₁.arcIso hR₁ K₁.iso (hF.arc_strand r)) (E.iso (R₀.arc r))).symm

/-- This isomorphism, followed by those of the larger refinement and of the embedding, is that of
the smaller refinement. -/
theorem compIso_strandIso (r : A.Strand) :
    S.action.compIso (hu.arcElem_mul hF hg hR₀ hR₁ rfl rfl rfl (hF.arc_strand r) _ _)
      (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁ r ≪≫ R₁.arcIso hR₁ K₁.iso (hF.arc_strand r))
        (E.iso (R₀.arc r)) = K₀.iso r := by
  have key : ∀ {a b c : G} {X X' Y Z : C} (h : a * b = c) (f : X ≅ (S.action.F a).obj Y)
      (g : Y ≅ (S.action.F b).obj Z) (l : X' ≅ (S.action.F c).obj Z),
      S.action.compIso h ((l ≪≫ (S.action.compIso h f g).symm) ≪≫ f) g = l := by
    intros
    ext
    simp [GroupAction.compIso, transIso]
  exact key _ _ _ _

/-- These isomorphisms at a place on a base of a coupon. -/
theorem compIso_slot {r : A.Strand} {s : B.Strand} (hrs : F'.strand r = s) {q : Γ.Arc}
    (hq : R₀.arc r = q) {p : Υ.Arc} (hp : F.arc q = p) (hps : R₁.arc s = p) {a b c : G}
    (hab : a = b) (h₀ : a * R₀.arcElem hR₀ φ hq (u₀.toUpright.track r) (u.track q) = c) :
    ((S.action.congrIso hab).app _ ≪≫ (S.action.F b).mapIso
      (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁ r ≪≫ eqToIso (congrArg u₁.colour hrs))) ≪≫
        S.action.compIso ((congrArg (· * _) hab).symm.trans h₀) (Iso.refl _)
          (S.action.compIso (hu.arcElem_mul hF hg hR₀ hR₁ hrs hq hp hps _ _)
            (R₁.arcIso hR₁ K₁.iso hps) (F.arcIso hg E.iso hp)) =
      S.action.compIso h₀ (Iso.refl _) (R₀.arcIso hR₀ K₀.iso hq) := by
  subst hrs hq hp hab h₀
  have key : ∀ {a b : G} {X Y Z : C} (θ : X ≅ Y) (f : Y ≅ (S.action.F b).obj Z)
      (l : X ≅ (S.action.F b).obj Z), θ ≪≫ f = l →
      ((S.action.congrIso rfl).app X ≪≫ (S.action.F a).mapIso (θ ≪≫ eqToIso rfl)) ≪≫
        S.action.compIso rfl (Iso.refl _) f = S.action.compIso rfl (Iso.refl _) l := by
    rintro a b X Y Z θ f _ rfl
    ext
    simp [GroupAction.congrIso, GroupAction.compIso, transIso]
  exact key _ _ _ ((Iso.trans_assoc _ _ _).trans
    ((congrArg (K₀.iso r ≪≫ ·) (Iso.symm_self_id _)).trans (Iso.trans_refl _)))

/-- The same at a coupon of the upright graphs, where these isomorphisms are moved. -/
theorem moveIso_slot {r : A.Strand} {s : B.Strand} (hrs : F'.strand r = s) {q : Γ.Arc}
    (hq : R₀.arc r = q) {p : Υ.Arc} (hp : F.arc q = p) (hps : R₁.arc s = p) {a b c d : G}
    (hab : a = b) (h₀ : c * d = a * R₀.arcElem hR₀ φ hq (u₀.toUpright.track r) (u.track q)) :
    ((S.action.congrIso hab).app _ ≪≫ (S.action.F b).mapIso
      (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁ r ≪≫ eqToIso (congrArg u₁.colour hrs))) ≪≫
        S.action.moveIso (h₀.trans (congrArg (· * _) hab))
          (S.action.compIso (hu.arcElem_mul hF hg hR₀ hR₁ hrs hq hp hps _ _)
            (R₁.arcIso hR₁ K₁.iso hps) (F.arcIso hg E.iso hp)) =
      S.action.moveIso h₀ (R₀.arcIso hR₀ K₀.iso hq) := by
  subst hab
  exact (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ S.action.splitIso h₀ _)
    (hu.compIso_slot hF hg hR₀ hR₁ E K₀ K₁ hrs hq hp hps rfl rfl))

include hu hF E K₀ K₁ in
/-- The morphisms of a new coupon. -/
theorem hom_comp_inserted {c : Fin A.coupons} (hc : c ∉ range R₀.coupon) :
    u₀.toUpright.hom c ≫ (hu.baseIso (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁) c true).hom =
      (hu.baseIso (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁) c false).hom ≫
        u₁.toUpright.hom (F'.coupon c) := by
  rw [K₀.hom_inserted c hc, K₁.hom_inserted _ (hF.notMem_range c hc)]
  refine congrArg Iso.hom ((tensorIso_trans (𝟭 C) rfl (F'.size_eq c) _ _).trans (Eq.trans
    (congrArg (tensorIso (𝟭 C) _) (funext fun i => ?_))
      (tensorIso_trans (𝟭 C) (F'.size_eq c) rfl _ _).symm))
  have key : ∀ {a b a' b' m m' : C} {P₀ : a ≅ m} {Q₀ : b ≅ m} {t : b ≅ b'} {t' : a ≅ a'}
      {P₁ : a' ≅ m'} {Q₁ : b' ≅ m'} {P : a' ≅ m} {Q : b' ≅ m}, t' ≪≫ P = P₀ → t ≪≫ Q = Q₀ →
        P ≪≫ Q.symm = P₁ ≪≫ Q₁.symm → (P₀ ≪≫ Q₀.symm) ≪≫ t = t' ≪≫ P₁ ≪≫ Q₁.symm := by
    rintro a b a' b' m m' _ _ t t' P₁ Q₁ P Q rfl rfl h
    rw [← h]
    ext
    simp
  have hn := hF.notMem_range c hc
  have hf := F'.strand_legStrand false ⟨c, i⟩
  have ht := F'.strand_legStrand true ⟨c, i⟩
  have hq := R₀.arc_inserted c hc i i
  have h₀ := (congrArg R₁.arc hf.symm).trans (hF.arc_strand _)
  have h₁ := (congrArg R₁.arc ht.symm).trans ((hF.arc_strand _).trans (congrArg F.arc hq))
  refine Eq.trans ?_ (congrArg (_ ≪≫ ·) (R₁.slotIso_congr hR₁ K₁.iso hn _ h₀ h₁ rfl _))
  refine key (hu.compIso_slot hF hg hR₀ hR₁ E K₀ K₁ hf rfl rfl h₀ _ _)
    (hu.compIso_slot hF hg hR₀ hR₁ E K₀ K₁ ht hq rfl h₁ _ _) ?_
  have key' : ∀ {a a' b b' c d e e' m : G} {X X' Y Z : C} (f : X ≅ (S.action.F b).obj Y)
      (f' : X' ≅ (S.action.F b').obj Y) (g : Y ≅ (S.action.F c).obj Z) (h : a * b = d)
      (h' : a' * b' = d) (he : b * c = e) (he' : b' * c = e') (hm : a * e = m) (hm' : a' * e' = m),
      S.action.compIso hm (Iso.refl _) (S.action.compIso he f g) ≪≫
          (S.action.compIso hm' (Iso.refl _) (S.action.compIso he' f' g)).symm =
        S.action.compIso h (Iso.refl _) f ≪≫ (S.action.compIso h' (Iso.refl _) f').symm := by
    intro a a' b b' c d e e' m X X' Y Z f f' g h h' he he' hm hm'
    have hd : d * c = m := by rw [← h, mul_assoc, he, hm]
    rw [← S.action.compIso_assoc _ f g h hd, ← S.action.compIso_assoc _ f' g h' hd]
    exact S.action.compIso_trans_symm _ _ _ _
  exact key' _ _ _ _ _ _ _ _ _

include hu hF E K₀ K₁ in
/-- The morphisms of a coupon of the upright graphs, for any name of it in the larger graph. -/
theorem hom_comp_coupon (c : Γ.Coupon) {d : Fin B.coupons} (hd : R₁.coupon (F.coupon c) = d)
    (hn : A.size (R₀.coupon c) = B.size d)
    (he : ∀ top i, UprightGraph.elem (Γ := A.toUpright) (a := ⟨R₀.coupon c, i⟩) φ
        (u₀.toUpright.couponTrack (R₀.coupon c))
          (u₀.toUpright.track (A.legStrand top ⟨R₀.coupon c, i⟩)) =
      UprightGraph.elem (Γ := B.toUpright) (a := ⟨d, i.cast hn⟩) φ (u₁.toUpright.couponTrack d)
        (u₁.toUpright.track (B.legStrand top ⟨d, i.cast hn⟩)))
    (hl : ∀ top i, F'.strand (A.legStrand top ⟨R₀.coupon c, i⟩) =
      B.legStrand top ⟨d, i.cast hn⟩) :
    u₀.toUpright.hom (R₀.coupon c) ≫ (tensorIso (𝟭 C) hn fun i =>
        (S.action.congrIso (he true i)).app _ ≪≫ (S.action.F _).mapIso
          (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁ _ ≪≫ eqToIso (congrArg u₁.colour (hl true i)))).hom =
      (tensorIso (𝟭 C) hn fun i =>
        (S.action.congrIso (he false i)).app _ ≪≫ (S.action.F _).mapIso
          (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁ _ ≪≫
            eqToIso (congrArg u₁.colour (hl false i)))).hom ≫ u₁.toUpright.hom d := by
  subst hd
  have key : ∀ {P Q P' Q' Z Z' : C} {l : P ⟶ Q} {l' : P' ⟶ Q'} {t : P ≅ P'} {t' : Q ≅ Q'}
      {b : P' ≅ Z} {b' : Q' ≅ Z'} {m : Z ⟶ Z'}, l' ≫ b'.hom = b.hom ≫ m →
      ∀ {a a'}, t ≪≫ b = a → t' ≪≫ b' = a' → l ≫ a'.hom = a.hom ≫ m →
        l ≫ t'.hom = t.hom ≫ l' := by
    rintro P Q P' Q' Z Z' l l' t t' b b' m h' _ _ rfl rfl h
    rw [← cancel_mono b'.hom, Category.assoc, Category.assoc, h']
    simpa using h
  have hbase : ∀ top, (tensorIso (𝟭 C) hn fun i =>
        (S.action.congrIso (he top i)).app _ ≪≫ (S.action.F _).mapIso
          (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁ _ ≪≫ eqToIso (congrArg u₁.colour (hl top i)))) ≪≫
      S.action.compIso (hu.couponElem_mul hF hg hR₀ hR₁ c _ _)
        (R₁.baseIso hR₁ (τ := v.couponTrack) K₁.iso (F.coupon c) top)
          (F.baseIso hg (τ' := v.couponTrack) (τ := u.couponTrack) E.iso c top) =
      R₀.baseIso hR₀ (τ := u.couponTrack) K₀.iso c top := by
    intro top
    refine (congrArg (_ ≪≫ ·) (tensorIso_transIso (S.action.mulIso _) _ _
      ((R₁.size_eq (F.coupon c)).trans (F.size_eq c).symm) _ _).symm).trans
        ((tensorIso_trans _ _ _ _ _).trans (congrArg (tensorIso _ _) (funext fun i => ?_)))
    have hp := F.arc_leg top c (i.cast ((R₀.size_eq c).trans (F.size_eq c)))
    have hps := R₁.arc_leg top (F.coupon c) (i.cast hn)
    refine (congrArg (_ ≪≫ ·) (S.action.moveIso_comp _ _ _ _
      (hu.arcElem_mul hF hg hR₀ hR₁ (hl top i) (R₀.arc_leg top c i) hp hps _ _) _ ?_)).trans
        (hu.moveIso_slot hF hg hR₀ hR₁ E K₀ K₁ (hl top i) (R₀.arc_leg top c i) hp hps _ _)
    have h₀ := (R₀.elem_mul_arcElem hR₀ φ top c i (u₀.toUpright.couponTrack _) (u.couponTrack c)
      (u₀.toUpright.track _) (u.track _)).symm
    exact h₀.trans (congrArg (· * _) (he top i))
  exact key (comp_transIso_hom _ (K₁.hom_comp (F.coupon c)) (E.hom_comp c)) (hbase false)
    (hbase true) (K₀.hom_comp c)

/-- **The colouring of the embedded graph with cut arcs is that of the larger one** if this holds
for the upright graphs which they refine. -/
def colouringIsoOfRefines : F'.toPart.ColouringIso u₀ u₁ :=
  hu.colouringIso (hu.strandIso hF hg hR₀ hR₁ E K₀ K₁) fun c => by
    by_cases hc : c ∈ range R₀.coupon
    · obtain ⟨c, rfl⟩ := hc
      exact hu.hom_comp_coupon hF hg hR₀ hR₁ E K₀ K₁ c (hF.coupon_coupon c).symm (F'.size_eq _)
        (fun top i => hu.elem_eq top _ i) fun top i => F'.strand_legStrand top _
    · exact hu.hom_comp_inserted hF hg hR₀ hR₁ E K₀ K₁ hc

end TracksAgree

end FurtherTheorems.GraphHQFT.CutGraph.Embedding

namespace FurtherTheorems.GraphHQFT.UprightGraph.Embedding

variable {V W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Υ : UprightGraph W}

/-- The embedding of the graphs with cut arcs that two upright graphs are. -/
theorem refines_toCut (F : Γ.Embedding Υ) (h₀ : Γ.IsTied) (h₁ : Υ.IsTied) :
    CutGraph.Embedding.Refines F F.strands.toCut h₀.refinement h₁.refinement where
  map_comp _ := rfl
  arc_strand := F.strands.strandArc_toCut
  coupon_coupon c := congrArg (fun c => Υ.couponEquiv.symm (F.coupon c))
    (Γ.couponEquiv.apply_symm_apply c)
  notMem_range c hc := (hc (Γ.couponEquiv.symm.surjective c)).elim

end FurtherTheorems.GraphHQFT.UprightGraph.Embedding

end
