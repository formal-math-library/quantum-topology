/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.Isomorphism

/-!
# Isomorphisms of embedded graphs

Let `P` be embedded in `Q` and `P'` in `Q'`, with the same colours.  If an isomorphism of `Q` and
`Q'` restricts to one of the `G`-graphs `P` and `P'`, then these are isomorphic as coloured
`G`-graphs.

## Main definitions

* `FurtherTheory.GraphHQFT.Isomorphism.restrict`: the restricted isomorphism.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open FieldTheoryResults.SurgeryHQFT (box)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MappedGraph.Embedding

section

variable {P Q : MappedGraph X x} {j : P.space.W → Q.space.W} (F : P.Embedding Q j)
  {e : P.graph.Stratum} {d : Q.graph.Stratum} (h : F.stratum e = d)

include h

theorem face_eq : Q.graph.face d = P.graph.face e := by
  subst h
  cases e <;> rfl

/-- The line along the framing of a stratum is carried to that of its image. -/
theorem apply_rise {p : ℝ × ℝ} (hp : p ∈ P.graph.face e) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    j (P.graph.rise e p z) = Q.graph.rise d p z := by
  subst h
  exact (F.thick_eqOn e (P.graph.face_subset e hp hz)).symm

/-- A stratum is carried onto its image. -/
theorem image_face : j '' ((P.graph.rise e · 0) '' P.graph.face e) =
    (Q.graph.rise d · 0) '' Q.graph.face d := by
  rw [F.face_eq h]
  exact (image_comp j _ _).symm.trans
    (image_congr fun p hp => F.apply_rise h hp (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))

omit h in
/-- The points above a stratum are carried to points above its image. -/
theorem mem_above {w : P.space.W} (hw : w ∈ P.graph.above e) :
    j w ∈ Q.graph.above (F.stratum e) := by
  obtain ⟨p, hp, rfl⟩ := hw
  exact ⟨p, hp, F.thick_eqOn e hp.1⟩

end

variable {P P' Q Q' : MappedGraph X x} {j : P.space.W → Q.space.W} {j' : P'.space.W → Q'.space.W}
  (F : P.Embedding Q j) (F' : P'.Embedding Q' j')
  (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
  (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points)
  (hs' : ∀ w, j' w ∈ Q'.graph.support → w ∈ P'.graph.support)
  (hp' : ∀ p ∈ boundaryPoints P'.space ∪ P'.points, j' p ∈ boundaryPoints Q'.space ∪ Q'.points)
  {f : P.toGGraph.Iso P'.toGGraph} {Φ : Q.toGGraph.Iso Q'.toGGraph}
  (H : ∀ w, j' (f.toDiffeomorph w) = Φ.toDiffeomorph (j w))

include H

/-- Detours that a restricted isomorphism carries to each other. -/
theorem mapsDetour_detour {p q : P.Point} {p' q' : P'.Point} {β : P.Detour p q}
    {β' : P'.Detour p' q'} (h : f.MapsDetour β β') :
    Φ.MapsDetour (F.detour hs hp β) (F'.detour hs' hp' β') := by
  obtain ⟨δ, δ', rfl, rfl, hδ⟩ := h
  exact ⟨δ.map (F.onComplement hs).continuous, δ'.map (F'.onComplement hs').continuous, rfl, rfl,
    fun s => (congrArg j' (hδ s)).trans (H _)⟩

/-- Tracks that a restricted isomorphism carries to each other. -/
theorem mapsTrack_map {p : P.Point} {p' : P'.Point} {e : P.graph.Stratum} {e' : P'.graph.Stratum}
    {γ : P.Track p e} {γ' : P'.Track p' e'} (h : f.MapsTrack γ γ')
    (hc : Q.graph.copy (F.stratum e) = F.onComplement hs (P.graph.copy e))
    (hc' : Q'.graph.copy (F'.stratum e') = F'.onComplement hs' (P'.graph.copy e')) :
    Φ.MapsTrack (p := F.point hs hp p) (q := F'.point hs' hp' p') (e := F.stratum e)
      (e' := F'.stratum e') ((γ.map (F.onComplement hs)).cast rfl hc)
        ((γ'.map (F'.onComplement hs')).cast rfl hc') := by
  obtain ⟨w, w', δ, δ', ρ, ρ', rfl, rfl, hδ, hρ, a, ha, t, ht, h₁, h₂, h₃⟩ := h
  refine ⟨F.onComplement hs w, F'.onComplement hs' w', δ.map (F.onComplement hs).continuous,
    δ'.map (F'.onComplement hs').continuous, (ρ.map (F.onComplement hs).continuous).cast rfl hc,
    (ρ'.map (F'.onComplement hs').continuous).cast rfl hc', ?_, ?_,
    fun s => (congrArg j' (hδ s)).trans (H _),
    fun s => ⟨F.mem_above (hρ s).1, F'.mem_above (hρ s).2⟩,
    a, (F.face_eq rfl).symm ▸ ha, t, ht, ?_, ?_, fun z hz => ?_⟩
  · exact map_trans_cast (F.onComplement hs) (.mk δ) (.mk ρ) hc
  · exact map_trans_cast (F'.onComplement hs') (.mk δ') (.mk ρ') hc'
  · rw [← F.apply_rise rfl ha (by norm_num),
      ← F'.apply_rise rfl (P'.graph.centre_mem_face e') (by norm_num), ← H, h₁]
  · rw [← F.apply_rise rfl ha ⟨by linarith [ht.1], ht.2⟩, ← h₂]
    rfl
  · rw [← F.apply_rise rfl ha ⟨by linarith [hz.1], hz.2.trans ht.2⟩, ← H]
    exact F'.mem_above (h₃ z hz)

/-- Tracks of arcs that a restricted isomorphism carries to each other. -/
theorem mapsTrack_track {p : P.Point} {p' : P'.Point} {r : Fin P.graph.arcs}
    {r' : Fin P'.graph.arcs} {γ : P.Track p (.inl r)} {γ' : P'.Track p' (.inl r')}
    (h : f.MapsTrack γ γ')
    {a : Fin Q.graph.arcs} {a' : Fin Q'.graph.arcs} (ha : a = F.arc r) (ha' : a' = F'.arc r') :
    Φ.MapsTrack (F.track hs hp γ ha) (F'.track hs' hp' γ' ha') := by
  subst ha ha'
  exact F.mapsTrack_map F' hs hp hs' hp' H h _ _

/-- Tracks of coupons that a restricted isomorphism carries to each other. -/
theorem mapsTrack_couponTrack {p : P.Point} {p' : P'.Point} {c : Fin P.graph.coupons}
    {c' : Fin P'.graph.coupons} {γ : P.Track p (.inr c)} {γ' : P'.Track p' (.inr c')}
    (h : f.MapsTrack γ γ') :
    Φ.MapsTrack (F.couponTrack hs hp γ) (F'.couponTrack hs' hp' γ') :=
  F.mapsTrack_map F' hs hp hs' hp' H h _ _

end MappedGraph.Embedding

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P P' Q Q' : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W} {j' : P'.space.W → Q'.space.W}
  {F : P.toMappedGraph.Embedding Q.toMappedGraph j}
  {F' : P'.toMappedGraph.Embedding Q'.toMappedGraph j'}
  {hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support}
  {hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points}
  {hs' : ∀ w, j' w ∈ Q'.graph.support → w ∈ P'.graph.support}
  {hp' : ∀ p ∈ boundaryPoints P'.space ∪ P'.points, j' p ∈ boundaryPoints Q'.space ∪ Q'.points}
  (w : Isomorphism F hs hp) (w' : Isomorphism F' hs' hp')
  (Φ : Q.toColouredXGraph.Iso Q'.toColouredXGraph) {f : P.toGGraph.Iso P'.toGGraph}
  (H : ∀ w, j' (f.toDiffeomorph w) = Φ.toDiffeomorph (j w))

namespace Isomorphism

/-- The isomorphism of the colours of tracks that correspond to each other. -/
def restrictIso {p : P.Point} {p' : P'.Point} {r : Fin P.graph.arcs} {r' : Fin P'.graph.arcs}
    (γ : P.Track p (.inl r)) (γ' : P'.Track p' (.inl r')) (h : f.MapsTrack γ γ') :
    P.colouring.colour γ ≅ P'.colouring.colour γ' :=
  let hm := F.mapsTrack_track F' hs hp hs' hp' H h rfl rfl
  (w.iso γ).symm ≪≫ Φ.colourIso (Sum.inl_injective (Φ.map_eq_of_mapsTrack hm)).symm
    (F.track hs hp γ rfl) (F'.track hs' hp' γ' rfl) hm ≪≫ w'.iso γ'

/-- A square read backwards. -/
theorem symm_trans_eq {C : Type u} [Category.{v} C] {T : C ⥤ C} {A B A' B' : C} {f : A ≅ B}
    {i : A ≅ T.obj A'} {j : B ≅ T.obj B'} {f' : A' ≅ B'} (h : i ≪≫ T.mapIso f' = f ≪≫ j) :
    f.symm ≪≫ i = j ≪≫ T.mapIso f'.symm := by
  ext
  have h := congrArg Iso.hom h
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h
  simp [Iso.inv_comp_eq, ← reassoc_of% h, ← Functor.map_comp]

/-- A square of morphisms that is compared with another one. -/
theorem hom_comp_of_square {C : Type u} [Category.{v} C] {A B A' B' Y Z Y' Z' : C} {E₀ : Y' ≅ Y}
    {E₁ : Z' ≅ Z} {E₀' : A' ≅ A} {E₁' : B' ≅ B} {B₀ : A ≅ Y} {B₁ : B ≅ Z} {B₀' : A' ≅ Y'}
    {B₁' : B' ≅ Z'} {q : A ⟶ B} {p : Y ⟶ Z} {q' : A' ⟶ B'} {p' : Y' ⟶ Z'}
    (h₀ : B₀' ≪≫ E₀ = E₀' ≪≫ B₀) (h₁ : B₁' ≪≫ E₁ = E₁' ≪≫ B₁) (h : q ≫ B₁.hom = B₀.hom ≫ p)
    (h' : q' ≫ B₁'.hom = B₀'.hom ≫ p') (e : E₀'.hom ≫ q = q' ≫ E₁'.hom) :
    E₀.hom ≫ p = p' ≫ E₁.hom := by
  have h₀ := congrArg Iso.hom h₀
  have h₁ := congrArg Iso.hom h₁
  rw [Iso.trans_hom, Iso.trans_hom] at h₀ h₁
  rw [← cancel_epi B₀'.hom, reassoc_of% h₀, ← h, reassoc_of% e, ← h₁, reassoc_of% h']

/-- Squares of tensor products of signed isomorphisms. -/
theorem tensorIso_signedIso_comm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {l m m' n : ℕ} (h₁ : l = m) (h₂ : m = n) (h₁' : l = m') (h₂' : m' = n)
    {e₁ : Fin l → Bool} {e₂ : Fin m → Bool} {e₂' : Fin m' → Bool} {e₃ : Fin n → Bool}
    {A₁ : Fin l → C} {A₂ : Fin m → C} {A₂' : Fin m' → C} {A₃ : Fin n → C}
    (he₁ : ∀ i, e₁ i = e₂ (i.cast h₁)) (he₂ : ∀ i, e₂ i = e₃ (i.cast h₂))
    (he₁' : ∀ i, e₁ i = e₂' (i.cast h₁')) (he₂' : ∀ i, e₂' i = e₃ (i.cast h₂'))
    {f : ∀ i, A₁ i ≅ A₂ (i.cast h₁)} {g : ∀ i, A₂ i ≅ A₃ (i.cast h₂)}
    {f' : ∀ i, A₁ i ≅ A₂' (i.cast h₁')} {g' : ∀ i, A₂' i ≅ A₃ (i.cast h₂')}
    (h : ∀ i, f i ≪≫ g (i.cast h₁) = f' i ≪≫ g' (i.cast h₁')) :
    tensorIso (𝟭 C) (X := fun i => signed (e₁ i) (A₁ i)) (Y := fun i => signed (e₂ i) (A₂ i)) h₁
        (fun i => signedIso (𝟭 C) (f i) (he₁ i)) ≪≫
      tensorIso (𝟭 C) (X := fun i => signed (e₂ i) (A₂ i)) (Y := fun i => signed (e₃ i) (A₃ i)) h₂
        (fun i => signedIso (𝟭 C) (g i) (he₂ i)) =
    tensorIso (𝟭 C) (X := fun i => signed (e₁ i) (A₁ i)) (Y := fun i => signed (e₂' i) (A₂' i)) h₁'
        (fun i => signedIso (𝟭 C) (f' i) (he₁' i)) ≪≫
      tensorIso (𝟭 C) (X := fun i => signed (e₂' i) (A₂' i)) (Y := fun i => signed (e₃ i) (A₃ i))
        h₂' (fun i => signedIso (𝟭 C) (g' i) (he₂' i)) := by
  subst h₁ h₁' h₂
  have key : ∀ {e₂ : Fin l → Bool} {A₂ : Fin l → C} (he₁ : ∀ i, e₁ i = e₂ i)
      (he₂ : ∀ i, e₂ i = e₃ i) (f : ∀ i, A₁ i ≅ A₂ i) (g : ∀ i, A₂ i ≅ A₃ i),
      tensorIso (𝟭 C) (X := fun i => signed (e₁ i) (A₁ i)) (Y := fun i => signed (e₂ i) (A₂ i)) rfl
          (fun i => signedIso (𝟭 C) (f i) (he₁ i)) ≪≫
        tensorIso (𝟭 C) (X := fun i => signed (e₂ i) (A₂ i)) (Y := fun i => signed (e₃ i) (A₃ i))
          rfl (fun i => signedIso (𝟭 C) (g i) (he₂ i)) =
      tensorIso (𝟭 C) (X := fun i => signed (e₁ i) (A₁ i)) (Y := fun i => signed (e₃ i) (A₃ i))
        rfl fun i => signedIso (𝟭 C) (f i ≪≫ g i) ((he₁ i).trans (he₂ i)) := by
    intro e₂ A₂ he₁ he₂ f g
    refine (transIso_id _ _).symm.trans ((tensorIso_transIso _ rfl rfl rfl _ _).symm.trans
      (congrArg (tensorIso _ rfl) (funext fun i => ?_)))
    refine (signedIso_transIso (Functor.leftUnitor (𝟭 C)) (f i) (g i) (he₁ i) (he₂ i)
      ((he₁ i).trans (he₂ i))).symm.trans ?_
    exact congrArg (signedIso _ · _) (transIso_id _ _)
  refine (key he₁ he₂ f g).trans (Eq.trans ?_ (key he₁' he₂' f' g').symm)
  exact congrArg (tensorIso (𝟭 C) rfl) (funext fun i => congrArg (signedIso (𝟭 C) · _) (h i))

/-- The isomorphisms of colours are compatible with the morphisms of the coupons, for any name of
the image. -/
theorem hom_comp_of_eq {P Q : ColouredXGraph S φ} (F : P.Iso Q) {p : P.Point} {q : Q.Point}
    {c : Fin P.graph.coupons} {c' : Fin Q.graph.coupons} (hc : c' = F.coupon c)
    (γ : P.Track p (.inr c)) (γ' : Q.Track q (.inr c')) (hγ : F.MapsTrack γ γ')
    (hl : ∀ top, (Q.graph.legs c' top).length = (P.graph.legs c top).length)
    (hs : ∀ top i, (((Q.graph.legs c' top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast (hl top))).2 != top))
    (w : ∀ top i, Q.colouring.colour (GGraph.leg γ' top i) ≅
      P.colouring.colour (GGraph.leg γ top (i.cast (hl top))))
    (hw : ∀ top i, ∃ hr h, w top i = (F.colourIso hr _ _ h).symm) :
    let E (top : Bool) : Q.colouring.base γ' top ≅ P.colouring.base γ top :=
      tensorIso (𝟭 C) (hl top) fun i => signedIso (𝟭 C) (w top i) (hs top i)
    (E false).hom ≫ P.colouring.hom γ = Q.colouring.hom γ' ≫ (E true).hom := by
  subst hc
  obtain rfl : w = fun top i => (F.colourIso (congrArg Prod.fst (RibbonGraph.get_of_eq_map
      (F.legs_eq c top) i)) _ _ (F.mapsTrack_leg hγ top i)).symm :=
    funext fun top => funext fun i => (hw top i).choose_spec.choose_spec
  exact F.hom_comp γ γ' hγ fun top i => F.mapsTrack_leg hγ top i

/-- The restricted isomorphisms of colours, for any names of the images. -/
theorem isoAlong_trans_restrictIso {p : P.Point} {p' : P'.Point} {r : Fin P.graph.arcs}
    {r' : Fin P'.graph.arcs} {γ : P.Track p (.inl r)} {γ' : P'.Track p' (.inl r')}
    (h : f.MapsTrack γ γ') {a : Fin Q.graph.arcs} {a' : Fin Q'.graph.arcs} (ha : a = F.arc r)
    (ha' : a' = F'.arc r') {τ : Q.Track (F.point hs hp p) (.inl a)}
    {τ' : Q'.Track (F'.point hs' hp' p') (.inl a')} (hτ : F.track hs hp γ ha = τ)
    (hτ' : F'.track hs' hp' γ' ha' = τ') (hr hm) :
    isoAlong F' hs' hp' w'.iso γ' ha' hτ' ≪≫ (w.restrictIso w' Φ H γ γ' h).symm =
      (Φ.colourIso hr τ τ' hm).symm ≪≫ isoAlong F hs hp w.iso γ ha hτ := by
  subst ha ha' hτ hτ'
  have aux : ∀ {A B D E : C} (i : A ≅ B) (c : A ≅ D) (k : D ≅ E),
      k ≪≫ (i.symm ≪≫ c ≪≫ k).symm = c.symm ≪≫ i := by
    intros
    ext
    simp
  exact aux _ _ _

/-- The restricted isomorphisms of colours are compatible with the morphisms of the coupons. -/
theorem hom_comp_restrictIso {p : P.Point} {p' : P'.Point} {c : Fin P.graph.coupons}
    (γ : P.Track p (.inr c)) (γ' : P'.Track p' (.inr (f.coupon c))) (hγ : f.MapsTrack γ γ')
    (h : ∀ top i, f.MapsTrack (GGraph.leg γ top (i.cast (RibbonGraph.length_of_eq_map
      (f.legs_eq c top)))) (GGraph.leg γ' top i))
    (w₁ : ∀ top i, P'.colouring.colour (GGraph.leg γ' top i) ≅ P.colouring.colour
      (GGraph.leg γ top (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top)))))
    (hw₁ : ∀ (top : Bool) (i : Fin (P'.graph.legs (f.coupon c) top).length),
      (w.restrictIso w' Φ H _ _ (h top i)).symm = w₁ top i) :
    let E (top : Bool) : P'.colouring.base γ' top ≅ P.colouring.base γ top :=
      tensorIso (𝟭 C) (RibbonGraph.length_of_eq_map (f.legs_eq c top)) fun i => signedIso (𝟭 C)
        (w₁ top i) (by rw [RibbonGraph.get_of_eq_map (f.legs_eq c top) i]; rfl)
    (E false).hom ≫ P.colouring.hom γ = P'.colouring.hom γ' ≫ (E true).hom := by
  intro E
  have hm := F.mapsTrack_couponTrack F' hs hp hs' hp' H hγ
  have hc : F'.coupon (f.coupon c) = Φ.coupon (F.coupon c) :=
    (Sum.inr_injective (Φ.map_eq_of_mapsTrack hm)).symm
  have hl (top) := (F'.length_eq (f.coupon c) top).trans
    ((RibbonGraph.length_of_eq_map (f.legs_eq c top)).trans (F.length_eq c top).symm)
  have hm' (top : Bool) (i : Fin (Q'.graph.legs (F'.coupon (f.coupon c)) top).length) :
      Φ.MapsTrack (GGraph.leg (F.couponTrack hs hp γ) top (i.cast (hl top)))
        (GGraph.leg (F'.couponTrack hs' hp' γ') top i) := by
    rw [F.leg_couponTrack, F'.leg_couponTrack]
    exact F.mapsTrack_track F' hs hp hs' hp' H
      (h top (i.cast (F'.length_eq (f.coupon c) top))) _ _
  have hb (top : Bool) (i : Fin (Q'.graph.legs (F'.coupon (f.coupon c)) top).length) :
      (((Q'.graph.legs (F'.coupon (f.coupon c)) top).get i).2 != top) =
        (((Q.graph.legs (F.coupon c) top).get (i.cast (hl top))).2 != top) := by
    rw [F'.get_eq, F.get_eq, RibbonGraph.get_of_eq_map (f.legs_eq c top)]
    rfl
  have e := hom_comp_of_eq Φ hc _ _ hm hl hb (fun top i => (Φ.colourIso
    (Sum.inl_injective (Φ.map_eq_of_mapsTrack (hm' top i))).symm _ _ (hm' top i)).symm)
      fun top i => ⟨_, _, rfl⟩
  extract_lets E' at e
  have hE (top : Bool) : isoBase F' hs' hp' w'.iso γ' top ≪≫ E top =
      E' top ≪≫ isoBase F hs hp w.iso γ top := by
    refine tensorIso_signedIso_comm (C := C)
      (e₁ := fun i => ((Q'.graph.legs (F'.coupon (f.coupon c)) top).get i).2 != top)
      (e₂ := fun i => ((P'.graph.legs (f.coupon c) top).get i).2 != top)
      (e₂' := fun i => ((Q.graph.legs (F.coupon c) top).get i).2 != top)
      (e₃ := fun i => ((P.graph.legs c top).get i).2 != top)
      (A₁ := fun i => Q'.colouring.colour (GGraph.leg (F'.couponTrack hs' hp' γ') top i))
      (A₂ := fun i => P'.colouring.colour (GGraph.leg γ' top i))
      (A₂' := fun i => Q.colouring.colour (GGraph.leg (F.couponTrack hs hp γ) top i))
      (A₃ := fun i => P.colouring.colour (GGraph.leg γ top i))
      (F'.length_eq (f.coupon c) top) (RibbonGraph.length_of_eq_map (f.legs_eq c top))
      (hl top) (F.length_eq c top) _ _ _ _ fun i => ?_
    rw [← hw₁]
    exact w.isoAlong_trans_restrictIso w' Φ H _ _ _ _ _ _ _
  exact hom_comp_of_square (hE false) (hE true) (w.hom_natural γ) (w'.hom_natural γ') e

/-- **The restriction of an isomorphism** of coloured graphs to embedded ones. -/
def restrict : P.toColouredXGraph.Iso P'.toColouredXGraph where
  toGraphIso := f
  colourIso _ γ γ' h := w.restrictIso w' Φ H γ γ' h
  colourIso_detour {p₁ p₂ q₁ q₂ r r'} hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb' := by
    have hd := (F.detour_trans_track hs hp β γ rfl).trans (congrArg (F.track hs hp · rfl) hρ)
    have hd' := (F'.detour_trans_track hs' hp' β' γ' rfl).trans
      (congrArg (F'.track hs' hp' · rfl) hρ')
    have e := (F.elem_detour hs hp β).trans hb
    have e' := (F'.elem_detour hs' hp' β').trans hb'
    have hm := F.mapsTrack_track F' hs hp hs' hp' H h rfl rfl
    have hm' := F.mapsTrack_track F' hs hp hs' hp' H h' rfl rfl
    refine ColouredXGraph.Iso.trans_eq_trans_mapIso
      (symm_trans_eq (w.iso_natural β γ ρ hρ b hb hd e))
      (ColouredXGraph.Iso.trans_eq_trans_mapIso (Φ.colourIso_detour
        (Sum.inl_injective (Φ.map_eq_of_mapsTrack hm)).symm _ _
        (F.mapsDetour_detour F' hs hp hs' hp' H hβ) _ _ hm _ _ hd hd' hm' b e e')
          (w'.iso_natural β' γ' ρ' hρ' b hb' hd' e').symm)
  hom_comp γ γ' hγ h := w.hom_comp_restrictIso w' Φ H γ γ' hγ h _ fun _ _ => rfl

end Isomorphism

end FurtherTheory.GraphHQFT

end
