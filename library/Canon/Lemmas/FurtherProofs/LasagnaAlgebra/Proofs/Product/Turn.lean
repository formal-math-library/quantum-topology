/-
The product of separated links under a half turn.
-/
import Canon.Lemmas.FoamCategories.Lasagna.EmptyMovie
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Mul
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.TurnTracks
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.SplitRedraw
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.SplitTraced

/-!
# The product under a half turn

A half turn about the axis of projection exchanges the two sides, and with them the two factors,
with the Koszul sign.  For drawn links the factors are first redrawn in the other order, which
gives the sign, and then turned with their diagrams, which is one event of a movie; other links
are carried to drawn ones by tracks that keep to their sides.

* `FurtherProofs.LasagnaAlgebra.linkMap_sideMul_turn`: **half turns exchange the factors**.
-/

open Knot FoamCat Set GlFoam Lasagna.GlTwo
open FloerLinks.Ball (HasOneMovieMap HasMovieDegree HasLinkMaps linkMap linkMap_isotopic
  linkMap_stack linkMap_cylinder isKhRMap_linkMap)
open FurtherProofs.SplitProduct (IsBeside exists_isBeside movieMap_splitMul_traced
  movieMap_splitMul_redraw_swap)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k]

/-- The link of a drawn link, as a link of space. -/
abbrev spaceOf (X : DrawnLink) : SpaceLink := ⟨X.numComponents, X.link⟩

/-- The link of a drawn link turned by a half turn. -/
abbrev turnedSpace (X : DrawnLink) : SpaceLink := ⟨X.numComponents, turnLink π X.link⟩

/-- A drawn link as a picture of its link, along the product. -/
def stillPicture (X : DrawnLink) : LinkPicture X.link :=
  ⟨X, LinkCobordism.cylinder X.link, X.link, X.link, Link.Isotopy.refl X.link,
    isTrackOf_cylinder X.link⟩

/-- A drawn link as a picture of its link, its diagram translated. -/
def shiftedPicture (X : DrawnLink) (v : ℝ × ℝ) : LinkPicture (spaceOf X).2 :=
  translatedPicture (stillPicture X) v

/-- A turned drawn link as a picture of the turned link. -/
def turnedPicture (X : DrawnLink) (w : ℝ × ℝ) : LinkPicture (turnedSpace X).2 :=
  ⟨turnedDrawn (translatedLink X w), LinkCobordism.cylinder (turnLink π X.link), _, _,
    Link.Isotopy.refl (turnLink π X.link), isTrackOf_cylinder _⟩

/-- A drawing of a union as a picture of the union. -/
def joinPicture {L K : SpaceLink} (h : IsSeparated L K)
    (a : FloerLinks.SameLink.Drawing (L.2.append K.2 h.disjoint)) :
    LinkPicture (L.join K h).2 :=
  ⟨a.toDrawnLink, LinkCobordism.cylinder (L.join K h).2, _, _,
    Link.Isotopy.refl (L.join K h).2, isTrackOf_cylinder _⟩

/-- Two links in one order and in the other are joined by a product. -/
theorem exists_swap (A B : SpaceLink) (h : ∀ i j s t, A.2 i s ≠ B.2 j t)
    (h' : ∀ i j s t, B.2 i s ≠ A.2 j t) :
    ∃ T : LinkCobordism (A.2.append B.2 h) (B.2.append A.2 h'),
      (∀ t x, (x, t) ∈ T.carrier ↔ x ∈ (A.2.append B.2 h).carrier) ∧
      (LinkCobordism.cylinder (A.2.append B.2 h)).SameFrames T := by
  obtain ⟨hA, hB⟩ := velocityAt_append A B h
  obtain ⟨T, hTc, -, hT⟩ := (LinkCobordism.cylinder (A.2.append B.2 h)).exists_sameFrames
    (M₀ := A.2.append B.2 h) (M₁ := B.2.append A.2 h')
    (LinkCobordism.cylinder (A.2.append B.2 h)).coframe
    ⟨1, one_pos, fun t _ => ⟨fun _ => Iff.rfl, fun i s =>
      congrArg collarCoframe (Link.velocityAt_apply _ i s)⟩⟩
    ⟨1, one_pos, fun t _ => ⟨fun z => by
      show z ∈ (A.2.append B.2 h).carrier ↔ z ∈ (B.2.append A.2 h').carrier
      rw [Link.carrier_append, Link.carrier_append, union_comm], fun i s => by
      refine congrArg collarCoframe (?_ : (A.2.append B.2 h).velocityAt
        ((B.2.append A.2 h') i s) = deriv ((B.2.append A.2 h') i) s)
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [funext (Link.append_castAdd B.2 A.2 h' j)]
        exact (hB _ (Link.apply_mem_carrier _ j s)).trans (Link.velocityAt_apply _ j s)
      · rw [funext (Link.append_natAdd B.2 A.2 h' j)]
        exact (hA _ (Link.apply_mem_carrier _ j s)).trans (Link.velocityAt_apply _ j s)⟩⟩
    fun V φ hφ w hw => hφ.wedge_pos hw
  exact ⟨T, fun t x => by rw [hTc]; exact Iff.rfl, hT⟩

/-- A turned union is the union of the turned links. -/
theorem turnLink_append (a : ℝ) (A B : SpaceLink) (h : ∀ i j s t, A.2 i s ≠ B.2 j t)
    (h' : ∀ i j s t, turnLink a A.2 i s ≠ turnLink a B.2 j t) :
    turnLink a (A.2.append B.2 h) = (turnLink a A.2).append (turnLink a B.2) h' :=
  Link.ext fun i s => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [turnLink_apply, Link.append_castAdd, Link.append_castAdd, turnLink_apply]
    · rw [turnLink_apply, Link.append_natAdd, Link.append_natAdd, turnLink_apply]

variable (hone : HasOneMovieMap N k) (hD : HasMovieDegree N k) (hM : HasLinkMaps N k)
  (hμ : IsMovieNatural (diagramMul N k))

include hM hμ in
/-- A cobordism that between pictures is a redrawing in the other order followed by cobordisms
traced by links that keep apart in projection exchanges the factors with the Koszul sign. -/
theorem linkMap_sideMul_of_redraw_traced {L K L' K' : SpaceLink} {c c' : ℝ}
    {h : IsSeparated L K} {h' : IsSeparated K' L'} (σ : SplitPictures h c c)
    (τ : SplitPictures h' c' c')
    {A B Z : DrawnLink} (hZ : IsBeside B A Z) {SA : LinkCobordism σ.left.target.link A.link}
    {SB : LinkCobordism σ.right.target.link B.link}
    {T : LinkCobordism σ.whole.target.link Z.link}
    (hA : (LinkCobordism.cylinder σ.left.target.link).SameFrames SA)
    (hB : (LinkCobordism.cylinder σ.right.target.link).SameFrames SB)
    (hT : (LinkCobordism.cylinder σ.whole.target.link).SameFrames T)
    {RA : LinkCobordism A.link τ.right.target.link} {RB : LinkCobordism B.link τ.left.target.link}
    {T₀ : LinkCobordism Z.link τ.whole.target.link}
    {Φ : ℝ → Link (𝓡 3) R3 B.numComponents} {Ψ : ℝ → Link (𝓡 3) R3 A.numComponents}
    (hRB : IsTracedBy B τ.left.target RB Φ) (hRA : IsTracedBy A τ.right.target RA Ψ)
    (hΦ₀ : Draws B.diagram (Φ 0) B.chart) (hΨ₀ : Draws A.diagram (Ψ 0) A.chart)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram B.numComponents,
      P.IsProjectionOf (Φ t))
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram A.numComponents,
      P.IsProjectionOf (Ψ t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      Disjoint (planeProj '' (Φ t).carrier) (planeProj '' (Ψ t).carrier))
    (hT₀ : T₀.carrier = RB.carrier ∪ RA.carrier)
    {S : LinkCobordism (L.join K h).2 (K'.join L' h').2} {SL : LinkCobordism L.2 L'.2}
    {SK : LinkCobordism K.2 K'.2}
    (isoL : (σ.left.track.stack (SA.stack RA)).IsotopicB (SL.stack τ.right.track))
    (isoK : (σ.right.track.stack (SB.stack RB)).IsotopicB (SK.stack τ.left.track))
    (isoU : (σ.whole.track.stack (T.stack T₀)).IsotopicB (S.stack τ.whole.track))
    {p q : ℤ × ℤ} {x : LinkKhR N k L.2} {y : LinkKhR N k K.2} (hx : x ∈ LinkKhR.part L.2 p)
    (hy : y ∈ LinkKhR.part K.2 q) :
    linkMap hM S (sideMul hone hD h x y) =
      ((-1 : k) ^ (p.1 * q.1)) • sideMul hone hD h' (linkMap hM SK y) (linkMap hM SL x) := by
  obtain ⟨f, hf, -⟩ := hone σ.left.target A SA
  obtain ⟨g, hg, -⟩ := hone σ.right.target B SB
  obtain ⟨m, hm, -⟩ := hone σ.whole.target Z T
  obtain ⟨f₀, hf₀, -⟩ := hone A τ.right.target RA
  obtain ⟨g₀, hg₀, -⟩ := hone B τ.left.target RB
  obtain ⟨m₀, hm₀, -⟩ := hone Z τ.whole.target T₀
  refine FloerLinks.Ball.eval_injective hone τ.whole ?_
  rw [map_smul, eval_sideMul hone hD hμ hM h' le_rfl τ,
    ← isKhRMap_linkMap hM S _ σ.whole τ.whole _ _
      (IsMovieMap.comp hm hm₀ (EmptyMovie.isotopicB_refl _)) isoU,
    ← isKhRMap_linkMap hM SL x σ.left τ.right _ _
      (IsMovieMap.comp hf hf₀ (EmptyMovie.isotopicB_refl _)) isoL,
    ← isKhRMap_linkMap hM SK y σ.right τ.left _ _
      (IsMovieMap.comp hg hg₀ (EmptyMovie.isotopicB_refl _)) isoK,
    eval_sideMul hone hD hμ hM h le_rfl σ, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply,
    movieMap_splitMul_redraw_swap hone σ.isBeside hZ hA hB hT hf hg hm
      (FloerLinks.Ball.eval_mem_part hx σ.left) (FloerLinks.Ball.eval_mem_part hy σ.right),
    map_zsmul, ← Int.cast_smul_eq_zsmul k, Int.cast_negOnePow,
    movieMap_splitMul_traced hone hZ τ.isBeside hRB hRA hΦ₀ hΨ₀ hΦ hΨ hd hT₀ hg₀ hf₀ hm₀]

/-- The track of the half turn of a drawn link. -/
def turnTrack (X : DrawnLink) : LinkCobordism X.link (turnedDrawn X).link :=
  (turnIsotopy X.link).track (Equiv.refl _) fun _ _ => rfl

/-- A turn between drawn links is a redrawing and a turn, seen between cylinders. -/
theorem isotopicB_redraw_turn {L L' M : SpaceLink} {T : LinkCobordism L.2 L'.2}
    (hT : IsProductOver T) {θ : ℝ → ℝ} {T₀ : LinkCobordism L'.2 M.2}
    (hT₀ : IsTurnTrack π (fun t => π * ramp t) T₀) {S : LinkCobordism L.2 M.2}
    (hS : IsTurnTrack π θ S) :
    ((LinkCobordism.cylinder L.2).stack (T.stack T₀)).IsotopicB
      (S.stack (LinkCobordism.cylinder M.2)) :=
  isotopicB_trans (LinkCobordism.isotopic_cylinder_stack _).symm
    (isotopicB_trans (isotopicB_of_isTurnTrack (hT.isTurnTrack_stack hT₀) hS)
      (LinkCobordism.isotopic_stack_cylinder S))

include hM hμ in
/-- **Drawn links exchange under a half turn.** -/
theorem linkMap_sideMul_turn_drawn {X Y : DrawnLink}
    (h : IsSeparated (spaceOf X) (spaceOf Y))
    (h' : IsSeparated (turnedSpace Y) (turnedSpace X)) {θ θX θY : ℝ → ℝ}
    {S : LinkCobordism (SpaceLink.join (spaceOf X) (spaceOf Y) h).2
      (SpaceLink.join (turnedSpace Y) (turnedSpace X) h').2}
    {RX : LinkCobordism (spaceOf X).2 (turnedSpace X).2}
    {RY : LinkCobordism (spaceOf Y).2 (turnedSpace Y).2}
    (hS : IsTurnTrack π θ S)
    (hX : IsTurnTrack (L := (spaceOf X)) (M := (turnedSpace X)) π θX RX)
    (hY : IsTurnTrack (L := (spaceOf Y)) (M := (turnedSpace Y)) π θY RY) {p q : ℤ × ℤ}
    {x : LinkKhR N k (spaceOf X).2} {y : LinkKhR N k (spaceOf Y).2}
    (hx : x ∈ LinkKhR.part (spaceOf X).2 p)
    (hy : y ∈ LinkKhR.part (spaceOf Y).2 q) :
    linkMap hM S (sideMul hone hD h x y) =
      ((-1 : k) ^ (p.1 * q.1)) • sideMul hone hD h' (linkMap hM RY y) (linkMap hM RX x) := by
  obtain ⟨c, hl, hr⟩ := id h
  obtain ⟨c', hl', hr'⟩ := id h'
  obtain ⟨v₁, hv₁⟩ := exists_tail_lt X
  obtain ⟨w₁, hw₁⟩ := exists_tail_gt Y
  obtain ⟨v₂, hv₂⟩ := exists_tail_lt Y
  obtain ⟨w₂, hw₂⟩ := exists_tail_gt X
  have hd : ∀ i j s t, Y.link i s ≠ X.link j t := fun i j s t e => h.disjoint j i t s e.symm
  obtain ⟨a₁, ha₁⟩ := exists_isBeside (X := translatedLink X v₁) (Y := translatedLink Y w₁)
    ⟨c, .inl ⟨hl, hr⟩⟩ h.disjoint hv₁ hw₁
  obtain ⟨a₂, ha₂⟩ := exists_isBeside (X := translatedLink Y v₂) (Y := translatedLink X w₂)
    ⟨c, .inr ⟨hl, hr⟩⟩ hd hv₂ hw₂
  obtain ⟨a₃, ha₃⟩ := exists_isBeside (X := turnedDrawn (translatedLink Y v₂))
    (Y := turnedDrawn (translatedLink X w₂)) ⟨c', .inl ⟨hl', hr'⟩⟩ h'.disjoint hv₂ hw₂
  obtain ⟨T, hTc, hT⟩ := exists_swap (spaceOf X) (spaceOf Y) h.disjoint hd
  let T₀ := (turnIsotopy a₂.toDrawnLink.link).track (K' := a₃.toDrawnLink.link) (Equiv.refl _)
    fun i s => congrArg (fun (L : Link (𝓡 3) R3 (Y.numComponents + X.numComponents)) => L i s)
      (turnLink_append π (spaceOf Y) (spaceOf X) hd h'.disjoint)
  have isoX := isotopicB_redraw_turn (L := (spaceOf X)) (L' := (spaceOf X))
    (M := (turnedSpace X)) (T := LinkCobordism.cylinder X.link)
    (T₀ := turnTrack (translatedLink X w₂)) (S := RX) (isProductOver_cylinder (spaceOf X))
    (isTurnTrack_of_turnIsotopy (L := (spaceOf X)) fun _ _ => Iff.rfl) hX
  have isoY := isotopicB_redraw_turn (L := (spaceOf Y)) (L' := (spaceOf Y))
    (M := (turnedSpace Y)) (T := LinkCobordism.cylinder Y.link)
    (T₀ := turnTrack (translatedLink Y v₂)) (S := RY) (isProductOver_cylinder (spaceOf Y))
    (isTurnTrack_of_turnIsotopy (L := (spaceOf Y)) fun _ _ => Iff.rfl) hY
  have isoS := isotopicB_redraw_turn (L := SpaceLink.join (spaceOf X) (spaceOf Y) h)
    (L' := ⟨_, a₂.toDrawnLink.link⟩)
    (M := SpaceLink.join (turnedSpace Y) (turnedSpace X) h') (T := T) (T₀ := T₀)
    hTc (isTurnTrack_of_turnIsotopy (L := ⟨_, a₂.toDrawnLink.link⟩) fun _ _ => Iff.rfl) hS
  refine linkMap_sideMul_of_redraw_traced hone hD hM hμ (c := c) (c' := c') (h := h) (h' := h')
    ⟨shiftedPicture X v₁, shiftedPicture Y w₁, joinPicture h a₁, ha₁,
      isUnionOf_cylinder h.disjoint, fun p hp => hl _ hp, fun p hp => hr _ hp⟩
    ⟨turnedPicture Y v₂, turnedPicture X w₂, joinPicture h' a₃, ha₃,
      isUnionOf_cylinder h'.disjoint, fun p hp => hl' _ hp, fun p hp => hr' _ hp⟩
    ha₂ (LinkCobordism.SameFrames.refl _) (LinkCobordism.SameFrames.refl _) hT
    (RA := turnTrack (translatedLink X w₂)) (RB := turnTrack (translatedLink Y v₂)) (T₀ := T₀)
    (Φ := fun t => turnLink (π * ramp t) Y.link) (Ψ := fun t => turnLink (π * ramp t) X.link)
    ⟨fun i => contDiff_turnLink (contDiff_const.mul contDiff_ramp) _ i, fun _ _ _ => Iff.rfl⟩
    ⟨fun i => contDiff_turnLink (contDiff_const.mul contDiff_ramp) _ i, fun _ _ _ => Iff.rfl⟩
    ?_ ?_ (fun t _ => (draws_turn Y.draws _).2.1) (fun t _ => (draws_turn X.draws _).2.1)
    (fun t _ => ?_) ?_
    isoX isoY isoS hx hy
  · show Draws (translatedLink Y v₂).diagram (turnLink (π * ramp 0) Y.link) _
    rw [ramp_zero, mul_zero, turnLink_zero]
    exact (translatedLink Y v₂).draws
  · show Draws (translatedLink X w₂).diagram (turnLink (π * ramp 0) X.link) _
    rw [ramp_zero, mul_zero, turnLink_zero]
    exact (translatedLink X w₂).draws
  · show Disjoint (planeProj '' (turnLink (π * ramp t) Y.link).carrier)
      (planeProj '' (turnLink (π * ramp t) X.link).carrier)
    rw [carrier_turnLink, carrier_turnLink, disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, e⟩
    simp only [← verticalTurn_eq_turn, planeProj_verticalTurn] at e
    exact absurd (congrArg Prod.fst ((planeTurn _).injective e))
      (ne_of_lt ((hl w hw).trans (hr u hu)))
  · ext ⟨z, t⟩
    show z ∈ (turnLink (π * ramp t) (Y.link.append X.link hd)).carrier ↔
      z ∈ (turnLink (π * ramp t) Y.link).carrier ∨ z ∈ (turnLink (π * ramp t) X.link).carrier
    rw [carrier_turnLink, Link.carrier_append, image_union, carrier_turnLink, carrier_turnLink]
    exact Iff.rfl

variable {L K L' K' : SpaceLink}

/-- Half turns carry tracks: the turned cobordism, and the square with the turns at its ends. -/
theorem exists_carried_turn {A A' : SpaceLink} (C : LinkCobordism A.2 L.2)
    (hA : RoundLink.IsImage halfTurnSphere A.round A'.round) {θ : ℝ → ℝ}
    {S : LinkCobordism L.2 L'.2} (hS : IsTurnTrack π θ S) :
    ∃ C' : LinkCobordism A'.2 L'.2,
      IsCarried (sweep (Motion.ofSpaceMotion halfTurn) fun _ => 1) C C' ∧
      ∀ (φ : ℝ → ℝ) (R : LinkCobordism A.2 A'.2), IsTurnTrack π φ R →
        ∀ z : LinkKhR N k A.2,
          linkMap hM C' (linkMap hM R z) = linkMap hM S (linkMap hM C z) := by
  obtain ⟨C', R₀, R₁, hC, hR₀, hR₁, hsq⟩ := exists_halfTurned C hA (isImage_of_isTurnTrack hS)
  refine ⟨C', hC, fun φ R hR z => ?_⟩
  have e := DFunLike.congr_fun (linkMap_isotopic hM hsq) z
  simp only [linkMap_stack, linkMap_cylinder, LinearMap.id_comp, LinearMap.comp_id,
    LinearMap.comp_apply] at e
  rw [linkMap_isotopic hM (isotopicB_of_isTurnTrack hR hR₀), e,
    linkMap_isotopic hM (isotopicB_of_isTurnTrack hR₁ hS)]

include hone in
/-- A class as the image of one of a drawn link under a track that keeps to an open set. -/
theorem exists_drawn_class {n : ℕ} {L : Link (𝓡 3) R3 n} {Ω : Set R3} (hΩ : IsOpen Ω)
    (hL : ∀ z ∈ L.carrier, z ∈ Ω) {p : ℤ × ℤ} {x : LinkKhR N k L} (hx : x ∈ LinkKhR.part L p) :
    ∃ (X : DrawnLink) (C : LinkCobordism (spaceOf X).2 L) (x' : LinkKhR N k (spaceOf X).2),
      (∀ w ∈ C.carrier, w.1 ∈ Ω) ∧ x' ∈ LinkKhR.part (spaceOf X).2 p ∧ linkMap hM C x' = x := by
  obtain ⟨P, ⟨B, φ, hφ⟩, hP⟩ := exists_linkPicture_mem L hΩ hL
  refine ⟨P.target, P.track.reverse, linkMap hM P.track x, fun w hw => hP (w.1, 1 - w.2) hw,
    mem_part_of_eval_mem hone (stillPicture P.target) ?_, ?_⟩
  · rw [← isKhRMap_linkMap hM P.track x P (stillPicture P.target) _ _
      (isMovieMap_cylinder k P.target) (EmptyMovie.isotopicB_refl _)]
    exact FloerLinks.Ball.eval_mem_part hx P
  · rw [← LinearMap.comp_apply, ← linkMap_stack,
      linkMap_isotopic hM (FloerLinks.Ball.isotopicB_stack_reverse hφ).symm, linkMap_cylinder,
      LinearMap.id_apply]

include hM hμ in
/-- **Half turns exchange the factors, with the Koszul sign.** -/
theorem linkMap_sideMul_turn (h : IsSeparated L K) (h' : IsSeparated K' L') {θ θL θK : ℝ → ℝ}
    {S : LinkCobordism (L.join K h).2 (K'.join L' h').2} {SL : LinkCobordism L.2 L'.2}
    {SK : LinkCobordism K.2 K'.2}
    (hS : IsTurnTrack π θ S) (hSL : IsTurnTrack π θL SL) (hSK : IsTurnTrack π θK SK)
    {p q : ℤ × ℤ} {x : LinkKhR N k L.2} {y : LinkKhR N k K.2} (hx : x ∈ LinkKhR.part L.2 p)
    (hy : y ∈ LinkKhR.part K.2 q) :
    linkMap hM S (sideMul hone hD h x y) =
      ((-1 : k) ^ (p.1 * q.1)) • sideMul hone hD h' (linkMap hM SK y) (linkMap hM SL x) := by
  obtain ⟨c, hl, hr⟩ := id h
  obtain ⟨X, CL, x', hCL, hx', rfl⟩ := exists_drawn_class hone hM
    (isOpen_lt (f := fun z : R3 => z 0) (by fun_prop) continuous_const) hl hx
  obtain ⟨Y, CK, y', hCK, hy', rfl⟩ := exists_drawn_class hone hM
    (isOpen_lt (g := fun z : R3 => z 0) continuous_const (by fun_prop)) hr hy
  have hXc := (ends_subset (L := (spaceOf X)) (L' := L) (P := fun z => z 0 < c) hCL).1
  have hYc := (ends_subset (L := (spaceOf Y)) (L' := K) (P := fun z => c < z 0) hCK).1
  have hXY : IsSeparated (spaceOf X) (spaceOf Y) := ⟨c, hXc, hYc⟩
  have hturn : ∀ z : R3, turn π z 0 = -z 0 := fun z => by simp [turn]
  have hYX : IsSeparated (turnedSpace Y) (turnedSpace X) := by
    refine ⟨-c, fun z hz => ?_, fun z hz => ?_⟩ <;> rw [carrier_turnLink] at hz <;>
      obtain ⟨w, hw, rfl⟩ := hz <;> rw [hturn]
    · exact neg_lt_neg (hYc w hw)
    · exact neg_lt_neg (hXc w hw)
  obtain ⟨CU, hCU⟩ := exists_isUnionOf (c := c) (L := (spaceOf X)) (K := (spaceOf Y)) CL CK hCL
    hCK hXY h
  obtain ⟨CL', hcL, eL⟩ := exists_carried_turn (N := N) (k := k) hM (A := (spaceOf X))
    (A' := (turnedSpace X)) CL (isImage_turnLink X.link) hSL
  obtain ⟨CK', hcK, eK⟩ := exists_carried_turn (N := N) (k := k) hM (A := (spaceOf Y))
    (A' := (turnedSpace Y)) CK (isImage_turnLink Y.link) hSK
  obtain ⟨CU', hcU, eU⟩ := exists_carried_turn (N := N) (k := k) hM CU
    (isImage_join_swap hXY hYX (isImage_turnLink X.link) (isImage_turnLink Y.link)) hS
  obtain ⟨RX, -, hRX⟩ := exists_halfTurn_track (X := (spaceOf X))
    (Y := (turnedSpace X)) (isImage_turnLink X.link)
  obtain ⟨RY, -, hRY⟩ := exists_halfTurn_track (X := (spaceOf Y))
    (Y := (turnedSpace Y)) (isImage_turnLink Y.link)
  obtain ⟨R, -, hR⟩ := exists_halfTurn_track
    (isImage_join_swap hXY hYX (isImage_turnLink X.link) (isImage_turnLink Y.link))
  have hU₀ := hcU.isUnionOf hcL hcK hCU
    (disjoint_left.2 fun w hw hw' => lt_asymm (show w.1 0 < c from hCL w hw) (hCK w hw'))
  have side : ∀ {A A' M M' : SpaceLink} {C : LinkCobordism A.2 M.2} {C' : LinkCobordism A'.2 M'.2},
      IsCarried (sweep (Motion.ofSpaceMotion halfTurn) fun _ => 1) C C' →
      ∀ w ∈ C'.carrier, ∃ u ∈ C.carrier, w.1 0 = -u.1 0 := by
    intro A A' M M' C C' hC w hw
    rw [hC.carrier] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    refine ⟨u, hu, ?_⟩
    show halfTurn.toFun 1 u.1 0 = _
    rw [halfTurn_apply, mul_one, hturn]
  rw [sideMul, ← linkMap_linkMul hone hD hasSplitPictures hμ hM (h := hXY) (h' := h) hCL hCK hCU,
    ← eU _ R hR, ← sideMul,
    linkMap_sideMul_turn_drawn hone hD hM hμ hXY hYX hR hRX hRY hx' hy', map_smul,
    sideMul, linkMap_linkMul hone hD hasSplitPictures hμ hM (c := -c) (h := hYX) (h' := h')
      (S := CK') (S' := CL') (T := CU')
      (fun w hw => by obtain ⟨u, hu, e⟩ := side hcK w hw; rw [e]; exact neg_lt_neg (hCK u hu))
      (fun w hw => by obtain ⟨u, hu, e⟩ := side hcL w hw; rw [e]; exact neg_lt_neg (hCL u hu))
      ⟨hU₀.1.trans (union_comm _ _), hU₀.2.2, hU₀.2.1⟩, ← sideMul,
    eK _ RY hRY, eL _ RX hRX]

end FurtherProofs.LasagnaAlgebra

end
