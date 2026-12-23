/-
Loose data capped on the edges, out of diagrams in the content boxes of the vertices.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CapExchange
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CapGeometry
import Canon.Lemmas.RibbonGraph.Juxtaposition

/-!
# Capped data

Diagrams with empty bottom and the legs of a vertex on top are placed in the content boxes, and
on every edge two coupons of the identity, joined by the middle lane, close their free bases.
This gives loose data in the core, and deforming the diagrams moves the graphs of these data by
loose moves inside the core.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.cappedFigure`: the figure of the capped data.
* `LatticeConjectures.Skein.LegBases`: the free bases of the contents at the legs.
* `LatticeConjectures.Skein.LegBases.shape`: the capped data.

## Main results

* `LatticeConjectures.Skein.exists_shape_cappedFigure`: loose data in the core with this figure.
* `LatticeConjectures.Skein.isLooseIsotopic_cappedFigure`: deformable contents give isotopic
  graphs inside the core.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open RibbonGraphB.Exists
open scoped ContDiff Manifold

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace ThickGraph

/-- The figure of diagrams in the content boxes and the caps of all edges. -/
def cappedFigure (P : V → BoxProfile) (Q : BandProfile) (up : E → Bool) (col : E → C)
    (L : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))) :
    Figure C :=
  (⨆ v, (L v).figure.map ((P v).contentBox G v)) ⊔ capFigure G Q fun e => (col e, up e)

end ThickGraph

/-! ### The capped graph -/

/-- Free bases of coloured graphs, one at each leg, with the colour and sign of the leg. -/
structure LegBases (up : E → Bool) (col : E → C) (gr : V → RibbonGraphB)
    (cols : ∀ v, (gr v).Colouring C) where
  /-- The base at a leg. -/
  base : ∀ d : D, Fin (gr (Γ.vert d)).ribbons × Bool
  isFree : ∀ d, (gr (Γ.vert d)).IsFree (base d)
  colour : ∀ d, (cols (Γ.vert d)).ribbon (base d).1 = col (Γ.edge d)
  upward : ∀ d, (gr (Γ.vert d)).upward (base d) true = !(G.isHead d == up (Γ.edge d))
  injective :
    Function.Injective fun d => (⟨Γ.vert d, base d⟩ : Σ v, Fin (gr v).ribbons × Bool)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A base hanging below is directed upwards when the same base standing above is not. -/
theorem upward_false_eq_not (Δ : RibbonGraphB) (b : Fin Δ.ribbons × Bool) :
    Δ.upward b false = !Δ.upward b true := by
  unfold RibbonGraphB.upward
  cases b.2 == Δ.dir b.1 <;> rfl

/-- The object of a base is that of its signed colour. -/
theorem legColour_eq_signedObj (Δ : RibbonGraphB) (col : Fin Δ.ribbons → C) (below : Bool)
    (b : Fin Δ.ribbons × Bool) :
    Δ.legColour col below b = signedObj (col b.1, Δ.upward b below) := by
  unfold RibbonGraphB.legColour
  cases Δ.upward b below <;> rfl

/-- The ribbons of capped data: those of the contents and the lanes. -/
abbrev CapPiece (E : Type*) (gr : V → RibbonGraphB) :=
  (Σ v, Fin (gr v).ribbons) ⊕ E

/-- The coupons of capped data: those of the contents and the caps. -/
abbrev CapCoupon (E : Type*) (gr : V → RibbonGraphB) :=
  (Σ v, Fin (gr v).coupons) ⊕ E × Bool

/-- The directions of the ribbons of capped data. -/
def capDir (up : E → Bool) (gr : V → RibbonGraphB) : CapPiece E gr → Bool
  | .inl r => (gr r.1).dir r.2
  | .inr e => up e

/-- Which ribbons of capped data are annuli. -/
def capAnnular (gr : V → RibbonGraphB) : CapPiece E gr → Bool
  | .inl r => (gr r.1).annular r.2
  | .inr _ => false

/-- The colours of the ribbons of capped data. -/
def capCol (col : E → C) {gr : V → RibbonGraphB} (cols : ∀ v, (gr v).Colouring C) :
    CapPiece E gr → C
  | .inl r => (cols r.1).ribbon r.2
  | .inr e => col e

/-- The object contributed by a base of capped data. -/
def capObj (up : E → Bool) (col : E → C) {gr : V → RibbonGraphB}
    (cols : ∀ v, (gr v).Colouring C) (below : Bool) (z : CapPiece E gr × Bool) : C :=
  signedObj (capCol col cols z.1, (z.2 == capDir up gr z.1) == below)

/-- The colours of the coupons of capped data. -/
def capArrow (up : E → Bool) (col : E → C) {gr : V → RibbonGraphB}
    (cols : ∀ v, (gr v).Colouring C) : CapCoupon E gr → Arrow C
  | .inl c => Arrow.mk ((cols c.1).coupon c.2)
  | .inr (e, _) => Arrow.mk (𝟙 (signedObj (col e, up e)))

section Maps

variable (P : V → BoxProfile) (Q : BandProfile) {gr : V → RibbonGraphB}
  (γ ν : ∀ v, Fin (gr v).ribbons → ℝ → ℝ × ℝ × ℝ)
  (sq : ∀ v, Fin (gr v).coupons → ℝ × ℝ → ℝ × ℝ × ℝ)

/-- The curves of capped data. -/
def capStrand : CapPiece E gr → ℝ → ℝ × ℝ × ℝ
  | .inl r => fun s => (P r.1).contentBox G r.1 (γ r.1 r.2 s)
  | .inr e => fun s => Q.bandBox G e (lanePlace s)

/-- The framings of capped data. -/
def capFraming : CapPiece E gr → ℝ → ℝ × ℝ × ℝ
  | .inl r => fun s => fderiv ℝ ((P r.1).contentBox G r.1) (γ r.1 r.2 s) (ν r.1 r.2 s)
  | .inr e => fun s => fderiv ℝ (Q.bandBox G e) (lanePlace s) (1, 0, 0)

/-- The squares of capped data. -/
def capSquare : CapCoupon E gr → ℝ × ℝ → ℝ × ℝ × ℝ
  | .inl c => fun q => (P c.1).contentBox G c.1 (sq c.1 c.2 q)
  | .inr (e, b) => fun q => Q.bandBox G e (capPlace b q)

end Maps

namespace LegBases

variable {G} {up : E → Bool} {col : E → C} {gr : V → RibbonGraphB}
  {cols : ∀ v, (gr v).Colouring C} (B : LegBases G up col gr cols)

include B

/-- The bases at the coupons: at a cap one base of the lane and one base at a leg. -/
def pieceLegs : CapCoupon E gr → Bool → List (CapPiece E gr × Bool)
  | .inl c, top => ((gr c.1).legs c.2 top).map fun b => (.inl ⟨c.1, b.1⟩, b.2)
  | .inr (e, b), top =>
    bif top == b then
      [(.inl ⟨Γ.vert (G.endDart e b), (B.base (G.endDart e b)).1⟩, (B.base (G.endDart e b)).2)]
    else [(.inr e, b)]

/-- No base is attached twice to one base of a coupon. -/
theorem pieceLegs_nodup (c : CapCoupon E gr) (top : Bool) : (B.pieceLegs c top).Nodup := by
  rcases c with c | ⟨e, b⟩
  · refine (RibbonGraphB.legs_nodup _ _ _).map ?_
    rintro ⟨r, x⟩ ⟨r', x'⟩ h
    simp_all
  · cases h : top == b <;> simp [pieceLegs, h]

/-- No base is attached to two bases of coupons. -/
theorem pieceLegs_disjoint (c : CapCoupon E gr) (top : Bool) (c' : CapCoupon E gr) (top' : Bool)
    (hne : (c, top) ≠ (c', top')) : (B.pieceLegs c top).Disjoint (B.pieceLegs c' top') := by
  have hfree : ∀ {v : V} {c : Fin (gr v).coupons} {top : Bool} {d : D} {b : Fin (gr v).ribbons},
      (b, (B.base d).2) ∈ (gr v).legs c top →
      ¬(v = Γ.vert d ∧ HEq b (B.base d).1) := by
    rintro v c top d b hm ⟨rfl, he⟩
    obtain rfl := eq_of_heq he
    exact (B.isFree d).2 c top hm
  intro z hz hz'
  rcases c with ⟨v, c⟩ | ⟨e, b⟩ <;> rcases c' with ⟨v', c'⟩ | ⟨e', b'⟩
  · obtain ⟨⟨r, x⟩, hm, rfl⟩ := List.mem_map.1 hz
    obtain ⟨⟨r', x'⟩, hm', he⟩ := List.mem_map.1 hz'
    simp only [Prod.mk.injEq, Sum.inl.injEq] at he
    obtain ⟨he, rfl⟩ := he
    cases he
    exact (gr v).legs_disjoint c top c' top' (fun h => hne (by simp_all)) hm hm'
  · obtain ⟨⟨r, x⟩, hm, rfl⟩ := List.mem_map.1 hz
    cases h : top' == b' <;> simp only [pieceLegs, h, cond_false, List.mem_cons, Prod.mk.injEq,
      reduceCtorEq, false_and, List.not_mem_nil, or_self, cond_true, Sum.inl.injEq, Sigma.mk.injEq,
      or_false] at hz'
    obtain ⟨h1, rfl⟩ := hz'
    exact hfree hm h1
  · obtain ⟨⟨r', x'⟩, hm, rfl⟩ := List.mem_map.1 hz'
    cases h : top == b <;> simp only [pieceLegs, h, cond_false, List.mem_cons, Prod.mk.injEq,
      reduceCtorEq, false_and, List.not_mem_nil, or_self, cond_true, Sum.inl.injEq, Sigma.mk.injEq,
      or_false] at hz
    obtain ⟨h1, rfl⟩ := hz
    exact hfree hm h1
  · cases h : top == b <;> cases h' : top' == b' <;>
      simp only [pieceLegs, h, h', cond_true, cond_false, List.mem_singleton] at hz hz' <;>
      rw [hz] at hz' <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hz'
    · obtain rfl := Sum.inr.inj h1
      obtain rfl : b = b' := h2
      refine hne (Prod.ext rfl ?_)
      cases top <;> cases top' <;> cases b <;> simp_all
    · exact Sum.inr_ne_inl h1
    · exact Sum.inl_ne_inr h1
    · obtain ⟨hv, h3⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj h1)
      have hd : G.endDart e b = G.endDart e' b' := B.injective (by
        refine Sigma.ext hv ?_
        dsimp only
        revert h2 h3
        generalize B.base (G.endDart e b) = p
        generalize B.base (G.endDart e' b') = p'
        revert p p'
        rw [hv]
        intro p p' h2 h3
        exact heq_of_eq (Prod.ext (eq_of_heq h3) h2))
      obtain rfl : e = e' := by rw [← G.edge_endDart e b, hd, G.edge_endDart]
      obtain rfl : b = b' := by rw [← G.isHead_endDart e b, hd, G.isHead_endDart]
      refine hne (Prod.ext rfl ?_)
      simp_all

variable [Finite V] [Finite E]

/-- The graph of capped data. -/
abbrev graph : RibbonGraphB where
  ribbons := Nat.card (CapPiece E gr)
  coupons := Nat.card (CapCoupon E gr)
  dir r := capDir up gr ((Finite.equivFin _).symm r)
  annular r := capAnnular gr ((Finite.equivFin _).symm r)
  legs c top := (B.pieceLegs ((Finite.equivFin _).symm c) top).map
    (Prod.map (Finite.equivFin _) id)
  legs_nodup c top := (B.pieceLegs_nodup _ top).map
    ((Finite.equivFin _).injective.prodMap Function.injective_id)
  legs_disjoint c top c' top' hne := by
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x', hx', he⟩ := List.mem_map.1 hz'
    obtain rfl := ((Finite.equivFin _).injective.prodMap Function.injective_id) he
    refine B.pieceLegs_disjoint _ top _ top' (fun h => hne ?_) hx hx'
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h ⊢
    exact h
  annular_not_leg r e c top hr hm := by
    obtain ⟨⟨p, x⟩, hx, he⟩ := List.mem_map.1 hm
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Equiv.symm_apply_apply] at hr
    revert hx
    rcases (Finite.equivFin (CapCoupon E gr)).symm c with ⟨v, c'⟩ | ⟨e, b⟩ <;> intro hx
    · obtain ⟨b', hb, he⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (gr v).annular_not_leg b'.1 b'.2 c' top hr hb
    · cases h : top == b <;> simp only [pieceLegs, h, cond_false, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false, cond_true] at hx <;> obtain ⟨rfl, rfl⟩ := hx
      · simp [capAnnular] at hr
      · simp [capAnnular, (B.isFree _).1] at hr

/-- The bases at a coupon of capped data. -/
theorem mem_graph_legs {c : CapCoupon E gr} {top e : Bool} {p : CapPiece E gr}
    (h : (p, e) ∈ B.pieceLegs c top) :
    (Finite.equivFin _ p, e) ∈ B.graph.legs (Finite.equivFin _ c) top := by
  change _ ∈ List.map _ (B.pieceLegs ((Finite.equivFin _).symm (Finite.equivFin _ c)) top)
  rw [Equiv.symm_apply_apply]
  exact List.mem_map.2 ⟨_, h, rfl⟩

omit [Finite V] [Finite E] in
/-- The base at a leg is attached to the cap of its end of the edge. -/
theorem base_mem_pieceLegs (d : D) :
    ((.inl ⟨Γ.vert d, (B.base d).1⟩, (B.base d).2) : CapPiece E gr × Bool) ∈
      B.pieceLegs (.inr (Γ.edge d, G.isHead d)) (G.isHead d) := by
  simp only [pieceLegs, beq_self_eq_true, cond_true, List.mem_singleton]
  rw [G.endDart_isHead]

/-- The objects carried by the bases of the coupons. -/
theorem baseColour_graph (c : Fin B.graph.coupons) (top : Bool) :
    B.graph.baseColour (fun r => capCol col cols ((Finite.equivFin _).symm r)) c top =
      bif top then (capArrow up col cols ((Finite.equivFin _).symm c)).right
      else (capArrow up col cols ((Finite.equivFin _).symm c)).left := by
  have h0 : B.graph.baseColour (fun r => capCol col cols ((Finite.equivFin _).symm r)) c top =
      tensorList
        ((B.pieceLegs ((Finite.equivFin _).symm c) top).map (capObj up col cols !top)) := by
    rw [RibbonGraphB.baseColour, List.map_map]
    refine congrArg tensorList (List.map_congr_left fun z _ => ?_)
    rw [Function.comp_apply, legColour_eq_signedObj]
    simp only [capObj, RibbonGraphB.upward, Prod.map_fst, Prod.map_snd, id_eq,
      Equiv.symm_apply_apply]
  rw [h0]
  rcases (Finite.equivFin (CapCoupon E gr)).symm c with ⟨v, c'⟩ | ⟨e, b⟩
  · have hl : ∀ top, tensorList (((gr v).legs c' top).map (fun x : Fin _ × Bool =>
        ((Sum.inl ⟨v, x.1⟩ : CapPiece E gr), x.2)) |>.map (capObj up col cols !top)) =
          (gr v).baseColour (cols v).ribbon c' top := fun top => by
      rw [List.map_map]
      exact congrArg tensorList (List.map_congr_left fun x _ =>
        (legColour_eq_signedObj _ _ _ x).symm)
    cases top <;> exact hl _
  · have hd := B.upward (G.endDart e b)
    have hc := B.colour (G.endDart e b)
    have hd' := upward_false_eq_not (gr _) (B.base (G.endDart e b))
    rw [G.edge_endDart] at hd hc
    rw [G.isHead_endDart] at hd
    rw [hd] at hd'
    unfold RibbonGraphB.upward at hd hd'
    cases top <;> cases b <;>
      simp [pieceLegs, capObj, capArrow, capCol, capDir, tensorList, hc, hd, hd']

/-- The colouring of capped data. -/
abbrev colouring : B.graph.Colouring C where
  ribbon r := capCol col cols ((Finite.equivFin _).symm r)
  coupon c := eqToHom (B.baseColour_graph c false) ≫
    (capArrow up col cols ((Finite.equivFin _).symm c)).hom ≫
      eqToHom (B.baseColour_graph c true).symm

/-! ### The capped data -/

variable (P : V → BoxProfile) (Q : BandProfile)
  (γ ν : ∀ v, Fin (gr v).ribbons → ℝ → ℝ × ℝ × ℝ)
  (sq : ∀ v, Fin (gr v).coupons → ℝ × ℝ → ℝ × ℝ × ℝ)

/-- The capped data of given curves, framings and squares of the contents. -/
abbrev shape : Shape C :=
  Shape.mk B.graph B.colouring (fun r => capStrand G P Q γ ((Finite.equivFin _).symm r))
    (fun r => capFraming G P Q γ ν ((Finite.equivFin _).symm r))
    fun c => capSquare G P Q sq ((Finite.equivFin _).symm c)

/-- The curve of a ribbon of capped data. -/
theorem shape_strand (p : CapPiece E gr) :
    (B.shape P Q γ ν sq).strand (Finite.equivFin _ p) = capStrand G P Q γ p :=
  congrArg (capStrand G P Q γ) ((Finite.equivFin _).symm_apply_apply p)

/-- The framing of a ribbon of capped data. -/
theorem shape_framing (p : CapPiece E gr) :
    (B.shape P Q γ ν sq).framing (Finite.equivFin _ p) = capFraming G P Q γ ν p :=
  congrArg (capFraming G P Q γ ν) ((Finite.equivFin _).symm_apply_apply p)

/-- The square of a coupon of capped data. -/
theorem shape_plaque (c : CapCoupon E gr) :
    (B.shape P Q γ ν sq).plaque (Finite.equivFin _ c) = capSquare G P Q sq c :=
  congrArg (capSquare G P Q sq) ((Finite.equivFin _).symm_apply_apply c)

/-- The colour of a coupon of capped data. -/
theorem arrow_coupon (c : CapCoupon E gr) :
    Arrow.mk (B.colouring.coupon (Finite.equivFin _ c)) = capArrow up col cols c :=
  (arrow_mk_eqToHom_comp _ _ _).trans
    (congrArg (capArrow up col cols) ((Finite.equivFin _).symm_apply_apply c))

/-- Capped data lie in the core. -/
theorem shapePoints_shape_subset : shapePoints (B.shape P Q γ ν sq) ⊆ G.core := by
  rintro x (hx | hx) <;> obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hx
  · change capStrand G P Q γ ((Finite.equivFin _).symm i) t ∈ G.core
    rcases (Finite.equivFin (CapPiece E gr)).symm i with r | e
    · exact (P r.1).contentBox_mem_core G r.1 _
    · exact Q.range_bandBox_subset_core G e (mem_range_self _)
  · change capSquare G P Q sq ((Finite.equivFin _).symm i) t ∈ G.core
    rcases (Finite.equivFin (CapCoupon E gr)).symm i with c | ⟨e, b⟩
    · exact (P c.1).contentBox_mem_core G c.1 _
    · exact Q.range_bandBox_subset_core G e (mem_range_self _)

omit B [Finite V] [Finite E] in
/-- The two coupons of a lane in a band box are the caps of its edge. -/
theorem image_laneExpr_snd_eq_capSquare (e : E) :
    (fun w => (Q.bandBox G e ∘ w.1, w.2)) ''
      (laneExpr (X := FreeMonoidalCategory.of (col e, up e))
        (Y := FreeMonoidalCategory.of (col e, up e)) (col e, up e)
        (𝟙 (signedObj (col e, up e))) (𝟙 (signedObj (col e, up e)))).figure.2 =
      {(unitSquare.domRestrict (capSquare G P Q sq (.inr (e, false))),
          capArrow up col cols (.inr (e, false))),
        (unitSquare.domRestrict (capSquare G P Q sq (.inr (e, true))),
          capArrow up col cols (.inr (e, true)))} := by
  erw [figure_laneExpr_snd]
  simp only [image_pair]
  have h1 : ∀ X : C, Arrow.mk (𝟙 X ≫ 𝟙 X ≫ 𝟙 X) = Arrow.mk (𝟙 X) := fun X => by simp
  have hf : (Q.bandBox G e ∘ squeeze false ∘ unitSquare.domRestrict square) =
      unitSquare.domRestrict (capSquare G P Q sq (.inr (e, false))) := funext fun q => by
    simp [capSquare, domRestrict, squeeze_square_eq_capPlace]
  have ht : (Q.bandBox G e ∘ squeeze true ∘ squeeze true ∘ unitSquare.domRestrict square) =
      unitSquare.domRestrict (capSquare G P Q sq (.inr (e, true))) := funext fun q => by
    simp [capSquare, domRestrict, squeeze_squeeze_square_eq_capPlace]
  rw [hf, ht]
  simp only [rowIso, Iso.refl_hom, Iso.refl_inv, capArrow]
  erw [h1]
  rfl

/-- The figure of capped data. -/
theorem shapeFigure_shape (hγ : ∀ v r, Differentiable ℝ (γ v r)) :
    shapeFigure (B.shape P Q γ ν sq) =
      (⨆ v, (shapeFigure (Shape.mk (gr v) (cols v) (γ v) (ν v) (sq v))).map
        ((P v).contentBox G v)) ⊔ capFigure G Q fun e => (col e, up e) := by
  have hd : ∀ v r s, deriv (fun s => (P v).contentBox G v (γ v r s)) s =
      fderiv ℝ ((P v).contentBox G v) (γ v r s) (deriv (γ v r) s) := fun v r s =>
    deriv_comp_space (((contDiffOn_univ.1 ((P v).isPositiveMap_contentBox G v).contDiffOn
      ).differentiable (by simp)) _) (hγ v r s)
  have hl : ∀ e s, deriv (fun s => Q.bandBox G e (lanePlace s)) s =
      fderiv ℝ (Q.bandBox G e) (lanePlace s) (0, 0, 1 / 2) := fun e s => by
    rw [deriv_comp_space (((contDiffOn_univ.1 (Q.isPositiveMap_bandBox G e).contDiffOn
      ).differentiable (by simp)) _) (contDiff_lanePlace.differentiable (by simp) _),
      deriv_lanePlace]
  refine Prod.ext ?_ ?_
  · ext z
    simp only [shapeFigure, capFigure, Figure.map, Prod.fst_sup, Prod.fst_iSup,
      sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨p, rfl⟩ := (Finite.equivFin (CapPiece E gr)).surjective i
      simp only [shape_strand, shape_framing, Equiv.symm_apply_apply]
      rcases p with ⟨v, r⟩ | e
      · refine Or.inl ⟨v, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        simp only [capStrand, capFraming, capDir, capCol, map_add, map_smul, hd]
      · refine Or.inr ⟨e, (lanePlace s, (0, 0, a / 2 * outward (up e)), (b, 0, c / 2), col e),
          ⟨(mem_figure_laneExpr_iff _ _ ?_).2 ?_, ?_⟩, ?_⟩
        · constructor <;> simp only [lanePlace] <;> linarith [hs.1, hs.2]
        · obtain ⟨j⟩ : Nonempty (Fin (ends (FreeMonoidalCategory.of (col e, up e))).length) :=
            ⟨⟨0, Nat.one_pos⟩⟩
          obtain ⟨h1, h2⟩ := rowY_single j
          exact ⟨_, (mem_boundary_pts_iff _).2 ⟨j, rfl⟩, a / 2, by positivity, b, hb,
            by simp [lanePlace, h1, h2]⟩
        · constructor <;> simp only [lanePlace] <;> linarith [hs.1, hs.2]
        · simp only [capStrand, capFraming, capDir, capCol, hl, ← map_smul, ← map_add]
          refine Prod.ext rfl (Prod.ext (congrArg _ ?_) (Prod.ext (congrArg _ ?_) rfl)) <;>
            simp [Prod.ext_iff] <;> ring_nf <;> simp only [and_self]
    · rintro (⟨v, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩ | ⟨e, w, ⟨hw, hh⟩, rfl⟩)
      · refine ⟨Finite.equivFin _ (Sum.inl ⟨v, r⟩), s, hs, a, ha, b, hb, c, ?_⟩
        simp only [shape_strand, shape_framing, Equiv.symm_apply_apply, capStrand, capFraming,
          capDir, capCol, map_add, map_smul, hd]
      · obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, X⟩ := w
        obtain ⟨b₀, hb₀, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
          (mem_figure_laneExpr_iff _ _ hh).1 hw
        obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 hb₀
        obtain ⟨h1, h2⟩ := rowY_single j
        simp only [h1, h2, mul_one, mul_zero] at e1 e2 e3 e4 e5 e6 e7 e8 hh
        subst e1 e2 e3 e4 e5 e6 e7 e8
        have hp : lanePlace (2 * (p3 - 1 / 3)) = (1 / 2, 1 / 2, p3) := by
          simp [lanePlace]
        refine ⟨Finite.equivFin _ (Sum.inr e), 2 * (p3 - 1 / 3),
          ⟨by linarith [hh.1], by linarith [hh.2]⟩, 2 * x, by positivity, n1, hy, 2 * n3, ?_⟩
        simp only [shape_strand, shape_framing, Equiv.symm_apply_apply, capStrand, capFraming,
          capDir, capCol, hl, hp, ← map_smul, ← map_add]
        refine Prod.ext rfl (Prod.ext (congrArg _ ?_) (Prod.ext (congrArg _ ?_) rfl)) <;>
          simp [Prod.ext_iff] <;> ring_nf <;> simp only [and_self]
  · have hcap := fun e =>
      image_laneExpr_snd_eq_capSquare (G := G) (up := up) (col := col) (cols := cols) P Q sq e
    ext w
    simp only [capFigure, Prod.snd_sup, Prod.snd_iSup, sup_eq_union,
      iSup_eq_iUnion, mem_union, mem_iUnion]
    simp only [Figure.map, hcap, mem_insert_iff, mem_singleton_iff]
    simp only [shapeFigure, mem_image, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨c, rfl⟩ := (Finite.equivFin (CapCoupon E gr)).surjective i
      rw [shape_plaque, arrow_coupon]
      rcases c with ⟨v, c⟩ | ⟨e, b⟩
      · exact Or.inl ⟨v, _, ⟨c, rfl⟩, rfl⟩
      · exact Or.inr ⟨e, by cases b <;> simp⟩
    · rintro (⟨v, _, ⟨c, rfl⟩, rfl⟩ | ⟨e, rfl | rfl⟩)
      · refine ⟨Finite.equivFin _ (Sum.inl ⟨v, c⟩), ?_⟩
        rw [shape_plaque, arrow_coupon]
        rfl
      · refine ⟨Finite.equivFin _ (Sum.inr (e, false)), ?_⟩
        rw [shape_plaque, arrow_coupon]
      · refine ⟨Finite.equivFin _ (Sum.inr (e, true)), ?_⟩
        rw [shape_plaque, arrow_coupon]

end LegBases

namespace LegBases

variable {G} {up : E → Bool} {col : E → C} {P : V → BoxProfile} {Q : BandProfile}
  {L : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))}
  (B : LegBases G up col (fun v => (L v).graph) fun v => (L v).colouring)

/-- A strand of a content reaches the top of its cube only at the base at a leg. -/
theorem exists_base_of_height_one (hΓ : Γ.IsTrivalent)
    (hpt : ∀ d, (L (Γ.vert d)).strand (B.base d).1 (level (B.base d).2) = G.legPoint d) {v : V}
    {r : Fin (L v).graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h1 : ((L v).strand r s).2.2 = 1) :
    ∃ d e, (⟨v, (r, e)⟩ : Σ v, Fin (L v).graph.ribbons × Bool) = ⟨Γ.vert d, B.base d⟩ ∧
      s = level e ∧ (L v).strand r s = G.legPoint d := by
  obtain ⟨e, hfree, rfl⟩ : ∃ e, (L v).graph.IsFree (r, e) ∧ s = level e := by
    by_contra hc
    push Not at hc
    have := ((L v).strand_mem_openCube r s hs hc).2.2
    linarith
  obtain ⟨top, a, ha, -, -, hend⟩ := (L v).free_end (r, e) hfree
  cases top
  · simp [Boundary.empty] at ha
  obtain ⟨d, rfl, rfl⟩ := (G.mem_boundary_vertexRow_iff hΓ up col).1 ha
  have hp : (L _).strand r (level e) = G.legPoint d := by
    rw [hend.1]
    rfl
  obtain ⟨rfl, hse | ⟨han, -⟩⟩ := (L _).strand_injective r (B.base d).1 _ _ (level_mem_Icc e)
    (level_mem_Icc _) (hp.trans (hpt d).symm)
  · exact ⟨d, e, by rw [level_injective hse], rfl, hp⟩
  · exact absurd han (by rw [hfree.1]; simp)

/-- A ribbon of capped data meets a square only at a base attached to it. -/
theorem exists_pieceLeg (hΓ : Γ.IsTrivalent) (hPQ : IsCapProfile P Q)
    (hpt : ∀ d, (L (Γ.vert d)).strand (B.base d).1 (level (B.base d).2) = G.legPoint d)
    {p : CapPiece E fun v => (L v).graph} {c : CapCoupon E fun v => (L v).graph} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : capStrand G P Q (fun v => (L v).strand) p s =
      capSquare G P Q (fun v => (L v).plaque) c q) :
    ∃ x top, (p, x) ∈ B.pieceLegs c top ∧ s = level x ∧ q.2 = level top := by
  have hle : ∀ v r, ∀ s ∈ Icc (0 : ℝ) 1, ((L v).strand r s).2.2 ≤ 1 := fun v r s hs =>
    ((L v).mem_openSquare_and_mem_Icc_of_mem_support
      (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))).2.2
  rcases p with ⟨v, r⟩ | e <;> rcases c with ⟨v', c⟩ | ⟨e', b⟩ <;>
    simp only [capStrand, capSquare] at h
  · obtain ⟨rfl, hx⟩ := G.contentBox_eq_imp h
    obtain ⟨x, top, hm, h1, h2⟩ := (L v).strand_plaque r c s q hs hq hx
    exact ⟨x, top, List.mem_map.2 ⟨_, hm, rfl⟩, h1, h2⟩
  · obtain ⟨b', hb', hv, hx1, hx⟩ :=
      hPQ.bandBox_eq_contentBox (capPlace_height hq) (hle v r s hs) h.symm
    obtain ⟨rfl, hq2⟩ := eq_of_capPlace_height hq hb'
    obtain ⟨d, x, hd, hs', hpd⟩ := B.exists_base_of_height_one hΓ hpt hs hx1
    obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 hd
    rw [hpd] at hx
    obtain rfl := hPQ.eq_endDart_of_across hΓ hv hx
    refine ⟨x, b, ?_, hs', hq2⟩
    simp only [pieceLegs, beq_self_eq_true, cond_true, List.mem_singleton]
    rw [← eq_of_heq hd]
  · exact absurd h (hPQ.lane_ne_content G hs ((L v').plaque_mem_openCube c q hq).2.2.le)
  · obtain ⟨rfl, hx⟩ := G.bandBox_eq_imp h
    obtain ⟨h1, h2⟩ := eq_of_lanePlace_eq_capPlace hq hs hx
    refine ⟨b, !b, ?_, h1, h2⟩
    cases b <;> simp [pieceLegs]

/-- The bases at a square of capped data are attached to it, in order. -/
theorem exists_legsAttached (hΓ : Γ.IsTrivalent) (hPQ : IsCapProfile P Q)
    (hpt : ∀ d, (L (Γ.vert d)).strand (B.base d).1 (level (B.base d).2) = G.legPoint d)
    (c : CapCoupon E fun v => (L v).graph) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun z x => IsLegAt (capStrand G P Q (fun v => (L v).strand) z.1)
        (capFraming G P Q (fun v => (L v).strand) (fun v => (L v).framing) z.1)
        (capSquare G P Q (fun v => (L v).plaque) c) z.2 top x) (B.pieceLegs c top) xs := by
  rcases c with ⟨v, c⟩ | ⟨e, b⟩
  · obtain ⟨xs, h1, h2, h3⟩ := (L v).legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_map_left_iff.2 (h3.imp fun z x hz => ?_)⟩
    exact hz.mapSpace ((G.contDiff_contentBox (P v) v).differentiable (by simp))
      (((P v).isPositiveMap_contentBox G v).det_pos _ (mem_univ _))
      (((L v).strand_contDiff z.1).differentiable (by simp))
      (((L v).plaque_contDiff c).differentiable (by simp))
  · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
    cases htb : top == b
    · obtain rfl : top = !b := by revert htb; cases top <;> cases b <;> simp
      simp only [pieceLegs, htb, cond_false]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact IsCapProfile.isLegAt_lane Q e b
    · obtain rfl : b = top := by revert htb; cases top <;> cases b <;> simp
      simp only [pieceLegs, beq_self_eq_true, cond_true]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      set d := G.endDart e b
      set r := (B.base d).1
      have hfree := B.isFree d
      have hh : ((L _).strand r (level (B.base d).2)).2.2 = 1 :=
        (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hpt d) : _)
      obtain ⟨μ, hμ, hd⟩ := exists_deriv_top_end (L (Γ.vert d)) hfree hh
      obtain ⟨top', a, ha, -, -, hend⟩ := (L (Γ.vert d)).free_end _ hfree
      cases top'
      · simp [Boundary.empty] at ha
      obtain ⟨d', -, rfl⟩ := (G.mem_boundary_vertexRow_iff hΓ up col).1 ha
      exact hPQ.isLegAt_content (((L _).strand_contDiff r).differentiable (by simp)) (hpt d)
        hend.2.1 hd hμ

/-- Every base of a ribbon of capped data with two ends is attached to a square. -/
theorem exists_mem_pieceLegs (hΓ : Γ.IsTrivalent)
    (hpt : ∀ d, (L (Γ.vert d)).strand (B.base d).1 (level (B.base d).2) = G.legPoint d)
    {p : CapPiece E fun v => (L v).graph} (han : capAnnular (fun v => (L v).graph) p = false)
    (x : Bool) : ∃ c top, (p, x) ∈ B.pieceLegs c top := by
  rcases p with ⟨v, r⟩ | e
  · by_cases hfree : (L v).graph.IsFree (r, x)
    · obtain ⟨top, a, ha, -, -, hend⟩ := (L v).free_end (r, x) hfree
      cases top
      · simp [Boundary.empty] at ha
      obtain ⟨d, e', hd, hs, -⟩ :=
        B.exists_base_of_height_one hΓ hpt (level_mem_Icc x) (by rw [hend.1]; rfl)
      obtain rfl := level_injective hs
      obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 hd
      refine ⟨.inr (Γ.edge d, G.isHead d), G.isHead d, ?_⟩
      have := B.base_mem_pieceLegs d
      rwa [← eq_of_heq hd] at this
    · simp only [RibbonGraphB.IsFree, not_and, not_forall, not_not] at hfree
      obtain ⟨c, top, hm⟩ := hfree han
      exact ⟨.inl ⟨v, c⟩, top, List.mem_map.2 ⟨_, hm, rfl⟩⟩
  · exact ⟨.inr (e, x), !x, by cases x <;> simp [pieceLegs]⟩

/-- The velocity and the framing of a ribbon of capped data are independent. -/
theorem linearIndependent_capFraming (p : CapPiece E fun v => (L v).graph) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (capStrand G P Q (fun v => (L v).strand) p) s,
      capFraming G P Q (fun v => (L v).strand) (fun v => (L v).framing) p s] := by
  rcases p with ⟨v, r⟩ | e
  · have hP := G.contDiff_contentBox (P v) v
    simp only [capStrand, capFraming]
    rw [deriv_comp_space (hP.differentiable (by simp) _)
      (((L v).strand_contDiff r).differentiable (by simp) _)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 ((L v).framing_independent r s hs) a b
      (injective_of_det3_pos _ (((P v).isPositiveMap_contentBox G v).det_pos _ (mem_univ _))
        (hab.trans (map_zero _).symm))
  · have hQ : ContDiff ℝ ∞ (Q.bandBox G e) :=
      contDiffOn_univ.1 (Q.isPositiveMap_bandBox G e).contDiffOn
    simp only [capStrand, capFraming]
    rw [deriv_comp_space (hQ.differentiable (by simp) _)
      (contDiff_lanePlace.differentiable (by simp) _), deriv_lanePlace]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    simpa [Prod.ext_iff, and_comm] using injective_of_det3_pos _
      ((Q.isPositiveMap_bandBox G e).det_pos _ (mem_univ _)) (hab.trans (map_zero _).symm)

/-- The squares of capped data are immersed. -/
theorem injective_fderiv_capSquare (c : CapCoupon E fun v => (L v).graph) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (capSquare G P Q (fun v => (L v).plaque) c) q) := by
  rcases c with ⟨v, c⟩ | ⟨e, b⟩ <;> intro z z' h <;> simp only [capSquare] at h
  · rw [fderiv_comp_space ((G.contDiff_contentBox (P v) v).differentiable (by simp) _)
      (((L v).plaque_contDiff c).differentiable (by simp) _), fderiv_comp_space
      ((G.contDiff_contentBox (P v) v).differentiable (by simp) _)
      (((L v).plaque_contDiff c).differentiable (by simp) _)] at h
    exact (L v).plaque_immersion c q hq (injective_of_det3_pos _
      (((P v).isPositiveMap_contentBox G v).det_pos _ (mem_univ _)) h)
  · have hQ : ContDiff ℝ ∞ (Q.bandBox G e) :=
      contDiffOn_univ.1 (Q.isPositiveMap_bandBox G e).contDiffOn
    rw [fderiv_comp_space (hQ.differentiable (by simp) _)
      ((contDiff_capPlace b).differentiable (by simp) _), fderiv_comp_space
      (hQ.differentiable (by simp) _)
      ((contDiff_capPlace b).differentiable (by simp) _)] at h
    have h' := injective_of_det3_pos _ ((Q.isPositiveMap_bandBox G e).det_pos _ (mem_univ _)) h
    simp only [fderiv_capPlace, Prod.mk.injEq, true_and] at h'
    refine Prod.ext (by linarith [h'.1]) ?_
    cases b <;> simp at h' <;> linarith [h'.2]

/-- Two ribbons of capped data meet only in the ends of an annulus. -/
theorem capStrand_eq_imp (hPQ : IsCapProfile P Q) {p p' : CapPiece E fun v => (L v).graph}
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : capStrand G P Q (fun v => (L v).strand) p s =
      capStrand G P Q (fun v => (L v).strand) p' s') :
    p = p' ∧ (s = s' ∨ capAnnular (fun v => (L v).graph) p = true ∧ |s - s'| = 1) := by
  have hle : ∀ v r, ∀ s ∈ Icc (0 : ℝ) 1, ((L v).strand r s).2.2 ≤ 1 := fun v r s hs =>
    ((L v).mem_openSquare_and_mem_Icc_of_mem_support
      (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))).2.2
  rcases p with ⟨v, r⟩ | e <;> rcases p' with ⟨v', r'⟩ | e' <;> simp only [capStrand] at h
  · obtain ⟨rfl, hx⟩ := G.contentBox_eq_imp h
    obtain ⟨rfl, h2⟩ := (L v).strand_injective r r' s s' hs hs' hx
    exact ⟨rfl, h2⟩
  · exact absurd h.symm (hPQ.lane_ne_content G hs' (hle v r s hs))
  · exact absurd h (hPQ.lane_ne_content G hs (hle v' r' s' hs'))
  · obtain ⟨rfl, hx⟩ := G.bandBox_eq_imp h
    exact ⟨rfl, Or.inl (by simpa [lanePlace] using hx)⟩

/-- The squares of capped data are disjoint and embedded. -/
theorem capSquare_eq_imp (hPQ : IsCapProfile P Q) {c c' : CapCoupon E fun v => (L v).graph}
    {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare)
    (h : capSquare G P Q (fun v => (L v).plaque) c q =
      capSquare G P Q (fun v => (L v).plaque) c' q') : c = c' ∧ q = q' := by
  have hopen : ∀ {v : V} {c : Fin (L v).graph.coupons} {q : ℝ × ℝ} {e : E} {b : Bool}
      {q' : ℝ × ℝ}, q ∈ unitSquare → q' ∈ unitSquare →
      Q.bandBox G e (capPlace b q') ≠ (P v).contentBox G v ((L v).plaque c q) := by
    intro v c q e b q' hq hq' h
    have hc := ((L v).plaque_mem_openCube c q hq).2
    obtain ⟨-, -, -, hx, -⟩ := hPQ.bandBox_eq_contentBox (capPlace_height hq') hc.2.le h
    linarith [hc.2]
  rcases c with ⟨v, c⟩ | ⟨e, b⟩ <;> rcases c' with ⟨v', c'⟩ | ⟨e', b'⟩ <;>
    simp only [capSquare] at h
  · obtain ⟨rfl, hx⟩ := G.contentBox_eq_imp h
    obtain ⟨rfl, rfl⟩ := (L v).plaque_injective c c' q q' hq hq' hx
    exact ⟨rfl, rfl⟩
  · exact absurd h.symm (hopen hq hq')
  · exact absurd h (hopen hq' hq)
  · obtain ⟨rfl, hx⟩ := G.bandBox_eq_imp h
    obtain ⟨rfl, rfl⟩ := capPlace_injective hq hq' hx
    exact ⟨rfl, rfl⟩

end LegBases

namespace LegBases

variable {G} {up : E → Bool} {col : E → C} {gr : V → RibbonGraphB}
  {cols : ∀ v, (gr v).Colouring C} (B : LegBases G up col gr cols) (P : V → BoxProfile)
  (Q : BandProfile) (γ ν : ∀ v, Fin (gr v).ribbons → ℝ → ℝ × ℝ × ℝ)
  (sq : ∀ v, Fin (gr v).coupons → ℝ × ℝ → ℝ × ℝ × ℝ) [Finite V] [Finite E]

/-- **Capped data are loose** when the contents are diagrams whose bases at the legs end at the
points of the legs. -/
theorem isLoose_shape (hΓ : Γ.IsTrivalent) (hPQ : IsCapProfile P Q)
    (hdia : ∀ v, ∃ L : Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v)),
      L.shape = Shape.mk (gr v) (cols v) (γ v) (ν v) (sq v))
    (hpt : ∀ d, γ (Γ.vert d) (B.base d).1 (level (B.base d).2) = G.legPoint d) :
    (B.shape P Q γ ν sq).IsLoose := by
  choose L hL using hdia
  obtain rfl : gr = fun v => (L v).graph := funext fun v => (congrArg Sigma.fst (hL v)).symm
  have hdata := fun v => eq_of_heq (Sigma.mk.inj_iff.1 (hL v)).2
  simp only [Prod.mk.injEq] at hdata
  obtain rfl : cols = fun v => (L v).colouring := funext fun v => (hdata v).1.symm
  obtain rfl : γ = fun v => (L v).strand := funext fun v => (hdata v).2.1.symm
  obtain rfl : ν = fun v => (L v).framing := funext fun v => (hdata v).2.2.1.symm
  obtain rfl : sq = fun v => (L v).plaque := funext fun v => (hdata v).2.2.2.symm
  clear hL hdata
  have hP : ∀ v, ContDiff ℝ ∞ ((P v).contentBox G v) := fun v => G.contDiff_contentBox (P v) v
  have hQ : ∀ e, ContDiff ℝ ∞ (Q.bandBox G e) := fun e =>
    contDiffOn_univ.1 (Q.isPositiveMap_bandBox G e).contDiffOn
  constructor
  · rintro ⟨i, x⟩ ⟨han, hlegs⟩
    obtain ⟨p, rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i
    change capAnnular (fun v => (L v).graph) ((Finite.equivFin _).symm _) = false at han
    rw [Equiv.symm_apply_apply] at han
    obtain ⟨c, top, hm⟩ := B.exists_mem_pieceLegs hΓ hpt han x
    exact hlegs _ top (B.mem_graph_legs hm)
  · intro i
    obtain ⟨z, rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i
    simp only [shape_strand]
    rcases z with ⟨v, r⟩ | e
    · exact (hP v).comp ((L v).strand_contDiff r)
    · exact (hQ e).comp contDiff_lanePlace
  · intro i
    obtain ⟨z, rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i
    simp only [shape_framing]
    rcases z with ⟨v, r⟩ | e
    · exact contDiff_fderiv_comp_apply (hP v) ((L v).strand_contDiff r) ((L v).framing_contDiff r)
    · exact contDiff_fderiv_comp_apply (hQ e) contDiff_lanePlace contDiff_const
  · intro i
    obtain ⟨z, rfl⟩ := (Finite.equivFin (CapCoupon E fun v => (L v).graph)).surjective i
    simp only [shape_plaque]
    rcases z with ⟨v, c⟩ | ⟨e, b⟩
    · exact (hP v).comp ((L v).plaque_contDiff c)
    · exact (hQ e).comp (contDiff_capPlace b)
  · intro i s hs
    obtain ⟨z, rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i
    simp only [shape_strand, shape_framing]
    exact linearIndependent_capFraming z hs
  · intro i q hq
    obtain ⟨z, rfl⟩ := (Finite.equivFin (CapCoupon E fun v => (L v).graph)).surjective i
    simp only [shape_plaque]
    exact injective_fderiv_capSquare z hq
  · intro i hi
    obtain ⟨p, rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i
    simp only [Equiv.symm_apply_apply] at hi
    rw [shape_strand, shape_framing]
    rcases p with ⟨v, r⟩ | e
    · obtain ⟨h1, h2⟩ := (L v).annular_periodic r hi
      exact ⟨fun s => by simp only [capStrand, h1 s],
        fun s => by simp only [capFraming, h1 s, h2 s]⟩
    · simp [capAnnular] at hi
  · intro i i' s hs s' hs' h
    obtain ⟨p, rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i
    obtain ⟨p', rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i'
    rw [shape_strand, shape_strand] at h
    simp only [Equiv.symm_apply_apply]
    obtain ⟨rfl, h2⟩ := capStrand_eq_imp hPQ hs hs' h
    exact ⟨rfl, h2⟩
  · intro i i' q hq q' hq' h
    obtain ⟨c, rfl⟩ := (Finite.equivFin (CapCoupon E fun v => (L v).graph)).surjective i
    obtain ⟨c', rfl⟩ := (Finite.equivFin (CapCoupon E fun v => (L v).graph)).surjective i'
    rw [shape_plaque, shape_plaque] at h
    obtain ⟨rfl, rfl⟩ := capSquare_eq_imp hPQ hq hq' h
    exact ⟨rfl, rfl⟩
  · intro i j s hs q hq h
    obtain ⟨p, rfl⟩ := (Finite.equivFin (CapPiece E fun v => (L v).graph)).surjective i
    obtain ⟨c, rfl⟩ := (Finite.equivFin (CapCoupon E fun v => (L v).graph)).surjective j
    rw [shape_strand, shape_plaque] at h
    obtain ⟨x, top, hm, h1, h2⟩ := B.exists_pieceLeg hΓ hPQ hpt hs hq h
    exact ⟨x, top, B.mem_graph_legs hm, h1, h2⟩
  · intro i top
    obtain ⟨c, rfl⟩ := (Finite.equivFin (CapCoupon E fun v => (L v).graph)).surjective i
    simp only [Equiv.symm_apply_apply, List.forall₂_map_left_iff, Prod.map_fst, Prod.map_snd,
      id_eq, shape_strand, shape_framing, shape_plaque]
    exact B.exists_legsAttached hΓ hPQ hpt c top

end LegBases

/-! ### Capped diagrams -/

variable {up : E → Bool} {col : E → C} {P : V → BoxProfile} {Q : BandProfile}

variable {G}

/-- Free bases of diagrams end at the points of the legs. -/
theorem strand_mem_range_legPoint (hΓ : Γ.IsTrivalent) {v : V}
    {L : Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))} {S : Shape C}
    (hL : L.shape = S) {b : Fin S.graph.ribbons × Bool} (hb : S.graph.IsFree b) :
    S.strand b.1 (level b.2) ∈ range G.legPoint := by
  subst hL
  obtain ⟨top, a, ha, -, -, hend⟩ := L.free_end b hb
  cases top
  · simp [Boundary.empty] at ha
  obtain ⟨d, -, rfl⟩ := (G.mem_boundary_vertexRow_iff hΓ up col).1 ha
  exact ⟨d, hend.1.symm⟩

/-- Diagrams in the content boxes have free bases at all legs. -/
theorem exists_legBases (hΓ : Γ.IsTrivalent) (hPQ : IsCapProfile P Q)
    (L : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))) :
    ∃ B : LegBases G up col (fun v => (L v).graph) fun v => (L v).colouring,
      ∀ d, (L _).strand (B.base d).1 (level (B.base d).2) = G.legPoint d := by
  have hmem : ∀ d, ((1 / 2, G.legY d), (1, 0), G.legEnd up col d) ∈
      (boundary (G.vertexRow up col (Γ.vert d))).pts := fun d =>
    (G.mem_boundary_vertexRow_iff hΓ up col).2 ⟨d, rfl, rfl⟩
  choose b hfree hb using fun d => (L (Γ.vert d)).boundary_covered true _ (hmem d)
  have hb' : ∀ d, (L _).strand (b d).1 (level (b d).2) = G.legPoint d := fun d => by
    rw [hb d]
    rfl
  have hfacts : ∀ d, (L _).colouring.ribbon (b d).1 = col (Γ.edge d) ∧
      (L _).graph.upward (b d) true = !(G.isHead d == up (Γ.edge d)) := fun d => by
    obtain ⟨top, a, ha, hc, hu, hend⟩ := (L _).free_end (b d) (hfree d)
    have h0 := hend.1.symm.trans (hb d)
    simp only [Prod.mk.injEq] at h0
    obtain rfl : top = true := level_injective h0.2.2
    obtain rfl := (boundary (G.vertexRow up col (Γ.vert d))).position_injective a ha _ (hmem d)
      (Prod.ext h0.1 h0.2.1)
    exact ⟨hc, hu.symm⟩
  refine ⟨⟨b, hfree, fun d => (hfacts d).1, fun d => (hfacts d).2, fun d d' he => ?_⟩, hb'⟩
  obtain ⟨hv, hbb⟩ := Sigma.mk.inj_iff.1 he
  refine hPQ.legY_inj hΓ hv (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (?_ :
    G.legPoint d = G.legPoint d'))
  rw [← hb' d, ← hb' d']
  exact congrArg (fun z : Σ v, Fin (L v).graph.ribbons × Bool =>
    (L z.1).strand z.2.1 (level z.2.2)) he

variable [Finite V] [Finite E]

/-- **Capped diagrams**: loose data in the core with the capped figure. -/
theorem exists_shape_cappedFigure (hΓ : Γ.IsTrivalent) (hPQ : IsCapProfile P Q)
    (L : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))) :
    ∃ S : Shape C, S.IsLoose ∧ shapePoints S ⊆ G.core ∧
      shapeFigure S = G.cappedFigure P Q up col L := by
  obtain ⟨B, hB⟩ := exists_legBases hΓ hPQ L
  exact ⟨_, B.isLoose_shape P Q (fun v => (L v).strand) (fun v => (L v).framing)
      (fun v => (L v).plaque) hΓ hPQ (fun v => ⟨L v, rfl⟩) hB,
    B.shapePoints_shape_subset P Q _ _ _,
    B.shapeFigure_shape P Q _ _ _ fun v r => ((L v).strand_contDiff r).differentiable (by simp)⟩

omit [Finite V] [Finite E] in
/-- A diagram deforms into itself. -/
theorem isDeformationStep_self {A A' : Boundary C} (L : Diagram A A') :
    L.IsDeformationStep L :=
  ⟨fun r p => L.strand r p.2, fun r p => L.framing r p.2, fun c p => L.plaque c p.2,
    fun r => ((L.strand_contDiff r).comp contDiff_snd).contDiffOn,
    fun r => ((L.framing_contDiff r).comp contDiff_snd).contDiffOn,
    fun c => ((L.plaque_contDiff c).comp contDiff_snd).contDiffOn,
    fun _ _ => ⟨L, rfl⟩, rfl, rfl⟩

/-- One deformation of all contents is a loose move inside the core. -/
theorem isLooseMove_cappedFigure (hΓ : Γ.IsTrivalent) (hPQ : IsCapProfile P Q)
    {L L' : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))}
    (h : ∀ v, (L v).IsDeformationStep (L' v)) {T T' : InManifold C spaceManifoldOrientation}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (G.cappedFigure P Q up col L))
    (hT' : T'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (G.cappedFigure P Q up col L')) :
    IsLooseMove G.core T T' := by
  choose γ ν sq hγ hν hsq hS h0 h1 using h
  obtain ⟨B, hB⟩ := exists_legBases hΓ hPQ L
  have hθ : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hc : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × Y → ℝ × ℝ × ℝ},
      ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) →
        ContDiff ℝ ∞ fun p : ℝ × Y => f (Real.smoothTransition p.1, p.2) :=
    fun {Y} _ _ {f} hf => hf.comp_contDiff
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
      fun p => ⟨hθ p.1, mem_univ _⟩
  have hP : ∀ v, ContDiff ℝ ∞ ((P v).contentBox G v) := fun v => G.contDiff_contentBox (P v) v
  have hQ : ∀ e, ContDiff ℝ ∞ (Q.bandBox G e) := fun e =>
    contDiffOn_univ.1 (Q.isPositiveMap_bandBox G e).contDiffOn
  have hcomp : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {g n : Y → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ n → ContDiff ℝ ∞ fun p => fderiv ℝ f (g p) (n p) :=
    fun {Y} _ _ {f g n} hf hg hn => ((hf.fderiv_right (m := ∞) (by simp)).comp hg).clm_apply hn
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d,
      γ _ (B.base d).1 (t, level (B.base d).2) = G.legPoint d := by
    intro t ht d
    have h00 : γ _ (B.base d).1 (0, level (B.base d).2) = G.legPoint d := by
      have e := eq_of_heq (Sigma.mk.inj_iff.1 (h0 (Γ.vert d))).2
      simp only [Prod.mk.injEq] at e
      rw [← hB d, e.2.1]
    rw [← h00]
    set f : ℝ → ℝ × ℝ × ℝ := fun t => γ _ (B.base d).1 (t, level (B.base d).2)
    have hf : ContinuousOn f (Icc 0 1) :=
      (hγ _ (B.base d).1).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun u hu => ⟨hu, mem_univ _⟩
    have hfin : (f '' Icc 0 1).Finite := by
      refine (Set.finite_range G.legPoint).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨L₀, hL₀⟩ := hS (Γ.vert d) u hu
      exact strand_mem_range_legPoint hΓ hL₀ (b := B.base d) (B.isFree d)
    exact hfin.countable.isTotallyDisconnected _ subset_rfl (isPreconnected_Icc.image _ hf)
      (mem_image_of_mem _ ht) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  let γt : ℝ → ∀ v, Fin (L v).graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun t v r s =>
    γ v r (Real.smoothTransition t, s)
  let νt : ℝ → ∀ v, Fin (L v).graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun t v r s =>
    ν v r (Real.smoothTransition t, s)
  let sqt : ℝ → ∀ v, Fin (L v).graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ := fun t v c q =>
    sq v c (Real.smoothTransition t, q)
  let Fam : LooseFamily C :=
    { graph := B.graph
      colouring := B.colouring
      strand := fun r p => capStrand G P Q (γt p.1) ((Finite.equivFin _).symm r) p.2
      framing := fun r p =>
        capFraming G P Q (γt p.1) (νt p.1) ((Finite.equivFin _).symm r) p.2
      plaque := fun c p => capSquare G P Q (sqt p.1) ((Finite.equivFin _).symm c) p.2
      strand_contDiff := fun r => by
        rcases (Finite.equivFin (CapPiece E fun v => (L v).graph)).symm r with ⟨v, r⟩ | e
        · exact (hP v).comp (hc (hγ v r))
        · exact (hQ e).comp (contDiff_lanePlace.comp contDiff_snd)
      framing_contDiff := fun r => by
        rcases (Finite.equivFin (CapPiece E fun v => (L v).graph)).symm r with ⟨v, r⟩ | e
        · exact hcomp (hP v) (hc (hγ v r)) (hc (hν v r))
        · exact hcomp (hQ e) (contDiff_lanePlace.comp contDiff_snd) contDiff_const
      plaque_contDiff := fun c => by
        rcases (Finite.equivFin (CapCoupon E fun v => (L v).graph)).symm c with ⟨v, c⟩ | ⟨e, b⟩
        · exact (hP v).comp (hc (hsq v c))
        · exact (hQ e).comp ((contDiff_capPlace b).comp contDiff_snd)
      isLoose := fun t _ => B.isLoose_shape P Q (γt t) (νt t) (sqt t) hΓ hPQ
        (fun v => hS v _ (hθ t)) fun d => hpt _ (hθ t) d }
  have hstage : ∀ t, Fam.shapeAt t = B.shape P Q (γt t) (νt t) (sqt t) := fun t => rfl
  have hdiff : ∀ t v r, Differentiable ℝ (γt t v r) := fun t v r =>
    ((hc (hγ v r)).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine ⟨id, univ, Fam, isSpaceChart_id,
    fun t _ => ⟨subset_univ _, by
      rw [image_id, hstage]
      exact B.shapePoints_shape_subset P Q _ _ _⟩,
    ?_, ?_⟩
  · rw [hT, hstage, B.shapeFigure_shape P Q _ _ _ (hdiff 0)]
    simp only [γt, νt, sqt, Real.smoothTransition.zero, ThickGraph.cappedFigure]
    congr 3
    funext v
    exact congrArg (Figure.map _) (congrArg shapeFigure (h0 v))
  · rw [hT', hstage, B.shapeFigure_shape P Q _ _ _ (hdiff 1)]
    simp only [γt, νt, sqt, Real.smoothTransition.one, ThickGraph.cappedFigure]
    congr 3
    funext v
    exact congrArg (Figure.map _) (congrArg shapeFigure (h1 v))

/-- **Deforming the contents**: graphs with the capped figures of deformable diagrams are isotopic
inside the core. -/
theorem isLooseIsotopic_cappedFigure (hΓ : Γ.IsTrivalent) (hPQ : IsCapProfile P Q)
    {L L' : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))}
    (h : ∀ v, (L v).IsDeformableTo (L' v)) {T T' : InManifold C spaceManifoldOrientation}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (G.cappedFigure P Q up col L))
    (hT' : T'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (G.cappedFigure P Q up col L')) :
    IsLooseIsotopic G.core T T' := by
  classical
  have hex : ∀ M, ∃ R : InManifold C spaceManifoldOrientation,
      R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (G.cappedFigure P Q up col M) := fun M => by
    obtain ⟨S, hS, -, hfig⟩ := exists_shape_cappedFigure hΓ hPQ M
    obtain ⟨R, hR⟩ := exists_looseGraph isSpaceChart_id hS (subset_univ _)
    exact ⟨R, hfig ▸ hR⟩
  choose R hR using hex
  obtain rfl : T = R L := InManifold.ext_figure (hT.trans (hR L).symm)
  obtain rfl : T' = R L' := InManifold.ext_figure (hT'.trans (hR L').symm)
  have hone : ∀ (M : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v)))
      (v : V) {a a' : Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))},
      a.IsDeformableTo a' →
        IsLooseIsotopic G.core (R (Function.update M v a)) (R (Function.update M v a')) := by
    intro M v a a' ha
    induction ha with
    | rel a a' h =>
      rcases h with h | h
      · rw [InManifold.ext_figure ((hR (Function.update M v a)).trans (Eq.trans ?_
          (hR (Function.update M v a')).symm))]
        · exact .refl _
        · simp only [ThickGraph.cappedFigure]
          congr 3
          funext w
          refine congrArg (Figure.map ((P w).contentBox G w)) ?_
          rcases eq_or_ne w v with rfl | hw
          · simpa using h
          · simp [hw]
      · refine .rel _ _ (isLooseMove_cappedFigure hΓ hPQ (fun w => ?_) (hR _) (hR _))
        rcases eq_or_ne w v with rfl | hw
        · simpa using h
        · simpa [hw] using isDeformationStep_self (M w)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  let mix : Finset V → ∀ v, Diagram (Boundary.empty : Boundary C)
      (boundary (G.vertexRow up col v)) := fun s v => if v ∈ s then L' v else L v
  have hmix : ∀ s, IsLooseIsotopic G.core (R L) (R (mix s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show mix ∅ = L from funext fun v => if_neg (Finset.notMem_empty v)]
      exact .refl _
    | insert a s has ih =>
      refine .trans _ _ _ ih ?_
      have e1 : mix s = Function.update (mix s) a (L a) := by
        rw [show L a = mix s a from (if_neg has).symm, Function.update_eq_self]
      have e2 : mix (insert a s) = Function.update (mix s) a (L' a) := funext fun w => by
        rcases eq_or_ne w a with rfl | hw
        · simp [mix]
        · simp [mix, hw]
      rw [e2]
      conv => arg 2; rw [e1]
      exact hone _ a (h a)
  have := Fintype.ofFinite V
  have hall := hmix Finset.univ
  rwa [show mix Finset.univ = L' from funext fun v => if_pos (Finset.mem_univ v)] at hall

end LatticeConjectures.Skein
