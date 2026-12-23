/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Filling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.Retie
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingOfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.Lines
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertCoupons
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Presentation

/-!
# Presentations seen straight from the viewer

In a closed connected manifold the complement of a ribbon graph is a target over which the graph
has the identity as its map.  There the lines from the viewer of a surgery presentation to the
coupons are tracks.  The presentation is carried to any other target by the map of the graph, and
with these tracks the labels of the coupons need no shift.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph.withTarget`: a graph with another map.

## Main results

* `FurtherTheory.GraphHQFT.exists_drawing`: closed connected upright `G`-graphs have surgery
  presentations with drawings.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe u' w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (layerTop layerBottom moveLabel spacePoint drawnCoupon LiesAlong)

/-- A list made from the entries of a list. -/
theorem ofFn_get_cast {α β : Type*} (f : α → β) {l : List α} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n => f (l.get (i.cast h.symm))) = l.map f := by
  subst h
  exact List.ext_getElem (by simp) fun i _ _ => by simp

theorem filterMap_map_passing {α β γ : Type*} (f : β → γ) (l : List (α ⊕ β)) :
    (l.map (Sum.map id f)).filterMap Sum.getLeft? = l.filterMap Sum.getLeft? := by
  rw [List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun a => by cases a <;> rfl)

section Labels

variable {G : Type w'} [Group G] {G' : Type w} [Group G'] (ψ : G' →* G) {ι ι' : Type} (f : ι' → ι)

section Row

variable {d : ι → G} {d' : ι' → G'} (hd : ∀ a, d (f a) = ψ (d' a))

include hd

theorem strandDegree_hom (s : G' × ι') :
    strandDegree d (Prod.map ψ f s) = ψ (strandDegree d' s) := by
  simp [strandDegree, hd]

theorem crossRow_hom : ∀ (i : ℕ) (e : Bool) (r : List (G' × ι')),
    crossRow d i e (r.map (Prod.map ψ f)) = (crossRow d' i e r).map (Prod.map ψ f)
  | 0, true, a :: b :: r => by simp [crossRow, strandDegree, hd]
  | 0, false, a :: b :: r => by simp [crossRow, strandDegree, hd]
  | i + 1, e, a :: r => by simp [crossRow, crossRow_hom i e r]
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl
  | _ + 1, _, [] => rfl

/-- A homomorphism carries the row below a braid word to the row above it. -/
theorem wordRow_hom {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G' × ι')),
    wordRow d w (r.map (Prod.map ψ f)) = (wordRow d' w r).map (Prod.map ψ f)
  | [], _ => rfl
  | a :: w, r => by rw [wordRow, wordRow_hom w, crossRow_hom ψ f hd, wordRow]

end Row

variable {m : ℕ} {l : Fin m → List (G × ι)} {l' : Fin m → List (G' × ι')} {shift : Fin m → G'}
  (h : ∀ c, l c = ((l' c).map (moveLabel (shift c))).map (Prod.map ψ f))

include h

theorem pageLabels_layerTop : ∀ page : List (Fin m ⊕ (G' × ι')),
    pageLabels l (page.map (Sum.map id (Prod.map ψ f))) =
      (layerTop l' shift page).map (Prod.map ψ f)
  | [] => rfl
  | .inl c :: r => (congrArg (l c ++ ·) (pageLabels_layerTop r)).trans (by
    rw [layerTop, List.map_append, h c])
  | .inr a :: r => congrArg (_ :: ·) (pageLabels_layerTop r)

theorem pageLabels_layerBottom : ∀ page : List (Fin m ⊕ (G' × ι')),
    pageLabels l (page.map (Sum.map id (Prod.map ψ f))) =
      (layerBottom l' shift page).map (Prod.map ψ f)
  | [] => rfl
  | .inl c :: r => (congrArg (l c ++ ·) (pageLabels_layerBottom r)).trans (by
    rw [layerBottom, List.map_append, h c])
  | .inr a :: r => congrArg (_ :: ·) (pageLabels_layerBottom r)

end Labels

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

namespace MappedGraph

variable (P : MappedGraph X x) {Y : Type u'} [TopologicalSpace Y] {y : Y}
  (m : C(↥P.graph.supportᶜ, Y)) (hm : ∀ q : P.Point, m q.1 = y)

/-- The graph with another map. -/
def withTarget : MappedGraph Y y where
  space := P.space
  graph := P.graph
  points := P.points
  point_mem := P.point_mem
  existsUnique_point := P.existsUnique_point
  map := m
  map_basepoint q hq := hm ⟨q, hq⟩
  mapClass := _
  mk_map := rfl

variable {P m hm} (φ : FundamentalGroup.Concat X x ≃* G) {g : C(Y, X)} (hg : g.comp m = P.map)
  (hx : g y = x)

include hg in
/-- The elements of detours, by way of the other map. -/
theorem elem_withTarget {p q : P.Point} (β : P.Detour p q) : GGraph.elem φ β =
    φ (FundamentalGroup.Concat.map g hx
      (GGraph.elem (P := (P.withTarget m hm).toGGraph) (.refl _) β)) := by
  have key : ∀ {U : Type} [TopologicalSpace U] {m : C(U, Y)} {f : C(U, X)} (_ : g.comp m = f)
      {a b : U} (β : Path.Homotopic.Quotient a b) (ha : x = f a) (hb : x = f b) (ha' : y = m a)
      (hb' : y = m b), (β.map f).cast ha hb =
        (((β.map m).cast ha' hb').map g).cast hx.symm hx.symm := by
    rintro U _ m _ rfl a b β ha hb rfl hb'
    obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  refine (elem_eq φ β).trans (congrArg φ (Eq.trans ?_ (congrArg (FundamentalGroup.Concat.map g hx)
    (elem_eq (P := P.withTarget m hm) (.refl _) β)).symm))
  refine congrArg MulOpposite.op (Eq.trans ?_ (FundamentalGroup.mapOfEq_apply ..).symm)
  exact (Path.Homotopic.Quotient.cast_cast ..).trans ((key hg β _ _ _ _).trans
    (congrArg (fun q => (q.map g).cast hx.symm hx.symm)
      (Path.Homotopic.Quotient.cast_cast ..).symm))

variable (P m hm) in
/-- The filling with the other map, coloured by lines. -/
def linesFilling (hP : P.IsFilling) (t : P.TrackSystem) : FieldTheoryResults.SurgeryHQFT.Filling
    (conjLines ℚ (FundamentalGroup.Concat Y y)) (.refl _) :=
  toFilling (P := P.withTarget m hm) (τ := fun r => image (P := P.withTarget m hm) (t (.inl r)).2)
    (σ := fun c => image (P := P.withTarget m hm) (t (.inr c)).2)
    (A := fun _ => Quotient.out _) (fun _ => Quotient.out_eq _)
    (T := fun _ => Quotient.out _) (fun _ => Quotient.out_eq _) (.refl _)
    (U := fun r => ⟨imageDegree (P := P.withTarget m hm) (.refl _)
      (image (P := P.withTarget m hm) (t (.inl r)).2)⟩) (fun _ => rfl) (fun _ => 0) hP

/-- The image of a track whose image under the other map is the line from a viewer. -/
theorem map_cast_eq_of_line {U : Type*} [TopologicalSpace U] {m : C(U, Y)} {f : C(U, X)}
    (hg : g.comp m = f) {a b : U} {γ : Path.Homotopic.Quotient a b} {v : Y} {l : Path y v}
    {H : Path (m b) v} (ha : x = f a) (ha' : y = m a)
    (h : (γ.map m).cast ha' rfl = .mk (l.trans H.symm)) {H' : Path (f b) (g v)}
    (hH : ∀ s, H' s = g (H s)) :
    (γ.map f).cast ha rfl = .mk (((l.map g.continuous).cast hx.symm rfl).trans H'.symm) := by
  subst hg ha' hx
  obtain rfl : H' = H.map g.continuous := Path.ext (funext hH)
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h ⊢
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  refine (congrArg (Path.Homotopic.Quotient.map · g) h).trans ?_
  exact congrArg Path.Homotopic.Quotient.mk ((Path.map_trans l H.symm g.continuous).trans
    (congrArg _ (Path.map_symm H g.continuous)))

variable {hP : P.IsFilling} {t : P.TrackSystem}
  (Q : FieldTheoryResults.SurgeryHQFT.SurgeryPresentation (P.linesFilling m hm hP t))

theorem firstSlot_linesFilling {α β : Type*} (f : α → β) {l : Fin P.graph.coupons → List β}
    (hl : ∀ c, (l c).length = (P.graph.legs c false).length) (c : Fin P.graph.coupons) :
    ∀ page : List (Fin P.graph.coupons ⊕ α), firstSlot l (page.map (Sum.map id f)) c =
      (P.linesFilling m hm hP t).firstSlot page c
  | [] => rfl
  | .inl c' :: page => by
    by_cases hc : c' = c
    · subst hc
      exact (firstSlot_cons_self _).trans (if_pos rfl).symm
    · refine (firstSlot_cons (by simpa using hc) _).trans (Eq.trans ?_ (if_neg hc).symm)
      exact congrArg₂ (· + ·) (hl c') (firstSlot_linesFilling f hl c page)
  | .inr _ :: page => (firstSlot_cons (by simp) _).trans
    (congrArg (1 + ·) (firstSlot_linesFilling f hl c page))

include hg in
theorem elem_leg_withTarget {p : P.Point} {c : Fin P.graph.coupons} (s : P.Track p (.inr c))
    (top : Bool) (i : Fin (P.graph.legs c top).length) :
    GGraph.elem φ ((GGraph.leg s top i).trans (t (.inl ((P.graph.legs c top).get i).1)).2.symm) =
      φ (FundamentalGroup.Concat.map g hx (quot (.refl _) (image (P := P.withTarget m hm) s)
          (image (P := P.withTarget m hm) (t (.inr c)).2) *
        quot (.refl _) (imageLeg (P := P.withTarget m hm)
          (image (P := P.withTarget m hm) (t (.inr c)).2) top i)
            (image (P := P.withTarget m hm) (t (.inl _)).2))) := by
  refine (elem_withTarget (hm := hm) φ hg hx _).trans (congrArg
    (fun a => φ (FundamentalGroup.Concat.map g hx a)) ?_)
  exact (elem_trans_symm (P := P.withTarget m hm) (.refl _) _ _).trans
    (quot_leg (P := P.withTarget m hm) (.refl _)
      (fun r => image (P := P.withTarget m hm) (t (.inl r)).2) s _ top i).symm

include hg hx in
/-- **A presentation over another target** gives one without shifts, for the lines from the viewer
to the coupons as their tracks, if these are tracks in the manifold. -/
theorem nonempty_plainPresentation
    (hl : ∀ c, (layerTop (P.linesFilling m hm hP t).drawnInputs Q.shift Q.segments)[
      (Q.componentSlot c : ℕ)]? = some (1, .inr c))
    (hs : ∀ c (l : Path.Homotopic.Quotient y (m (P.graph.copy (.inr c)))),
      ∃ s : (p : P.Point) × P.Track p (.inr c), image (P := P.withTarget m hm) s.2 = l) :
    Nonempty (PlainPresentation φ P.toGGraph) := by
  choose l hl' hq using Q.shift_eq
  choose s hs using fun c => hs c (.mk ((l c).trans (Q.homotopy.evalAt _).symm))
  let t' : P.TrackSystem
    | .inl r => t (.inl r)
    | .inr c => s c
  let ψ := φ.toMonoidHom.comp (FundamentalGroup.Concat.map g hx)
  let f : hP.2.byInputs.Arc ⊕ Fin Q.components → Fin P.graph.arcs ⊕ Fin Q.components :=
    Sum.map (hP.2.legEquiv false) id
  have hquot : ∀ c, quot (.refl _) (image (P := P.withTarget m hm) (s c).2)
      (image (P := P.withTarget m hm) (t (.inr c)).2) = Q.shift c := fun c => by
    have key : ∀ {a b : Y} (u v : Path a b) {σ τ : Path.Homotopic.Quotient a b} (_ : .mk v = σ)
        (_ : τ = .mk u), quot (.refl _) τ σ = FundamentalGroup.Concat.mk (u.trans v.symm) := by
      rintro a b u v _ _ rfl rfl
      rfl
    exact (key _ _ (Quotient.out_eq _) (hs c)).trans (hq c)
  have hin : ∀ c, GGraph.plainLabels φ t' (l := Q.components) false (.inl c) =
      (((P.linesFilling m hm hP t).drawnInputs c).map (moveLabel (Q.shift c))).map
        (Prod.map ψ f) := by
    intro c
    simp only [FieldTheoryResults.SurgeryHQFT.Filling.drawnInputs, FieldTheoryResults.SurgeryHQFT.Colouring.inputs,
      List.map_ofFn]
    refine Eq.trans ?_ List.map_ofFn.symm
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
    exact (elem_leg_withTarget (t := t) φ hg hx (s c).2 false i).trans
      (congrArg (fun a => ψ (a * _)) (hquot c))
  have hout : ∀ c, GGraph.plainLabels φ t' (l := Q.components) true (.inl c) =
      (((P.linesFilling m hm hP t).drawnOutputs c).map (moveLabel (Q.shift c))).map
        (Prod.map ψ f) := by
    intro c
    simp only [FieldTheoryResults.SurgeryHQFT.Filling.drawnOutputs, FieldTheoryResults.SurgeryHQFT.Colouring.outputs,
      List.map_ofFn]
    have key : ∀ {m n : ℕ} (h : m = n) {α : Type _} {f : Fin m → α} {g : Fin n → α},
        (∀ i, f i = g (i.cast h)) → List.ofFn f = List.ofFn g := by
      rintro m _ rfl α f g h
      exact congrArg List.ofFn (funext h)
    refine Eq.trans ?_ List.map_ofFn.symm
    refine key (hP.2.2 c).1 fun i => Prod.ext ?_ ?_
    · exact (elem_leg_withTarget (t := t) φ hg hx (s c).2 true i).trans
        (congrArg (fun a => ψ (a * _)) (hquot c))
    · exact congrArg Sum.inl (hP.2.legEquiv_false_perm_symm c i).symm
  have htop := pageLabels_layerTop ψ f hin Q.segments
  have hfirst := firstSlot_linesFilling (hm := hm) (hP := hP) (t := t) (Prod.map ψ f)
    (l := fun c => GGraph.plainLabels φ t' (l := Q.components) false (.inl c))
    fun c => List.length_ofFn
  have hd : ∀ a, Sum.elim (fun r => GGraph.degree φ (t (.inl r)).2) (fun i => ψ (Q.linkDegree i))
      (f a) = ψ (Sum.elim (P.linesFilling m hm hP t).colouring.degree Q.linkDegree a) := by
    rintro (a | i)
    · exact (elem_withTarget (hm := hm) φ hg hx _).trans (congrArg ψ
        (imageDegree_image (φ := .refl _) (P := P.withTarget m hm) (t (.inl _)).2).symm)
    · rfl
  let label : Fin Q.slots → G × (Fin P.graph.arcs ⊕ Fin Q.components) := fun i => Prod.map ψ f
    ((layerTop (P.linesFilling m hm hP t).drawnInputs Q.shift Q.segments).get
      (i.cast Q.length_eq.symm))
  have hofFn : List.ofFn label =
      (layerTop (P.linesFilling m hm hP t).drawnInputs Q.shift Q.segments).map (Prod.map ψ f) :=
    ofFn_get_cast _ Q.length_eq
  have hlabel : ∀ {i : Fin Q.slots} {a},
      (layerTop (P.linesFilling m hm hP t).drawnInputs Q.shift Q.segments)[(i : ℕ)]? = some a →
        label i = Prod.map ψ f a := by
    intro i a h
    have hi : (List.ofFn label)[(i : ℕ)]? = some (label i) := by simp
    exact Option.some_injective _ (hi.symm.trans ((congrArg (·[(i : ℕ)]?) hofFn).trans
      (List.getElem?_map.trans (congrArg _ h))))
  exact ⟨{
    isUpright := hP.2
    components := Q.components
    link := Q.link
    tube := Q.tube
    surgery := Q.surgery
    isSurgeryMap := Q.isSurgeryMap
    map := P.rep
    viewed := g.comp (Q.viewed.comp ⟨hP.2.complement.symm, hP.2.complement.symm.continuous⟩)
    homotopy :=
      { toFun := fun a => g (Q.homotopy (a.1, hP.2.complement.symm a.2))
        continuous_toFun := g.continuous.comp ((map_continuous Q.homotopy).comp
          (continuous_fst.prodMk (hP.2.complement.symm.continuous.comp continuous_snd)))
        map_zero_left := fun a => (congrArg g (Q.homotopy.map_zero_left _)).trans
          (DFunLike.congr_fun hg a)
        map_one_left := fun a => congrArg g (Q.homotopy.map_one_left _) }
    viewed_high := fun p hp h => (congrArg g (Q.viewed_high p hp _)).trans hx
    slots := Q.slots
    word := Q.word
    tracks := t'
    page := Q.segments.map (Sum.map id (Prod.map ψ f))
    page_perm := (List.Perm.of_eq (filterMap_map_passing _ _)).trans Q.segments_perm
    degree := Sum.elim (fun r => GGraph.degree φ (t (.inl r)).2) fun i => ψ (Q.linkDegree i)
    degree_arc := fun _ => rfl
    label := label
    row_eq := htop.trans hofFn.symm
    wordRow_eq := (congrArg (wordRow _ _) (pageLabels_layerBottom ψ f hout Q.segments)).trans
      ((wordRow_hom ψ f hd Q.word _).trans ((congrArg (List.map _) Q.row_eq).trans hofFn.symm))
    componentSlot := Q.componentSlot
    label_componentSlot := fun i => (hlabel (hl i)).trans (Prod.ext (map_one ψ) rfl)
    link_eq := Q.link_eq
    framing_eq := Q.framing_eq
    slot := fun r => Q.slot ((hP.2.legEquiv false).symm r)
    turns := fun r => Q.turns ((hP.2.legEquiv false).symm r)
    slot_eq := fun c i => (congrArg (fun a => (Q.slot a : ℕ))
      ((hP.2.legEquiv false).symm_apply_apply ⟨c, i⟩)).trans
        ((Q.slot_eq ⟨c, i⟩).trans (congrArg (· + (i : ℕ)) (hfirst c _).symm))
    slot_end := fun c i => by
      refine (congrArg (fun a => ((Braid.strandPerm Q.word ^ Q.turns a) (Q.slot a) : ℕ))
        ((Equiv.symm_apply_eq _).2 (hP.2.legEquiv_false_perm_symm c i).symm)).trans ?_
      refine (congrArg Fin.val (Q.turns_end _)).trans ((congrArg (fun a => (Q.slot a : ℕ))
        (hP.2.perm.apply_symm_apply ⟨c, i.cast (hP.2.2 c).1⟩)).trans ?_)
      exact (Q.slot_eq ⟨c, i.cast (hP.2.2 c).1⟩).trans
        (congrArg (· + (i : ℕ)) (hfirst c _).symm)
    turns_pos := fun r => Q.turns_pos _
    slot_ne := fun r i h₀ h₁ r' => Q.turns_between _ i h₀ h₁ _
    cover := fun i => (Q.cover i).imp_left fun ⟨a, j, hj, h⟩ => by
      have ha := (hP.2.legEquiv false).symm_apply_apply a
      exact ⟨hP.2.legEquiv false a, j, hj.trans_eq (congrArg Q.turns ha.symm),
        (congrArg (fun a => (Braid.strandPerm Q.word ^ j) (Q.slot a)) ha).trans h⟩
    coupon_eq := fun c q hq => (Q.coupon_eq c q hq).trans
      (congrArg (fun s => Q.surgery (Knot.stereoInv (drawnCoupon Q.slots s _ q)))
        (hfirst c Q.segments).symm)
    arc_eq := fun r q hq =>
      (congrArg (P.graph.arc · q) ((hP.2.legEquiv false).apply_symm_apply r).symm).trans
        (Q.arc_eq ((hP.2.legEquiv false).symm r) q hq)
    meridian := fun i => by
      obtain ⟨p, a, ha, hp, h⟩ := Q.meridian i
      refine ⟨(p.map g.continuous).cast hx.symm hx.symm, fun s => ?_, Eq.trans ?_
        ((strandDegree_hom ψ f hd a).symm.trans (congrArg (strandDegree _) (hlabel ha).symm))⟩
      · obtain ⟨h, e⟩ := hp s
        exact ⟨fun h' => h (hP.2.support_byInputs.symm.subset h'), congrArg g e⟩
      · refine Eq.trans (congrArg φ ?_) (congrArg ψ h)
        exact congrArg MulOpposite.op
          (FundamentalGroup.mapOfEq_apply g hx (FundamentalGroup.fromPath (.mk p))).symm
    track_eq := fun c => by
      refine ⟨((l c).map g.continuous).cast hx.symm rfl, ?_,
        map_cast_eq_of_line hx hg _ _ (hs c) fun _ => rfl⟩
      have key : ∀ n : ℕ, n = (P.linesFilling m hm hP t).firstSlot Q.segments c →
          ∀ s : unitInterval,
          ∃ h : Q.surgery (Knot.stereoInv (drawnCoupon Q.slots n (P.graph.legs c false).length
            (1 / 2, 1 / 2, 8 - 7 * s))) ∈ hP.2.byInputs.supportᶜ, l c s = Q.viewed ⟨_, h⟩ := by
        rintro _ rfl s
        simp only [PlainPresentation.drawnCoupon_middle_line]
        exact hl' c s
      intro s
      obtain ⟨h, e⟩ := key _ (hfirst c Q.segments) s
      exact ⟨fun h' => h (hP.2.support_byInputs.symm.subset h'), congrArg g e⟩ }⟩

end MappedGraph

/-- A graph in a closed connected manifold has at most one base point. -/
theorem GGraph.point_eq {P : GGraph X x} (h₀ : IsEmpty P.space.base₀.M)
    (h₁ : IsEmpty P.space.base₁.M) [ConnectedSpace P.space.W] (p q : P.Point) : q = p := by
  have hb : boundaryPoints P.space = ∅ := eq_empty_of_forall_notMem fun w hw => by
    rcases hw with ⟨m, -⟩ | ⟨m, -⟩
    exacts [h₀.elim m, h₁.elim m]
  have hp : ∀ p : P.Point, (p : P.space.W) ∈ P.points := fun p =>
    p.2.resolve_left fun h => notMem_empty _ (hb.subset h)
  have hc : ∀ a b : P.space.W, a ∈ connectedComponent b := fun a b =>
    PreconnectedSpace.connectedComponent_eq_univ b ▸ mem_univ a
  obtain ⟨-, hd, w, -, hw⟩ := P.point_mem p (hp p)
  have hd' := connectedComponent_eq (hc w p.1) ▸ hd
  exact Subtype.ext (Subtype.ext ((P.existsUnique_point w hw hd').unique ⟨hp q, hc _ _⟩
    ⟨hp p, hc _ _⟩))

/-- The labels of the link may be moved so that each component has the element one at its slot. -/
theorem exists_label_one {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
    {φ : FundamentalGroup.Concat X x ≃* G} {F : FieldTheoryResults.SurgeryHQFT.Filling S φ}
    (Q : FieldTheoryResults.SurgeryHQFT.SurgeryPresentation F) :
    ∃ R : FieldTheoryResults.SurgeryHQFT.SurgeryPresentation F, ∀ c,
      (layerTop F.drawnInputs R.shift R.segments)[(R.componentSlot c : ℕ)]? = some (1, .inr c) := by
  choose g hg using Q.componentSlot_label
  exact ⟨ShortProofs.SurgeryHQFT.retiedPresentation Q fun c => (g c)⁻¹, fun c =>
    ((congrArg (·[(Q.componentSlot c : ℕ)]?)
      (ShortProofs.SurgeryHQFT.layerTop_retie Q _ Q.segments)).trans List.getElem?_map).trans
        ((congrArg (Option.map _) (hg c)).trans
          (congrArg (fun s => some (s, Sum.inr c)) (mul_inv_cancel (g c))))⟩

attribute [local instance] linesPivotal

/-- **Every upright `G`-graph in a closed connected manifold has a surgery presentation** that can
be drawn. -/
theorem exists_drawing [PathConnectedSpace X] (φ : FundamentalGroup.Concat X x ≃* G)
    {P : GGraph X x} (hP : P.IsFilling) (h : IsEmpty P.space.base₁.M)
    (hc : ConnectedSpace P.space.W) : ∃ Q : SurgeryPresentation P, Nonempty (Q.Drawing φ) := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  suffices h : Nonempty (PlainPresentation φ P.toGGraph) from ⟨_, ⟨h.some.drawing⟩⟩
  rcases isEmpty_or_nonempty (Fin P.graph.coupons) with he | ⟨⟨c⟩⟩
  · have ha : IsEmpty (Fin P.graph.arcs) := ⟨fun r => he.false (hP.2.1 r true).choose⟩
    obtain ⟨Q⟩ := ShortProofs.SurgeryHQFT.nonempty_surgeryPresentation
      (P.linesFilling P.map (fun q => P.map_basepoint q.1 q.2) hP isEmptyElim) h hc
    obtain ⟨Q, hQ⟩ := exists_label_one Q
    exact MappedGraph.nonempty_plainPresentation φ (ContinuousMap.id_comp _) rfl Q hQ
      isEmptyElim
  · obtain ⟨p, -⟩ := P.exists_track (.inr c)
    have hU : PathConnectedSpace ↥P.graph.supportᶜ := by
      refine ⟨⟨p.1⟩, fun a b => (joinedIn_iff_joined a.2 b.2).1 (P.graph.joinedIn_compl a.2 b.2 ?_)⟩
      exact PreconnectedSpace.connectedComponent_eq_univ (a : P.space.W) ▸ mem_univ _
    obtain ⟨Q⟩ := ShortProofs.SurgeryHQFT.nonempty_surgeryPresentation
      (P.linesFilling (y := p.1) (.id _)
        (fun q => congrArg Subtype.val (GGraph.point_eq hP.1 h p q))
        hP fun e => ⟨p, .mk (PathConnectedSpace.somePath _ _)⟩) h hc
    obtain ⟨Q, hQ⟩ := exists_label_one Q
    refine MappedGraph.nonempty_plainPresentation φ (ContinuousMap.comp_id _)
      (P.map_basepoint p.1 p.2) Q hQ fun c l => ⟨⟨p, l⟩, ?_⟩
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

end FurtherTheory.GraphHQFT
