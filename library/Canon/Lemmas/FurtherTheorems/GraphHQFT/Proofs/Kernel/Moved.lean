/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Posts
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Moved

/-!
# Graphs with cut arcs and a moved map

The map off a graph with cut arcs between coloured surfaces is moved along a homotopy that fixes the
base points of the surfaces.  Then the matrix of the graph stays the same.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.moved`: the moved colouring.
* `FurtherTheorems.GraphHQFT.CutBordism.moved`: the graph with the moved map.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.upright_moved`: its upright graph is the moved one.
* `FurtherTheorems.GraphHQFT.CutBordism.matOf_moved`: its matrix is the same.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FurtherTheory.GraphHQFT (continuous_slice_uncurry rowIso)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Every point off the marked points of a surface is joined there to a base point. -/
theorem TiledSurface.exists_path (M : TiledSurface X x) (m : M.Off) :
    ∃ p : M.Point, Nonempty (Path p.1 m) := by
  obtain ⟨p, ⟨hp, hpm⟩, -⟩ := M.existsUnique_basepoint m.1
  have hs : ∀ m : M.Off, (M.bare.slice 0 m.1 : M.bare.cylinderCobordism.W) ∉ M.posts.support :=
    fun m h => (M.mem_support_posts.1 h).elim m.2
  have hp' : ∀ a, M.tile a (1 / 2, 0) ≠ p := fun a h => M.mark_notMem a (h ▸ hp)
  have hc : Continuous fun m => (M.bare.slice 0 m : M.bare.cylinderCobordism.W) :=
    continuous_slice_uncurry.comp (continuous_const.prodMk continuous_id)
  have hj := M.posts.joinedIn_compl (hs m) (hs ⟨p, hp'⟩)
    (hc.image_connectedComponent_subset m.1 (mem_image_of_mem _ hpm))
  obtain ⟨γ⟩ := (joinedIn_iff_joined (hs m) (hs ⟨p, hp'⟩)).1 hj
  exact ⟨⟨⟨p, hp'⟩, hp⟩, ⟨(γ.map M.postProj.continuous).symm⟩⟩

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {g g₁ : C(↥Γ.supportᶜ, X)}

/-- The homotopy of the maps off the upright graph. -/
def uprightHomotopy (H : g.Homotopy g₁) : (Γ.uprightMap g).Homotopy (Γ.uprightMap g₁) where
  toFun p := H (p.1, ⟨p.2.1, fun h => p.2.2 (Γ.support_toUpright.superset h)⟩)
  continuous_toFun := by fun_prop
  map_zero_left _ := H.apply_zero _
  map_one_left _ := H.apply_one _

variable {k : Type w} [Field k] {G : Type w'} [Group G] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {S : BraidedGCrossed k G B}
  {φ : FundamentalGroup.Concat X x ≃* G}

theorem Colouring.degree_mk (u : Γ.Colouring S φ g) (r : Γ.Strand) :
    UprightGraph.degree (Γ := Γ.toUpright) (g := Γ.uprightMap g) (r := r) φ
      (.mk (u.strandTrack r)) = u.degree r := by
  obtain ⟨_, p, l, hp, hl, h⟩ := u.degree_eq r
  exact (CutGraph.degree_mk φ (u.strandTrack r) hp hl).trans h

/-- The colouring moved along a homotopy of the map off the graph. -/
def Colouring.moved (u : Γ.Colouring S φ g) (H : g.Homotopy g₁) : Γ.Colouring S φ g₁ :=
  let w := u.toUpright.moved (uprightHomotopy H)
  let w' := ofTracks (g := g₁) (fun r => (u.strandTrack r).trans (H.evalAt _))
    (fun c => (u.couponTrack c).trans (H.evalAt _)) w.colour_mem w.hom
  { strandTrack := w'.strandTrack
    couponTrack := w'.couponTrack
    degree := u.degree
    degree_eq := fun r => by
      obtain ⟨y, p, l, hp, hl, h⟩ := w'.degree_eq r
      exact ⟨y, p, l, hp, hl, h.trans ((UprightGraph.degree_follow φ (uprightHomotopy H)
        (.mk (u.strandTrack r))).trans (u.degree_mk r))⟩
    colour := u.colour
    colour_mem := u.colour_mem
    inElem := u.inElem
    inElem_eq := fun c i => by
      obtain ⟨p, hp, h⟩ := w'.inElem_eq c i
      exact ⟨p, hp, h.trans ((UprightGraph.elem_follow φ (uprightHomotopy H)
        (top := false) (a := ⟨c, i⟩) (.mk (u.couponTrack c))
          (.mk (u.strandTrack _))).trans (u.elem_false c i))⟩
    outElem := u.outElem
    outElem_eq := fun c i => by
      obtain ⟨y, p, q, hp, hq, h⟩ := w'.outElem_eq c i
      exact ⟨y, p, q, hp, hq, h.trans ((UprightGraph.elem_follow φ (uprightHomotopy H)
        (top := true) (a := ⟨c, i⟩) (.mk (u.couponTrack c))
          (.mk (u.strandTrack _))).trans (u.elem_true c i))⟩
    hom := u.hom }

/-- Equal elements at the strands of a row. -/
theorem rowIso_congr (S : BraidedGCrossed k G B) {ι : Type} (V : ι → B) {n : ℕ} {b b₁ a : Fin n → G}
    (e : b₁ = b) (l : Fin n → ι) (ha : ∀ i, b i = a i) (ha₁ : ∀ i, b₁ i = a i) :
    rowIso S V (l := fun i => (a i, l i)) rfl
        (fun i => eqToIso (congrArg (fun b => (S.action.F b).obj (V (l i))) (ha₁ i))) =
      eqToIso (by rw [e]) ≪≫ rowIso S V (l := fun i => (a i, l i)) rfl
        (fun i => eqToIso (congrArg (fun b => (S.action.F b).obj (V (l i))) (ha i))) := by
  subst e
  ext
  simp

omit [Preadditive B] [MonoidalCategory B] in
theorem comp_congr {Y Z Y' Z' Y₁ Z₁ : B} {a₁ : Y₁ ≅ Y'} {a : Y ≅ Y'} {b₁ : Z₁ ≅ Z'} {b : Z ≅ Z'}
    (hY : Y₁ = Y) (hZ : Z₁ = Z) (f : Y' ⟶ Z') (ha : a₁ = eqToIso hY ≪≫ a)
    (hb : b₁ = eqToIso hZ ≪≫ b) :
    a₁.hom ≫ f ≫ b₁.inv = eqToHom hY ≫ (a.hom ≫ f ≫ b.inv) ≫ eqToHom hZ.symm := by
  subst hY hZ ha hb
  simp

theorem Colouring.baseRowIso_moved (u : Γ.Colouring S φ g) (H : g.Homotopy g₁) (c : Fin Γ.coupons)
    (top : Bool) {a : Fin (Γ.size c) → G} (ha ha₁) :
    baseRowIso (g := g₁) (S := S) (φ := φ) (c := c) (a := a)
      (fun r => follow (uprightHomotopy H) (.mk (u.strandTrack r)))
      u.colour (follow (uprightHomotopy H) (.mk (u.couponTrack c))) top ha₁ =
        eqToIso (UprightGraph.base_follow (Γ := Γ.toUpright) (uprightHomotopy H)
          (fun r => .mk (u.strandTrack r)) u.colour (.mk (u.couponTrack c)) top) ≪≫
        baseRowIso (fun r => .mk (u.strandTrack r)) u.colour (.mk (u.couponTrack c)) top ha :=
  rowIso_congr S u.colour (funext fun i => UprightGraph.elem_follow φ (uprightHomotopy H)
      (top := top) (a := ⟨c, i⟩) _ _) _ ha ha₁

theorem Colouring.hom_toUpright_moved (u : Γ.Colouring S φ g) (H : g.Homotopy g₁)
    (c : Fin Γ.coupons) :
    (u.moved H).toUpright.hom c = (u.toUpright.moved (uprightHomotopy H)).hom c :=
  comp_congr _ _ (u.hom c) (u.baseRowIso_moved H c false (u.elem_false c) _)
    (u.baseRowIso_moved H c true (u.elem_true c) _)

end CutGraph

section Bordism

variable {k : Type w} [Field k] {G : Type w'} [Group G] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {S : BraidedGCrossed k G B}
  {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

namespace CutBordism

variable (P : CutBordism M N) {g : C(↥P.graph.supportᶜ, X)} (H : P.map.Homotopy g)
  (hH : FixesPoints P.place H)
  (hM : ∀ (m : M.Off) h, g ⟨P.place (.inl m.1), h⟩ = M.charMap.1 m)
  (hN : ∀ (m : N.Off) h, g ⟨P.place (.inr m.1), h⟩ = N.charMap.1 m)

/-- The upright graph between marked surfaces with the other map. -/
def uprightWithMap : UprightCobordism M N :=
  P.uprightCobordism.withMap (g := P.graph.uprightMap g) (fun m _ => hM m _) fun m _ => hN m _

include hH in
theorem fixesPoints : FixesPoints P.uprightCobordism.place (CutGraph.uprightHomotopy H) :=
  ⟨fun p hp _ t => hH.1 p hp _ t, fun p hp _ t => hH.2 p hp _ t⟩

include hH in
theorem markTrack_follow (i : Marks M N) :
    (markTrack i).trans ((P.uprightWithMap hM hN).tileClass i) =
      follow (CutGraph.uprightHomotopy H) (.mk (P.colouring.strandTrack (P.strandAt i))) := by
  let H' := CutGraph.uprightHomotopy H
  have h := UprightCobordism.mk_eq_refl (P.fixesPoints H hH) (fun m _ => hM m _)
    (fun m _ => hN m _) i (l := (H'.evalAt _).cast (P.uprightCobordism.map_front i).symm
      ((P.uprightWithMap hM hN).map_front i).symm) fun _ => rfl
  have h' := along_trans_mk H' (θ := P.uprightCobordism.graph.front (P.strandAt i))
    (s := unitLevel (markEnd i)) (t := 1) (P.uprightCobordism.map_front i) rfl
    ((P.uprightWithMap hM hN).map_front i) rfl (p := (H'.evalAt _).cast
      (P.uprightCobordism.map_front i).symm ((P.uprightWithMap hM hN).map_front i).symm)
    (q := H'.evalAt _) (fun _ => rfl) fun _ => rfl
  rw [h, Path.Homotopic.Quotient.refl_trans] at h'
  refine (congrArg (markTrack i).trans h'.symm).trans ?_
  rw [← Path.Homotopic.Quotient.trans_assoc]
  exact congrArg (Path.Homotopic.Quotient.trans · _) (P.markTrack_trans i)

include hH hM hN in
theorem exists_track_moved {i : Marks M N} {r : P.graph.Strand} (h : r.1.1 ∈ P.graph.cut)
    (hi : P.mark (⟨r.1.1, h⟩, r.1.2) = i) :
    ∃ p : Path (markPoint i) (g (P.graph.strandBase r)),
      FieldTheoryResults.SurgeryHQFT.LiesAlong g
        (fun s => P.graph.thick r (1 / 2, (1 - s) * RibbonGraphB.level r.1.2 + s, 1)) p ∧
      (markTrack i).trans (.mk p) = .mk ((P.colouring.moved H).strandTrack r) := by
  obtain rfl : P.strandAt i = r := hi ▸ P.strandAt_mark r h
  let κ := (P.graph.uprightMap g).comp (P.graph.toUpright.front (P.strandAt i))
  have h₀ : κ (unitLevel (markEnd i)) = markPoint i := (P.uprightWithMap hM hN).map_front i
  refine ⟨((straight (unitLevel (markEnd i)) 1).map κ.continuous).cast h₀.symm rfl, fun u => ?_, ?_⟩
  · refine CutGraph.exists_uprightMap_eq (g := g) _ (CutGraph.front_straight _ _ _ u ?_)
    rw [P.markEnd_eq]
    change RibbonGraphB.level _ + u * (1 - RibbonGraphB.level _) = _
    ring
  · refine Eq.trans ?_ (P.markTrack_follow H hH hM hN i)
    exact congrArg (markTrack i).trans (mk_eq_along (κ := κ) (t := 1) h₀ rfl _
      (straight (unitLevel (markEnd i)) 1) fun _ => rfl)

/-- **The graph with its map moved along a homotopy** that fixes the base points of the surfaces. -/
def moved : CutBordism M N where
  space := P.space
  graph := P.graph
  map := g
  colouring := P.colouring.moved H
  place := P.place
  injective_place := P.injective_place
  range_place := P.range_place
  mark := P.mark
  mark_end := P.mark_end
  tile_eq := P.tile_eq
  map_inl := hM
  map_inr := hN
  colourIso := P.colourIso
  track_eq _ h := P.exists_track_moved H hH hM hN h rfl

/-- Other names of the element in an isomorphism. -/
theorem congrIso_trans {a b : G} (h : 1 = a) (h' : 1 = b) (e : a = b) (Y : B) :
    (S.action.congrIso h').app Y =
      (S.action.congrIso h).app Y ≪≫ eqToIso (congrArg (fun a => (S.action.F a).obj Y) e) := by
  subst h e
  ext
  simp

omit [Preadditive B] [MonoidalCategory B] in
theorem assoc_congr {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} {a : Y₀ ≅ Y₁} {b : Y₁ ≅ Y₂} {c : Y₂ ≅ Y₃} {d : Y₃ ≅ Y₄}
    {e : Y₄ ≅ Y₅} {d' : Y₃ ≅ Y₅} (h : d' = d ≪≫ e) :
    a ≪≫ b ≪≫ c ≪≫ d' = (a ≪≫ b ≪≫ c ≪≫ d) ≪≫ e := by
  subst h
  simp

theorem colourIso_moved (i : Marks M N) : (P.moved H hH hM hN).upright.colourIso i =
    (P.upright.moved (CutGraph.uprightHomotopy H) (P.fixesPoints H hH) (fun m _ => hM m _)
      fun m _ => hN m _).colourIso i := by
  have e := UprightCobordism.between_follow (φ := φ) (P.fixesPoints H hH) (fun m _ => hM m _)
    (fun m _ => hN m _) i (.mk (P.colouring.strandTrack (P.strandAt i)))
  have h := congrIso_trans (S := S) (P.between_tileClass i).symm
    ((P.moved H hH hM hN).between_tileClass i).symm e.symm (P.colouring.colour (P.strandAt i))
  dsimp only [upright, UprightBordism.moved]
  exact assoc_congr h

theorem place_mem_compl {m : M.M ⊕ N.M} (h : ∀ i : Marks M N, markTile i (1 / 2, 0) ≠ m) :
    P.place m ∈ P.graph.supportᶜ :=
  fun h' => P.uprightCobordism.place_notMem h (P.graph.support_toUpright.superset h')

variable {P}

include hH in
/-- The points of the incoming surface run through null-homotopic loops. -/
theorem mk_evalAt_inl (m : M.Off) (h : P.place (.inl m.1) ∈ P.graph.supportᶜ) :
    Path.Homotopic.Quotient.mk ((H.evalAt ⟨P.place (.inl m.1), h⟩).cast (P.map_inl m h).symm
      (hM m h).symm) = .refl _ := by
  have hm (m : M.Off) : P.place (.inl m.1) ∈ P.graph.supportᶜ := P.place_mem_compl fun i => by
    rcases i with b | b
    exacts [fun e => m.2 b (Sum.inl_injective e), Sum.inr_ne_inl]
  obtain ⟨p, ⟨c⟩⟩ := M.exists_path m
  exact TiledSurface.mk_eq_refl (f := ⟨fun m : M.Off => ⟨P.place (.inl m.1), hm m⟩, by fun_prop⟩)
    H (fun m => P.map_inl m _) (fun m => hM m _) (fun p t => hH.1 _ p.2 _ t) c fun _ => rfl

include hH in
/-- The points of the outgoing surface run through null-homotopic loops. -/
theorem mk_evalAt_inr (m : N.Off) (h : P.place (.inr m.1) ∈ P.graph.supportᶜ) :
    Path.Homotopic.Quotient.mk ((H.evalAt ⟨P.place (.inr m.1), h⟩).cast (P.map_inr m h).symm
      (hN m h).symm) = .refl _ := by
  have hm (m : N.Off) : P.place (.inr m.1) ∈ P.graph.supportᶜ := P.place_mem_compl fun i => by
    rcases i with b | b
    exacts [Sum.inl_ne_inr, fun e => m.2 b (Sum.inr_injective e)]
  obtain ⟨p, ⟨c⟩⟩ := N.exists_path m
  exact TiledSurface.mk_eq_refl (f := ⟨fun m : N.Off => ⟨P.place (.inr m.1), hm m⟩, by fun_prop⟩)
    H (fun m => P.map_inr m _) (fun m => hN m _) (fun p t => hH.2 _ p.2 _ t) c fun _ => rfl

variable (P)

/-- Its upright graph is the moved one. -/
theorem upright_moved : (P.moved H hH hM hN).upright =
    P.upright.moved (CutGraph.uprightHomotopy H) (P.fixesPoints H hH) (fun m _ => hM m _)
      fun m _ => hN m _ := by
  have key : ∀ (Q : UprightCobordism M N) (ρ τ U hU h h') (_ : h = h') (ι ι') (_ : ι = ι'),
      (⟨Q, ⟨ρ, τ, U, hU, h⟩, ι⟩ : UprightBordism M N) = ⟨Q, ⟨ρ, τ, U, hU, h'⟩, ι'⟩ := by
    rintro Q ρ τ U hU h _ rfl ι _ rfl
    rfl
  exact key (P.uprightWithMap hM hN) _ _ _ _ _ _
    (funext fun c => P.colouring.hom_toUpright_moved H c) _ _
    (funext (P.colourIso_moved H hH hM hN))

end CutBordism

end Bordism

section Paths

variable {y y' z b b' : X}

/-- A path to the base point moved back along a null-homotopic loop. -/
theorem homotopic_cast_of_mk_eq_refl (e : y = z) (e' : y' = z) {ε : Path y y'} {p : Path z x}
    {q : Path y x} (hε : Path.Homotopic.Quotient.mk (ε.cast e.symm e'.symm) = .refl z)
    (hq : q.Homotopic (p.cast e rfl)) : (ε.symm.trans q).Homotopic (p.cast e' rfl) := by
  subst e e'
  have hε' : Path.Homotopic.Quotient.mk ε = .mk (.refl _) := hε
  exact ((Path.Homotopic.Quotient.eq.1 hε').symm₂.hcomp hq).trans (Path.Homotopic.refl_trans p)

/-- The sides of a square, run from another corner. -/
theorem homotopic_of_square {ε : Path y y'} {α : Path y b} {β : Path y' b'} {δ : Path b b'}
    {p : Path b x} {q : Path y x} (h : (α.trans δ).Homotopic (ε.trans β))
    (hq : q.Homotopic (α.trans p)) : (ε.symm.trans q).Homotopic (β.trans (δ.symm.trans p)) := by
  have h' := Path.Homotopic.Quotient.eq.2 h
  refine Path.Homotopic.Quotient.eq.1 ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h' ⊢
  rw [Path.Homotopic.Quotient.eq.2 hq, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.refl_trans (.mk β), ← Path.Homotopic.Quotient.symm_trans (.mk ε),
    Path.Homotopic.Quotient.trans_assoc _ _ (.mk β), ← h']
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk δ), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

end Paths

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ}

namespace CutBordism

variable {B : CutBordism M N} {f : Frame M R} {f' : Frame N R} {g : C(↥B.graph.supportᶜ, X)}
  (H : B.map.Homotopy g) (hH : FixesPoints B.place H)
  (hM : ∀ (m : M.Off) h, g ⟨B.place (.inl m.1), h⟩ = M.charMap.1 m)
  (hN : ∀ (m : N.Off) h, g ⟨B.place (.inr m.1), h⟩ = N.charMap.1 m)

/-- The paths to the base point moved along the homotopy. -/
def Choice.moved (D : B.Choice f f') : (B.moved H hH hM hN).Choice f f' where
  split := D.split
  path q := (H.evalAt q).symm.trans (D.path q)
  path_inl m h := homotopic_cast_of_mk_eq_refl (B.map_inl m h) (hM m h)
    (mk_evalAt_inl H hH hM m h) (D.path_inl m h)
  path_inr m h := homotopic_cast_of_mk_eq_refl (B.map_inr m h) (hN m h)
    (mk_evalAt_inr H hH hN m h) (D.path_inr m h)
  path_corner v := by
    have h := Path.Homotopic.map_trans_evalAt H (B.graph.cornerCurve v)
    have h' := homotopic_of_square h (D.path_corner v)
    have e : (B.colouring.moved H).cornerTrack v =
        (H.evalAt (B.graph.cornerBase v)).symm.trans (B.colouring.cornerTrack v) := by
      cases v <;> exact Path.trans_symm _ _
    exact (congrArg (Path.Homotopic _) (congrArg (Path.trans _) e)).mpr h'

/-- **The matrix does not change.** -/
theorem matOf_moved [Nonempty R.Label] (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (D : B.Choice f f') : (B.moved H hH hM hN).matOf (D.moved H hH hM hN) = B.matOf D := by
  classical
  ext j i
  let _ := Fintype.ofFinite f.Tri
  let P := B.region (Sum.elim (B.inTri f) (B.outTri f')) D.path
  have hP : P.IsRegular := B.isRegular_region f f' D.path
  let Q := P.withMap B.graph.support g fun q => (H.evalAt q).symm.trans (D.path q)
  let K : (Q.map.comp Region.offInclusion).Homotopy (P.map.comp (Region.offMap (Q := Q) (f := id)
      continuousOn_id fun _ _ h => h)) :=
    { toFun := fun p => H.symm (p.1, Region.offInclusion p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun q => H.symm.apply_zero _
      map_one_left := fun q => H.symm.apply_one _ }
  refine congrArg (i.1.norm * ·) ?_
  refine (Region.sum_withMap (P := P) (Ψ := fun χ s => P.frozen (.inr ∘ .inr) j.1 χ s *
    P.frozen (.inr ∘ .inl) i.1 χ s * B.weight D.split (B.slits i.2 j.2) χ s) hP hγ hc
      hP.graph_inter_subset subset_rfl K (fun q _ _ _ => .refl _) hP.vertex_notMem ?_).symm
  simpa only [mul_assoc] using Region.IsWeight.frozen_mul _ _ (Region.IsWeight.frozen_mul _ _
      (B.isWeight_weight _ _ _))

end CutBordism

end FurtherTheorems.GraphHQFT

end
