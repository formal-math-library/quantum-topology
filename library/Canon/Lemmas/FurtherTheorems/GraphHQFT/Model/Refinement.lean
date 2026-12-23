/-
Isomorphism, stabilisation and conjugation of coloured cobordisms.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.CopyPath
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Cobordism

/-!
# Refinements

Two coloured cobordisms stand for the same morphism if they are related by isomorphisms,
stabilisations and conjugations.

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement`: isomorphisms and stabilisations of `G`-graphs.
* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso`: the colouring of the refined graph.
* `FurtherTheorems.GraphHQFT.GraphCobordism.IsRefinement`: refinements of coloured cobordisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The `G`-graph `Q` is a **refinement** of the `G`-graph `P`: it is isomorphic to one that is
obtained from `P` by stabilisations.

The manifold of `Q` is that of `P` by a diffeomorphism that carries the graph `P` into the graph `Q`
and the map of `P` to `X` to that of `Q`.  The coupons of `P` are carried to coupons of `Q`.  The
other coupons of `Q` are small coupons with one input and one output that are inserted in arcs of
`P`, and the arcs of `Q` are the pieces into which the arcs of `P` are cut. -/
structure Refinement (P Q : GGraph X x) extends toIso : P.bare.XHomeomorph Q.bare where
  mapsTo_support : MapsTo toDiffeomorph P.graph.support Q.graph.support
  /-- The map in the class of `P`. -/
  g : P.mapClass.Rep
  /-- The map in the class of `Q`. -/
  h : Q.mapClass.Rep
  map_eq : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ),
    (w' : Q.space.W) = toDiffeomorph w.1 → h.1.1 w' = g.1.1 w
  /-- The arc of `P` of which an arc of `Q` is a piece. -/
  arc : Fin Q.graph.arcs → Fin P.graph.arcs
  arc_eq : ∀ r, ∀ q ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
    Q.graph.arc r q = toDiffeomorph (P.graph.arc (arc r) (q.1, t, q.2.2))
  /-- The image of a coupon. -/
  coupon : Fin P.graph.coupons → Fin Q.graph.coupons
  coupon_eq : ∀ c, EqOn (Q.graph.coupon (coupon c)) (toDiffeomorph ∘ P.graph.coupon c) box
  legs_eq : ∀ c top, P.graph.legs c top = (Q.graph.legs (coupon c) top).map (Prod.map arc id)
  inserted : ∀ c ∉ range coupon, ∃ r₀ r₁ e, Q.graph.legs c false = [(r₀, e)] ∧
    Q.graph.legs c true = [(r₁, !e)] ∧ arc r₀ = arc r₁ ∧
      IsInserted toDiffeomorph (arc r₀, e) c false (Icc 0 1)

namespace Refinement

variable {P Q : GGraph X x} (F : Refinement P Q) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

theorem length_legs (c : Fin P.graph.coupons) (top : Bool) :
    (Q.graph.legs (F.coupon c) top).length = (P.graph.legs c top).length :=
  (RibbonGraph.length_of_eq_map (F.legs_eq c top)).symm

/-- An arc or coupon of `Q` lies on an arc of `P`.  The track `γ'` of the former and the track `γ`
of the latter, led to the same point, have images in `X` that differ by `a`. -/
def Follows {q : Q.Point} {s : Q.graph.Stratum} (γ' : Q.Track q s) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (a : G) : Prop :=
  ∃ e δ, (Q.graph.copy s : Q.space.W) = F.toDiffeomorph (P.graph.copyPoint (.inl r) e).1 ∧
    Path.Homotopic.Quotient.trans δ (.mk (P.graph.copyPath (.inl r) e RibbonGraph.centre)) = γ ∧
      GGraph.DiffersBy φ F.h F.g γ' (p := p) δ a

variable {φ}

omit [Group G] in
theorem trans_cast_trans {Y : Type*} [TopologicalSpace Y] {a b b' c d : Y} (h : b = b')
    {α : Path a b} {δ : Path b' c} {ε : Path c d} {ζ : Path b' d}
    (hδ : Path.Homotopic.Quotient.trans (.mk δ) (.mk ε) = .mk ζ) :
    Path.Homotopic.Quotient.trans (.mk (α.trans (δ.cast h rfl))) (.mk ε) =
      .mk (α.trans (ζ.cast h rfl)) := by
  subst h
  exact (Path.Homotopic.Quotient.trans_assoc (.mk α) (.mk δ) (.mk ε)).trans
    (congrArg (Path.Homotopic.Quotient.trans (.mk α)) hδ)

theorem follows_leg {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons}
    {γ' : Q.Track q (.inr (F.coupon c))} {γ : P.Track p (.inr c)} {a : G}
    (ha : GGraph.DiffersBy φ F.h F.g γ' γ a) (top : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    F.Follows φ (GGraph.leg γ' top i) (GGraph.leg γ top (i.cast (F.length_legs c top))) a := by
  have hi := RibbonGraph.get_of_eq_map (F.legs_eq c top) (i.cast (F.length_legs c top))
  rw [show (i.cast (F.length_legs c top)).cast _ = i from rfl] at hi
  set r := (P.graph.legs c top).get (i.cast (F.length_legs c top)) with hr
  set r' := (Q.graph.legs (F.coupon c) top).get i with hr'
  have hc : ∀ b : unitSquare, ∃ b' : unitSquare, (Q.graph.copyPoint (.inl r'.1) b : Q.space.W) =
      F.toDiffeomorph (P.graph.copyPoint (.inl r.1) b').1 := fun b => by
    obtain ⟨t, ht, h⟩ := F.arc_eq r'.1 (b.1.1, b.1.2, 1) ⟨b.2.1, b.2.2, by norm_num⟩
    refine ⟨⟨(b.1.1, t), b.2.1, ht⟩, h.trans ?_⟩
    rw [hi]
    rfl
  have hl : ∀ b : unitSquare, (Q.graph.copyPoint (.inr (F.coupon c)) b : Q.space.W) =
      F.toDiffeomorph (P.graph.copyPoint (.inr c) b).1 := fun b =>
    F.coupon_eq c ⟨b.2.1, b.2.2, by norm_num⟩
  have hp : RibbonGraph.legPlace i top =
      RibbonGraph.legPlace (i.cast (F.length_legs c top)) top :=
    Subtype.ext (by simp only [RibbonGraph.legPlace, F.length_legs, Fin.val_cast])
  obtain ⟨e, he⟩ := hc RibbonGraph.centre
  obtain ⟨δ, hδ, hδ'⟩ := RibbonGraph.exists_path_eq_copyPath (V := P.space) (W := Q.space)
    F.toDiffeomorph.continuous F.toDiffeomorph.injective (.inl r.1)
    (a := RibbonGraph.endPlace r.2) (b := e)
    (Q.graph.copyPath (.inl r'.1) (RibbonGraph.endPlace r'.2) RibbonGraph.centre) (fun s => hc _)
    (by
      rw [← Q.graph.copyPoint_endPlace (F.coupon c) top i, hl, hp,
        P.graph.copyPoint_endPlace c top]) he
  refine ⟨e, γ.trans (.mk ((P.graph.copyPath (.inr c) RibbonGraph.centre
    (RibbonGraph.legPlace (i.cast (F.length_legs c top)) top)).trans
      (δ.cast (P.graph.copyPoint_endPlace c top _) rfl))), he, ?_,
    ha.trans_mk _ _ fun s => F.map_eq _ _ ?_⟩
  · have h := P.graph.copyPath_trans (.inl r.1) (RibbonGraph.endPlace r.2) e RibbonGraph.centre
    rw [← hδ] at h
    exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
      (congrArg (Path.Homotopic.Quotient.trans γ) (trans_cast_trans _ h))
  · rw [RibbonGraph.legPath, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (hl _).trans (by rw [hp]; rfl)
    · exact hδ' _

theorem follows_leg_of_notMem {q : Q.Point} {c : Fin Q.graph.coupons} (hc : c ∉ range F.coupon)
    {γ' : Q.Track q (.inr c)} {p : P.Point} {r : Fin P.graph.arcs} {γ : P.Track p (.inl r)} {a : G}
    (ha : F.Follows φ γ' γ a) (top : Bool) (i : Fin (Q.graph.legs c top).length) :
    F.Follows φ (GGraph.leg γ' top i) γ a := by
  obtain ⟨b, δ, hb, hδ, ha⟩ := ha
  obtain ⟨r₀, r₁, e, h₀, h₁, hr, hI⟩ := F.inserted c hc
  have hm : ∀ y ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, Q.graph.coupon c (1 / 2, y, 1) =
      F.toDiffeomorph (P.graph.arc (F.arc r₀) (1 / 2, t, 1)) := fun y hy => by
    have h : ∀ z, joint 1 0 e false (1 / 2) (bif e then y / 3 else -y / 3) z = (1 / 2, y, z) :=
      fun z => by cases e <;> norm_num [joint, portPlace, level] <;> ring
    have h' := hI (1 / 2) (by norm_num) (bif e then y / 3 else -y / 3) (by rwa [h]) 1 (by norm_num)
    rwa [h] at h'
  obtain rfl : F.arc r₀ = r := by
    obtain ⟨t, ht, h⟩ := hm (1 / 2) (by norm_num)
    by_contra hr
    exact (P.graph.arc_disjoint _ _ hr).ne_of_mem
      (mem_image_of_mem _ ⟨by norm_num, ht, by norm_num⟩)
      (mem_image_of_mem _ ⟨b.2.1, b.2.2, by norm_num⟩)
      (F.toDiffeomorph.injective (h.symm.trans hb))
  have ha' : ∀ r, F.arc r = F.arc r₀ → ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.arc r (1 / 2, t, 1) = F.toDiffeomorph (P.graph.arc (F.arc r₀) (1 / 2, t', 1)) :=
    fun r hr t ht => hr ▸ F.arc_eq r (1 / 2, t, 1) ⟨by norm_num, ht, by norm_num⟩
  have hp : ∀ s, ∃ b' : unitSquare, (Q.graph.legPath c top i s : Q.space.W) =
      F.toDiffeomorph (P.graph.copyPoint (.inl (F.arc r₀)) b').1 := fun s => by
    suffices h : (Q.graph.legPath c top i s : Q.space.W) ∈ {w | ∃ t ∈ Icc (0 : ℝ) 1,
        w = F.toDiffeomorph (P.graph.arc (F.arc r₀) (1 / 2, t, 1))} by
      obtain ⟨t, ht, h⟩ := h
      exact ⟨⟨(1 / 2, t), by norm_num, ht⟩, h⟩
    have hu : uIcc (1 / 2) (level top) ⊆ Icc (0 : ℝ) 1 :=
      uIcc_subset_Icc (by norm_num) (RibbonGraph.level_mem top)
    cases top
    · exact RibbonGraph.legPath_mem h₀ (fun t ht => hm t (hu ht)) (ha' r₀ rfl) i s
    · exact RibbonGraph.legPath_mem h₁ (fun t ht => hm t (hu ht)) (ha' r₁ hr.symm) i s
  obtain ⟨b', hb'⟩ := hp 1
  obtain ⟨δ₂, hδ₂, hp⟩ := RibbonGraph.exists_path_eq_copyPath (V := P.space) (W := Q.space)
    F.toDiffeomorph.continuous F.toDiffeomorph.injective (.inl (F.arc r₀)) (Q.graph.legPath c top i)
    hp hb ((congrArg Subtype.val (Q.graph.legPath c top i).target).symm.trans hb')
  refine ⟨b', Path.Homotopic.Quotient.trans δ (.mk δ₂),
    (congrArg Subtype.val (Q.graph.legPath c top i).target).symm.trans hb', ?_,
    ha.trans_mk _ _ fun s => F.map_eq _ _ (hp s)⟩
  rw [Path.Homotopic.Quotient.trans_assoc, hδ₂, RibbonGraph.copyPath_trans, hδ]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

/-- An **isomorphism** between the colouring `u` of the `G`-graph `P` and the colouring `v` of its
refinement `Q`.

* If a track `γ'` of an arc of `Q` and a track `γ` of the arc of `P` that contains it differ by the
  element `a` of `G`, then the colour of `γ'` is isomorphic to `T_a u_γ`.
* These isomorphisms agree with those of both colourings for detours.
* They carry the morphism of a coupon of `P` to that of its image, and give the morphism of an
  inserted coupon, the identity of the colour of its arc. -/
structure ColouringIso (u : Colouring S φ P) (v : Colouring S φ Q) where
  /-- The isomorphism of the colours of an arc. -/
  iso {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (a : G) (ha : F.Follows φ γ' γ a) :
    v.colour γ' ≅ (S.action.F a).obj (u.colour γ)
  iso_detour {q q' : Q.Point} {r' : Fin Q.graph.arcs} (β : Q.Detour q' q) (γ' : Q.Track q (.inl r'))
    (γ'' : Q.Track q' (.inl r')) (hγ : β.trans γ' = γ'') {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) (a b : G) (hb : GGraph.elem φ β = b) (ha hba) :
    iso γ'' γ (b * a) hba = v.iso β γ' γ'' hγ b hb ≪≫ (S.action.F b).mapIso (iso γ' γ a ha) ≪≫
      (S.action.γ b a).app (u.colour γ)
  iso_detour' {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p p' : P.Point}
    {r : Fin P.graph.arcs} (β : P.Detour p' p) (γ : P.Track p (.inl r)) (γ'' : P.Track p' (.inl r))
    (hγ : β.trans γ = γ'') (a b : G) (hb : GGraph.elem φ β = b) (ha hab) :
    iso γ' γ (a * b) hab = iso γ' γ'' a ha ≪≫ (S.action.F a).mapIso (u.iso β γ γ'' hγ b hb) ≪≫
      (S.action.γ a b).app (u.colour γ)
  hom_comp {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons}
    (γ' : Q.Track q (.inr (F.coupon c))) (γ : P.Track p (.inr c)) (a : G)
    (ha : GGraph.DiffersBy φ F.h F.g γ' γ a) :
    let E (top : Bool) : v.base γ' top ≅ (S.action.F a).obj (u.base γ top) :=
      tensorIso _ (F.length_legs c top) fun i => signedIso _ (iso _ _ a (F.follows_leg ha top i))
        (by rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) (i.cast _)]; rfl)
    v.hom γ' ≫ (E true).hom = (E false).hom ≫ (S.action.F a).map (u.hom γ)
  hom_inserted {q : Q.Point} {c : Fin Q.graph.coupons} (hc : c ∉ range F.coupon)
    (γ' : Q.Track q (.inr c)) {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (a : G)
    (ha : F.Follows φ γ' γ a) :
    let E : v.base γ' false ≅ v.base γ' true :=
      tensorIso (𝟭 C) (by obtain ⟨_, _, _, h₀, h₁, -⟩ := F.inserted c hc; rw [h₀, h₁]; rfl)
        fun i => signedIso (𝟭 C) (iso _ γ a (F.follows_leg_of_notMem hc ha false i) ≪≫
            (iso _ γ a (F.follows_leg_of_notMem hc ha true _)).symm)
          (by obtain ⟨_, _, _, h₀, h₁, -⟩ := F.inserted c hc; simp [h₀, h₁])
    v.hom γ' = E.hom

/-- The refinement carries the identification `E` of a coloured surface with an end of `P` to the
identification `E'` with an end of `Q`, with the isomorphisms of the colours. -/
def ColouringIso.Carries {F : Refinement P Q} {u : Colouring S φ P} {v : Colouring S φ Q}
    (Φ : F.ColouringIso u v) {M : LabelledSurface S φ} {B B' : XManifold.{0} PUnit.{1} PUnit.unit 2}
    {i : B.M → P.space.W} {i' : B'.M → Q.space.W} {f : {m // i m ∉ P.graph.support} → X}
    {f' : {m // i' m ∉ Q.graph.support} → X} {o : Bool} (E : M.EndIso u B i f o)
    (E' : M.EndIso v B' i' f' o) : Prop :=
  (∀ m, F.toDiffeomorph (i (E.toDiffeomorph m)) = i' (E'.toDiffeomorph m)) ∧
  ∀ {a p r} (γ : P.TipTrack p r) (hγ : GraphHQFT.Carries _ (M.track a).2 γ) {p' r'}
    (γ' : Q.TipTrack p' r') (hγ' : GraphHQFT.Carries _ (M.track a).2 γ')
    (h₁ : F.Follows φ γ'.track γ.track 1), E'.colourIso γ' hγ' =
      Φ.iso γ'.track γ.track 1 h₁ ≪≫ S.action.unitIso.app _ ≪≫ E.colourIso γ hγ

end Refinement

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C}

/-- The coloured cobordism `Q` is a **refinement** of the coloured cobordism `P`: it is obtained
from `P` by an isomorphism, stabilisations and conjugations, which keep the identifications with the
coloured surfaces `M` and `N`. -/
def GraphCobordism.IsRefinement {M N : LabelledSurface S φ} (P Q : GraphCobordism M N) : Prop :=
  ∃ (F : Refinement P.toXGraph Q.toXGraph) (Φ : F.ColouringIso P.colouring Q.colouring),
    Φ.Carries P.source Q.source ∧ Φ.Carries P.target Q.target

end FurtherTheorems.GraphHQFT
