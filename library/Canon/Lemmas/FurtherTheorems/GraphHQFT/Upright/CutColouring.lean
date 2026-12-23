/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Colouring

/-!
# Colourings of graphs with cut arcs and of upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.uprightMap`: the map off the graph, for the upright graph.
* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.toUpright`: a colouring of a graph with cut arcs as a
  colouring of the upright graph.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.exists_toUpright_eq`: all colourings of the upright
  graph come from the graph with cut arcs.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

open FieldTheoryResults.SurgeryHQFT (LiesAlong meridianLoop portPlace)

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

theorem support_toUpright : Γ.toUpright.support = Γ.support := by
  refine congrArg₂ (· ∪ ·) rfl (subset_antisymm ?_ ?_)
  · exact iUnion_subset fun r => subset_iUnion₂_of_subset r.1.1 r.1.2 subset_rfl
  · refine iUnion₂_subset fun a e => ?_
    rw [← Γ.thick_strand]
    exact subset_iUnion_of_subset (Γ.strand a e) subset_rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- The map off the graph, for the upright graph. -/
def uprightMap (g : C(↥Γ.supportᶜ, X)) : C(↥Γ.toUpright.supportᶜ, X) :=
  g.comp ⟨_, (Homeomorph.setCongr (congrArg _ Γ.support_toUpright)).continuous⟩

variable {Γ} {g : C(↥Γ.supportᶜ, X)}

theorem exists_uprightMap_eq {w : W.W} (w' : ↥Γ.toUpright.supportᶜ) (e : (w' : W.W) = w) :
    ∃ h : w ∈ Γ.supportᶜ, Γ.uprightMap g w' = g ⟨w, h⟩ := by
  subst e
  exact ⟨fun h' => w'.2 (Γ.support_toUpright.superset h'), rfl⟩

/-- The class of a path along the image of a simply connected space. -/
theorem mk_eq_of_liesAlong {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K]
    {κ : C(K, ↥Γ.toUpright.supportᶜ)} {s t : K} (c : Path s t) {γ : ℝ → W.W} {y z : X}
    {p : Path y z} (hp : LiesAlong g γ p) (hγ : ∀ u : I, (κ (c u) : W.W) = γ u)
    (hy : Γ.uprightMap g (κ s) = y) (hz : Γ.uprightMap g (κ t) = z) :
    Path.Homotopic.Quotient.mk p = along ((Γ.uprightMap g).comp κ) hy hz :=
  mk_eq_along (κ := (Γ.uprightMap g).comp κ) hy hz p c fun u => by
    obtain ⟨_, e⟩ := hp u
    obtain ⟨_, e'⟩ := exists_uprightMap_eq (g := g) _ (hγ u)
    exact e.trans e'.symm

theorem couponFront_straight (top : Bool) (a : Γ.Arc) (u : I) {t : ℝ}
    (ht : 1 / 2 + u * (level top - 1 / 2) = t) : (Γ.toUpright.couponFront a.1
      (((straight unitHalf (Γ.toUpright.port a)).prod (straight unitHalf (unitLevel top))) u) :
        W.W) = Γ.coupon a.1 ((1 - u) / 2 + u * portPlace (Γ.size a.1) a.2 (1 / 2), t, 1) := by
  refine congrArg (Γ.coupon a.1) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · refine (coe_straight _ _ u).trans ?_
    change 1 / 2 + _ * (portPlace (Γ.size a.1) a.2 (1 / 2) - 1 / 2) = _
    ring
  · exact (coe_straight _ _ u).trans ht

theorem front_straight (r : Γ.Strand) (s t u : I) {v : ℝ} (hv : s + u * (t - s) = v) :
    (Γ.toUpright.front r (straight s t u) : W.W) = Γ.thick r (1 / 2, v, 1) :=
  congrArg (fun v : ℝ => Γ.thick r (1 / 2, v, 1)) ((coe_straight s t u).trans hv)

variable (φ : FundamentalGroup.Concat X x ≃* G)

/-- The degree of a strand along its track, by explicit paths. -/
theorem degree_mk {r : Γ.Strand} (T : Path x (g (Γ.strandBase r))) {y : X}
    {p : Path (g (Γ.strandBase r)) y} {l : Path y y}
    (hp : LiesAlong g (fun s => Γ.thick r (1 / 2, 1 - s / 2, 1)) p)
    (hl : LiesAlong g (fun s => Γ.thick r (meridianLoop s)) l) :
    UprightGraph.degree (Γ := Γ.toUpright) (g := Γ.uprightMap g) (r := r) φ (.mk T) =
      φ (FundamentalGroup.Concat.mk ((T.trans ((p.trans l).trans p.symm)).trans T.symm)) := by
  have hy : Γ.uprightMap g (Γ.toUpright.front r unitHalf) = y := by
    obtain ⟨_, e⟩ := hp 1
    obtain ⟨_, e'⟩ := exists_uprightMap_eq (g := g) (Γ.toUpright.front r unitHalf)
      (w := Γ.thick r (1 / 2, 1 - (1 : I) / 2, 1))
      (congrArg (fun t : ℝ => Γ.thick r (1 / 2, t, 1)) (by norm_num [unitHalf]))
    exact e'.trans (e.symm.trans p.target)
  subst hy
  have h₁ := mk_eq_of_liesAlong (straight 1 unitHalf) hp (fun u => front_straight r _ _ u (by
    rw [unitHalf, Icc.coe_one]; ring)) rfl rfl
  have h₂ := mk_eq_of_liesAlong (straight unitHalf 1) (p := p.symm)
    (γ := fun s => Γ.thick r (1 / 2, 1 - (1 - s) / 2, 1)) (fun u => hp (σ u))
    (fun u => front_straight r _ _ u (by rw [unitHalf, Icc.coe_one]; ring)) rfl rfl
  have h₃ : (Path.Homotopic.Quotient.mk (Γ.toUpright.meridian r)).map (Γ.uprightMap g) = .mk l := by
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
    obtain ⟨_, e⟩ := hl u
    obtain ⟨_, e'⟩ := exists_uprightMap_eq (g := g) (Γ.toUpright.meridian r u) rfl
    exact e'.trans e.symm
  have key : ∀ α μ β, α = Path.Homotopic.Quotient.mk p → μ = Path.Homotopic.Quotient.mk l →
      β = Path.Homotopic.Quotient.mk p.symm →
      between φ (.mk T) ((α.trans μ).trans β) (.mk T) =
        φ (FundamentalGroup.Concat.mk ((T.trans ((p.trans l).trans p.symm)).trans T.symm)) := by
    rintro _ _ _ rfl rfl rfl
    rfl
  exact key _ _ _ h₁.symm h₃ h₂.symm

/-- The element at an input, by an explicit path. -/
theorem elem_mk_false {c : Fin Γ.coupons} {i : Fin (Γ.size c)} (T : Path x (g (Γ.couponBase c)))
    (A : Path x (g (Γ.strandBase (Γ.strand ⟨c, i⟩ false))))
    {p : Path (g (Γ.couponBase c)) (g (Γ.strandBase (Γ.strand ⟨c, i⟩ false)))}
    (hp : LiesAlong g (fun s => Γ.coupon c
      ((1 - s) / 2 + s * portPlace (Γ.size c) i (1 / 2), (1 - s) / 2, 1)) p) :
    UprightGraph.elem (Γ := Γ.toUpright) (g := Γ.uprightMap g) (top := false) (a := ⟨c, i⟩) φ
      (.mk T) (.mk A) = φ (FundamentalGroup.Concat.mk ((T.trans p).trans A.symm)) := by
  have h₁ := mk_eq_of_liesAlong _ hp (fun u => couponFront_straight false ⟨c, i⟩ u (by
    norm_num [level]; ring)) rfl
    (congrArg _ (Γ.toUpright.couponFront_port false ⟨c, i⟩))
  have key : ∀ α, α = Path.Homotopic.Quotient.mk p → between φ (.mk T) α (.mk A) =
      φ (FundamentalGroup.Concat.mk ((T.trans p).trans A.symm)) := by
    rintro _ rfl
    rfl
  exact key _ ((Γ.toUpright.legClass_false _).trans h₁.symm)

/-- The element at an output, by explicit paths. -/
theorem elem_mk_true {c : Fin Γ.coupons} {i : Fin (Γ.size c)} (T : Path x (g (Γ.couponBase c)))
    (A : Path x (g (Γ.strandBase (Γ.strand (Γ.perm.symm ⟨c, i⟩) true)))) {y : X}
    {p : Path (g (Γ.couponBase c)) y}
    {q : Path y (g (Γ.strandBase (Γ.strand (Γ.perm.symm ⟨c, i⟩) true)))}
    (hp : LiesAlong g (fun s => Γ.coupon c
      ((1 - s) / 2 + s * portPlace (Γ.size c) i (1 / 2), (1 + s) / 2, 1)) p)
    (hq : LiesAlong g
      (fun s => Γ.thick (Γ.strand (Γ.perm.symm ⟨c, i⟩) true) (1 / 2, s, 1)) q) :
    UprightGraph.elem (Γ := Γ.toUpright) (g := Γ.uprightMap g) (top := true) (a := ⟨c, i⟩) φ
      (.mk T) (.mk A) = φ (FundamentalGroup.Concat.mk ((T.trans (p.trans q)).trans A.symm)) := by
  have hy : Γ.uprightMap g (Γ.toUpright.front (Γ.toUpright.leg true ⟨c, i⟩) (unitLevel false)) =
      y := by
    obtain ⟨_, e⟩ := hq 0
    obtain ⟨_, e'⟩ := exists_uprightMap_eq (g := g)
      (Γ.toUpright.front (Γ.toUpright.leg true ⟨c, i⟩) (unitLevel false)) rfl
    exact e'.trans (e.symm.trans q.source)
  subst hy
  have h₁ := mk_eq_of_liesAlong _ hp (fun u => couponFront_straight true ⟨c, i⟩ u (by
    norm_num [level]; ring)) rfl (congrArg _ (Γ.toUpright.couponFront_port true ⟨c, i⟩))
  have h₂ := mk_eq_of_liesAlong (straight (unitLevel false) 1) hq (fun u =>
    front_straight _ _ _ u (by
      change (0 : ℝ) + _ * (1 - 0) = _
      ring)) rfl rfl
  have key : ∀ α β, α = Path.Homotopic.Quotient.mk p → β = Path.Homotopic.Quotient.mk q →
      between φ (.mk T) (α.trans β) (.mk A) =
        φ (FundamentalGroup.Concat.mk ((T.trans (p.trans q)).trans A.symm)) := by
    rintro _ _ rfl rfl
    rfl
  exact key _ _ h₁.symm h₂.symm

theorem liesAlong_map {K : Type*} [TopologicalSpace K] {κ : C(K, ↥Γ.toUpright.supportᶜ)} {s t : K}
    (c : Path s t) {γ : ℝ → W.W} (hγ : ∀ u : I, (κ (c u) : W.W) = γ u) :
    LiesAlong g γ (c.map ((Γ.uprightMap g).comp κ).continuous) := fun u =>
  exists_uprightMap_eq (g := g) _ (hγ u)

theorem exists_liesAlong_coupon (top : Bool) (a : Γ.Arc) {t : ℝ → ℝ}
    (ht : ∀ s, 1 / 2 + s * (level top - 1 / 2) = t s) :
    ∃ p : Path (g (Γ.couponBase a.1))
      (Γ.uprightMap g (Γ.toUpright.front (Γ.legStrand top a) (unitLevel !top))),
      LiesAlong g (fun s => Γ.coupon a.1
        ((1 - s) / 2 + s * portPlace (Γ.size a.1) a.2 (1 / 2), t s, 1)) p :=
  ⟨Path.cast (((straight unitHalf (Γ.toUpright.port a)).prod
    (straight unitHalf (unitLevel top))).map
      ((Γ.uprightMap g).comp (Γ.toUpright.couponFront a.1)).continuous) rfl
        (congrArg (Γ.uprightMap g) (Γ.toUpright.couponFront_port top a)).symm,
    fun u => exists_uprightMap_eq (g := g) _ (couponFront_straight top a u (ht u))⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ}

/-- The object of a base of a coupon is that of the row of its strands. -/
def baseRowIso (ρ : ∀ r, Path.Homotopic.Quotient x (Γ.uprightMap g (Γ.toUpright.front r 1)))
    (U : Γ.Strand → C) {c : Fin Γ.coupons}
    (τ : Path.Homotopic.Quotient x
      (Γ.uprightMap g (Γ.toUpright.couponFront c (unitHalf, unitHalf))))
    (top : Bool) {a : Fin (Γ.size c) → G} (ha : ∀ i, UprightGraph.elem (Γ := Γ.toUpright)
      (g := Γ.uprightMap g) (top := top) (a := ⟨c, i⟩) φ τ (ρ _) = a i) :
    UprightGraph.base (Γ := Γ.toUpright) φ S ρ U τ top ≅
      rowObj S U (List.ofFn fun i => (a i, Γ.legStrand top ⟨c, i⟩)) :=
  rowIso S _ rfl fun i => eqToIso (congrArg (fun b => (S.action.F b).obj _) (ha i))

namespace Colouring

variable (u : Γ.Colouring S φ g)

theorem elem_false (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    UprightGraph.elem (Γ := Γ.toUpright) (g := Γ.uprightMap g) (top := false) (a := ⟨c, i⟩) φ
      (.mk (u.couponTrack c)) (.mk (u.strandTrack (Γ.strand ⟨c, i⟩ false))) = u.inElem c i := by
  obtain ⟨p, hp, h⟩ := u.inElem_eq c i
  exact (elem_mk_false φ _ _ hp).trans h

theorem elem_true (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    UprightGraph.elem (Γ := Γ.toUpright) (g := Γ.uprightMap g) (top := true) (a := ⟨c, i⟩) φ
      (.mk (u.couponTrack c)) (.mk (u.strandTrack (Γ.strand (Γ.perm.symm ⟨c, i⟩) true))) =
        u.outElem c i := by
  obtain ⟨_, p, q, hp, hq, h⟩ := u.outElem_eq c i
  exact (elem_mk_true φ _ _ hp hq).trans h

/-- A colouring of a graph with cut arcs as a colouring of the upright graph. -/
def toUpright : Γ.toUpright.Colouring φ (Γ.uprightMap g) S where
  track r := .mk (u.strandTrack r)
  couponTrack c := .mk (u.couponTrack c)
  colour := u.colour
  colour_mem r := by
    obtain ⟨_, p, l, hp, hl, h⟩ := u.degree_eq r
    have h' := (degree_mk φ (u.strandTrack r) hp hl).trans h
    exact h' ▸ u.colour_mem r
  hom c := (baseRowIso (fun r => .mk (u.strandTrack r)) u.colour (.mk (u.couponTrack c)) false
    (u.elem_false c)).hom ≫ u.hom c ≫ (baseRowIso (fun r => .mk (u.strandTrack r)) u.colour
      (.mk (u.couponTrack c)) true (u.elem_true c)).inv

section OfTracks

variable (A : ∀ r, Path x (g (Γ.strandBase r))) (T : ∀ c, Path x (g (Γ.couponBase c)))
  {U : Γ.Strand → C} (hU : ∀ r, S.grading.component (UprightGraph.degree (Γ := Γ.toUpright)
    (g := Γ.uprightMap g) (r := r) φ (.mk (A r))) (U r))
  (h : ∀ c : Fin Γ.coupons,
    UprightGraph.base (Γ := Γ.toUpright) (g := Γ.uprightMap g) (c := c) φ S
        (fun r => .mk (A r)) U (.mk (T c)) false ⟶
      UprightGraph.base (Γ := Γ.toUpright) (g := Γ.uprightMap g) (c := c) φ S
        (fun r => .mk (A r)) U (.mk (T c)) true)

/-- The colouring with given paths as tracks. -/
def ofTracks : Γ.Colouring S φ g where
  strandTrack := A
  couponTrack := T
  degree r := UprightGraph.degree (Γ := Γ.toUpright) (g := Γ.uprightMap g) (r := r) φ (.mk (A r))
  degree_eq r := by
    have hp := liesAlong_map (g := g) (straight 1 unitHalf)
      (γ := fun s => Γ.thick r (1 / 2, 1 - s / 2, 1)) fun u => front_straight r _ _ u (by
        rw [unitHalf, Icc.coe_one]; ring)
    have hl : LiesAlong g (fun s => Γ.thick r (meridianLoop s))
        ((Γ.toUpright.meridian r).map (Γ.uprightMap g).continuous) := fun u =>
      exists_uprightMap_eq (g := g) _ rfl
    exact ⟨_, _, _, hp, hl, (degree_mk φ (A r) hp hl).symm⟩
  colour := U
  colour_mem := hU
  inElem c i := UprightGraph.elem (Γ := Γ.toUpright) (g := Γ.uprightMap g) (top := false)
    (a := ⟨c, i⟩) φ (.mk (T c)) (.mk (A (Γ.strand ⟨c, i⟩ false)))
  inElem_eq c i := by
    obtain ⟨p, hp⟩ := exists_liesAlong_coupon (g := g) false ⟨c, i⟩ (t := fun s => (1 - s) / 2)
      fun s => by norm_num [level]; ring
    exact ⟨p, hp, (elem_mk_false φ (T c) _ hp).symm⟩
  outElem c i := UprightGraph.elem (Γ := Γ.toUpright) (g := Γ.uprightMap g) (top := true)
    (a := ⟨c, i⟩) φ (.mk (T c)) (.mk (A (Γ.strand (Γ.perm.symm ⟨c, i⟩) true)))
  outElem_eq c i := by
    obtain ⟨p, hp⟩ := exists_liesAlong_coupon (g := g) true ⟨c, i⟩ (t := fun s => (1 + s) / 2)
      fun s => by norm_num [level]; ring
    have hq := liesAlong_map (g := g) (straight (unitLevel false) 1) (γ := fun s =>
      Γ.thick (Γ.strand (Γ.perm.symm ⟨c, i⟩) true) (1 / 2, s, 1)) fun u =>
        front_straight _ _ _ u (by
          change (0 : ℝ) + _ * (1 - 0) = _
          ring)
    exact ⟨_, p, _, hp, hq, (elem_mk_true φ (T c) _ hp hq).symm⟩
  hom c := (baseRowIso (fun r => .mk (A r)) U (.mk (T c)) false fun _ => rfl).inv ≫ h c ≫
    (baseRowIso (fun r => .mk (A r)) U (.mk (T c)) true fun _ => rfl).hom

theorem hom_toUpright_ofTracks (c : Fin Γ.coupons) : (ofTracks A T hU h).toUpright.hom c = h c := by
  have key : ∀ {X Y X' Y' : C} (e : X ≅ X') (f : X ⟶ Y) (e' : Y ≅ Y'),
      e.hom ≫ (e.inv ≫ f ≫ e'.hom) ≫ e'.inv = f := by simp
  exact key _ _ _

theorem toUpright_ofTracks : (ofTracks A T hU h).toUpright =
    ⟨fun r => .mk (A r), fun c => .mk (T c), U, hU, h⟩ :=
  congrArg (UprightGraph.Colouring.mk (Γ := Γ.toUpright) (g := Γ.uprightMap g)
    (fun r => .mk (A r)) (fun c => .mk (T c)) U hU) (funext (hom_toUpright_ofTracks A T hU h))

end OfTracks

/-- Every colouring of the upright graph is one of the graph with cut arcs. -/
theorem exists_toUpright_eq (w : Γ.toUpright.Colouring φ (Γ.uprightMap g) S) :
    ∃ u : Γ.Colouring S φ g, u.toUpright = w := by
  obtain ⟨ρ, τ, U, hU, h⟩ := w
  choose A hA using fun r => Path.Homotopic.Quotient.mk_surjective (ρ r)
  choose T hT using fun c => Path.Homotopic.Quotient.mk_surjective (τ c)
  obtain rfl : (fun r => .mk (A r)) = ρ := funext hA
  obtain rfl : (fun c => .mk (T c)) = τ := funext hT
  exact ⟨ofTracks A T hU h, toUpright_ofTracks A T hU h⟩

end Colouring

end FurtherTheorems.GraphHQFT.CutGraph

end
