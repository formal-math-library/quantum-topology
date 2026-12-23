/-
Ribbon diagrams without coupons all of whose ribbons have one colour.
-/
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.OfClass
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Words

/-!
# Diagrams of one colour

A ribbon diagram without coupons is a framed tangle whose components have colours. The diagrams
all of whose ribbons, the closed ones included, have one colour `X` are determined by the class of
their tangle.

## Main definitions

* `IsColoured X D`: all ribbons of the diagram `D` have the colour `X`.
* `IsDrawnBy X f D`: `D` has no coupons, the colour `X`, and a tangle of the class `f`.

## Main results

* `IsDrawnBy.exists_isomorphic`: two diagrams of one class and one colour between the same
  boundaries are isomorphic.
* `IsDrawnBy.comp`, `IsDrawnBy.tensor`: stacks draw composites and juxtapositions draw
  juxtapositions.
* `exists_isMonotone`: boundaries with one word of colours are joined by rising ribbons.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB TangleB TangleB.RibbonCat
open Autonomous Set

noncomputable section

namespace FurtherNotions.KirbyValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-! ### Diagrams of one colour -/

/-- All ribbons of the diagram have the colour `X`. -/
def IsColoured (X : V) {A B : Boundary V} (D : Diagram A B) : Prop :=
  ∀ z ∈ D.figure.1, z.2.2.2 = X

/-- An isotopy does not change whether all ribbons have a given colour. -/
theorem isColoured_iff_of_isotopicB {X : V} {A B : Boundary V} {D D' : Diagram A B}
    (h : D.IsotopicB D') : IsColoured X D ↔ IsColoured X D' := by
  have key (E : Diagram A B) : IsColoured X E ↔ ∀ Y ∈ E.figure.colours, Y = X :=
    ⟨fun h Y ⟨z, hz, e⟩ => e ▸ h z hz, fun h z hz => h _ ⟨z, hz, rfl⟩⟩
  rw [key, key, h.colours_eq]

/-- Isomorphic diagrams have the same colour. -/
theorem isColoured_iff_of_isomorphic {X : V} {A B : Boundary V} {D D' : Diagram A B}
    (h : D.Isomorphic D') : IsColoured X D ↔ IsColoured X D' := by
  induction h with
  | rel _ _ h => exact isColoured_iff_of_isotopicB h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A diagram without coupons and closed ribbons has the colours of its boundaries. -/
theorem isColoured_of_annular_eq_false {X : V} {v w : List Bool} {A B : Boundary V}
    {D : Diagram A B}
    (h0 : D.graph.coupons = 0) (hD : ∀ r, D.graph.annular r = false)
    (ha : A.colWord = v.map (Prod.mk X)) (hb : B.colWord = w.map (Prod.mk X)) :
    IsColoured X D := by
  rintro z ⟨r, s, hs, a, -, b, -, e, rfl⟩
  obtain ⟨top, p, hp, hcol, -⟩ :=
    D.free_end (r, false) (D.isFree_of_coupons_eq_zero h0 (hD r) false)
  have key : ∀ {P : Boundary V} {u : List Bool}, P.colWord = u.map (Prod.mk X) → p ∈ P.pts →
      p.2.2.1 = X := fun {P u} h hp => by
    have hm : (p.2.2.1, p.2.2.2) ∈ P.colWord :=
      List.mem_map.2 ⟨p, P.mem_pointList.2 hp, rfl⟩
    rw [h] at hm
    obtain ⟨s, -, e⟩ := List.mem_map.1 hm
    exact (Prod.mk.inj e).1.symm
  show D.colouring.ribbon r = X
  rw [hcol]
  cases top
  · exact key ha hp
  · exact key hb hp

/-- The diagram `D` has no coupons, all its ribbons have the colour `X`, and its tangles are
members of the class `f`. -/
def IsDrawnBy (X : V) {A B : Boundary V} {v w : List Bool} (f : FramedHom v w)
    (D : Diagram A B) : Prop :=
  D.graph.coupons = 0 ∧ IsColoured X D ∧
    ∃ (n c : ℕ) (S : FramedTangleB n c), D.IsTangle S ∧ f.IsClassOf S

/-- Two diagrams of one class and one colour are isomorphic up to figures. -/
theorem IsDrawnBy.exists_isomorphic {X : V} {A B : Boundary V} {v w : List Bool}
    {f : FramedHom v w} {D D' : Diagram A B} (hD : IsDrawnBy X f D) (hD' : IsDrawnBy X f D')
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ E : Diagram A B, D.Isomorphic E ∧ E.figure = D'.figure := by
  obtain ⟨h0, hX, n, c, S, hS, hf⟩ := hD
  obtain ⟨h0', hX', n', c', S', hS', hf'⟩ := hD'
  obtain ⟨h₁, h₂⟩ := hf.components hf'
  subst h₁ h₂
  obtain ⟨E, hE, hfig⟩ := D.exists_isomorphic_of_freeEndIsotopic D' h0 h0' hA hB (fun _ => rfl)
    hS hS' (hf.freeEndIsotopic hf')
  have hXE := (isColoured_iff_of_isomorphic hE).1 hX
  have h0E := (Diagram.coupons_eq_zero_iff_of_isomorphic hE).1 h0
  refine ⟨E, hE, Prod.ext ?_ ?_⟩
  · have key : ∀ {F G : Diagram A B}, IsColoured X F → IsColoured X G →
        (fun z => (z.1, z.2.1, z.2.2.1)) '' F.figure.1 =
          (fun z => (z.1, z.2.1, z.2.2.1)) '' G.figure.1 → F.figure.1 ⊆ G.figure.1 := by
      intro F G hF hG h z hz
      obtain ⟨z', hz', e⟩ := h ▸ mem_image_of_mem _ hz
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      obtain rfl : z' = z :=
        Prod.ext e1 (Prod.ext e2 (Prod.ext e3 ((hG z' hz').trans (hF z hz).symm)))
      exact hz'
    exact (key hXE hX' hfig).antisymm (key hX' hXE hfig.symm)
  · rw [(Diagram.coupons_eq_zero_iff_figure E).1 h0E,
      (Diagram.coupons_eq_zero_iff_figure D').1 h0']

/-- A class with a member among the tangles of a diagram has the directions of its boundaries. -/
theorem IsDrawnBy.signs {X : V} {A B : Boundary V} {v w : List Bool} {f : FramedHom v w}
    {D : Diagram A B} (hD : IsDrawnBy X f D) (hA : A.IsCentred) (hB : B.IsCentred) :
    v = A.signs ∧ w = B.signs := by
  obtain ⟨h0, -, n, c, S, hS, hends, -⟩ := hD
  have h := hS.hasEnds h0 hA hB
  exact ⟨hends.1.symm.trans h.1, hends.2.symm.trans h.2⟩

/-- The points at the ends of a diagram of the colour `X` have the colour `X`. -/
theorem IsColoured.eq_of_mem {X : V} {A B : Boundary V} {D : Diagram A B} (hD : IsColoured X D)
    (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (ha : a ∈ (if top then B else A).pts) :
    a.2.2.1 = X := by
  obtain ⟨b, hb, h⟩ := D.boundary_covered top a ha
  obtain ⟨top', a', ha', hc, -, hv, -⟩ := D.free_end b hb
  have h' : (a.1.1, a.1.2, level top) = (a'.1.1, a'.1.2, level top') := h.symm.trans hv
  obtain rfl : top = top' := level_injective (congrArg (fun p => p.2.2) h')
  obtain rfl : a = a' := by
    refine Boundary.position_injective _ a ha a' ha' (Prod.ext ?_ ?_)
    · exact congrArg (fun p => p.1) h'
    · exact congrArg (fun p => p.2.1) h'
  rw [← hc]
  exact hD _ ⟨b.1, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩

/-- A drawing of a class has the words of the class, in its colour, at its ends. -/
theorem IsDrawnBy.colWord_eq {X : V} {A B : Boundary V} {v w : List Bool} {f : FramedHom v w}
    {D : Diagram A B} (hD : IsDrawnBy X f D) (hA : A.IsCentred) (hB : B.IsCentred) :
    A.colWord = v.map (Prod.mk X) ∧ B.colWord = w.map (Prod.mk X) := by
  obtain ⟨rfl, rfl⟩ := hD.signs hA hB
  have key : ∀ {P : Boundary V}, P.IsCentred → (∀ a ∈ P.pts, a.2.2.1 = X) →
      P.colWord = P.signs.map (Prod.mk X) := fun {P} hP h => by
    rw [hP.signs_eq, Boundary.colWord, List.map_map, List.map_map]
    exact List.map_congr_left fun a ha => Prod.ext (h a (P.mem_pointList.1 ha)) rfl
  exact ⟨key hA fun a ha => hD.2.1.eq_of_mem false ha, key hB fun a ha => hD.2.1.eq_of_mem true ha⟩

/-- A stack of two drawings draws the composite. -/
theorem IsDrawnBy.comp {X : V} {A B E : Boundary V} {u v w : List Bool} {f : FramedHom u v}
    {g : FramedHom v w} {D : Diagram A B} {D' : Diagram B E} (hf : IsDrawnBy X f D)
    (hg : IsDrawnBy X g D') (hA : A.IsCentred) (hB : B.IsCentred) (hE : E.IsCentred) :
    ∃ H : Diagram A E, D.IsStack D' H ∧ IsDrawnBy X (FramedHom.comp f g) H := by
  obtain ⟨rfl, rfl⟩ := hf.signs hA hB
  obtain ⟨-, rfl⟩ := hg.signs hB hE
  obtain ⟨h0, hX, n, c, S, hS, hfS⟩ := hf
  obtain ⟨h0', hX', n', c', S', hS', hgS⟩ := hg
  obtain rfl := hfS.eq (hS.isClassOf h0 hA hB)
  obtain rfl := hgS.eq (hS'.isClassOf h0' hB hE)
  obtain ⟨H, hH⟩ := D.exists_isStack D'
  have hH0 := hH.coupons_eq_zero h0 h0'
  refine ⟨H, hH, hH0, ?_, _, _, H.tangle hH0 hA hE, H.isTangle_tangle hH0 hA hE, ?_⟩
  · rw [IsColoured, hH.1]
    rintro z (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact hX z hz
    · exact hX' z hz
  · rw [← (FramedHom.isComp_iff _ _ _).1 (hH.isComp_tangleClass h0 h0' hH0 hA hB hE)]
    exact (H.isTangle_tangle hH0 hA hE).isClassOf hH0 hA hE

/-- A juxtaposition of two drawings draws the juxtaposition. -/
theorem IsDrawnBy.tensor {X : V} {A B A' B' : Boundary V} {u v w z : List Bool}
    {f : FramedHom u v} {g : FramedHom w z} {D : Diagram A B} {D' : Diagram A' B'}
    (hf : IsDrawnBy X f D) (hg : IsDrawnBy X g D') (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    ∃ H : Diagram (A.tensor A') (B.tensor B'), D.IsTensor D' H ∧
      IsDrawnBy X (FramedHom.tensor f g) H := by
  obtain ⟨rfl, rfl⟩ := hf.signs hA hB
  obtain ⟨rfl, rfl⟩ := hg.signs hA' hB'
  obtain ⟨h0, hX, n, c, S, hS, hfS⟩ := hf
  obtain ⟨h0', hX', n', c', S', hS', hgS⟩ := hg
  obtain rfl := hfS.eq (hS.isClassOf h0 hA hB)
  obtain rfl := hgS.eq (hS'.isClassOf h0' hA' hB')
  obtain ⟨H, hH⟩ := D.exists_isTensor D'
  have hH0 := hH.coupons_eq_zero h0 h0'
  have key : ∀ {x y : List Bool} (h : FramedHom x y), x = A.signs ++ A'.signs →
      y = B.signs ++ B'.signs →
      (D.tangleClass h0 hA hB).IsTensor (D'.tangleClass h0' hA' hB') h →
      ∀ {a b : ℕ} {U : FramedTangleB a b}, h.IsClassOf U →
      (FramedHom.tensor (D.tangleClass h0 hA hB) (D'.tangleClass h0' hA' hB')).IsClassOf U := by
    rintro x y h rfl rfl hT a b U hU
    rwa [← (FramedHom.isTensor_iff _ _ _).1 hT]
  have happ : ∀ {P Q : Boundary V}, P.IsCentred → Q.IsCentred →
      (P.tensor Q).signs = P.signs ++ Q.signs := fun hP hQ => by
    rw [(hP.tensor hQ).signs_eq, hP.signs_eq, hQ.signs_eq, Boundary.colWord_tensor,
      List.map_append]
  refine ⟨H, hH, hH0, ?_, _, _, H.tangle hH0 (hA.tensor hA') (hB.tensor hB'),
    H.isTangle_tangle hH0 _ _, key _ (happ hA hA') (happ hB hB')
      (hH.isTensor_tangleClass h0 h0' hH0 hA hB hA' hB')
      ((H.isTangle_tangle hH0 _ _).isClassOf hH0 _ _)⟩
  rw [IsColoured, hH.figure_fst]
  rintro z (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact hX z hz
  · exact hX' z hz

/-! ### Boundaries of one colour -/

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- There is a boundary with any given word of one colour. -/
theorem exists_boundary (X : V) (v : List Bool) :
    ∃ A : Boundary V, A.IsCentred ∧ A.colWord = v.map (Prod.mk X) :=
  ⟨boundary (listRow (v.map (Prod.mk X))), isCentred_boundary _,
    (colWord_boundary _).trans (ends_listRow _)⟩

/-- Centred boundaries with one word of colours are joined by ribbons that rise in the plane of the
centres. -/
theorem exists_isMonotone {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (h : A.colWord = B.colWord) {X : V} (hX : ∀ q ∈ A.colWord, q.1 = X) :
    ∃ D : Diagram A B, D.graph.coupons = 0 ∧ D.IsMonotone ∧ IsColoured X D := by
  have hn : A.pointList.length = B.pointList.length := by
    simpa [Boundary.colWord] using congrArg List.length h
  set a : Fin A.pointList.length → ℝ := fun i => (A.pointList.get i).1.2
  set b : Fin A.pointList.length → ℝ := fun i => (B.pointList.get (i.cast hn)).1.2
  set col : Fin A.pointList.length → V := fun i => (A.pointList.get i).2.2.1
  set dir : Fin A.pointList.length → Bool := fun i => (A.pointList.get i).2.2.2
  have hab : ∀ i j, a i < a j → b i < b j := fun i j hij => by
    rcases lt_trichotomy i j with h | h | h
    · exact hB.get_pointList_lt h
    · exact absurd hij (by rw [h]; exact lt_irrefl _)
    · exact absurd (hA.get_pointList_lt h) hij.not_gt
  have hmem : ∀ {P : Boundary V} (i : Fin P.pointList.length),
      (P.pointList.get i).1.2 ∈ Ioo (0 : ℝ) 1 := fun {P} i =>
    (P.mem_openSquare _ (P.get_pointList_mem i)).2
  have hcol : ∀ i : Fin A.pointList.length, (B.pointList.get (i.cast hn)).2.2 = (col i, dir i) := by
    intro i
    have e := List.getElem_of_eq h (i := i) (by simp [Boundary.colWord])
    simp only [Boundary.colWord, List.getElem_map] at e
    exact e.symm
  have hpts : ∀ {P : Boundary V}, P.IsCentred → ∀ i : Fin P.pointList.length,
      P.pointList.get i =
        ((1 / 2, (P.pointList.get i).1.2), (1, 0), (P.pointList.get i).2.2) := fun {P} hP i => by
    obtain ⟨e₁, e₂⟩ := hP _ (P.get_pointList_mem i)
    exact Prod.ext (Prod.ext e₁ rfl) (Prod.ext e₂ rfl)
  have hget : ∀ {P : Boundary V} {z}, z ∈ P.pts ↔ ∃ i, P.pointList.get i = z := fun {P z} => by
    rw [← P.mem_pointList, List.mem_iff_get]
  have hinj : Function.Injective a := fun i j h => hA.get_pointList_injective h
  obtain ⟨L, hL0, hL1, hLx⟩ : ∃ L : Lanes A.pointList.length, (∀ i, L.pos i 0 = (1 / 2, a i)) ∧
      (∀ i, L.pos i 1 = (1 / 2, b i)) ∧ ∀ i t, (L.pos i t).1 = 1 / 2 :=
    ⟨Lanes.slide a b (fun i => hmem i) (fun i => hmem _) hinj hab, Lanes.slide_pos_zero _ _ _ _,
      Lanes.slide_pos_one _ _ _ _, fun _ _ => rfl⟩
  have h0 : (L.tracks col dir).boundary 0 = A := Boundary.eq_of_pts_eq (by
    ext z
    rw [hget (P := A)]
    refine exists_congr fun i => ?_
    rw [hpts hA i]
    show ((L.pos i 0, (1, 0), col i, dir i) = z) ↔ _
    rw [hL0])
  have h1 : (L.tracks col dir).boundary 1 = B := Boundary.eq_of_pts_eq (by
    ext z
    rw [hget (P := B)]
    refine (finCongr hn).exists_congr fun i => ?_
    rw [finCongr_apply, hpts hB, hcol]
    show ((L.pos i 1, (1, 0), col i, dir i) = z) ↔ _
    rw [hL1])
  have key : ∀ {A' B' : Boundary V}, A' = A → B' = B →
      (∃ D : Diagram A' B', D.graph.coupons = 0 ∧ D.IsMonotone ∧ IsColoured X D) →
        ∃ D : Diagram A B, D.graph.coupons = 0 ∧ D.IsMonotone ∧ IsColoured X D := by
    rintro _ _ rfl rfl h
    exact h
  refine key h0 h1 ⟨(L.tracks col dir).diagram, ?_, ?_, ?_⟩
  · rw [Diagram.coupons_eq_zero_iff_figure, MovingPoints.figure_diagram]
    rfl
  · refine fun r s hs => Diagram.upright_of_figure _ ?_ r hs
    rw [MovingPoints.figure_diagram]
    rintro z ⟨i, s, -, x, hx, y, hy, w, rfl⟩
    have hd : (deriv (L.pos i) s).1 = 0 := by
      have h : HasDerivAt (L.pos i) (deriv (L.pos i) s) s :=
        ((L.contDiff_pos i).differentiable (by simp) s).hasDerivAt
      exact HasDerivAt.unique h.fst ((hasDerivAt_const s (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (hLx i)))
    refine ⟨hLx i s, ?_, ?_⟩
    · cases hi : dir i <;> simp [MovingPoints.velocity, Lanes.tracks, outward, hi, hx.ne']
    · simpa [MovingPoints.velocity, MovingPoints.normal, Lanes.tracks, hd] using hy
  · rw [IsColoured, MovingPoints.figure_diagram]
    rintro z ⟨i, s, -, x, hx, y, hy, w, rfl⟩
    exact hX _ (List.mem_map_of_mem (A.pointList.get_mem i))

end FurtherNotions.KirbyValue

end
