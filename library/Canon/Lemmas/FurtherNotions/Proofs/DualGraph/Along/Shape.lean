/-
A ribbon graph along the dual of a triangulation has the shape of a dual graph.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Across
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Disc
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Legs
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Moved

/-!
# The shape of a graph along the dual of a triangulation

A ribbon graph that is drawn along the lines and points dual to a triangulation satisfies the
inequalities by which the place of a dual graph is described, for the triangulation in whose
coordinates it is drawn.  The direction of the lines is the point to see: a line starts at the
coupon of a tetrahedron, where its coordinate opposite to the face is largest, and a ribbon does not
meet itself, so this coordinate falls along the whole line.  Some of the lines may have no ribbon.

## Main definitions

* `FurtherNotions.DualGraph.IsDrawn`: the picture in the coordinates of the triangulation itself.

## Main results

* `FurtherNotions.DualGraph.exists_isDrawn`: a graph along the dual is drawn in the coordinates of a
  moved triangulation.
* `FurtherNotions.DualGraph.IsDrawn.isDualPoint`: its points satisfy the conditions of a dual graph.
* `FurtherNotions.DualGraph.IsDrawn.isDualShape`: it has the shape of a dual graph.
* `FurtherNotions.DualGraph.exists_isDualShape`: a graph along the dual has the shape of a graph dual to
  a moved triangulation.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold FurtherTheory.Orbifold
open FieldTheoryResults.Orbifold.Dual (bary bary_faceCentre faceCentre hasFDerivAt_bary
  sum_coordinates_eq_one)

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

/-- An injective continuous function on a segment from an end of `[0, 1]`, with its largest value
there, falls away from it. -/
theorem falls_away {f : ℝ → ℝ} {e : Bool} {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (uIcc (level e) w)) (hi : InjOn f (uIcc (level e) w))
    (hmax : f w ≤ f (level e)) :
    (∀ v ∈ uIcc (level e) w, f w ≤ f v) ∧ ∀ u ∈ uIcc (level e) w, ∀ δ,
      HasDerivWithinAt f δ (uIcc (level e) w) u → UniqueDiffWithinAt ℝ (uIcc (level e) w) u →
        0 ≤ outward e * δ := by
  cases e
  · rw [show uIcc (level false) w = Icc 0 w from uIcc_of_le hw.1] at *
    have h := ContinuousOn.strictAntiOn_of_injOn_Icc hw.1 hmax hc hi
    refine ⟨fun v hv => h.antitoneOn hv (right_mem_Icc.2 hw.1) hv.2, fun u _ δ hδ hu => ?_⟩
    have h1 := h.antitoneOn.derivWithin_nonpos (x := u)
    rw [hδ.derivWithin hu] at h1
    simpa [outward] using h1
  · rw [show uIcc (level true) w = Icc w 1 from uIcc_of_ge hw.2] at *
    have h := ContinuousOn.strictMonoOn_of_injOn_Icc hw.2 hmax hc hi
    refine ⟨fun v hv => h.monotoneOn (left_mem_Icc.2 hw.2) hv hv.1, fun u _ δ hδ hu => ?_⟩
    have h1 := h.monotoneOn.derivWithin_nonneg (x := u)
    rw [hδ.derivWithin hu] at h1
    simpa [outward] using h1

section Cells

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- The numbers of the omitted vertices tell faces apart. -/
theorem face_injective (s : t.toTriangulation.Simplex 3) : Function.Injective s.face := by
  intro i j h
  by_contra hij
  have h1 : s.vertex i ∈ (s.face j).1 := Finset.mem_erase.2
    ⟨fun e => hij (s.vertex.injective e), Finset.orderEmbOfFin_mem _ _ _⟩
  rw [← h] at h1
  exact (Finset.notMem_erase _ _) h1

/-- A vertex of a tetrahedron is given by its number. -/
theorem exists_vertex_eq (s : t.toTriangulation.Simplex 3) {a : Fin t.toTriangulation.numVertices}
    (ha : a ∈ s.1) : ∃ j, s.vertex j = a := by
  simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using ha

/-- A point of two tetrahedra with a common face, at different vertices, is on the face. -/
theorem coord_eq_zero_of_ne {s s₀ : t.toTriangulation.Simplex 3} {i i₀ : Fin 4} (hne : s ≠ s₀)
    (hi : s.face i = s₀.face i₀) {x : W.carrier} (hx : x ∈ t.toTriangulation.simplex s₀.1) :
    tetraCoord t s x i = 0 := by
  refine (mem_simplex_iff.1 hx).2 _ fun hv => hne (Subtype.ext ?_)
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [s.2.2, s₀.2.2])
  obtain ⟨j, rfl⟩ := exists_vertex_eq s ha
  rcases eq_or_ne j i with rfl | hj
  · exact hv
  · have h1 : s.vertex j ∈ (s.face i).1 := Finset.mem_erase.2
      ⟨fun e => hj (s.vertex.injective e), Finset.orderEmbOfFin_mem _ _ _⟩
    rw [hi] at h1
    exact Finset.mem_of_mem_erase h1

/-- A point of a tetrahedron is given by its coordinates there. -/
theorem eq_of_coord_eq {s : t.toTriangulation.Simplex 3} {x y : W.carrier}
    (hx : x ∈ t.toTriangulation.simplex s.1) (hy : y ∈ t.toTriangulation.simplex s.1)
    (e : tetraCoord t s x = tetraCoord t s y) : x = y := by
  refine t.toTriangulation.toHomeomorph.symm.injective (Subtype.ext (funext fun a => ?_))
  by_cases ha : a ∈ s.1
  · obtain ⟨l, rfl⟩ := exists_vertex_eq s ha
    exact congrFun e l
  · exact ((mem_simplex_iff.1 hx).2 a ha).trans ((mem_simplex_iff.1 hy).2 a ha).symm

/-- How far a point is on the side of the tetrahedron `s` of its face without the vertex `i`: its
coordinate at this vertex, less its coordinates outside `s`. -/
def side (t : BordismTriangulation W τ τ') (s : t.toTriangulation.Simplex 3) (i : Fin 4)
    (x : W.carrier) : ℝ :=
  tetraCoord t s x i - ∑ a ∈ s.1ᶜ, coordinates t.toTriangulation x a

/-- The side changes continuously. -/
theorem continuous_side (s : t.toTriangulation.Simplex 3) (i : Fin 4) :
    Continuous (side t s i) := by
  have h (a) : Continuous fun x => coordinates t.toTriangulation x a :=
    (continuous_apply a).comp continuous_coordinates
  exact (h _).sub (continuous_finsetSum _ fun a _ => h a)

/-- In the tetrahedron it is the coordinate. -/
theorem side_of_mem {s : t.toTriangulation.Simplex 3} (i : Fin 4) {x : W.carrier}
    (hx : x ∈ t.toTriangulation.simplex s.1) : side t s i x = tetraCoord t s x i := by
  rw [side, Finset.sum_eq_zero fun a ha => (mem_simplex_iff.1 hx).2 a (Finset.mem_compl.1 ha),
    sub_zero]

/-- In the tetrahedron beyond the face it is less the coordinate there. -/
theorem side_of_ne {s p : t.toTriangulation.Simplex 3} {i j : Fin 4} (hne : s ≠ p)
    (hi : s.face i = p.face j) {x : W.carrier} (hx : x ∈ t.toTriangulation.simplex p.1) :
    side t s i x = -tetraCoord t p x j := by
  have h0 := coord_eq_zero_of_ne hne hi hx
  have hp : p.vertex j ∉ s.1 := fun hv => hne (Subtype.ext (Eq.symm
    (Finset.eq_of_subset_of_card_le (fun a ha => by
      obtain ⟨l, rfl⟩ := exists_vertex_eq p ha
      rcases eq_or_ne l j with rfl | hl
      · exact hv
      · have h1 : p.vertex l ∈ (p.face j).1 := Finset.mem_erase.2
          ⟨fun e => hl (p.vertex.injective e), Finset.orderEmbOfFin_mem _ _ _⟩
        rw [← hi] at h1
        exact Finset.mem_of_mem_erase h1) (by rw [s.2.2, p.2.2]))))
  rw [side, h0, zero_sub, Finset.sum_eq_single (p.vertex j) (fun a ha hne' => ?_)
    (fun h => absurd (Finset.mem_compl.2 hp) h)]
  · rfl
  · by_contra hpos
    have hap : a ∈ p.1 := by_contra fun h => hpos ((mem_simplex_iff.1 hx).2 a h)
    have h1 : a ∈ (p.face j).1 := Finset.mem_erase.2 ⟨hne', hap⟩
    rw [← hi] at h1
    exact Finset.mem_compl.1 ha (Finset.mem_of_mem_erase h1)

/-- A tetrahedron is given by a point inside it. -/
theorem eq_of_coord_pos {s p : t.toTriangulation.Simplex 3} {x : W.carrier}
    (hs : ∀ j, 0 < tetraCoord t s x j) (hp : x ∈ t.toTriangulation.simplex p.1) : s = p := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun a ha => by_contra fun hn => ?_)
    (by rw [s.2.2, p.2.2]))
  obtain ⟨j, rfl⟩ := exists_vertex_eq s ha
  exact (hs j).ne' ((mem_simplex_iff.1 hp).2 _ hn)

end Cells

section Drawn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}

open Classical in
/-- The graph `G` lies along lines and the points of the dual of the triangulation `t`, in the
coordinates of `t` itself, with one ribbon at most along a line. -/
structure IsDrawn (t : BordismTriangulation W τ τ') (G : DGGPR.CobordismGraph (S := R) (S' := R') W)
    (line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2)
    (point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3) (r : ℝ) : Prop where
  /-- Coupons are small. -/
  size : r ∈ Ioo 0 (1 / 4)
  /-- Different ribbons are along different lines. -/
  injective : Function.Injective line
  /-- The legs of a coupon are the lines to the faces, in their order and directions. -/
  legs : ∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
      ((legFaces (t.sign (point c)) top).map (point c).face).filter (· ∈ range line) ∧
    ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true
  /-- A coupon is an upright rectangle at the centre of the cube. -/
  coupon : ∀ h c, ∀ q ∈ unitSquare,
    G.chart h (G.diagram.plaque c q) ∈ t.toTriangulation.simplex (point c).1 ∧
      inCube (t.sign (point c)) (tetraCoord t (point c) (G.chart h (G.diagram.plaque c q))) =
        (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0)
  /-- A line runs along a diagonal of the cube, framed by the normals of a disc. -/
  strand : ∀ h ρ, ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
    let p := G.diagram.strand ρ u
    let κ := fun (s : t.toTriangulation.Simplex 3) p => tetraCoord t s (G.chart h p)
    ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = line ρ ∧
      G.chart h p ∈ t.toTriangulation.simplex s.1 ∧
      (∃ d ∈ Icc (2 * r) 1, inCube (t.sign s) (κ s p) =
        legCurve r (-inCube (t.sign s) (Pi.single i 1)) d) ∧
      ((∀ j, 0 < κ s p j) → IsInFront i (fderiv ℝ (κ s) p (deriv (G.diagram.strand ρ) u))
        (fderiv ℝ (κ s) p (G.diagram.framing ρ u)))

variable {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := R) (S' := R') W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3} {r : ℝ}

/-- The legs of a coupon are lines to faces. -/
theorem IsDrawn.exists_face (hG : IsDrawn t G line point r) {c : Fin G.diagram.graph.coupons}
    {b : Fin G.diagram.graph.ribbons × Bool} {top : Bool}
    (hb : b ∈ G.diagram.graph.legs c top) :
    ∃ i ∈ legFaces (t.sign (point c)) top, (point c).face i = line b.1 := by
  have h := List.mem_map_of_mem (f := fun b : Fin G.diagram.graph.ribbons × Bool => line b.1) hb
  rw [(hG.legs c top).1] at h
  exact List.mem_map.1 (List.mem_filter.1 h).1

/-- The directions in which the lines at a coupon run. -/
theorem IsDrawn.outward_eq (hG : IsDrawn t G line point r) {c : Fin G.diagram.graph.coupons}
    {ρ : Fin G.diagram.graph.ribbons} {e top : Bool} (hb : (ρ, e) ∈ G.diagram.graph.legs c top)
    {i : Fin 4} (hi : (point c).face i = line ρ) :
    ((t.sign (point c) : ℤ) : ℝ) * (-1) ^ (i : ℕ) * outward (G.diagram.graph.dir ρ) =
      outward e := by
  obtain ⟨j, hj, hji⟩ := hG.exists_face hb
  obtain rfl := face_injective _ (hji.trans hi.symm)
  have hup := (hG.legs c top).2 _ hb
  rw [RibbonGraphB.upward] at hup
  dsimp only at hup
  revert hup hj
  generalize G.diagram.graph.dir ρ = d
  rcases Int.units_eq_one_or (t.sign (point c)) with h | h <;> rw [h] <;> fin_cases j <;>
    cases top <;> cases e <;> cases d <;> simp [legFaces, outward] <;> norm_num

/-- A line has an end at the coupon of every tetrahedron at its triangle, and the sign tells in
which direction it runs there. -/
theorem IsDrawn.exists_end (hG : IsDrawn t G line point r) {ρ : Fin G.diagram.graph.ribbons}
    {s : t.toTriangulation.Simplex 3} {i : Fin 4} (hi : s.face i = line ρ) :
    ∃ e top, (ρ, e) ∈ G.diagram.graph.legs (point.symm s) top ∧
      ((t.sign s : ℤ) : ℝ) * (-1) ^ (i : ℕ) * outward (G.diagram.graph.dir ρ) = outward e := by
  obtain ⟨c, rfl⟩ := point.surjective s
  rw [Equiv.symm_apply_apply]
  obtain ⟨top, htop⟩ : ∃ top, i ∈ legFaces (t.sign (point c)) top := by
    rcases Int.units_eq_one_or (t.sign (point c)) with h | h <;> rw [h] <;> fin_cases i <;> decide
  have hF : (point c).face i ∈ (G.diagram.graph.legs c top).map fun b => line b.1 := by
    rw [(hG.legs c top).1]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem htop, decide_eq_true ⟨ρ, hi.symm⟩⟩
  obtain ⟨⟨ρ', e⟩, hb, hbi⟩ := List.mem_map.1 hF
  obtain rfl : ρ' = ρ := hG.injective (hbi.trans hi)
  exact ⟨e, top, hb, hG.outward_eq hb hi⟩

/-- There are no annuli. -/
theorem IsDrawn.annular_eq_false (hG : IsDrawn t G line point r)
    (ρ : Fin G.diagram.graph.ribbons) : G.diagram.graph.annular ρ = false := by
  obtain ⟨s, hs⟩ := t.exists_tetrahedron (line ρ).2.1
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hs
  obtain ⟨e, top, hl, -⟩ := hG.exists_end hi
  by_contra hann
  exact G.diagram.graph.annular_not_leg ρ e _ top (by simpa using hann) hl

/-- The coordinates of a point of a line in a tetrahedron at its triangle. -/
theorem IsDrawn.isOnLeg (hG : IsDrawn t G line point r) (h : G.nhd.Nonempty)
    {ρ : Fin G.diagram.graph.ribbons} {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = line ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube)
    (hs : G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1) :
    IsOnLeg (t.sign s) r i (tetraCoord t s (G.chart h (G.diagram.strand ρ u))) := by
  obtain ⟨s₀, i₀, hi₀, hs₀, ⟨d, hd, e⟩, -⟩ := hG.strand h ρ u hu hc
  have h₀ := isOnLeg_of_inCube (sum_coordinates_eq_one hs₀) hd e
  by_cases hss : s = s₀
  · subst hss
    rwa [face_injective s (hi.trans hi₀.symm)]
  -- the centre of the triangle
  have hz₀ := coord_eq_zero_of_ne (Ne.symm hss) (hi₀.trans hi.symm) hs
  have hz := coord_eq_zero_of_ne hss (hi.trans hi₀.symm) hs₀
  have hcentre (ε : ℤˣ) (i : Fin 4) : bary (dualLine ε r i 0) = bary (faceCentre i) := by
    rw [dualLine_zero ε hG.size.1 hG.size.2.le]
  have e₀ : tetraCoord t s₀ (G.chart h (G.diagram.strand ρ u)) = bary (faceCentre i₀) := by
    rw [← hcentre (t.sign s₀), ← hz₀]
    exact h₀.eq
  have e₁ : tetraCoord t s (G.chart h (G.diagram.strand ρ u)) = bary (faceCentre i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [hz, bary_faceCentre, Fin.insertNth_apply_same]
    · have h1 : s.vertex j ∈ (s.face i).1 := Finset.mem_erase.2
        ⟨fun e => hj (s.vertex.injective e), Finset.orderEmbOfFin_mem _ _ _⟩
      rw [hi, ← hi₀] at h1
      obtain ⟨l, hl⟩ := exists_vertex_eq s₀ (Finset.mem_of_mem_erase h1)
      have hl' : l ≠ i₀ := fun e => (Finset.mem_erase.1 h1).1 (by rw [← hl, e])
      have hval : ∀ {i j : Fin 4}, j ≠ i → bary (faceCentre i) j = 1 / 3 := fun {i j} hj => by
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [bary_faceCentre, Fin.insertNth_apply_succAbove]
        fin_cases m <;> rfl
      rw [hval hj, ← hval hl', ← e₀]
      exact congrArg (coordinates t.toTriangulation _) hl.symm
  refine ⟨?_, ?_⟩
  · rw [hz]
    exact ⟨le_rfl, by linarith [hG.size.2]⟩
  · rw [hz, hcentre, e₁]

/-- A point of a line on the side of a tetrahedron is in it. -/
theorem IsDrawn.mem_of_side_nonneg (hG : IsDrawn t G line point r) (h : G.nhd.Nonempty)
    {ρ : Fin G.diagram.graph.ribbons} {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = line ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube)
    (h0 : 0 ≤ side t s i (G.chart h (G.diagram.strand ρ u))) :
    G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1 := by
  obtain ⟨p, j, hj, hp, -⟩ := hG.strand h ρ u hu hc
  rcases eq_or_ne s p with rfl | hne
  · exact hp
  have hm := mem_simplex_iff.1 hp
  rw [side_of_ne hne (hi.trans hj.symm) hp] at h0
  have hz : tetraCoord t p (G.chart h (G.diagram.strand ρ u)) j = 0 :=
    le_antisymm (by linarith) (hm.1.1 _)
  refine mem_simplex_iff.2 ⟨hm.1, fun a ha => ?_⟩
  by_cases hap : a ∈ p.1
  · obtain rfl : a = p.vertex j := by_contra fun e => ha (Finset.mem_of_mem_erase
      (show a ∈ (s.face i).1 by rw [hi, ← hj]; exact Finset.mem_erase.2 ⟨e, hap⟩))
    exact hz
  · exact hm.2 a hap

/-- Points of a line at one distance on the same side are one. -/
theorem IsDrawn.eq_of_side_eq (hG : IsDrawn t G line point r) (h : G.nhd.Nonempty)
    {ρ : Fin G.diagram.graph.ribbons} {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = line ρ) {u w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hcu : G.diagram.strand ρ u ∈ openCube) (hw : w ∈ Icc (0 : ℝ) 1)
    (hcw : G.diagram.strand ρ w ∈ openCube)
    (e : side t s i (G.chart h (G.diagram.strand ρ u)) =
      side t s i (G.chart h (G.diagram.strand ρ w))) : u = w := by
  set x := fun v => G.chart h (G.diagram.strand ρ v)
  -- equal coordinates in one tetrahedron
  have key : ∀ {p : t.toTriangulation.Simplex 3} {j : Fin 4}, p.face j = line ρ →
      x u ∈ t.toTriangulation.simplex p.1 → x w ∈ t.toTriangulation.simplex p.1 →
      tetraCoord t p (x u) j = tetraCoord t p (x w) j → u = w := fun {p j} hj hxu hxw e => by
    have h1 := (hG.isOnLeg h hj hu hcu hxu).eq
    have h2 := (hG.isOnLeg h hj hw hcw hxw).eq
    have h3 : tetraCoord t p (x u) = tetraCoord t p (x w) :=
      h1.trans ((congrArg (fun y => bary (dualLine (t.sign p) r j y)) e).trans h2.symm)
    have h4 := G.injOn_chart h (strand_mem_nhd G ρ hu hcu) (strand_mem_nhd G ρ hw hcw)
      (eq_of_coord_eq hxu hxw h3)
    exact (G.diagram.strand_injective ρ ρ u w hu hw h4).2.resolve_right fun ha => by
      simp [hG.annular_eq_false] at ha
  by_cases h0 : 0 ≤ side t s i (x u)
  · have hxu := hG.mem_of_side_nonneg h hi hu hcu h0
    have hxw := hG.mem_of_side_nonneg h hi hw hcw (e ▸ h0)
    refine key hi hxu hxw ?_
    rw [← side_of_mem i hxu, ← side_of_mem i hxw]
    exact e
  obtain ⟨p, j, hj, hp, -⟩ := hG.strand h ρ u hu hcu
  obtain ⟨q, l, hl, hq, -⟩ := hG.strand h ρ w hw hcw
  have hps : p ≠ s := by
    rintro rfl
    exact h0 (by rw [side_of_mem i hp]; exact (mem_simplex_iff.1 hp).1.1 _)
  have hqs : q ≠ s := by
    rintro rfl
    exact h0 (by
      rw [show side t q i (x u) = side t q i (x w) from e, side_of_mem i hq]
      exact (mem_simplex_iff.1 hq).1.1 _)
  obtain rfl := eq_of_face_eq hps hqs (hj.trans hi.symm) (hl.trans hi.symm)
  obtain rfl := face_injective p (hj.trans hl.symm)
  refine key hj hp hq (neg_injective ?_)
  rw [← side_of_ne hps.symm (hi.trans hj.symm) hp, ← side_of_ne hps.symm (hi.trans hj.symm) hq]
  exact e

/-- A point of a line over a point of the coupon is this point, and the foot of the line. -/
theorem IsDrawn.eq_foot (hG : IsDrawn t G line point r) (h : G.nhd.Nonempty)
    {ρ : Fin G.diagram.graph.ribbons} {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = line ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube)
    (hs : G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1)
    {c : Fin G.diagram.graph.coupons} (hcs : point c = s) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h1 : tetraCoord t s (G.chart h (G.diagram.strand ρ u)) 1 +
      tetraCoord t s (G.chart h (G.diagram.strand ρ u)) 2 =
        tetraCoord t s (G.chart h (G.diagram.plaque c q)) 1 +
          tetraCoord t s (G.chart h (G.diagram.plaque c q)) 2)
    (h2 : tetraCoord t s (G.chart h (G.diagram.strand ρ u)) 0 +
      tetraCoord t s (G.chart h (G.diagram.strand ρ u)) 2 =
        tetraCoord t s (G.chart h (G.diagram.plaque c q)) 0 +
          tetraCoord t s (G.chart h (G.diagram.plaque c q)) 2) :
    tetraCoord t s (G.chart h (G.diagram.strand ρ u)) i = (1 - 2 * r) / 4 ∧
      tetraCoord t s (G.chart h (G.diagram.strand ρ u)) =
        tetraCoord t s (G.chart h (G.diagram.plaque c q)) := by
  subst hcs
  obtain ⟨hm, e⟩ := hG.coupon h c q hq
  refine (hG.isOnLeg h hi hu hc hs).eq_of_view_eq hG.size (sum_coordinates_eq_one hs)
    (sum_coordinates_eq_one hm) ?_ e h1 h2
  rw [abs_mul, abs_of_pos hG.size.1]
  exact mul_le_of_le_one_right hG.size.1.le (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)

/-- **A line runs away from its coupon**: in each tetrahedron at its triangle the coordinate
opposite to the triangle falls on the way from the coupon, and the others follow it. -/
theorem IsDrawn.velocity (hG : IsDrawn t G line point r) (h : G.nhd.Nonempty)
    {ρ : Fin G.diagram.graph.ribbons} {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = line ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube)
    (hs : G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1) :
    let δ := tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
      (G.diagram.strand ρ u) (deriv (G.diagram.strand ρ) u))
    AccPt u (𝓟 {w | w ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ w ∈ openCube ∧
      G.chart h (G.diagram.strand ρ w) ∈ t.toTriangulation.simplex s.1}) ∧
    0 < ((t.sign s : ℤ) : ℝ) * (-1) ^ (i : ℕ) * outward (G.diagram.graph.dir ρ) * δ i ∧
    ∀ j, δ j = deriv (fun y => bary (dualLine (t.sign s) r i y) j)
      (tetraCoord t s (G.chart h (G.diagram.strand ρ u)) i) * δ i := by
  intro δ
  obtain ⟨e, top, hl, hsign⟩ := hG.exists_end hi
  rw [hsign]
  set x := fun w => G.chart h (G.diagram.strand ρ w)
  set f := fun w => side t s i (x w)
  -- the end at the coupon
  obtain ⟨y, hy, hleg⟩ := G.diagram.exists_isLegAt hl
  have hq : (y, level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self hy, level_mem_Icc top⟩
  have he : level e ∈ Icc (0 : ℝ) 1 := level_mem_Icc e
  have hep : G.diagram.strand ρ (level e) = G.diagram.plaque (point.symm s) (y, level top) := hleg.1
  have hec : G.diagram.strand ρ (level e) ∈ openCube := by
    rw [hep]
    exact G.diagram.plaque_mem_openCube _ _ hq
  have hes : x (level e) ∈ t.toTriangulation.simplex s.1 := by
    have h1 := (hG.coupon h (point.symm s) _ hq).1
    rw [Equiv.apply_symm_apply, ← hep] at h1
    exact h1
  have hfoot : f (level e) = (1 - 2 * r) / 4 := (side_of_mem i hes).trans
    (hG.eq_foot h hi he hec hes (point.apply_symm_apply s) hq (by rw [hep]) (by rw [hep])).1
  have hmax : ∀ w ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ w ∈ openCube → f w ≤ f (level e) :=
    fun w hw hwc => by
      rw [hfoot]
      by_cases h0 : 0 ≤ f w
      · have hws := hG.mem_of_side_nonneg h hi hw hwc h0
        exact (side_of_mem i hws).le.trans (hG.isOnLeg h hi hw hwc hws).mem.2
      · linarith [hG.size.2]
  have hcont : ∀ v ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ v ∈ openCube → ContinuousAt f v :=
    fun v hv hvc => (continuous_side s i).continuousAt.comp
      (hasMFDerivAt_chart_strand G h ρ (strand_mem_nhd G ρ hv hvc)).continuousAt
  -- the line is in the cube between this end and any of its points in the cube
  have hseg : ∀ w ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ w ∈ openCube → ∀ v ∈ uIcc (level e) w,
      v ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ v ∈ openCube := fun w hw hwc v hv => by
    have hv' := ordConnected_Icc.uIcc_subset he hw hv
    refine ⟨hv', ?_⟩
    by_cases hvw : v = w
    · rwa [hvw]
    refine G.diagram.strand_mem_openCube ρ v hv' fun e' hfree hve => hvw ?_
    have hne : e' ≠ e := fun h => hfree.2 _ _ (h ▸ hl)
    cases e <;> cases e' <;> first | exact absurd rfl hne |
      (simp only [level, if_true, if_false, Bool.false_eq_true] at hve hv
       rw [mem_uIcc] at hv
       have := hw.1
       have := hw.2
       rcases hv with hv | hv <;> linarith [hv.1, hv.2])
  -- a segment of the line in the tetrahedron with the given point
  obtain ⟨w, hw, hwc, hwe, huw, hfw⟩ : ∃ w ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ w ∈ openCube ∧
      w ≠ level e ∧ u ∈ uIcc (level e) w ∧ 0 ≤ f w := by
    by_cases hue : u = level e
    · have h1 : ∀ᶠ v in 𝓝 (level e), G.diagram.strand ρ v ∈ openCube ∧ 0 < f v :=
        ((G.diagram.strand_contDiff ρ).continuous.continuousAt.eventually
          (isOpen_openCube.mem_nhds hec)).and ((hcont _ he hec).eventually_const_lt
            (by rw [hfoot]; linarith [hG.size.2]))
      have h2 := accPt_iff_frequently_nhdsNE.1
        (uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc zero_lt_one (level e) he))
      obtain ⟨v, ⟨hv, hv'⟩, hne⟩ := ((h2.and_eventually
        (h1.filter_mono nhdsWithin_le_nhds)).and_eventually self_mem_nhdsWithin).exists
      exact ⟨v, hv, hv'.1, hne, hue ▸ left_mem_uIcc, hv'.2.le⟩
    · exact ⟨u, hu, hc, hue, right_mem_uIcc,
        ((mem_simplex_iff.1 hs).1.1 _).trans_eq (side_of_mem i hs).symm⟩
  have hS := hseg w hw hwc
  obtain ⟨hfall, hsgn⟩ := falls_away hw
    (fun v hv => (hcont v (hS v hv).1 (hS v hv).2).continuousWithinAt)
    (fun v hv v' hv' => hG.eq_of_side_eq h hi (hS v hv).1 (hS v hv).2 (hS v' hv').1 (hS v' hv').2)
    (hmax w hw hwc)
  have hmem : ∀ v ∈ uIcc (level e) w, x v ∈ t.toTriangulation.simplex s.1 := fun v hv =>
    hG.mem_of_side_nonneg h hi (hS v hv).1 (hS v hv).2 (hfw.trans (hfall v hv))
  have hud : UniqueDiffWithinAt ℝ (uIcc (level e) w) u :=
    uniqueDiffOn_Icc (inf_lt_sup.2 hwe.symm) u huw
  have hd : ∀ j, HasDerivWithinAt (fun v => tetraCoord t s (x v) j) (δ j) (uIcc (level e) w) u :=
    fun j => (hasDerivWithinAt_tetraCoord h ρ s j hu hc hs).mono hmem
  have h1 : 0 ≤ outward e * δ i :=
    hsgn u huw _ ((hd i).congr (fun v hv => side_of_mem i (hmem v hv)) (side_of_mem i hs)) hud
  have h2 : ∀ j, δ j = deriv (fun y => bary (dualLine (t.sign s) r i y) j)
      (tetraCoord t s (x u) i) * δ i := fun j => by
    have h3 : DifferentiableAt ℝ (fun y => bary (dualLine (t.sign s) r i y) j)
        (tetraCoord t s (x u) i) := differentiableAt_pi.1
      ((hasFDerivAt_bary _).differentiableAt.comp (tetraCoord t s (x u) i)
        ((contDiff_dualLine (t.sign s) r i).differentiable one_ne_zero _)) j
    have h4 := h3.hasDerivAt.comp_hasDerivWithinAt u (hd i)
    exact hud.eq_deriv _ (hd j) (h4.congr
      (fun v hv => congrFun (hG.isOnLeg h hi (hS v hv).1 (hS v hv).2 (hmem v hv)).eq j)
      (congrFun (hG.isOnLeg h hi hu hc hs).eq j))
  refine ⟨(uniqueDiffWithinAt_iff_accPt.1 hud).mono (principal_mono.2 fun v hv =>
    ⟨(hS v hv).1, (hS v hv).2, hmem v hv⟩), lt_of_le_of_ne h1 fun h0 => ?_, h2⟩
  -- the velocity does not vanish
  have hδ : δ i = 0 := by cases e <;> simpa [outward] using h0.symm
  have hv : coordDeriv (𝓡∂ (2 + 1)) t.toTriangulation s.1 (x u)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ u)
        (deriv (G.diagram.strand ρ) u)) = 0 := by
    funext a
    by_cases ha : a ∈ s.1
    · obtain ⟨j, rfl⟩ := exists_vertex_eq s ha
      exact (h2 j).trans (by rw [hδ, mul_zero]; rfl)
    · exact (coordDeriv_mem t.isOfClass s.2.1 (by rw [s.2.2]; simp) hs _).1 a ha
  have hv' := injective_coordDeriv t.isOfClass s.2.1 (by rw [s.2.2]; simp) hs
    (hv.trans (map_zero _).symm)
  exact (G.diagram.framing_independent ρ u hu).ne_zero 0
    ((G.bijective_mfderiv_chart h (strand_mem_nhd G ρ hu hc)).injective
      (hv'.trans (map_zero _).symm))

/-- The derivatives in the cube of the coordinates, at a point inside a tetrahedron. -/
theorem fderiv_coord (h : G.nhd.Nonempty) (s : t.toTriangulation.Simplex 3) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ G.nhd) (hs : G.chart h p ∈ t.toTriangulation.simplex s.1)
    (hpos : ∀ j, 0 < tetraCoord t s (G.chart h p) j) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p => tetraCoord t s (G.chart h p)) p v =
      tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) p v) := by
  have h1 := hasMFDerivAt_coordinates t.isOfClass s.2.1 (by rw [s.2.2]; simp) hs fun a ha => by
    obtain ⟨j, rfl⟩ := exists_vertex_eq s ha
    exact hpos j
  have h2 := hasMFDerivAt_iff_hasFDerivAt.1
    (h1.comp p (G.mdifferentiableAt_chart h hp).hasMFDerivAt)
  exact DFunLike.congr_fun ((ContinuousLinearMap.pi fun j : Fin 4 => ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ => ℝ) (s.vertex j)).hasFDerivAt.comp p h2).fderiv v

/-- What is in front of a line is so for either direction and every speed. -/
theorem isInFront_smul {i : Fin 4} {δ n : Fin 4 → ℝ}
    (h : IsInFront i δ n) {a : ℝ} (ha : a ≠ 0) : IsInFront i (a • δ) n := by
  obtain ⟨x, hx, y, z, rfl⟩ := h
  exact ⟨x, hx, y, z * a⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]⟩

/-- **The points of a line satisfy the conditions of a dual graph.** -/
theorem IsDrawn.isDualPoint (hG : IsDrawn t G line point r) (h : G.nhd.Nonempty)
    (ρ : Fin G.diagram.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube) :
    IsDualPoint t (line ρ) (G.chart h (G.diagram.strand ρ u))
      (outward (G.diagram.graph.dir ρ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand ρ u) (deriv (G.diagram.strand ρ) u))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ u)
        (G.diagram.framing ρ u))
      (ribbonSet G h ρ) (couponSet G h point) := by
  obtain ⟨s₀, i₀, hi₀, hs₀, -, hf⟩ := hG.strand h ρ u hu hc
  refine ⟨fun a ha => ?_, ⟨s₀, hi₀ ▸ Finset.erase_subset _ _, hs₀⟩, fun s i hi hs => ?_⟩
  · rw [← hi₀] at ha
    obtain ⟨j, rfl⟩ := exists_vertex_eq s₀ (Finset.mem_of_mem_erase ha)
    exact (hG.isOnLeg h hi₀ hu hc hs₀).pos hG.size fun e => (Finset.mem_erase.1 ha).1 (by rw [e])
  obtain ⟨hacc, hdir, hvel⟩ := hG.velocity h hi hu hc hs
  have hleg := hG.isOnLeg h hi hu hc hs
  have hquarter := inQuarter_dualLine (t.sign s) hG.size.1 hG.size.2 i hleg.mem
  rw [← hleg.eq] at hquarter
  set x := G.chart h (G.diagram.strand ρ u)
  set d := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ u)
  set σ := outward (G.diagram.graph.dir ρ) with hσ
  have hsmul : tetraDeriv t s x (σ • d (deriv (G.diagram.strand ρ) u)) =
      σ • tetraDeriv t s x (d (deriv (G.diagram.strand ρ) u)) := by
    funext j
    show coordDeriv _ _ _ _ (_ • _) _ = _
    rw [map_smul]
    rfl
  have hdir' : 0 < ((t.sign s : ℤ) : ℝ) * (-1) ^ (i : ℕ) *
      (σ • tetraDeriv t s x (d (deriv (G.diagram.strand ρ) u))) i := by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact hdir
  have hne : σ ≠ 0 := by
    rw [hσ]
    cases G.diagram.graph.dir ρ <;> simp [outward]
  have hsum : ∑ j, (σ • tetraDeriv t s x (d (deriv (G.diagram.strand ρ) u))) j = 0 := by
    rw [← hsmul]
    exact sum_tetraDeriv s hs _
  refine ⟨accPt_ribbonSet G h ρ hu hc hacc, ⟨hquarter.1, hquarter.2, by rw [hsmul]; exact hdir'⟩,
    ?_, fun hpos => ?_⟩
  · rintro _ ⟨c, hcs, _, ⟨q, hq, rfl⟩, rfl⟩ h1 h2
    exact eq_of_coord_eq hs (hcs ▸ (hG.coupon h c q hq).1)
      (hG.eq_foot h hi hu hc hs hcs hq h1 h2).2
  · have hpos' : ∀ j, 0 < tetraCoord t s x j := fun j => hpos j (Finset.mem_univ j)
    obtain rfl := eq_of_coord_pos hpos' hs₀
    obtain rfl := face_injective s (hi.trans hi₀.symm)
    have hnhd := strand_mem_nhd G ρ hu hc
    have hfront := hf hpos'
    rw [fderiv_coord h s hnhd hs hpos', fderiv_coord h s hnhd hs hpos'] at hfront
    refine ⟨?_, ?_⟩
    · rw [hsmul]
      exact det3_pos_of_isInFront (isInFront_smul hfront hne) hdir' hsum
    · rintro ⟨-, c, -, _, ⟨q, hq, rfl⟩, e⟩
      have hcs := eq_of_coord_pos hpos' (e ▸ (hG.coupon h c q hq).1)
      have hfoot := (hG.eq_foot h hi hu hc hs hcs.symm hq (by rw [e]) (by rw [e])).1
      have hv : tetraDeriv t s x (d (deriv (G.diagram.strand ρ) u)) =
          fun j : Fin 4 => (-1) ^ ((i : ℕ) + j) *
            tetraDeriv t s x (d (deriv (G.diagram.strand ρ) u)) i :=
        funext fun j => (hvel j).trans
          (by rw [hfoot, (hasDerivAt_bary_dualLine hG.size.1 j).deriv])
      have h0 : tetraDeriv t s x (d (deriv (G.diagram.strand ρ) u)) i ≠ 0 := fun h0 => by
        rw [Pi.smul_apply, h0, smul_zero, mul_zero] at hdir'
        exact hdir'.false
      have hfoot' := isInFront_foot i h0
      rw [← hv] at hfoot'
      rw [hsmul]
      exact det3_pos_of_isInFront (isInFront_smul hfoot' hne) hdir' hsum

/-- A graph along the dual of a triangulation is drawn in the coordinates of a moved one. -/
theorem exists_isDrawn (hline : Function.Injective line) (h : IsAlongDual t G line point) :
    ∃ (φ : _) (hφ : IsMove t φ) (r : ℝ), IsDrawn (moved t hφ) G line point r := by
  obtain ⟨φ, r, hT, hφ, hr, hlegs, hcoupon, hstrand⟩ := h
  exact ⟨φ, ⟨hT, hφ⟩, r, hr, hline, hlegs, hcoupon, hstrand⟩

end Drawn

section Datum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3} {r : ℝ}

/-- **A graph along the dual of a triangulation has the shape of a dual graph.** -/
theorem IsDrawn.isDualShape (hG : IsDrawn t G line point r)
    (hT : ∀ ρ, G.diagram.colouring.ribbon ρ = D.T) : IsDualShape t G line point :=
  isDualShape_of_isDualPoint hT hG.annular_eq_false (fun c top =>
    ⟨(hG.legs c top).1.trans (List.filter_eq_self.2 fun F _ =>
      decide_eq_true (line.surjective F)), (hG.legs c top).2⟩) (fun h c =>
    isAcrossTetrahedron_of_inCube h c (point c) hG.size (hG.coupon h c)) fun h ρ _ hu hc =>
      hG.isDualPoint h ρ hu hc

variable (line point) in
/-- **A graph along the dual of a triangulation has the shape of a graph dual to a moved
triangulation.** -/
theorem exists_isDualShape (hT : ∀ ρ, G.diagram.colouring.ribbon ρ = D.T)
    (h : IsAlongDual t G line point) :
    ∃ (φ : _) (hφ : IsMove t φ), IsDualShape (moved t hφ) G line point :=
  let ⟨φ, hφ, _, hG⟩ := exists_isDrawn line.injective h
  ⟨φ, hφ, hG.isDualShape hT⟩

end Datum

end FurtherNotions.DualGraph

end
