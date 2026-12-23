/-
The group of the corners of a site net and the edge-path group of its dual complex, for the cells of
the namespace `Port`.
-/
import Canon.Lemmas.Links2.EdgePathGroup.SpanningTree
import Canon.Lemmas.Port.Manifold.SurfaceCells.Monodromy

/-!
# The dual complex of a site net of the namespace `Port`

The proofs about cells on surfaces stand in the library twice, in the namespaces
`Canon.SurfaceCells` and `Port.SurfaceCells`.  This file treats the second;
`Published2.Links.DualComplex` treats the first in the same way.

A site net `N` cuts a surface into cells.  The proofs present a group, `SiteNet.CellGroup T`: its
generators are the sides between two cells near the core, without those in a set `T`, and its
relations are the corners in the core.  `SiteNet.toLoops` is a homomorphism from it to the
fundamental group of the surface.

The official notions are those of a 2-complex.  Here it is the complex dual to the cells: its
vertices are the sites, its edges the sides and its 2-cells the corners.

## Main results

* `Published2.Links.PortDualComplex.cellGroupEquiv`: for every net and every set `T` of sides the
  group of the corners is `Published2.QuiverEdgePathGroup.TreePresentation` of the dual complex,
  relative to the edges in `T`.
* `Published2.Links.PortDualComplex.toLoops_eq`: on the closed edge paths at a site, `toLoops` is
  `Published2.QuiverEdgePathGroup.toFundamentalGroup`, carried from the site to the base point.
* `Published2.Links.PortDualComplex.toLoops_word`: the same for edge paths that are not closed.  As
  this includes the single edges, it determines `toLoops`.
-/

open CategoryTheory

noncomputable section

namespace Published2.Links.PortDualComplex

open QuiverEdgePathGroup Port.Skein Port.SurfaceCells Port.SurfaceCells.SiteNet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : SiteNet E)

/-- The vertices of the dual complex: the sites of the cells near the core. -/
@[ext]
structure Vertex where
  /-- The number of the site. -/
  index : Fin N.n
  deep : N.Deep index

/-- The edges of the dual complex: one for each two cells that share a side, from the cell with the
smaller number to the other. -/
instance : Quiver (Vertex N) where
  Hom a b := PLift (a.index < b.index ∧ N.Adj a.index b.index)

variable {N}

/-- The step between two cells that share a side, as an edge path. -/
def step {a b : Vertex N} (h : N.Adj a.index b.index) :
    (Quiver.FreeGroupoid.of (Vertex N)).obj a ⟶ (Quiver.FreeGroupoid.of (Vertex N)).obj b :=
  if hlt : a.index < b.index then
    (Quiver.FreeGroupoid.of (Vertex N)).map (show a ⟶ b from ⟨hlt, h⟩)
  else Groupoid.inv ((Quiver.FreeGroupoid.of (Vertex N)).map
    (show b ⟶ a from ⟨lt_of_le_of_ne (not_lt.1 hlt) h.1.symm, h.symm⟩))

/-- The sites of the cells round a corner of the core, in order. -/
def ringVertex (p : N.CoreCorner) (i : ℕ) : Vertex N :=
  ⟨ring p i, deep_of_mem_cell (near_core p) (by norm_num) ((isRing p).mem_cell i)⟩

/-- The edge path that makes `i` steps round a corner of the core. -/
def ringPath (p : N.CoreCorner) : ∀ i, (Quiver.FreeGroupoid.of (Vertex N)).obj (ringVertex p 0) ⟶
    (Quiver.FreeGroupoid.of (Vertex N)).obj (ringVertex p i)
  | 0 => 𝟙 _
  | i + 1 => ringPath p i ≫ step ((isRing p).adj i)

/-- After one turn round a corner the first site comes again. -/
theorem ringVertex_length (p : N.CoreCorner) : ringVertex p 0 = ringVertex p (ringLength p) :=
  Vertex.ext (((isRing p).periodic 0).symm.trans (congrArg (ring p) (zero_add _)))

/-- The 2-cells of the dual complex: one for each corner of the core, bounded by the edge path that
runs once round the corner. -/
inductive Cell : HomRel (Quiver.FreeGroupoid (Vertex N))
  | mk (p : N.CoreCorner) :
    Cell (ringPath p (ringLength p)) (eqToHom (congrArg _ (ringVertex_length p)))

/-- The edges of the dual complex that cross the sides in a set. -/
def edges (T : N.SideSet) : Set (Quiver.Total (Vertex N)) :=
  {e | T.rel e.left.index e.right.index}

/-- Let a functor from edge paths to a group have the value `(f a b)⁻¹` on the edge from `a` to `b`.
If `f b a = (f a b)⁻¹`, it has that value on the step from `a` to `b` for either order of their
numbers. -/
theorem map_step {G : Type*} [Group G] (F : Quiver.FreeGroupoid (Vertex N) ⥤ SingleObj G)
    (f : Fin N.n → Fin N.n → G) (h : ∀ (a b : Vertex N) (e : a ⟶ b), (show G from
      F.map ((Quiver.FreeGroupoid.of (Vertex N)).map e)) = (f a.index b.index)⁻¹)
    {a b : Vertex N} (hab : N.Adj a.index b.index)
    (hf : f b.index a.index = (f a.index b.index)⁻¹) :
    (show G from F.map (step hab)) = (f a.index b.index)⁻¹ := by
  unfold step
  split_ifs with hlt
  · exact h a b _
  · rw [Groupoid.inv_eq_inv, Functor.map_inv, SingleObj.inv_as_inv]
    refine (congrArg (fun g : G => g⁻¹) (h b a _)).trans ?_
    rw [inv_inv, hf]

/-- The value of such a functor on the steps round a corner. -/
theorem map_ringPath {G : Type*} [Group G] (F : Quiver.FreeGroupoid (Vertex N) ⥤ SingleObj G)
    (f : Fin N.n → Fin N.n → G) (h : ∀ (a b : Vertex N) (e : a ⟶ b), (show G from
      F.map ((Quiver.FreeGroupoid.of (Vertex N)).map e)) = (f a.index b.index)⁻¹)
    (p : N.CoreCorner)
    (hf : ∀ i, f (ring p (i + 1)) (ring p i) = (f (ring p i) (ring p (i + 1)))⁻¹) (g : ℕ → G)
    (h0 : g 0 = 1) (hg : ∀ i, g (i + 1) = g i * f (ring p i) (ring p (i + 1))) (i : ℕ) :
    (show G from F.map (ringPath p i)) = (g i)⁻¹ := by
  induction i with
  | zero => rw [h0, inv_one]; exact F.map_id _
  | succ i ih =>
    rw [hg, mul_inv_rev, ← ih]
    refine (F.map_comp _ _).trans ?_
    exact congrArg (· * (show G from F.map (ringPath p i)))
      (map_step F f h ((isRing p).adj i) (hf i))

/-- A functor to a group sends the identity of an object to the unit. -/
theorem map_eqToHom_eq_one {G C : Type*} [Group G] [Category* C] (F : C ⥤ SingleObj G) {a b : C}
    (h : a = b) : (show G from F.map (eqToHom h)) = 1 := by
  subst h
  exact F.map_id a

section Group

variable (T : N.SideSet)

variable {T} in
/-- The step across a side in `T` has no letter. -/
theorem letter_eq_nil {a b : Fin N.n} (h : T.rel a b) : letter T a b = [] := by
  unfold letter
  rw [dif_neg (by tauto), dif_neg fun h' => h'.2.2.2.2 (T.symm _ _ h)]

variable {T} in
/-- The step across a side in `T` has the value one. -/
theorem stepValue_eq_one {a b : Fin N.n} (h : T.rel a b) : stepValue T a b = 1 := by
  rw [stepValue, letter_eq_nil h]
  exact map_one _

variable {T} in
/-- The step along an edge has one letter. -/
theorem letter_of_hom {a b : Vertex N} (e : a ⟶ b) (h : ¬ T.rel a.index b.index) :
    letter T a.index b.index =
      [(⟨(a.index, b.index), e.down.1, e.down.2, a.deep, b.deep, h⟩, true)] := by
  unfold letter
  rw [dif_pos ⟨e.down.1, e.down.2, a.deep, b.deep, h⟩]

/-- The inverse of the word of an edge path in the group of the corners. -/
def cellWord : Quiver.FreeGroupoid (Vertex N) ⥤ SingleObj (CellGroup T) :=
  word ⋙ SingleObj.mapHom _ _ (FreeGroup.lift fun e => (stepValue T e.left.index e.right.index)⁻¹)

/-- The value on an edge. -/
theorem cellWord_of {a b : Vertex N} (e : a ⟶ b) :
    (show CellGroup T from (cellWord T).map ((Quiver.FreeGroupoid.of (Vertex N)).map e)) =
      (stepValue T a.index b.index)⁻¹ := by
  refine (congrArg (FreeGroup.lift fun e : Quiver.Total (Vertex N) =>
    (stepValue T e.left.index e.right.index)⁻¹) (word_of e)).trans ?_
  rw [FreeGroup.lift_apply_of]

/-- The homomorphism from the presentation of the dual complex to the group of the corners: an edge
goes to the inverse of the generator of its side. -/
def toCellGroup : TreePresentation (Cell (N := N)) (edges T) →* CellGroup T :=
  PresentedGroup.toGroup
    (f := fun e : Quiver.Total (Vertex N) => (stepValue T e.left.index e.right.index)⁻¹) (by
    rintro w (⟨e, he, rfl⟩ | ⟨a, b, _, _, ⟨p⟩, rfl⟩)
    · rw [FreeGroup.lift_apply_of, stepValue_eq_one he, inv_one]
    · rw [map_mul, map_inv]
      have h1 := map_ringPath (cellWord T) (stepValue T) (fun a b e => cellWord_of T e) p
        (fun i => stepValue_swap T _ _) (initialValue T p) (initialValue_zero T p)
        (initialValue_succ T p) (ringLength p)
      have h2 := map_eqToHom_eq_one (cellWord T)
        (congrArg (Quiver.FreeGroupoid.of (Vertex N)).obj (ringVertex_length p))
      rw [initialValue_length, inv_one] at h1
      exact (congrArg₂ (fun a b : CellGroup T => a * b⁻¹) h1 h2).trans (by simp))

/-- The word of an edge path in the presentation of the dual complex. -/
def presentedWord : Quiver.FreeGroupoid (Vertex N) ⥤
    SingleObj (TreePresentation (Cell (N := N)) (edges T)) :=
  CategoryTheory.Quotient.functor _ ⋙ treeWord _ _

/-- A generator of the group of the corners as an edge of the dual complex. -/
def edgeOf (e : Arc T) : Quiver.Total (Vertex N) :=
  Quiver.Total.mk (⟨e.1.1, e.2.2.2.1⟩ : Vertex N) ⟨e.1.2, e.2.2.2.2.1⟩ ⟨e.2.1, e.2.2.1⟩

/-- The value of a generator in the presentation of the dual complex. -/
def arcValue (e : Arc T) : TreePresentation (Cell (N := N)) (edges T) :=
  (PresentedGroup.of (edgeOf T e))⁻¹

/-- An edge is the inverse of the value of its letter. -/
theorem of_eq_inv_letter {a b : Vertex N} (e : a ⟶ b) :
    (PresentedGroup.of (Quiver.Total.mk a b e) : TreePresentation (Cell (N := N)) (edges T)) =
      (FreeGroup.lift (arcValue T) (FreeGroup.mk (letter T a.index b.index)))⁻¹ := by
  by_cases h : T.rel a.index b.index
  · rw [letter_eq_nil h]
    refine (PresentedGroup.one_of_mem (Or.inl ⟨_, h, rfl⟩)).trans ?_
    exact inv_one.symm.trans (congrArg _ (map_one _).symm)
  · rw [letter_of_hom e h, FreeGroup.lift_mk]
    simp only [arcValue, edgeOf, List.map_cons, List.map_nil, List.prod_singleton, inv_inv]
    rfl

/-- The word of the steps round a corner in the presentation of the dual complex. -/
theorem presentedWord_ringPath (p : N.CoreCorner) (i : ℕ) :
    (show TreePresentation (Cell (N := N)) (edges T) from (presentedWord T).map (ringPath p i)) =
      (FreeGroup.lift (arcValue T) (FreeGroup.mk (initialWord T p i)))⁻¹ := by
  refine map_ringPath (presentedWord T)
    (fun a b => FreeGroup.lift (arcValue T) (FreeGroup.mk (letter T a b)))
    (fun a b e => (congrArg (PresentedGroup.mk _) (word_of e)).trans (of_eq_inv_letter T e)) p
    (fun i => ?_) (fun i => FreeGroup.lift (arcValue T) (FreeGroup.mk (initialWord T p i)))
    (map_one _) (fun i => ?_) i
  · rw [letter_swap, ← FreeGroup.inv_mk, map_inv]
  · rw [← map_mul, FreeGroup.mul_mk, initialWord]

/-- The homomorphism from the group of the corners to the presentation of the dual complex. -/
def ofCellGroup : CellGroup T →* TreePresentation (Cell (N := N)) (edges T) :=
  PresentedGroup.toGroup (f := arcValue T) (by
    rintro _ ⟨p, rfl⟩
    have h : (presentedWord T).map (ringPath p (ringLength p)) = _ :=
      congrArg (treeWord (Cell (N := N)) (edges T)).map
        (CategoryTheory.Quotient.sound _ (Cell.mk p))
    exact inv_eq_one.1 ((presentedWord_ringPath T p (ringLength p)).symm.trans
      (h.trans (map_eqToHom_eq_one (presentedWord T) _))))

/-- **The group of the corners.**  For every net and every set `T` of sides the group that the
proofs present by the sides and the corners of the core is the official presentation of the dual
complex relative to the edges in `T`.  The generator of a side goes to the inverse of its edge,
since the official words are written in the opposite order. -/
def cellGroupEquiv : CellGroup T ≃* TreePresentation (Cell (N := N)) (edges T) :=
  MonoidHom.toMulEquiv (ofCellGroup T) (toCellGroup T)
    (by
      refine PresentedGroup.ext fun e => ?_
      have h : ofCellGroup T (PresentedGroup.of e) = (PresentedGroup.of (edgeOf T e))⁻¹ :=
        PresentedGroup.toGroup.of _
      have h' : toCellGroup T (PresentedGroup.of (edgeOf T e)) = (stepValue T e.1.1 e.1.2)⁻¹ :=
        PresentedGroup.toGroup.of _
      rw [MonoidHom.comp_apply, h, map_inv, h', inv_inv, stepValue,
        show letter T e.1.1 e.1.2 = [(e, true)] by unfold letter; rw [dif_pos e.2]]
      rfl)
    (by
      refine PresentedGroup.ext fun e => ?_
      have h : toCellGroup T (PresentedGroup.of e) = (stepValue T e.left.index e.right.index)⁻¹ :=
        PresentedGroup.toGroup.of _
      rw [MonoidHom.comp_apply, h, map_inv]
      exact (of_eq_inv_letter T e.hom).symm)

end Group

section Loops

/-- The sites of two cells that share a side are joined inside the two cells. -/
theorem joinedIn_of_hom {a b : Vertex N} (e : a ⟶ b) :
    JoinedIn (N.cellOn a.index ∪ N.cellOn b.index) (N.siteOn a.index) (N.siteOn b.index) := by
  obtain ⟨-, x, hx, -⟩ := e.down.2
  exact joinedIn_sites (z := ⟨x, hx.1.1⟩) a.deep b.deep hx.1 hx.2

/-- The dual complex in the surface: a vertex is its site, and an edge runs from site to site inside
the two cells. -/
def siteMap : Vertex N ⥤q FundamentalGroupoid N.S where
  obj a := FundamentalGroupoid.mk (N.siteOn a.index)
  map e := Path.Homotopic.Quotient.mk (joinedIn_of_hom e).somePath

variable [PathConnectedSpace N.S] {x₀ : N.S}

/-- The loop at the base point of a concatenation of paths. -/
theorem basedLoop_trans {a b c : N.S} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) :
    basedLoop (x₀ := x₀) (p.trans q) = basedLoop q * basedLoop p := by
  have h := pathValue_trans (MonoidHom.id (FundamentalGroup N.S x₀)) p q
  simp only [pathValue, MonoidHom.id_apply, ← mul_inv_rev, inv_inj] at h
  exact h

/-- The loop at the base point of a constant path. -/
theorem basedLoop_refl (a : N.S) :
    basedLoop (x₀ := x₀) (Path.Homotopic.Quotient.refl a) = 1 := by
  have h := basedLoop_trans (x₀ := x₀) (Path.Homotopic.Quotient.refl a)
    (Path.Homotopic.Quotient.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact mul_eq_left.1 h.symm

private theorem conj_trans {G : Type*} [Group G] (a b c p q : G) :
    c * (q * p) * a⁻¹ = (c * q * b⁻¹) * (b * p * a⁻¹) := by group

/-- The loop at the base point of an edge path: the edge path, joined to the base point by chosen
paths and loops `σ`. -/
def gaugedLoop (σ : Fin N.n → FundamentalGroup N.S x₀) :
    Quiver.FreeGroupoid (Vertex N) ⥤ SingleObj (FundamentalGroup N.S x₀) where
  obj _ := SingleObj.star _
  map {a b} p := σ (show Vertex N from b.as).index *
    basedLoop ((Quiver.FreeGroupoid.lift siteMap).map p) *
    (σ (show Vertex N from a.as).index)⁻¹
  map_id a := (congrArg (fun g => σ _ * g * (σ _)⁻¹)
    ((congrArg basedLoop ((Quiver.FreeGroupoid.lift siteMap).map_id a)).trans
      (basedLoop_refl _))).trans ((congrArg (· * _) (mul_one _)).trans (mul_inv_cancel _))
  map_comp p q := (congrArg (fun g => σ _ * g * (σ _)⁻¹)
    ((congrArg basedLoop ((Quiver.FreeGroupoid.lift siteMap).map_comp p q)).trans
      (basedLoop_trans _ _))).trans (conj_trans _ _ _ _ _)

variable {T : N.SideSet} {σ : Fin N.n → FundamentalGroup N.S x₀} (hK : N.K ⊆ N.S)
  (hT : IsGauge T σ)

/-- The loop of an edge is the inverse of the value of the step. -/
theorem gaugedLoop_of {a b : Vertex N} (e : a ⟶ b) :
    (show FundamentalGroup N.S x₀ from
      (gaugedLoop σ).map ((Quiver.FreeGroupoid.of (Vertex N)).map e)) =
      (gaugedValue x₀ σ a.index b.index)⁻¹ := by
  have h : (Quiver.FreeGroupoid.lift siteMap).map ((Quiver.FreeGroupoid.of (Vertex N)).map e) =
    Path.Homotopic.Quotient.mk (joinedIn_of_hom e).somePath := lift_map_of siteMap e
  refine (congrArg (fun q => σ b.index * basedLoop q * (σ a.index)⁻¹) h).trans ?_
  rw [gaugedValue, valueIn, dif_pos (joinedIn_of_hom e), pathValue, MonoidHom.id_apply,
    mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]
  rfl

/-- The value of a step under the homomorphism to the fundamental group. -/
theorem toLoops_stepValue {a b : Vertex N} (e : a ⟶ b) :
    toLoops hK hT (stepValue T a.index b.index) = gaugedValue x₀ σ a.index b.index := by
  by_cases h : T.rel a.index b.index
  · rw [stepValue_eq_one h, map_one, hT _ _ e.down.2 h]
  · rw [stepValue, toLoops_mk, letter_of_hom e h]
    simp [FreeGroup.lift_mk]

include hK in
/-- The edge path round a corner of the core is trivial in the surface. -/
theorem basedLoop_ringPath (p : N.CoreCorner) : basedLoop (x₀ := x₀)
    ((Quiver.FreeGroupoid.lift siteMap).map (ringPath p (ringLength p))) = 1 := by
  have hm (i : ℕ) := (isRing p).mem_cell i
  have h := map_ringPath (gaugedLoop (x₀ := x₀) (N := N) 1) (gaugedValue x₀ 1)
    (fun a b e => gaugedLoop_of e) p
    (fun i => eq_inv_of_mul_eq_one_left ((gaugedValue_mul 1 (z := ⟨p.1, hK p.2.2⟩) p.2.2
      (hm (i + 1)) (hm i) (hm (i + 1))).trans
        (gaugedValue_self (z := ⟨p.1, hK p.2.2⟩) p.2.2 (hm (i + 1)))))
    (fun i => gaugedValue x₀ 1 (ring p 0) (ring p i))
    (gaugedValue_self (z := ⟨p.1, hK p.2.2⟩) p.2.2 (hm 0))
    (fun i => (gaugedValue_mul 1 (z := ⟨p.1, hK p.2.2⟩) p.2.2 (hm 0) (hm i) (hm (i + 1))).symm)
    (ringLength p)
  have hr : ring p (ringLength p) = ring p 0 := by simpa using (isRing p).periodic 0
  rw [hr, gaugedValue_self (z := ⟨p.1, hK p.2.2⟩) p.2.2 (hm 0), inv_one] at h
  refine Eq.trans ?_ h
  change _ = 1 * basedLoop _ * 1⁻¹
  rw [one_mul, inv_one, mul_one]

/-- A closed edge path whose loop at the base point is trivial is trivial in the surface. -/
theorem map_eq_map_eqToHom {a b : Quiver.FreeGroupoid (Vertex N)} (h : a = b) (p : a ⟶ b)
    (hp : basedLoop (x₀ := x₀) ((Quiver.FreeGroupoid.lift siteMap).map p) = 1) :
    (Quiver.FreeGroupoid.lift siteMap).map p =
      (Quiver.FreeGroupoid.lift siteMap).map (eqToHom h) := by
  subst h
  refine (eq_refl_of_pathValue_eq_one (x₀ := x₀) _ ?_).trans
    ((Quiver.FreeGroupoid.lift siteMap).map_id a).symm
  rw [pathValue, MonoidHom.id_apply]
  exact inv_eq_one.2 hp

include hK in
/-- Edge paths that together bound a 2-cell are homotopic in the surface. -/
theorem siteMap_cell (a b : Quiver.FreeGroupoid (Vertex N)) (p q : a ⟶ b) (h : Cell p q) :
    (Quiver.FreeGroupoid.lift siteMap).map p = (Quiver.FreeGroupoid.lift siteMap).map q := by
  obtain ⟨p⟩ := h
  exact map_eq_map_eqToHom (x₀ := N.siteOn (ring p 0)) _ _ (basedLoop_ringPath hK p)

/-- **The homomorphism on edge paths.**  The homomorphism of the proofs sends the word of an edge
path, closed or not, to its loop at the base point.  A generator is the inverse of the word of an
edge, so this determines the homomorphism. -/
theorem toLoops_word {a b : Quiver.FreeGroupoid (Vertex N)} (p : a ⟶ b) :
    toLoops hK hT ((cellGroupEquiv T).symm (PresentedGroup.mk _ (word.map p))) =
      (show FundamentalGroup N.S x₀ from (gaugedLoop σ).map p) := by
  refine map_eq_of_edges (E := word ⋙ SingleObj.mapHom _ _ ((toLoops hK hT).comp
    ((cellGroupEquiv T).symm.toMonoidHom.comp (PresentedGroup.mk _)))) (F := gaugedLoop σ) ?_ p
  intro a b e
  refine (congrArg (fun w => toLoops hK hT ((cellGroupEquiv T).symm (PresentedGroup.mk _ w)))
    (word_of e)).trans ?_
  have h : toCellGroup T (PresentedGroup.of (Quiver.Total.mk a b e)) =
    (stepValue T a.index b.index)⁻¹ := PresentedGroup.toGroup.of _
  refine (congrArg (toLoops hK hT) h).trans ?_
  rw [map_inv, toLoops_stepValue hK hT e, gaugedLoop_of]

/-- **The homomorphism to the fundamental group.**  For every net, every set of sides and every
gauge, the homomorphism of the proofs sends the word of a closed edge path at a site to its class
under the official homomorphism `QuiverEdgePathGroup.toFundamentalGroup`, joined to the base point
by the chosen path and the loop of the gauge. -/
theorem toLoops_eq (a : Vertex N) (p : QuiverEdgePathGroup (Cell (N := N)) a) :
    toLoops hK hT ((cellGroupEquiv T).symm (toTreePresentation _ (edges T) a p)) =
      σ a.index * basedLoop (FundamentalGroup.toPath
        (toFundamentalGroup siteMap (siteMap_cell hK) a p)) * (σ a.index)⁻¹ := by
  obtain ⟨q, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective p
  exact toLoops_word hK hT q

end Loops

end Published2.Links.PortDualComplex
