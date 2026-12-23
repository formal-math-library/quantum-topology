import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.TwoThreeStep
import Canon.Lemmas.RelativeModular.StateSum.Basic.Numbering

/-!
# 2–3 moves of complexes and 2–3 H-moves

A 2–3 move of complexes of tetrahedra knows only which vertices, edges and faces the tetrahedra
share; a 2–3 H-move takes place inside a bipyramid in a manifold. Between the complexes of two
H-triangulations the moves of complexes that take place in the manifold are the H-moves: the
vertices are the same points, the kept tetrahedra and the six outer faces of the bipyramid have the
same maps, and its five tetrahedra are numbered with one parity.

## Main definitions

* `Published2.Links.TwoThreeMove.IsLocal`: a move of complexes takes place inside the bipyramid.

## Main results

* `Published2.Links.TwoThreeMove.IsLocal.nonempty`: such a move gives a 2–3 H-move.
* `Published2.Links.TwoThreeMove.isLocal_twoThree`: the move of complexes of a 2–3 H-move is one.
* `Published2.Links.TwoThreeMove.nonempty_twoThreeHMove_iff`: the 2–3 H-moves between two
  H-triangulations are the moves of their complexes that take place inside the bipyramid.
-/

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus
open Equiv (Perm)
open scoped Manifold

noncomputable section

namespace Published2.Links.TwoThreeMove

variable {M : Type} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'} [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)} {hπ : H.tri.IsPositiveNumbering o π}
  {hπ' : H'.tri.IsPositiveNumbering o π'}

variable (μ : TetComplex.TwoThree (toTetComplex H hπ) (toTetComplex H' hπ'))

/-- The coordinates at the five vertices of the bipyramid of a point of an old tetrahedron. -/
def oldCoord (j : Fin 2) (p : Fin 4 → ℝ) (v : Fin 5) : ℝ :=
  ∑ a with TetComplex.oldPoint j a = v, p (π (μ.tet (.inr j)) (μ.order j a))

/-- The coordinates at the five vertices of the bipyramid of a point of a new tetrahedron. -/
def newCoord (i : Fin 3) (p : Fin 4 → ℝ) (v : Fin 5) : ℝ :=
  ∑ a with TetComplex.newPoint i a = v, p (π' (μ.tet' (.inr i)) (μ.order' i a))

/-- A 2–3 move from the complex of one H-triangulation of `M` to that of another **takes place
inside the bipyramid**: the vertices are the same points, the kept tetrahedra have the same maps to
`M`, the maps of the old and of the new tetrahedra agree at points with the same coordinates at the
five vertices, and the five tetrahedra are numbered with one parity. -/
structure IsLocal : Prop where
  /-- The vertices are the same points. -/
  vertexMap : ∀ v, (μ.vertexMap v : M) = v
  /-- The kept tetrahedra have the same maps. -/
  kept : ∀ (t : μ.Kept) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal (μ.tet (.inl t))))
    (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (μ.tet' (.inl t)))), (p' : Fin 4 → ℝ) = p →
      H'.tri.tetrahedronMap (μ.tet' (.inl t)) p' = H.tri.tetrahedronMap (μ.tet (.inl t)) p
  /-- The maps of the old and the new tetrahedra agree on the outer faces. -/
  outer : ∀ (j : Fin 2) (i : Fin 3)
    (p : TuraevViro.truncatedTetrahedron (H.tri.ideal (μ.tet (.inr j))))
    (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (μ.tet' (.inr i)))),
    newCoord μ i p' = oldCoord μ j p →
      H'.tri.tetrahedronMap (μ.tet' (.inr i)) p' = H.tri.tetrahedronMap (μ.tet (.inr j)) p
  /-- The five tetrahedra are numbered with one parity. -/
  sign : ∃ b, (∀ j, Perm.sign (π (μ.tet (.inr j))) = orientationSign b) ∧
    ∀ i, Perm.sign (π' (μ.tet' (.inr i))) = orientationSign b

variable (b : Bool)

/-- The tetrahedra before the move. -/
def oldTet (j : Fin 2) : H.tri.Tet := μ.tet (.inr j)

/-- The tetrahedra after the move. -/
def newTet (k : Fin 3) : H'.tri.Tet := μ.tet' (.inr ((bipyramidIndex b).symm k))

/-- The tetrahedra before the move are distinct. -/
theorem oldTet_injective : Function.Injective (oldTet μ) := fun _ _ h =>
  Sum.inr_injective (μ.tet.injective h)

/-- The tetrahedra after the move are distinct. -/
theorem newTet_injective : Function.Injective (newTet μ b) := fun _ _ h =>
  (bipyramidIndex b).symm.injective (Sum.inr_injective (μ.tet'.injective h))

/-- The order of the vertices before the move. -/
def oldOrder (j : Fin 2) : Perm (Fin 4) :=
  (exists_oldPlacing b j).choose * (μ.order j)⁻¹ * (π (oldTet μ j))⁻¹

/-- The order of the vertices after the move. -/
def newOrder (k : Fin 3) : Perm (Fin 4) :=
  (exists_newPlacing b ((bipyramidIndex b).symm k)).choose *
    (μ.order' ((bipyramidIndex b).symm k))⁻¹ * (π' (newTet μ b k))⁻¹

/-- The names of the five vertices, as a permutation. -/
def nameEquiv : Perm (Fin 5) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (bipyramidName_injective b))

/-- The five vertices of the bipyramid by their names. -/
def vertexPoint (v : Fin 5) : M := (μ.point ((nameEquiv b).symm v)).1

/-- The vertices of the move of complexes by their names. -/
theorem vertexPoint_bipyramidName (p : Fin 5) :
    vertexPoint μ b (bipyramidName b p) = (μ.point p).1 := by
  rw [vertexPoint, show bipyramidName b p = nameEquiv b p from rfl, Equiv.symm_apply_apply]

/-- The five vertices are distinct. -/
theorem vertexPoint_injective : Function.Injective (vertexPoint μ b) := fun _ _ h =>
  (nameEquiv b).symm.injective (μ.point_injective (Subtype.ext h))

/-- The name of a vertex of an old tetrahedron. -/
theorem oldLabel_order (j : Fin 2) (c : Fin 4) :
    (missedOld j).succAbove (oldOrder μ b j (π (oldTet μ j) (μ.order j c))) =
      bipyramidName b (TetComplex.oldPoint j c) := by
  rw [← (exists_oldPlacing b j).choose_spec.2 c]
  simp [oldOrder]

/-- The name of a vertex of a new tetrahedron. -/
theorem newLabel_order (i : Fin 3) (c : Fin 4) :
    (missedNew (bipyramidIndex b i)).succAbove (newOrder μ b (bipyramidIndex b i)
      (π' (μ.tet' (.inr i)) (μ.order' i c))) = bipyramidName b (TetComplex.newPoint i c) := by
  rw [← (exists_newPlacing b i).choose_spec.2 c]
  simp [newOrder, newTet]

/-- The coordinates at the five vertices by their names. -/
theorem oldCoord_eq (j : Fin 2) (p : Fin 4 → ℝ) (v : Fin 5) : oldCoord μ j p v =
    ∑ u with (missedOld j).succAbove (oldOrder μ b j u) = bipyramidName b v, p u := by
  rw [oldCoord, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv ((μ.order j).trans (π (oldTet μ j))) _ _ fun a => if_congr ?_ rfl rfl
  rw [Equiv.trans_apply, oldLabel_order, (bipyramidName_injective b).eq_iff]

/-- The coordinates at the five vertices by their names. -/
theorem newCoord_eq (k : Fin 3) (p : Fin 4 → ℝ) (v : Fin 5) :
    newCoord μ ((bipyramidIndex b).symm k) p v =
      ∑ u with (missedNew k).succAbove (newOrder μ b k u) = bipyramidName b v, p u := by
  obtain ⟨i, rfl⟩ := (bipyramidIndex b).surjective k
  rw [Equiv.symm_apply_apply, newCoord, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv ((μ.order' i).trans (π' (μ.tet' (.inr i)))) _ _ fun a =>
    if_congr ?_ rfl rfl
  rw [Equiv.trans_apply, newLabel_order, (bipyramidName_injective b).eq_iff]

/-- The corners of the old tetrahedra. -/
theorem cornerPoint_oldTet (j : Fin 2) (a : Fin 4) :
    cornerPoint H.quasiRegular (oldTet μ j) a =
      vertexPoint μ b ((missedOld j).succAbove (oldOrder μ b j a)) := by
  obtain ⟨c, rfl⟩ := ((μ.order j).trans (π (oldTet μ j))).surjective a
  rw [Equiv.trans_apply, oldLabel_order, vertexPoint_bipyramidName, ← μ.vertex_old j c]
  rfl

variable {μ} in
/-- The corners of the new tetrahedra. -/
theorem cornerPoint_newTet (hμ : ∀ v, (μ.vertexMap v : M) = v) (k : Fin 3) (a : Fin 4) :
    cornerPoint H'.quasiRegular (newTet μ b k) a =
      vertexPoint μ b ((missedNew k).succAbove (newOrder μ b k a)) := by
  obtain ⟨i, rfl⟩ := (bipyramidIndex b).surjective k
  have hi : newTet μ b (bipyramidIndex b i) = μ.tet' (.inr i) := by simp [newTet]
  obtain ⟨c, rfl⟩ := ((μ.order' i).trans (π' (μ.tet' (.inr i)))).surjective a
  rw [Equiv.trans_apply, newLabel_order, vertexPoint_bipyramidName, ← hμ, ← μ.vertex_new i c, hi]
  rfl

variable {μ b}

/-- The order of the vertices before the move is positive. -/
theorem sign_oldOrder (hb : ∀ j, Perm.sign (π (μ.tet (.inr j))) = orientationSign b) (j : Fin 2) :
    Perm.sign (oldOrder μ b j) = 1 := by
  rw [oldOrder, map_mul, map_mul, Perm.sign_inv, Perm.sign_inv, μ.sign_order, mul_one, oldTet, hb,
    (exists_oldPlacing b j).choose_spec.1, Int.units_mul_self]

/-- The signs of the orders of the vertices after the move. -/
theorem sign_newOrder (hb : ∀ i, Perm.sign (π' (μ.tet' (.inr i))) = orientationSign b)
    (k : Fin 3) : Perm.sign (newOrder μ b k) = if k = 1 then -1 else 1 := by
  rw [newOrder, map_mul, map_mul, Perm.sign_inv, Perm.sign_inv, μ.sign_order', mul_one, newTet, hb,
    (exists_newPlacing b _).choose_spec.1, mul_assoc, Int.units_mul_self, mul_one,
    Equiv.apply_symm_apply]

/-- The elements on the left of a sum are those that are not on the right. -/
def leftEquiv {A B T : Type} (e : A ⊕ B ≃ T) {S : Set T} (hS : S = Set.range fun x => e (.inr x)) :
    A ≃ {t // t ∉ S} :=
  Equiv.ofBijective (fun a => ⟨e (.inl a), by rw [hS]; rintro ⟨x, hx⟩; simp at hx⟩)
    ⟨fun a a' h => by simpa using congrArg Subtype.val h, fun ⟨t, ht⟩ => by
      obtain ⟨a | x, rfl⟩ := e.surjective t
      · exact ⟨a, rfl⟩
      · exact absurd (hS ▸ ⟨x, rfl⟩) ht⟩

variable (μ b)

/-- The tetrahedra that are kept. -/
def keep : {t : H.tri.Tet // t ∉ Set.range (oldTet μ)} ≃
    {t : H'.tri.Tet // t ∉ Set.range (newTet μ b)} :=
  (leftEquiv μ.tet (S := Set.range (oldTet μ)) rfl).symm.trans (leftEquiv μ.tet' (by
    show Set.range ((fun x => μ.tet' (.inr x)) ∘ (bipyramidIndex b).symm) = _
    rw [(bipyramidIndex b).symm.surjective.range_comp]))

/-- A kept tetrahedron is a kept tetrahedron of the move of complexes. -/
theorem exists_kept (t : {t : H.tri.Tet // t ∉ Set.range (oldTet μ)}) :
    ∃ s, t.1 = μ.tet (.inl s) ∧ (keep μ b t).1 = μ.tet' (.inl s) := by
  obtain ⟨s, rfl⟩ := (leftEquiv μ.tet (S := Set.range (oldTet μ)) rfl).surjective t
  refine ⟨s, rfl, ?_⟩
  rw [keep, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

variable {μ b}

/-- The corners of the kept tetrahedra are the same points. -/
theorem IsLocal.cornerPoint_kept (h : IsLocal μ) (s : μ.Kept) (a : Fin 4) :
    cornerPoint H'.quasiRegular (μ.tet' (.inl s)) a =
      cornerPoint H.quasiRegular (μ.tet (.inl s)) a :=
  h.kept s (simplexPoint H.quasiRegular _ ⟨_, single_mem_stdSimplex ℝ a⟩)
    (simplexPoint H'.quasiRegular _ ⟨_, single_mem_stdSimplex ℝ a⟩) rfl

/-- On the kept tetrahedra the numberings agree. -/
theorem IsLocal.numbering_kept (h : IsLocal μ) (s : μ.Kept) :
    π' (μ.tet' (.inl s)) = π (μ.tet (.inl s)) := by
  ext1 a
  refine cornerPoint_injective H'.quasiRegular _ (Eq.trans ?_ (h.cornerPoint_kept s _).symm)
  exact (congrArg Subtype.val (μ.vertex_kept s a)).trans (h.vertexMap _)

variable (μ b) in
/-- A side before the move corresponds to a side after it. -/
abbrev SideCorr (x : H.tri.Tet × Fin 4) (x' : H'.tri.Tet × Fin 4) (φ : Perm (Fin 4)) : Prop :=
  SidesCorrespond (oldTet μ) (newTet μ b) (keep μ b) (oldOrder μ b) (newOrder μ b) x x' φ

/-- The names of the vertices of the tetrahedra increase. -/
theorem strictMono_oldPoint : ∀ j, StrictMono (TetComplex.oldPoint j) := by
  unfold StrictMono
  decide

/-- The names of the vertices of the tetrahedra increase. -/
theorem strictMono_newPoint : ∀ i, StrictMono (TetComplex.newPoint i) := by
  unfold StrictMono
  decide

/-- Corresponding sides are on one kept face. -/
theorem IsLocal.face_sideCorr (h : IsLocal μ) {x : H.tri.Tet × Fin 4} {x' : H'.tri.Tet × Fin 4}
    {φ : Perm (Fin 4)} (hx : SideCorr μ b x x' φ) :
    ∃ y, faceAt H.tri x = μ.face (.inl y) ∧ faceAt H'.tri x' = μ.face' (.inl y) := by
  obtain ⟨t, v⟩ := x
  obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, rfl, h1, h2, h3, -, -⟩ := hx
  · obtain ⟨s, hs, hs'⟩ := exists_kept μ b ⟨t, ht⟩
    dsimp only at hs
    subst hs
    rw [hs']
    obtain ⟨y, hy, hy'⟩ := μ.face_kept s ((π (μ.tet (.inl s))).symm v)
    refine ⟨y, by simpa [faceOf_toTetComplex] using hy, ?_⟩
    rw [faceOf_toTetComplex, h.numbering_kept] at hy'
    simpa using hy'
  · obtain ⟨t', v'⟩ := x'
    obtain rfl : t' = newTet μ b k := h2
    obtain ⟨c, rfl⟩ := ((μ.order j).trans (π (oldTet μ j))).surjective v
    obtain ⟨i, rfl⟩ := (bipyramidIndex b).surjective k
    have hi : newTet μ b (bipyramidIndex b i) = μ.tet' (.inr i) := by simp [newTet]
    obtain ⟨a, rfl⟩ := ((μ.order' i).trans (π' (μ.tet' (.inr i)))).surjective v'
    simp only [Equiv.trans_apply] at h1 h3
    rw [oldLabel_order] at h1
    rw [newLabel_order] at h3
    have hold := μ.face_old j c
    have hnew := μ.face_new i a
    rw [TetComplex.oldFace_eq_map] at hold
    rw [TetComplex.newFace_eq_map] at hnew
    have hpole : ∀ k : Fin 3, missedNew k ≠ 0 ∧ missedNew k ≠ 4 := by decide
    rcases oldFace_cases b j c with ⟨h4, -⟩ | ⟨q, hq, hq'⟩
    · rw [h1] at h4
      exact absurd h4 (not_or.2 (hpole _))
    rcases newFace_cases b i a with ⟨j', q', hF, hj, hq''⟩ | ⟨-, l, -, hl, -⟩
    · obtain rfl : j = j' := (show Function.Injective missedOld by decide) (h3.symm.trans hj)
      obtain rfl : q = q' := (show Function.Injective outerPoint by decide)
        (bipyramidName_injective b ((hq' ▸ h1).trans hq''.symm))
      rw [hq] at hold
      rw [hF] at hnew
      refine ⟨μ.outer j q, hold, ?_⟩
      rw [hi]
      exact hnew
    · exact absurd (hl.symm.trans h3) (missedOld_ne_missedNew _ _).symm

/-- The map of vertices of corresponding sides carries the opposite vertex to the opposite one. -/
theorem apply_sideCorr {x : H.tri.Tet × Fin 4} {x' : H'.tri.Tet × Fin 4} {φ : Perm (Fin 4)}
    (hx : SideCorr μ b x x' φ) : φ x.2 = x'.2 := by
  obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, -, -, -, -, h4, -⟩ := hx
  · rfl
  · exact h4

/-- Corresponding vertices of corresponding sides are one point. -/
theorem IsLocal.cornerPoint_sideCorr (h : IsLocal μ) {x : H.tri.Tet × Fin 4}
    {x' : H'.tri.Tet × Fin 4} {φ : Perm (Fin 4)} (hx : SideCorr μ b x x' φ) {v : Fin 4}
    (hv : v ≠ x.2) :
    cornerPoint H'.quasiRegular x'.1 (φ v) = cornerPoint H.quasiRegular x.1 v := by
  obtain ⟨t, u⟩ := x
  obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, h1, -, h2, -, -, h5⟩ := hx
  · obtain ⟨s, hs, hs'⟩ := exists_kept μ b ⟨t, ht⟩
    dsimp only at hs
    subst hs
    rw [hs']
    exact h.cornerPoint_kept s v
  · rw [h1, h2, cornerPoint_newTet b h.vertexMap, cornerPoint_oldTet μ b, h5 v hv]

/-- Corresponding edges of corresponding sides are one edge. -/
theorem IsLocal.edgeOf_sideCorr (h : IsLocal μ) {x : H.tri.Tet × Fin 4}
    {x' : H'.tri.Tet × Fin 4} {φ : Perm (Fin 4)} (hx : SideCorr μ b x x' φ) {v w : Fin 4}
    (hvw : v ≠ w) (hv : v ≠ x.2) (hw : w ≠ x.2) :
    edgeOf H'.tri x'.1 (φ v) (φ w) = μ.edgeMap (.inl (edgeOf H.tri x.1 v w)) := by
  obtain ⟨t, u⟩ := x
  obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, rfl, -, h2, -, -, h5⟩ := hx
  · obtain ⟨s, hs, hs'⟩ := exists_kept μ b ⟨t, ht⟩
    dsimp only at hs
    subst hs
    rw [hs']
    have he : edgeOf H'.tri _ (π' (μ.tet' (.inl s)) _) (π' (μ.tet' (.inl s)) _) =
        μ.edgeMap (.inl (edgeOf H.tri _ (π (μ.tet (.inl s)) _) (π (μ.tet (.inl s)) _))) :=
      μ.edge_kept s ((π (μ.tet (.inl s))).symm v) ((π (μ.tet (.inl s))).symm w)
        ((Equiv.injective _).ne hvw)
    rw [h.numbering_kept] at he
    simpa using he
  · obtain ⟨t', v'⟩ := x'
    obtain rfl : t' = newTet μ b k := h2
    obtain ⟨i, rfl⟩ := (bipyramidIndex b).surjective k
    have hi : newTet μ b (bipyramidIndex b i) = μ.tet' (.inr i) := by simp [newTet]
    obtain ⟨c, rfl⟩ := ((μ.order j).trans (π (oldTet μ j))).surjective v
    obtain ⟨d, rfl⟩ := ((μ.order j).trans (π (oldTet μ j))).surjective w
    have key : ∀ c : Fin 4, ((μ.order j).trans (π (oldTet μ j))) c ≠ u → ∃ a,
        φ ((μ.order j).trans (π (oldTet μ j)) c) = π' (μ.tet' (.inr i)) (μ.order' i a) ∧
          TetComplex.newPoint i a = TetComplex.oldPoint j c := fun c hc => by
      obtain ⟨a, ha⟩ := ((μ.order' i).trans (π' (μ.tet' (.inr i)))).surjective
        (φ ((μ.order j).trans (π (oldTet μ j)) c))
      have := h5 _ hc
      rw [← ha] at this
      simp only [Equiv.trans_apply] at this
      rw [oldLabel_order, newLabel_order] at this
      exact ⟨a, ha.symm, bipyramidName_injective b this⟩
    obtain ⟨a, ha, ha'⟩ := key c hv
    obtain ⟨e, he, he'⟩ := key d hw
    have hcd : c ≠ d := fun e => hvw (congrArg _ e)
    have key' : ∀ c d a e, c < d → TetComplex.newPoint i a = TetComplex.oldPoint j c →
        TetComplex.newPoint i e = TetComplex.oldPoint j d →
        edgeOf H'.tri (μ.tet' (.inr i)) (π' _ (μ.order' i a)) (π' _ (μ.order' i e)) =
          μ.edgeMap (.inl (edgeOf H.tri (oldTet μ j) (π _ (μ.order j c)) (π _ (μ.order j d)))) :=
      fun c d a e hlt ha he => (μ.edge_new i a e ((strictMono_newPoint i).lt_iff_lt.1 (by
        rw [ha, he]
        exact strictMono_oldPoint j hlt))).trans
          (((μ.edge_old j c d hlt).trans (by rw [ha, he])).symm)
    rw [ha, he, hi]
    rcases lt_or_gt_of_ne hcd with hlt | hlt
    · exact key' c d a e hlt ha' he'
    · rw [edgeOf_swap, edgeOf_swap (T := H.tri)]
      exact key' d c e a hlt he' ha'

/-- A side after the move corresponds to one side before it. -/
theorem sideCorr_injective {x y : H.tri.Tet × Fin 4} {x' : H'.tri.Tet × Fin 4}
    {φ ψ : Perm (Fin 4)} (hx : SideCorr μ b x x' φ) (hy : SideCorr μ b y x' ψ) : x = y := by
  obtain ⟨hx', rfl, -⟩ | ⟨j, k, h1, h2, h3, h4, -, -⟩ := hx <;>
    obtain ⟨hy', hxy, -⟩ | ⟨j', k', h1', h2', h3', h4', -, -⟩ := hy
  · have := (keep μ b).injective (Subtype.ext (congrArg Prod.fst hxy))
    exact Prod.ext (congrArg Subtype.val this) (Prod.ext_iff.1 hxy).2
  · exact absurd ⟨k', h3'.symm⟩ (keep μ b ⟨x.1, hx'⟩).2
  · rw [hxy] at h3
    exact absurd ⟨k, h3.symm⟩ (keep μ b ⟨y.1, hy'⟩).2
  · obtain rfl : k = k' := newTet_injective μ b (h3.symm.trans h3')
    obtain rfl : j = j' := (show Function.Injective missedOld by decide) (h4.symm.trans h4')
    exact Prod.ext (h1.trans h1'.symm)
      ((oldOrder μ b j).injective (Fin.succAbove_right_injective (h2.trans h2'.symm)))

/-- The side of an old tetrahedron opposite to a pole is on the face that disappears. -/
theorem faceAt_of_isPole {j : Fin 2} {a : Fin 4}
    (h : IsPole ((missedOld j).succAbove (oldOrder μ b j a))) :
    faceAt H.tri (oldTet μ j, a) = μ.face (.inr ()) := by
  obtain ⟨c, rfl⟩ := ((μ.order j).trans (π (oldTet μ j))).surjective a
  simp only [Equiv.trans_apply] at h
  rw [oldLabel_order] at h
  have hold := μ.face_old j c
  rw [TetComplex.oldFace_eq_map] at hold
  rcases oldFace_cases b j c with ⟨-, hF⟩ | ⟨q, -, hq⟩
  · rw [hF] at hold
    exact hold
  · rw [hq] at h
    exact absurd h (bipyramidName_outerPoint b q)

/-- The side of a new tetrahedron inside the bipyramid is on one of the three new faces. -/
theorem exists_faceAt_newTet {k l : Fin 3} {a : Fin 4}
    (h : (missedNew k).succAbove (newOrder μ b k a) = missedNew l) :
    ∃ q, faceAt H'.tri (newTet μ b k, a) = μ.face' (.inr q) ∧
      ((k = bipyramidIndex b (innerPair q).1 ∧ l = bipyramidIndex b (innerPair q).2) ∨
        (l = bipyramidIndex b (innerPair q).1 ∧ k = bipyramidIndex b (innerPair q).2)) := by
  obtain ⟨i, rfl⟩ := (bipyramidIndex b).surjective k
  have hi : newTet μ b (bipyramidIndex b i) = μ.tet' (.inr i) := by simp [newTet]
  obtain ⟨c, rfl⟩ := ((μ.order' i).trans (π' (μ.tet' (.inr i)))).surjective a
  simp only [Equiv.trans_apply] at h
  rw [newLabel_order] at h
  have hnew := μ.face_new i c
  rw [TetComplex.newFace_eq_map] at hnew
  rcases newFace_cases b i c with ⟨j, q, -, hj, -⟩ | ⟨q, l', hF, hl, hq⟩
  · exact absurd (hj.symm.trans h) (missedOld_ne_missedNew _ _)
  · obtain rfl : l = l' := (show Function.Injective missedNew by decide) (h.symm.trans hl)
    rw [hF] at hnew
    refine ⟨q, ?_, hq⟩
    rw [hi]
    exact hnew

/-- Names of vertices of old tetrahedra are those of their points. -/
theorem oldLabel_eq_of_cornerPoint_eq {j j' : Fin 2} {a a' : Fin 4}
    (h : cornerPoint H.quasiRegular (oldTet μ j) a = cornerPoint H.quasiRegular (oldTet μ j') a') :
    (missedOld j).succAbove (oldOrder μ b j a) = (missedOld j').succAbove (oldOrder μ b j' a') := by
  rw [cornerPoint_oldTet μ b, cornerPoint_oldTet μ b] at h
  exact vertexPoint_injective μ b h

/-- Names of vertices of new tetrahedra are those of their points. -/
theorem IsLocal.newLabel_eq_of_cornerPoint_eq (hμ : IsLocal μ) {k k' : Fin 3} {a a' : Fin 4}
    (h : cornerPoint H'.quasiRegular (newTet μ b k) a =
      cornerPoint H'.quasiRegular (newTet μ b k') a') :
    (missedNew k).succAbove (newOrder μ b k a) = (missedNew k').succAbove (newOrder μ b k' a') := by
  rw [cornerPoint_newTet b hμ.vertexMap, cornerPoint_newTet b hμ.vertexMap] at h
  exact vertexPoint_injective μ b h

/-- The kept tetrahedra have the same maps. -/
theorem IsLocal.map_keep (h : IsLocal μ) (t : {t : H.tri.Tet // t ∉ Set.range (oldTet μ)})
    (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
    (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (keep μ b t)))
    (hp : (p' : Fin 4 → ℝ) = p) :
    H'.tri.tetrahedronMap (keep μ b t) p' = H.tri.tetrahedronMap t p := by
  obtain ⟨s, hs, hs'⟩ := exists_kept μ b t
  have key : ∀ (t : H.tri.Tet) (t' : H'.tri.Tet), t = μ.tet (.inl s) → t' = μ.tet' (.inl s) →
      ∀ (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
        (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal t')), (p' : Fin 4 → ℝ) = p →
        H'.tri.tetrahedronMap t' p' = H.tri.tetrahedronMap t p := by
    rintro _ _ rfl rfl p p' hp
    exact h.kept s p p' hp
  exact key _ _ hs hs' p p' hp

/-- The poles among the vertices of a new tetrahedron, in increasing order, are `1` and `3`. -/
theorem newPoint_of_isPole : ∀ (b : Bool) (i : Fin 3) (a c : Fin 4), a < c →
    IsPole (bipyramidName b (TetComplex.newPoint i a)) →
      IsPole (bipyramidName b (TetComplex.newPoint i c)) →
        TetComplex.newPoint i a = 1 ∧ TetComplex.newPoint i c = 3 := by
  unfold IsPole
  decide +kernel

/-- A move of complexes that takes place inside the bipyramid gives a 2–3 H-move. -/
theorem IsLocal.nonempty (h : IsLocal μ) : Nonempty (TwoThreeHMove H H') := by
  obtain ⟨b, hb, hb'⟩ := h.sign
  refine ⟨{
    oldTet := oldTet μ
    oldTet_injective := oldTet_injective μ
    newTet := newTet μ b
    newTet_injective := newTet_injective μ b
    keep := keep μ b
    oldOrder := oldOrder μ b
    sign_oldOrder := sign_oldOrder hb
    newOrder := newOrder μ b
    sign_newOrder := sign_newOrder hb'
    glue_old := ?_
    glue_new := ?_
    glue_outer := ?_
    ideal_keep := fun t a => iff_of_false (H'.quasiRegular.1 _ _) (H.quasiRegular.1 _ _)
    ideal_bipyramid := fun j a k a' _ =>
      iff_of_false (H'.quasiRegular.1 _ _) (H.quasiRegular.1 _ _)
    map_keep := ?_
    map_outer := ?_
    link_iff := ?_
    axis_notMem := ?_ }⟩
  · intro a ha
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (show (4 : Fin 5) ≠ missedOld 1 by decide)
    obtain ⟨a', rfl⟩ := (oldOrder μ b 1).surjective z
    have hface : faceAt H.tri (oldTet μ 1, a') = faceAt H.tri (oldTet μ 0, a) :=
      (faceAt_of_isPole (Or.inr hz)).trans (faceAt_of_isPole (Or.inl ha)).symm
    rcases eq_or_eq_neighbourSide_of_faceAt_eq hface with e | e
    · exact absurd (oldTet_injective μ (congrArg Prod.fst e)) (by decide)
    · refine ⟨congrArg Prod.fst e.symm, fun v hv => oldLabel_eq_of_cornerPoint_eq ?_⟩
      have := cornerPoint_neighbourSide H.quasiRegular (t := oldTet μ 0) hv
      rwa [← e] at this
  · intro k l hkl a ha
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq
      ((show Function.Injective missedNew by decide).ne hkl)
    obtain ⟨a', rfl⟩ := (newOrder μ b l).surjective z
    obtain ⟨q, hq, hq'⟩ := exists_faceAt_newTet ha
    obtain ⟨r, hr, hr'⟩ := exists_faceAt_newTet hz
    obtain rfl : q = r := by
      revert hq' hr'
      clear * -
      revert b q r k l
      decide
    rcases eq_or_eq_neighbourSide_of_faceAt_eq (hr.trans hq.symm) with e | e
    · exact absurd (newTet_injective μ b (congrArg Prod.fst e)) hkl.symm
    · refine ⟨congrArg Prod.fst e.symm, fun v hv => h.newLabel_eq_of_cornerPoint_eq ?_⟩
      have := cornerPoint_neighbourSide H'.quasiRegular (t := newTet μ b k) hv
      rwa [← e] at this
  · intro x x' φ hx y' ψ hy
    obtain ⟨f, hf, hf'⟩ := h.face_sideCorr hx
    obtain ⟨g, hg, hg'⟩ := h.face_sideCorr hy
    rw [faceAt_neighbourSide, hf] at hg
    obtain rfl : f = g := Sum.inl_injective (μ.face.injective hg)
    rcases eq_or_eq_neighbourSide_of_faceAt_eq (hg'.trans hf'.symm) with e | e
    · exact absurd (sideCorr_injective (e ▸ hy) hx) (H.tri.neighbourSide_ne _ _)
    · refine ⟨e.symm, Equiv.ext fun w => ?_⟩
      obtain ⟨v, rfl⟩ := φ.surjective w
      refine Eq.trans ?_ (show ψ (H.tri.gluingPerm x.1 x.2 v) = _ by simp)
      by_cases hv : v = x.2
      · subst hv
        rw [apply_sideCorr hx, gluingPerm_apply_self, gluingPerm_apply_self, ← e,
          apply_sideCorr hy]
      · have hne : φ v ≠ x'.2 := fun e => hv (φ.injective (e.trans (apply_sideCorr hx).symm))
        have hne' : H.tri.gluingPerm x.1 x.2 v ≠ (H.tri.neighbourSide x.1 x.2).2 := fun e =>
          hv ((H.tri.gluingPerm x.1 x.2).injective (e.trans (gluingPerm_apply_self ..).symm))
        have h1 := cornerPoint_neighbourSide H'.quasiRegular (t := x'.1) hne
        rw [← e] at h1
        refine cornerPoint_injective H'.quasiRegular y'.1 (h1.trans ?_)
        rw [h.cornerPoint_sideCorr hx hv, h.cornerPoint_sideCorr hy hne',
          cornerPoint_neighbourSide H.quasiRegular hv]
  · exact h.map_keep
  · intro x x' φ hx p p' hp hpp'
    obtain ⟨t, u⟩ := x
    obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, rfl, h1, h2, h3, h4, h5⟩ := hx
    · exact h.map_keep (b := b) ⟨t, ht⟩ p p' (funext hpp' : (p' : Fin 4 → ℝ) = p)
    · obtain ⟨t', u'⟩ := x'
      obtain rfl : t' = newTet μ b k := h2
      refine h.outer j _ p p' (funext fun v => ?_)
      rw [newCoord_eq μ b, oldCoord_eq μ b]
      simp only [Finset.sum_filter]
      rw [← Equiv.sum_comp φ]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hpp']
      by_cases hw : w = u
      · rw [hw, show (p : Fin 4 → ℝ) u = 0 from hp, ite_self, ite_self]
      · rw [h5 w hw]
  · intro x x' φ hx s s' hs hs'
    obtain ⟨v, w, hvw, hsv⟩ := Finset.card_eq_two.1 s.2
    have hv : v ≠ x.2 := fun e => hs (by simp [hsv, e])
    have hw : w ≠ x.2 := fun e => hs (by simp [hsv, e])
    obtain rfl : s = ⟨{v, w}, Finset.card_pair hvw⟩ := Subtype.ext hsv
    obtain rfl : s' = ⟨{φ v, φ w}, Finset.card_pair (φ.injective.ne hvw)⟩ :=
      Subtype.ext (hs'.trans (by simp [Finset.image_insert]))
    rw [← edgeOf_eq hvw, ← edgeOf_eq (φ.injective.ne hvw), h.edgeOf_sideCorr hx hvw hv hw]
    exact μ.link_kept _
  · intro k a c hac ha hc
    rw [← edgeOf_eq hac]
    obtain ⟨i, rfl⟩ := (bipyramidIndex b).surjective k
    have hi : newTet μ b (bipyramidIndex b i) = μ.tet' (.inr i) := by simp [newTet]
    have key : ∀ a c : Fin 4, a < c → IsPole (bipyramidName b (TetComplex.newPoint i a)) →
        IsPole (bipyramidName b (TetComplex.newPoint i c)) → edgeOf H'.tri (μ.tet' (.inr i))
          (π' (μ.tet' (.inr i)) (μ.order' i a)) (π' (μ.tet' (.inr i)) (μ.order' i c)) ∉
            H'.linkEdges := fun a c hlt ha hc => by
      have hac : TetComplex.newPoint i a = 1 ∧ TetComplex.newPoint i c = 3 :=
        newPoint_of_isPole b i a c hlt ha hc
      rw [show edgeOf H'.tri _ _ _ = _ from μ.edge_new i a c hlt, hac.1, hac.2, μ.span_axis]
      exact μ.axis_notMem
    obtain ⟨c, rfl⟩ := ((μ.order' i).trans (π' (μ.tet' (.inr i)))).surjective c
    obtain ⟨a, rfl⟩ := ((μ.order' i).trans (π' (μ.tet' (.inr i)))).surjective a
    simp only [Equiv.trans_apply] at ha hc ⊢
    rw [newLabel_order] at ha hc
    rw [hi]
    rcases lt_or_gt_of_ne (fun e => hac (congrArg _ e) : a ≠ c) with hlt | hlt
    · exact key a c hlt ha hc
    · rw [edgeOf_swap]
      exact key c a hlt hc ha

variable (m : TwoThreeHMove H H') (hkeep : ∀ t, π' (m.keep t).1 = π t.1)
  (hold : ∀ j, Perm.sign (π (m.oldTet j)) = orientationSign b)
  (hnew : ∀ k, Perm.sign (π' (m.newTet k)) = orientationSign b)

/-- The coordinates of a point of an old tetrahedron of a 2–3 H-move. -/
theorem oldCoord_twoThree (j : Fin 2) (p : Fin 4 → ℝ) (v : Fin 5) :
    oldCoord (m.twoThree hπ hπ' hkeep b hold hnew) j p v =
      ∑ u with m.oldLabel j u = bipyramidName b v, p u := by
  have h : oldOrder (m.twoThree hπ hπ' hkeep b hold hnew) b j = m.oldOrder j := by
    show _ * ((π (m.oldTet j))⁻¹ * (m.oldOrder j)⁻¹ * _)⁻¹ * (π (m.oldTet j))⁻¹ = _
    group
  rw [oldCoord_eq _ b, h]
  rfl

/-- The coordinates of a point of a new tetrahedron of a 2–3 H-move. -/
theorem newCoord_twoThree (i : Fin 3) (p : Fin 4 → ℝ) (v : Fin 5) :
    newCoord (m.twoThree hπ hπ' hkeep b hold hnew) i p v =
      ∑ u with m.newLabel (bipyramidIndex b i) u = bipyramidName b v, p u := by
  have h : ∀ k, newOrder (m.twoThree hπ hπ' hkeep b hold hnew) b k = m.newOrder k := fun k => by
    refine Eq.trans ?_ (congrArg m.newOrder ((bipyramidIndex b).apply_symm_apply k))
    set l := bipyramidIndex b ((bipyramidIndex b).symm k)
    show _ * ((π' (m.newTet l))⁻¹ * (m.newOrder l)⁻¹ * _)⁻¹ * (π' (m.newTet l))⁻¹ = _
    group
  have := newCoord_eq (m.twoThree hπ hπ' hkeep b hold hnew) b (bipyramidIndex b i) p v
  rw [h, Equiv.symm_apply_apply] at this
  exact this

/-- The coordinate at a vertex. -/
theorem sum_label {f : Fin 4 → Fin 5} (hf : Function.Injective f) (p : Fin 4 → ℝ) (u : Fin 4) :
    ∑ w with f w = f u, p w = p u := by
  simp [hf.eq_iff, Finset.sum_filter]

/-- The coordinate at a point that is not a vertex. -/
theorem sum_label_eq_zero {f : Fin 4 → Fin 5} (p : Fin 4 → ℝ) {v : Fin 5} (hv : ∀ w, f w ≠ v) :
    ∑ w with f w = v, p w = 0 := by
  simp [hv]

/-- The move of complexes of a 2–3 H-move takes place inside the bipyramid. -/
theorem isLocal_twoThree : IsLocal (m.twoThree hπ hπ' hkeep b hold hnew) where
  vertexMap _ := rfl
  kept t p p' h := m.map_keep t p p' h
  outer j i p p' h := by
    set k := bipyramidIndex b i with hk
    have key : ∀ v, ∑ u with m.newLabel k u = v, (p' : Fin 4 → ℝ) u =
        ∑ u with m.oldLabel j u = v, (p : Fin 4 → ℝ) u := fun v => by
      obtain ⟨v, rfl⟩ := (nameEquiv b).surjective v
      have := congrFun h v
      rwa [newCoord_twoThree, oldCoord_twoThree] at this
    have ha := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
    have hp : (p : Fin 4 → ℝ) (m.oldVertex j (missedNew k)) = 0 := by
      rw [← sum_label (m.oldLabel_injective j) p, ha, ← key]
      exact sum_label_eq_zero _ (m.newLabel_ne k)
    refine m.map_outer _ _ _ (m.sideCorr_outer ha) p p' hp fun a => ?_
    refine (sum_label (m.newLabel_injective k) p' _).symm.trans ((key _).trans ?_)
    by_cases h' : a = m.oldVertex j (missedNew k)
    · rw [h', m.newLabel_outerMap, ha, Equiv.swap_apply_right, hp]
      exact sum_label_eq_zero _ (m.oldLabel_ne j)
    · rw [m.newLabel_outerMap_of_ne ha h', sum_label (m.oldLabel_injective j)]
  sign := ⟨b, hold, fun i => hnew (bipyramidIndex b i)⟩

/-- **2–3 H-moves are the 2–3 moves of complexes inside the bipyramid.** For a positive numbering
`π` of the tetrahedra before the move there is an H-move to another H-triangulation exactly if, for
some positive numbering `π'` of its tetrahedra, there is a move from the complex of the first to
that of the second that takes place inside the bipyramid. -/
theorem nonempty_twoThreeHMove_iff (hπ : H.tri.IsPositiveNumbering o π) :
    Nonempty (TwoThreeHMove H H') ↔ ∃ (π' : H'.tri.Tet → Perm (Fin 4))
      (hπ' : H'.tri.IsPositiveNumbering o π')
      (μ : TetComplex.TwoThree (toTetComplex H hπ) (toTetComplex H' hπ')), IsLocal μ := by
  refine ⟨fun ⟨m⟩ => ?_, fun ⟨π', hπ', μ, h⟩ => h.nonempty⟩
  obtain ⟨π₁, hπ₁⟩ := H'.exists_isPositiveNumbering o
  obtain ⟨π', hπ', hkeep, hnew⟩ := m.exists_adapted_numbering hπ hπ₁
  obtain ⟨b, hb⟩ : ∃ b, Perm.sign (π (m.oldTet 0)) = orientationSign b := by
    rcases Int.units_eq_one_or (Perm.sign (π (m.oldTet 0))) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  exact ⟨π', hπ', _, isLocal_twoThree m hkeep
    (fun j => ((hnew j 0).symm.trans (hnew 0 0)).trans hb) fun k => (hnew 0 k).trans hb⟩

end Published2.Links.TwoThreeMove

end
