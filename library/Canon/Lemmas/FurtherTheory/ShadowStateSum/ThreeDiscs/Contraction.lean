/-
The vertex-and-edge factor of three discs on a circle.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameIndependence
import Canon.Lemmas.FurtherTheory.ShadowStateSum.ThreeDiscs.Frame

/-!
# The contraction round the circle

On three discs with a common boundary circle the contraction of a colouring is a trace round the
circle: the dimension of the multiplicity space of the three colours.

## Main results

* `FurtherTheory.ThreeDiscs.germLeg_eq`: the legs along the circle.
* `FurtherTheory.ThreeDiscs.vertexEdgeFactor_eq_finrank`: the factor.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set Geometry
  Geometry.SimplicialComplex SpineModels FurtherTheory.ShadowFrames

noncomputable section

namespace FurtherTheory.ThreeDiscs

universe w v u

/-- A colouring of the discs has one colour in each corner. -/
theorem eq_of_sameCorner {ι : Type*} {col : Finset (Fin 5 → ℝ) → ι}
    (hcol : ∀ s ∈ threeDiscs.faces, ∀ t ∈ threeDiscs.faces, s.card = 3 → t.card = 3 →
      discOf s = discOf t → col s = col t) (u : Fin 5 → ℝ) (s t : Finset (Fin 5 → ℝ))
    (h : threeDiscs.SameCorner u s t) : col s = col t := by
  have apex : ∀ t ∈ threeDiscs.faces, corner 4 ∈ t → corner 3 ∉ t := fun t ht h4 h3 => by
    obtain ⟨a, ha, rfl⟩ := mem_faces.1 ht
    simp only [Finset.mem_image, corner_injective.eq_iff, exists_eq_right] at h4 h3
    exact ha.2.2 ⟨h3, h4⟩
  induction h with
  | refl => rfl
  | @tail b c _ h ih =>
    obtain ⟨hs, ht, hs3, ht3, z, hz, huz, hn⟩ := h
    refine ih.trans (hcol b hs c ht hs3 ht3 ?_)
    have hu : u ∈ b ∧ u ∈ c := Finset.mem_inter.1 (hz ▸ Finset.mem_insert_self _ _)
    have hz' : z ∈ b ∧ z ∈ c := Finset.mem_inter.1 (hz ▸ by simp)
    obtain ⟨q, hq, hq'⟩ : ∃ q ∈ ({3, 4} : Finset (Fin 5)), corner q ∈ b ∧ corner q ∈ c := by
      obtain ⟨S, -, rfl⟩ := mem_faces.1 hs
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz'.1
      rcases (by decide +kernel : ∀ i j : Fin 5, i ≠ j → ¬(i ≠ j ∧ i ∈ circle ∧ j ∈ circle) →
        i ∈ ({3, 4} : Finset (Fin 5)) ∨ j ∈ ({3, 4} : Finset (Fin 5))) i j
          (fun h => huz (h ▸ rfl)) (isSingularEdge_corner.not.1 hn) with h | h
      exacts [⟨i, h, hu⟩, ⟨j, h, hz'⟩]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    obtain rfl | rfl := hq
    · rw [discOf, discOf, if_pos hq'.1, if_pos hq'.2]
    · rw [discOf, discOf, if_neg (apex b hs hq'.1), if_neg (apex c ht hq'.2), if_pos hq'.1,
        if_pos hq'.2]

/-- The edges of the circle, each with its first end. -/
def edge (i : Fin 3) : FirstEnds frame :=
  ⟨(corner (i.castAdd 2), corner (next (i.castAdd 2))),
    isSingularEdge_corner.2 ((by decide +kernel : ∀ i : Fin 3, i.castAdd 2 ≠ next (i.castAdd 2) ∧
      i.castAdd 2 ∈ circle ∧ next (i.castAdd 2) ∈ circle) i),
    by simp [frame, label_corner]⟩

theorem edge_surjective : Function.Surjective edge := by
  rintro ⟨⟨w, x⟩, h, hf⟩
  obtain ⟨a, b, rfl, rfl⟩ := exists_corner_of_isSingularEdge h
  obtain rfl : b = next a := by simpa [frame, label_corner] using hf
  obtain ⟨i, rfl⟩ := (by decide +kernel : ∀ a ∈ circle, ∃ i : Fin 3, i.castAdd 2 = a) a
    (isSingularEdge_corner.1 h).2.1
  exact ⟨i, rfl⟩

/-- The points of the circle as nodes. -/
def node (i : Fin 3) : Nodes threeDiscs :=
  .inl ⟨corner (i.castAdd 2),
    ncard_branches ((by decide +kernel : ∀ i : Fin 3, i.castAdd 2 ∈ circle) i)⟩

theorem node_surjective : Function.Surjective node := by
  rintro (⟨w, h⟩ | ⟨w, h⟩) <;> obtain ⟨a, ha, rfl⟩ := exists_corner_of_ncard (by rw [h]; decide)
  · obtain ⟨i, rfl⟩ := (by decide +kernel : ∀ a ∈ circle, ∃ i : Fin 3, i.castAdd 2 = a) a ha
    exact ⟨i, rfl⟩
  · rw [ncard_branches ha] at h
    exact absurd h (by decide)

variable {ι : Type*} {ε : threeDiscs.RegionOrientation} {col : Finset (Fin 5 → ℝ) → ι}

/-- The legs at two edges of the circle that follow one another are the same. -/
theorem germLeg_next (hcol : ∀ u s t, threeDiscs.SameCorner u s t → col s = col t) {a : Fin 5}
    (ha : a ∈ circle) (j : Fin 3) :
    germLeg ε col (corner (next a)) (corner (next (next a)))
      (corner (third (next a) (next (next a)) j)) =
        germLeg ε col (corner a) (corner (next a)) (corner (third a (next a) j)) := by
  obtain ⟨hb, h3, hr, hf⟩ := (by decide +kernel : ∀ a ∈ circle, ∀ j,
    next a ∈ circle ∧ next (next (next a)) = a ∧ third (next a) a j.rev = third a (next a) j ∧
      IsTriple a (next a) (third a (next a) j)) a ha j
  have h := germLeg_pairNumbering ε frame hcol (ncard_branches hb) j
  simp only [frame, label_corner, Matrix.cons_val_zero, Matrix.cons_val_one, h3, hr] at h
  rw [germLeg_swap ε col (isOrderedFace_corner.2 hf)] at h
  exact Prod.ext (congrArg Prod.fst h).symm (Bool.not_inj (congrArg Prod.snd h).symm)

/-- The three legs at an edge of the circle are the same all round. -/
theorem germLeg_eq (hcol : ∀ u s t, threeDiscs.SameCorner u s t → col s = col t) (i j : Fin 3) :
    germLeg ε col (edge i).1.1 (edge i).1.2 (frame.side (edge i).1.1 (edge i).1.2 j) =
      germLeg ε col (corner 0) (corner 1) (corner (![2, 3, 4] j)) := by
  have h0 := germLeg_next (ε := ε) hcol (a := 0) (by decide) j
  have h1 := germLeg_next (ε := ε) hcol (a := 1) (by decide) j
  simp only [edge, frame, label_corner]
  fin_cases i
  · rfl
  · exact h0
  · exact h1.trans h0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k}

/-- The pairing of vectors moved to equal legs. -/
theorem multiplicityPairing_recast {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y')
    (hz : z = z') (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V (recast V f : multiplicitySpace V x' y' z') (recast V g) =
      multiplicityPairing k θ V f g := by
  subst hx hy hz
  rw [recast_self, recast_self]

/-- The value at a vertex of valence two whose first edge starts there and whose second edge ends
there, with opposite listings at the ends of the latter. -/
theorem pairValueOf_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {F : T.GermFrame} {col : Finset E → ι}
    (u : ∀ e, firstSpace V ε F col e) (u' : ∀ e, secondSpace V ε F col e) (e e' : FirstEnds F)
    (h : e'.1.2 = e.1.1) (h0 : F.pairNumbering e.1.1 0 = e.1.2)
    (h1 : F.pairNumbering e.1.1 1 = e'.1.1)
    (hs : F.side e'.1.2 e'.1.1 =
      ![F.side e'.1.1 e'.1.2 2, F.side e'.1.1 e'.1.2 1, F.side e'.1.1 e'.1.2 0])
    (hl : ∀ j, germLeg ε col e'.1.1 e'.1.2 (F.side e'.1.1 e'.1.2 j) =
      germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 j)) :
    pairValueOf k θ V ε F col (germVectorOf k V r ε F col u u') e.1.1 =
      multiplicityPairing k θ V (u e) (recast V (u' e')) := by
  have key : ∀ (vec : ∀ w x, germSpace V ε F col w x) (w x x' : E),
      F.pairNumbering w 0 = x → F.pairNumbering w 1 = x' →
        pairValueOf k θ V ε F col vec w =
          multiplicityPairing k θ V (vec w x) (recast V (vec w x')) := by
    rintro vec w _ _ rfl rfl
    rfl
  rw [key _ _ _ _ h0 h1]
  obtain ⟨⟨w, x⟩, he⟩ := e
  obtain ⟨⟨x', w'⟩, he'⟩ := e'
  obtain rfl : w' = w := h
  dsimp only at *
  have hn : ¬(T.IsSingularEdge w' x' ∧ F.isFirst w' x') := fun h' =>
    (F.isFirst_spec _ _ he'.1).1 he'.2 h'.2
  have hsw : ∀ j, germLeg ε col w' x' (F.side x' w' j) =
      negLeg (germLeg ε col x' w' (F.side x' w' j)) := fun j =>
    germLeg_swap ε col (isOrderedFace_side F he'.1 j)
  congr 1
  · rw [germVectorOf, dif_pos he]
  · rw [germVectorOf, dif_neg hn, dif_pos he', relist, if_pos hs]
    rw [recast_recast, recast_recast]
    all_goals simp [hs, hsw, hl]

/-- The value at a point of the circle pairs the vectors of its two edges. -/
theorem nodeValue_node (hcol : ∀ u s t, threeDiscs.SameCorner u s t → col s = col t)
    (u : ∀ e, firstSpace V ε frame col e) (u' : ∀ e, secondSpace V ε frame col e) (i : Fin 3) :
    nodeValue k θ V ε frame col (germVectorOf k V r ε frame col u u') (node i) =
      multiplicityPairing k θ V (u (edge i)) (recast V (u' (edge (i - 1)))) := by
  have h := (by decide +kernel : ∀ i : Fin 3, next ((i - 1).castAdd 2) = i.castAdd 2 ∧
    next (next (i.castAdd 2)) = (i - 1).castAdd 2) i
  refine pairValueOf_eq u u' (edge i) (edge (i - 1)) (congrArg corner h.1) ?_ ?_ ?_ fun j =>
    (germLeg_eq hcol _ j).trans (germLeg_eq hcol _ j).symm
  · simp [frame, edge, label_corner]
  · simp [frame, edge, label_corner, h.2]
  · have h' := (by decide +kernel : ∀ (i j : Fin 3), third (next (i.castAdd 2)) (i.castAdd 2) j =
      third (i.castAdd 2) (next (i.castAdd 2)) j.rev) (i - 1)
    ext j : 1
    simp only [frame, edge, label_corner, h']
    fin_cases j <;> rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- Dual families moved to equal legs. -/
theorem isDualPair_recast {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y') (hz : z = z')
    {κ : Type*} [Fintype κ] {b : κ → multiplicitySpace V x y z}
    {b' : κ → multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)}
    (h : IsDualPair (pairForm k
      (tripleCap (legPairing θ V x) (legPairing θ V y) (legPairing θ V z))) b b') :
    IsDualPair (pairForm k
      (tripleCap (legPairing θ V x') (legPairing θ V y') (legPairing θ V z')))
      (fun i => recast V (b i)) fun i => recast V (b' i) := by
  subst hx hy hz
  simpa only [recast_self] using h

/-- **The factor of a colouring of three discs** is the dimension of the multiplicity space of
the three colours. -/
theorem vertexEdgeFactor_eq_finrank (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    (hdisc : ∀ s ∈ threeDiscs.faces, ∀ t ∈ threeDiscs.faces, s.card = 3 → t.card = 3 →
      discOf s = discOf t → col s = col t) (F : threeDiscs.GermFrame) :
    vertexEdgeFactor k θ V r ε F col =
      (Module.finrank k (multiplicitySpace V (germLeg ε col (corner 0) (corner 1) (corner 2))
        (germLeg ε col (corner 0) (corner 1) (corner 3))
          (germLeg ε col (corner 0) (corner 1) (corner 4))) : k) := by
  classical
  have hcol := eq_of_sameCorner hdisc
  have hval : ∀ w x, threeDiscs.IsSingularEdge w x →
      (threeDiscs.branches w).ncard = 2 ∨ (threeDiscs.branches w).ncard = 4 := fun w x hw => by
    obtain ⟨a, b, rfl, rfl⟩ := exists_corner_of_isSingularEdge hw
    exact .inl (ncard_branches (isSingularEdge_corner.1 hw).2.1)
  rw [vertexEdgeFactor_eq_of_frames hθ h hr finite_faces hval hcol frame F]
  have := finite_nodes finite_faces
  have := finite_firstEnds finite_faces frame
  let _ := Fintype.ofFinite (Nodes threeDiscs)
  let _ := Fintype.ofFinite (FirstEnds frame)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  set L : Fin 3 → ι × Bool := fun j => germLeg ε col (corner 0) (corner 1) (corner (![2, 3, 4] j))
    with hL
  let b := Module.finBasis k (multiplicitySpace V (L 0) (L 1) (L 2))
  obtain ⟨b', hb, hdual⟩ := exists_dual_multiplicityPairing V k θ b
  have legs : ∀ (e : FirstEnds frame) (j : Fin 3),
      L j = germLeg ε col e.1.1 e.1.2 (frame.side e.1.1 e.1.2 j) := fun e j => by
    obtain ⟨i, rfl⟩ := edge_surjective e
    exact (germLeg_eq hcol i j).symm
  rw [vertexEdgeFactor_eq_sum hval (fun _ i => recast V (b i)) (fun _ i => recast V (b' i))
    fun e => isDualPair_recast (legs e 0) (legs e 1) (legs e 2) hb]
  have value : ∀ (p : FirstEnds frame → _) (i : Fin 3), nodeValue k θ V ε frame col
      (germVectorOf k V r ε frame col (fun e => recast V (b (p e))) fun e => recast V (b' (p e)))
        (node i) = if p (edge i) = p (edge (i - 1)) then 1 else 0 := fun p i => by
    rw [nodeValue_node hcol, recast_recast, multiplicityPairing_recast (legs _ 0) (legs _ 1)
      (legs _ 2)]
    · exact (hdual _ _).2 rfl _
    all_goals simp only [← legs]
  have prod : ∀ p : FirstEnds frame → _, ∏ n, nodeValue k θ V ε frame col
      (germVectorOf k V r ε frame col (fun e => recast V (b (p e))) fun e => recast V (b' (p e)))
        n = if ∀ i, p (edge i) = p (edge (i - 1)) then 1 else 0 := fun p => by
    split_ifs with hp
    · refine Finset.prod_eq_one fun n _ => ?_
      obtain ⟨i, rfl⟩ := node_surjective n
      rw [value, if_pos (hp i)]
    · obtain ⟨i, hi⟩ := not_forall.1 hp
      exact Finset.prod_eq_zero (Finset.mem_univ (node i)) (by rw [value, if_neg hi])
  simp only [prod, Finset.sum_boole]
  congr 1
  refine Eq.trans ?_ (Fintype.card_fin (Module.finrank k (multiplicitySpace V (L 0) (L 1) (L 2))))
  refine Finset.card_bij' (fun p _ => p (edge 0)) (fun i _ _ => i) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩)
    (fun p hp => funext fun e => ?_) fun _ _ => rfl
  have hp := (Finset.mem_filter.1 hp).2
  obtain ⟨i, rfl⟩ := edge_surjective e
  fin_cases i
  exacts [rfl, (hp 1).symm, hp 0]

end FurtherTheory.ThreeDiscs
