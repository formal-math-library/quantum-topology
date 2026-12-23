/-
Symmetries of the cube acting on the little cubes.
-/
import Canon.Lemmas.FurtherTheory.CubeNerve.Symmetry
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Lemmas.FurtherNotions.CoherentEdges

/-!
# Symmetries of the little cubes

An involution of the cube that carries rectilinear maps to rectilinear maps, together with
involutions of the numbers of the copies of the cube, acts on the ∞-operad of little cubes by
conjugation.

## Main definitions and results

* `FurtherNotions.LittleCubes.conj`: the action on the morphisms of little cubes.
* `FurtherNotions.LittleCubes.symmetryIso`: the action on the ∞-operad, with `symmetryIso_app_edge`.
* `FurtherNotions.LittleCubes.mirror`: the reflection of the cube in its centre.
* `FurtherNotions.LittleCubes.transpose`: the coordinates in the opposite order.
* `FurtherNotions.LittleCubes.reversal`: the copies of the cube in the opposite order.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat FactorizationHomology
  FurtherTheory

noncomputable section

namespace FurtherNotions.LittleCubes

variable {n : ℕ} (s : CubeSymmetry n) {l m p : ℕ}

/-- Rectilinear maps of the cube with the same values are equal. -/
theorem rectMap_ext {ρ ρ' : RectMap n} (h : ∀ y, ρ.apply y = ρ'.apply y) : ρ = ρ' := by
  have h0 := fun i => congrFun (congrArg Subtype.val (h (Cube.const 0 (by norm_num)))) i
  have h1 := fun i => congrFun (congrArg Subtype.val (h (Cube.const (1 / 2) (by norm_num)))) i
  have e0 : ∀ i, ρ.shift i = ρ'.shift i := fun i => by
    have := h0 i
    change ρ.scale i * 0 + ρ.shift i = ρ'.scale i * 0 + ρ'.shift i at this
    linarith
  refine RectMap.ext (funext fun i => ?_) (funext e0)
  have := h1 i
  change ρ.scale i * (1 / 2) + ρ.shift i = ρ'.scale i * (1 / 2) + ρ'.shift i at this
  linarith [e0 i]

/-- The conjugate of a rectilinear embedding. -/
def conjEmb (c : RectEmb n) : RectEmb n :=
  rectHomeomorph n (s.rect ((rectHomeomorph n).symm c))

/-- The conjugate of the identity of the cube is the identity. -/
theorem conjEmb_id : conjEmb s (RectEmb.id n) = RectEmb.id n := by
  refine congrArg (rectHomeomorph n) (rectMap_ext (ρ' := RectMap.one) fun y => ?_)
  rw [s.rect_apply]
  exact (congrArg s.point (RectMap.apply_one _)).trans
    ((s.involutive_point y).trans (RectMap.apply_one y).symm)

/-- The conjugate of a composite of rectilinear embeddings is the composite of the conjugates. -/
theorem conjEmb_comp (c' c : RectEmb n) :
    conjEmb s (c'.comp c) = (conjEmb s c').comp (conjEmb s c) := by
  refine congrArg (rectHomeomorph n) (rectMap_ext (ρ' := (s.rect ((rectHomeomorph n).symm c')).comp
    (s.rect ((rectHomeomorph n).symm c))) fun y => ?_)
  rw [RectMap.apply_comp, s.rect_apply, s.rect_apply, s.rect_apply, s.involutive_point]
  exact congrArg s.point
    (RectMap.apply_comp ((rectHomeomorph n).symm c') ((rectHomeomorph n).symm c) _)

/-- Conjugation of rectilinear embeddings is an involution. -/
theorem conjEmb_conjEmb (c : RectEmb n) : conjEmb s (conjEmb s c) = c := by
  refine (rectHomeomorph n).symm.injective (rectMap_ext fun y => ?_)
  refine (s.rect_apply _ y).trans ((congrArg s.point (s.rect_apply _ (s.point y))).trans ?_)
  rw [s.involutive_point, s.involutive_point]

/-- Rectilinear embeddings with disjoint images have conjugates with disjoint images. -/
theorem disjoint_image_conjEmb {c c' : RectEmb n} (h : Disjoint c.image c'.image) :
    Disjoint (conjEmb s c).image (conjEmb s c').image := by
  rw [conjEmb, conjEmb, image_rectHomeomorph, image_rectHomeomorph,
    Set.disjoint_image_iff Subtype.val_injective]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨y', h'⟩
  rw [s.rect_apply, s.rect_apply] at h'
  have h'' := s.involutive_point.injective h'
  exact Set.disjoint_left.1 h ⟨_, (mem_cube_iff_mem_openCube _).1 (s.point y).2, rfl⟩
    ⟨_, (mem_cube_iff_mem_openCube _).1 (s.point y').2, congrArg Subtype.val h''⟩

/-- What the conjugate of a morphism does to a copy of the cube. -/
def conjSlot (t : CubeFam.Slot n m) : CubeFam.Slot n m :=
  Sum.map id (fun q => ⟨s.number m q.1, conjEmb s q.2⟩) t

/-- If the conjugate of a morphism sends a copy of the cube to the copy `j` by `c`, then the
morphism sends it to the renumbered copy by the conjugate of `c`. -/
theorem conjSlot_eq_inr {t : CubeFam.Slot n m} {j : Fin m} {c : RectEmb n}
    (h : conjSlot s t = Sum.inr ⟨j, c⟩) :
    t = Sum.inr ⟨s.number m j, conjEmb s c⟩ := by
  rcases t with u | ⟨j', c'⟩
  · exact absurd h Sum.inl_ne_inr
  · obtain ⟨rfl, hc⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hc
    rw [s.involutive_number, conjEmb_conjEmb]

/-- The conjugate of a morphism of little cubes. -/
def conj (f : CubeFam.Hom n l m) : CubeFam.Hom n l m :=
  ⟨fun i => conjSlot s (f.1 (s.number l i)), fun i i' j c c' hne h h' => by
    have hd := disjoint_image_conjEmb s (f.2 _ _ _ _ _ ((s.involutive_number l).injective.ne hne)
      (conjSlot_eq_inr s h) (conjSlot_eq_inr s h'))
    rwa [conjEmb_conjEmb, conjEmb_conjEmb] at hd⟩

/-- Conjugation of morphisms of little cubes is an involution. -/
theorem conj_conj (f : CubeFam.Hom n l m) : conj s (conj s f) = f := by
  refine Subtype.ext (funext fun i => ?_)
  change conjSlot s (conjSlot s (f.1 (s.number l (s.number l i)))) = f.1 i
  rw [s.involutive_number]
  rcases f.1 i with u | ⟨j, c⟩
  · rfl
  · exact congrArg Sum.inr (Sigma.ext (s.involutive_number m j) (heq_of_eq (conjEmb_conjEmb s c)))

/-- The conjugate of the identity of a family of cubes is the identity. -/
theorem conj_id : conj s (CubeFam.Hom.id n m) = CubeFam.Hom.id n m :=
  Subtype.ext (funext fun i => congrArg Sum.inr
    (Sigma.ext (s.involutive_number m i) (heq_of_eq (conjEmb_id s))))

/-- The conjugate of a composite of morphisms of little cubes is the composite of the conjugates. -/
theorem conj_comp (f : CubeFam.Hom n l m) (g : CubeFam.Hom n m p) :
    conj s (f.comp g) = (conj s f).comp (conj s g) := by
  refine Subtype.ext (funext fun i => ?_)
  change conjSlot s (CubeFam.Slot.comp g.1 (f.1 (s.number l i))) =
    CubeFam.Slot.comp (fun j => conjSlot s (g.1 (s.number m j))) (conjSlot s (f.1 (s.number l i)))
  rcases f.1 (s.number l i) with u | ⟨j, c⟩
  · rfl
  · change _ = Sum.map _ _ (conjSlot s (g.1 (s.number m (s.number m j))))
    rw [s.involutive_number]
    change conjSlot s (Sum.map _ _ (g.1 j)) = _
    rcases g.1 j with u | ⟨k, c'⟩
    · rfl
    · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (conjEmb_comp s c' c)))

/-- What the conjugate does to a copy of the cube depends continuously on what the morphism does to
it. -/
theorem continuous_conjSlot : Continuous (conjSlot s : CubeFam.Slot n m → CubeFam.Slot n m) :=
  continuous_id.sumMap (continuous_sigma fun j =>
    (continuous_sigmaMk (σ := fun _ : Fin m => RectEmb n) (i := s.number m j)).comp
      ((rectHomeomorph n).continuous.comp
        (s.continuous_rect.comp (rectHomeomorph n).symm.continuous)))

/-- Conjugation is continuous on the space of morphisms of little cubes. -/
theorem continuous_conj : Continuous (conj s : CubeFam.Hom n l m → CubeFam.Hom n l m) :=
  Continuous.subtype_mk (continuous_pi fun i => (continuous_conjSlot s).comp
    ((continuous_apply (s.number l i)).comp continuous_subtype_val)) _

/-- The action on the topological category of little cubes. -/
def symmetryFunctor : EnrichedFunctor SSet.{0} (CubeFam n) (CubeFam n) where
  obj m := m
  map _ _ := TopCat.toSSet.map (TopCat.ofHom ⟨conj s, continuous_conj s⟩)
  map_id m := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext
    exact conj_id s
  map_comp l m p := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext q
    exact conj_comp s q.1 q.2

/-- The action on the ∞-operad of little cubes. -/
def symmetryMap : LittleCubesOperad n ⟶ LittleCubesOperad n :=
  CoherentNerve.mapOfEnriched (symmetryFunctor s)

/-- The action of a symmetry on the infinity-operad of little cubes is an involution. -/
theorem symmetryMap_comp_symmetryMap : symmetryMap s ≫ symmetryMap s = 𝟙 _ := by
  ext d S
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (S.map i j ≫ ·) ?_)
    (Category.comp_id _))
  refine (Functor.map_comp ..).symm.trans (Eq.trans (congrArg _ ?_) (TopCat.toSSet.map_id _))
  ext f
  exact conj_conj s f

/-- The action on the ∞-operad of little cubes is by isomorphisms. -/
def symmetryIso : LittleCubesOperad n ≅ LittleCubesOperad n :=
  ⟨symmetryMap s, symmetryMap s, symmetryMap_comp_symmetryMap s, symmetryMap_comp_symmetryMap s⟩

/-- The edge of a morphism goes to the edge of its conjugate. -/
theorem symmetryIso_app_edge (f : CubeFam.Hom n l m) :
    (symmetryIso s).hom.app _ (LittleCubesOperad.edge f) = LittleCubesOperad.edge (conj s f) := by
  refine (comp_edge (symmetryFunctor s) (X := (l : CubeFam n)) (Y := (m : CubeFam n)) f).trans ?_
  refine congrArg (fun g => (CoherentNerve.ofNerve (CubeFam n)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ g)) ?_
  refine (CoherentNerve.underlying_map (symmetryFunctor s) (x := (l : CubeFam n))
    (y := (m : CubeFam n)) f).trans ?_
  refine (CubeFam.homEquiv'_symm_eq _).trans ?_
  exact congrArg (fun t => TopCat.toSSetObj₀Equiv
    (((symmetryFunctor s).map (l : CubeFam n) m).app (op ⦋0⦌) t)) (CubeFam.homEquiv'_eq f)

/-! ### Examples -/

/-- The reflection of the cube in its centre. -/
def mirror (n : ℕ) : CubeSymmetry n where
  number _ := id
  point x := ⟨-x.1, fun i => (abs_neg (x.1 i)).trans_lt (x.2 i)⟩
  rect r := ⟨(r.scale, -r.shift), fun i => ⟨r.scale_pos i,
    (congrArg (· + r.scale i) (abs_neg (r.shift i))).trans_le (r.2 i).2⟩⟩
  involutive_number _ _ := rfl
  involutive_point x := Subtype.ext (neg_neg x.1)
  continuous_rect := (RectMap.continuous_scale.prodMk RectMap.continuous_shift.neg).subtype_mk _
  rect_apply r x := Subtype.ext (funext fun i => by
    change r.scale i * x.1 i + -r.shift i = -(r.scale i * -x.1 i + r.shift i)
    ring)

/-- The coordinates of the cube in the opposite order. -/
def transpose (n : ℕ) : CubeSymmetry n where
  number _ := id
  point x := ⟨x.1 ∘ Fin.rev, fun i => x.2 i.rev⟩
  rect r := ⟨(r.scale ∘ Fin.rev, r.shift ∘ Fin.rev), fun i => r.2 i.rev⟩
  involutive_number _ _ := rfl
  involutive_point x := Subtype.ext (funext fun i => congrArg x.1 (Fin.rev_rev i))
  continuous_rect := ((continuous_pi fun i : Fin n => (continuous_apply i.rev).comp
    RectMap.continuous_scale).prodMk (continuous_pi fun i : Fin n => (continuous_apply i.rev).comp
      RectMap.continuous_shift)).subtype_mk _
  rect_apply r x := Subtype.ext (funext fun i => by
    change r.scale i.rev * x.1 i + r.shift i.rev =
      r.scale i.rev * x.1 i.rev.rev + r.shift i.rev
    rw [Fin.rev_rev])

/-- The copies of the cube in the opposite order. -/
def reversal (n : ℕ) : CubeSymmetry n where
  number _ := Fin.rev
  point := id
  rect := id
  involutive_number _ := Fin.rev_rev
  involutive_point _ := rfl
  continuous_rect := continuous_id
  rect_apply _ _ := rfl

end FurtherNotions.LittleCubes
