/-
The point model of the exterior algebra of the circles of a smoothing, for odd Khovanov homology.
-/
import Canon.Lemmas.ExteriorAlgebra.Annihilator
import Canon.Lemmas.Khovanov.CubeCommutes

/-!
# Point models of exterior algebras of circles

Let a finite set `X` of points be divided into circles by a map `f : X → A`.  The point space of
`f` is the set of the elements of the exterior algebra of the free module on `X` that are killed
by every difference of two points of one circle.  It is a copy of the exterior algebra of the free
module on the circles.  When a circle is cut in two, by `KhovanovB.CubeCommutes.Refines`, the
point space of the coarser map lies in that of the finer one, and it is the image of the finer
one under multiplication by the difference `z` of the two marked points.  So in this model a
split of odd Khovanov homology is an inclusion and a merge is multiplication by `z`.

## Main definitions and results

* `KhovanovOdd.pushPoints`, `KhovanovOdd.pointDiff`, `KhovanovOdd.circleIndicator`.
* `KhovanovOdd.pointSpace`.
* `KhovanovOdd.Refines.pointSpace_le`, `KhovanovOdd.Refines.pointSpace_eq_map`: the two spaces
  of a merge or split.
* `KhovanovOdd.pointCollapse`, `KhovanovOdd.map_pointCollapse_pointSpace`: the point space of
  `f` from that of its restriction to a set of points that meets every circle, and in particular
  from the exterior algebra of the circles.
* `KhovanovOdd.pointCollapse_congr`, `KhovanovOdd.ι_pointDiff_mul_pointCollapse`: the change
  of points does not depend on the projection and passes the edge maps.
-/

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB
open CliffordAlgebra (contractLeft)

variable (R : Type*) [CommRing R] {X Y A B : Type*} [Fintype X] [DecidableEq X]

/-- The linear map of free modules that a map of finite sets induces. -/
def pushPoints [DecidableEq Y] (g : X → Y) : (X → R) →ₗ[R] (Y → R) :=
  Fintype.linearCombination R fun x => Pi.single (g x) 1

/-- The induced map on a basis vector. -/
@[simp]
theorem pushPoints_single [DecidableEq Y] (g : X → Y) (x : X) :
    pushPoints R g (Pi.single x 1) = Pi.single (g x) 1 := by
  rw [pushPoints, Fintype.linearCombination_apply_single, one_smul]

/-- The difference of the basis vectors of two points. -/
def pointDiff (x y : X) : X → R :=
  Pi.single x 1 - Pi.single y 1

omit [Fintype X] in
/-- The difference of a point with itself. -/
@[simp]
theorem pointDiff_self (x : X) : pointDiff R x x = 0 :=
  sub_self _

omit [Fintype X] in
/-- Differences of points add up. -/
theorem pointDiff_add (x y w : X) : pointDiff R x y + pointDiff R y w = pointDiff R x w := by
  simp only [pointDiff, sub_add_sub_cancel]

omit [Fintype X] in
/-- Exchanging the two points changes the sign of their difference. -/
theorem neg_pointDiff (x y : X) : -pointDiff R x y = pointDiff R y x :=
  neg_sub _ _

/-- The image of the difference of two points. -/
@[simp]
theorem pushPoints_pointDiff [DecidableEq Y] (g : X → Y) (x y : X) :
    pushPoints R g (pointDiff R x y) = pointDiff R (g x) (g y) := by
  simp [pointDiff]

/-- The functional that adds up the coordinates of the points of the circle `a`. -/
def circleIndicator [DecidableEq A] (f : X → A) (a : A) : Module.Dual R (X → R) :=
  LinearMap.proj a ∘ₗ pushPoints R f

/-- The indicator of a circle on the difference of two points. -/
theorem circleIndicator_pointDiff [DecidableEq A] (f : X → A) (a : A) (x y : X) :
    circleIndicator R f a (pointDiff R x y) =
      (if f x = a then 1 else 0) - (if f y = a then 1 else 0) := by
  simp only [circleIndicator, LinearMap.comp_apply, pushPoints_pointDiff, LinearMap.proj_apply]
  simp only [pointDiff, Pi.sub_apply, Pi.single_apply, eq_comm]

/-- The differences of two points of one circle. -/
def sameCircleDiffs (f : X → A) : Set (X → R) :=
  {v | ∃ x y, f x = f y ∧ v = pointDiff R x y}

/-- **The point space** of a division `f` of the points into circles: the elements of the
exterior algebra of the free module on the points that are killed by the differences of two
points of one circle. -/
def pointSpace (f : X → A) : Submodule R (ExteriorAlgebra R (X → R)) :=
  annihilator (sameCircleDiffs R f)

variable {R}

omit [Fintype X] in
/-- Membership in the point space. -/
theorem mem_pointSpace {f : X → A} {ω : ExteriorAlgebra R (X → R)} :
    ω ∈ pointSpace R f ↔ ∀ x y, f x = f y → ι R (pointDiff R x y) * ω = 0 := by
  constructor
  · exact fun h x y hxy => h _ ⟨x, y, hxy, rfl⟩
  · rintro h _ ⟨x, y, hxy, rfl⟩
    exact h x y hxy

omit [Fintype X] in
/-- The point space depends only on which points share a circle. -/
theorem pointSpace_congr {f : X → A} {g : X → B} (h : ∀ x y, f x = f y ↔ g x = g y) :
    pointSpace R f = pointSpace R g := by
  ext ω
  simp only [mem_pointSpace, h]

omit [Fintype X] in
/-- When every circle is one point the point space is the whole exterior algebra. -/
theorem pointSpace_eq_top_of_injective {f : X → A} (hf : Function.Injective f) :
    pointSpace R f = ⊤ := by
  refine eq_top_iff.2 fun ω _ => mem_pointSpace.2 fun x y hxy => ?_
  rw [hf hxy, pointDiff_self, map_zero, zero_mul]

omit [Fintype X] in
/-- Multiplication by a vector keeps a point space. -/
theorem ι_mul_mem_pointSpace {f : X → A} (v : X → R) {ω : ExteriorAlgebra R (X → R)}
    (hω : ω ∈ pointSpace R f) : ι R v * ω ∈ pointSpace R f :=
  ι_mul_mem_annihilator v hω

/-- The contraction with the indicator of a circle keeps the point space. -/
theorem contractLeft_mem_pointSpace [DecidableEq A] (f : X → A) (a : A)
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointSpace R f) :
    contractLeft (circleIndicator R f a) ω ∈ pointSpace R f := by
  refine contractLeft_mem_annihilator ?_ hω
  rintro _ ⟨x, y, hxy, rfl⟩
  rw [circleIndicator_pointDiff, hxy, sub_self]

namespace Refines

variable {fine : X → A} {coarse : X → B} {p q : X}

omit [Fintype X] in
/-- The point space of the coarser division lies in that of the finer one. -/
theorem pointSpace_le (h : CubeCommutes.Refines fine coarse p q) :
    pointSpace R coarse ≤ pointSpace R fine := fun _ hω =>
  mem_pointSpace.2 fun x y hxy => mem_pointSpace.1 hω x y (h.of_fine_eq hxy)

omit [Fintype X] in
/-- The coarser division adds the difference of the two marked points to the relations of the
finer one. -/
theorem pointSpace_coarse_eq (h : CubeCommutes.Refines fine coarse p q) :
    pointSpace R coarse = annihilator (insert (pointDiff R p q) (sameCircleDiffs R fine)) := by
  refine annihilator_eq_of_subset_span ?_ ?_
  · rintro _ ⟨x, y, hxy, rfl⟩
    set S := Submodule.span R (insert (pointDiff R p q) (sameCircleDiffs R fine)) with hS
    have hfine : ∀ u v, fine u = fine v → pointDiff R u v ∈ S := fun u v huv =>
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨u, v, huv, rfl⟩)
    have hz : pointDiff R p q ∈ S := Submodule.subset_span (Set.mem_insert _ _)
    have hp : ∀ u, fine u = fine p ∨ fine u = fine q → pointDiff R u p ∈ S := by
      rintro u (hu | hu)
      · exact hfine u p hu
      · rw [← pointDiff_add R u q p, ← neg_pointDiff R p q]
        exact S.add_mem (hfine u q hu) (S.neg_mem hz)
    rcases (h.2.2 x y).1 hxy with hf | ⟨hx, hy⟩
    · exact hfine x y hf
    · rw [← pointDiff_add R x p y, ← neg_pointDiff R y p]
      exact S.add_mem (hp x hx) (S.neg_mem (hp y hy))
  · rintro _ (rfl | ⟨x, y, hxy, rfl⟩)
    · exact Submodule.subset_span ⟨p, q, h.2.1, rfl⟩
    · exact Submodule.subset_span ⟨x, y, h.of_fine_eq hxy, rfl⟩

omit [Fintype X] in
/-- The point space of the coarser division inside that of the finer one: the elements killed by
the difference of the marked points. -/
theorem mem_pointSpace_coarse (h : CubeCommutes.Refines fine coarse p q)
    {ω : ExteriorAlgebra R (X → R)} :
    ω ∈ pointSpace R coarse ↔ ω ∈ pointSpace R fine ∧ ι R (pointDiff R p q) * ω = 0 := by
  rw [pointSpace_coarse_eq h]
  constructor
  · exact fun hω => ⟨annihilator_anti (Set.subset_insert _ _) hω, hω _ (Set.mem_insert _ _)⟩
  · rintro ⟨h1, h2⟩ v (rfl | hv)
    · exact h2
    · exact h1 v hv

omit [Fintype X] in
/-- A merge: multiplication by the difference of the marked points goes from the finer space
into the coarser one. -/
theorem ι_mul_mem (h : CubeCommutes.Refines fine coarse p q) {ω : ExteriorAlgebra R (X → R)}
    (hω : ω ∈ pointSpace R fine) : ι R (pointDiff R p q) * ω ∈ pointSpace R coarse := by
  rw [pointSpace_coarse_eq h]
  exact ι_mul_mem_annihilator_insert _ hω

/-- The indicator of the circle of the first marked point has the value `1` on the difference. -/
theorem circleIndicator_apply [DecidableEq A] (h : CubeCommutes.Refines fine coarse p q) :
    circleIndicator R fine (fine p) (pointDiff R p q) = 1 := by
  rw [circleIndicator_pointDiff, if_pos rfl, if_neg (Ne.symm h.1), sub_zero]

/-- **A merge is onto**: the coarser point space is the product of the difference of the marked
points with the finer one. -/
theorem pointSpace_eq_map [DecidableEq A] (h : CubeCommutes.Refines fine coarse p q) :
    pointSpace R coarse =
      (pointSpace R fine).map (LinearMap.mulLeft R (ι R (pointDiff R p q))) := by
  rw [pointSpace_coarse_eq h]
  refine annihilator_insert_eq_map (circleIndicator_apply h) ?_
  rintro _ ⟨x, y, hxy, rfl⟩
  rw [circleIndicator_pointDiff, hxy, sub_self]

end Refines

section ChangeOfPoints

variable [Fintype Y] [DecidableEq Y]

variable (R) in
/-- The listed vectors of a change of points `i : Y → X` with the projection `g`: for every
point outside the image, its difference with the point of the image that `g` gives it, with its
coordinate as functional. -/
noncomputable def extraDiffs (i : Y → X) (g : X → Y) : List ((X → R) × Module.Dual R (X → R)) :=
  (Finset.univ.filter fun x => ∀ y, i y ≠ x).toList.map fun x =>
    (pointDiff R x (i (g x)), LinearMap.proj x)

variable (R) in
/-- **The change of points**: an element of the exterior algebra on the points `Y` goes to its
image times the differences of the points outside the image of `i` with their projections. -/
noncomputable def pointCollapse (i : Y → X) (g : X → Y) :
    ExteriorAlgebra R (Y → R) →ₗ[R] ExteriorAlgebra R (X → R) :=
  collapse ((extraDiffs R i g).map Prod.fst) (pushPoints R i)

/-- A projection `g` that is a left inverse of `i` satisfies the hypotheses of a collapse. -/
theorem collapses_extraDiffs {i : Y → X} {g : X → Y} (hg : ∀ y, g (i y) = y) :
    Collapses (pushPoints R i) (pushPoints R g) (extraDiffs R i g) := by
  have hout : ∀ x ∈ (Finset.univ.filter fun x => ∀ y, i y ≠ x).toList, ∀ y, i y ≠ x :=
    fun x hx => (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
  have hgi : ∀ x, g (i (g x)) = g x := fun x => hg (g x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have : pushPoints R g ∘ₗ pushPoints R i = LinearMap.id := by
      refine LinearMap.pi_ext' fun y => LinearMap.ext_ring ?_
      simp [hg]
    exact LinearMap.congr_fun this u
  · intro p hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    simp [hgi]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    simp [pointDiff, Pi.single_eq_of_ne (Ne.symm (hout x hx (g x)))]
  · intro p hp u
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have : LinearMap.proj x ∘ₗ pushPoints R i = 0 := by
      refine LinearMap.pi_ext' fun y => LinearMap.ext_ring ?_
      simp [Pi.single_eq_of_ne (Ne.symm (hout x hx y))]
    exact LinearMap.congr_fun this u
  · refine List.pairwise_map.2 ((Finset.nodup_toList _).imp_of_mem ?_)
    intro x x' hx hx' hne
    simp [pointDiff, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Ne.symm (hout x hx (g x')))]
  · intro v
    set S := Submodule.span R {w | w ∈ (extraDiffs R i g).map Prod.fst} with hS
    have key : ∀ x, pointDiff R x (i (g x)) ∈ S := by
      intro x
      by_cases hx : ∀ y, i y ≠ x
      · refine Submodule.subset_span (List.mem_map.2 ⟨(_, LinearMap.proj x), ?_, rfl⟩)
        exact List.mem_map.2 ⟨x, Finset.mem_toList.2 (by simp [hx]), rfl⟩
      · push Not at hx
        obtain ⟨y, rfl⟩ := hx
        rw [hg, pointDiff_self]
        exact S.zero_mem
    have h : ∀ u, ((LinearMap.id : (X → R) →ₗ[R] X → R) -
        pushPoints R i ∘ₗ pushPoints R g) u ∈ S := by
      intro u
      rw [pi_eq_sum_univ' u, map_sum]
      refine S.sum_mem fun x _ => ?_
      rw [map_smul]
      refine S.smul_mem _ ?_
      simpa [pointDiff] using key x
    exact h v

/-- The change of points is injective. -/
theorem pointCollapse_injective {i : Y → X} {g : X → Y} (hg : ∀ y, g (i y) = y) :
    Function.Injective (pointCollapse R i g) :=
  (collapses_extraDiffs hg).collapse_injective

/-- **A difference of points passes the change of points** to the difference of the
projections. -/
theorem ι_pointDiff_mul_pointCollapse {i : Y → X} {g : X → Y} (hg : ∀ y, g (i y) = y) (p q : X)
    (ξ : ExteriorAlgebra R (Y → R)) :
    ι R (pointDiff R p q) * pointCollapse R i g ξ =
      pointCollapse R i g (ι R (pointDiff R (g p) (g q)) * ξ) := by
  rw [pointCollapse, (collapses_extraDiffs hg).ι_mul_collapse, pushPoints_pointDiff]

/-- **The point space through a change of points.**  If every point lies on the circle of its
projection, the point space of `f` is the image of that of `f ∘ i`. -/
theorem map_pointCollapse_pointSpace {f : X → A} {i : Y → X} {g : X → Y}
    (hg : ∀ y, g (i y) = y) (hfg : ∀ x, f (i (g x)) = f x) :
    (pointSpace R (f ∘ i)).map (pointCollapse R i g) = pointSpace R f := by
  have himage : pushPoints R g '' sameCircleDiffs R f = sameCircleDiffs R (f ∘ i) := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
      exact ⟨g x, g y, by simp [hfg, hxy], pushPoints_pointDiff R g x y⟩
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨_, ⟨i x, i y, hxy, rfl⟩, by simp [hg]⟩
  have h := (collapses_extraDiffs (R := R) hg).map_collapse_annihilator (sameCircleDiffs R f)
  rw [himage] at h
  refine h.trans (le_antisymm (annihilator_anti Set.subset_union_right) ?_)
  rintro ω hω v (hv | hv)
  · obtain ⟨_, hp, rfl⟩ := List.mem_map.1 hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact hω _ ⟨x, i (g x), (hfg x).symm, rfl⟩
  · exact hω v hv

/-- **The point space is the exterior algebra of the circles**: a choice of one point on every
circle gives an isomorphism. -/
theorem map_pointCollapse_top [Fintype A] [DecidableEq A] {f : X → A} {r : A → X}
    (hr : ∀ a, f (r a) = a) :
    (⊤ : Submodule R (ExteriorAlgebra R (A → R))).map (pointCollapse R r f) = pointSpace R f := by
  rw [← pointSpace_eq_top_of_injective (f := f ∘ r) fun a b h => by simpa [hr] using h]
  exact map_pointCollapse_pointSpace hr fun x => hr (f x)

/-- Two projections with the same extra points along which the circles agree give the same
change of points on the point space. -/
theorem pointCollapse_congr {f : X → A} {i : Y → X} {g g' : X → Y}
    (hfg : ∀ x, f (i (g x)) = f x) (hfg' : ∀ x, f (i (g' x)) = f x)
    {ξ : ExteriorAlgebra R (Y → R)} (hξ : ξ ∈ pointSpace R (f ∘ i)) :
    pointCollapse R i g ξ = pointCollapse R i g' ξ := by
  have key : ∀ l : List X,
      map (pushPoints R i) ξ * wedgeList (l.map fun x => pointDiff R x (i (g x))) =
        map (pushPoints R i) ξ * wedgeList (l.map fun x => pointDiff R x (i (g' x))) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hu : ι R (pointDiff R (g x) (g' x)) * ξ = 0 :=
        mem_pointSpace.1 hξ _ _ ((hfg x).trans (hfg' x).symm)
      have h0 : ι R (pointDiff R (i (g x)) (i (g' x))) * map (pushPoints R i) ξ = 0 := by
        rw [← pushPoints_pointDiff, ← map_apply_ι, ← map_mul, hu, map_zero]
      set η := map (pushPoints R i) ξ
      have hswap : ∀ v : X → R, ∀ t : ExteriorAlgebra R (X → R),
          η * (ι R v * t) = ι R v * (CliffordAlgebra.involute η * t) := by
        intro v t
        rw [← mul_assoc, ← mul_assoc, ι_mul_eq_involute_mul, CliffordAlgebra.involute_involute]
      simp only [List.map_cons, wedgeList_cons]
      have h1 : η * ι R (pointDiff R (i (g x)) (i (g' x))) = 0 := by
        have := congrArg CliffordAlgebra.involute h0
        rw [map_mul, map_zero, CliffordAlgebra.involute_ι, neg_mul, neg_eq_zero,
          ι_mul_eq_involute_mul, CliffordAlgebra.involute_involute] at this
        exact this
      rw [← pointDiff_add R x (i (g x)) (i (g' x)), map_add, add_mul, mul_add, ← mul_assoc η
        (ι R (pointDiff R (i (g x)) (i (g' x)))), h1, zero_mul, add_zero, hswap, hswap]
      have hinv := congrArg CliffordAlgebra.involute ih
      rw [map_mul, map_mul] at hinv
      have hlen : ∀ (f : X → X) (m : List X),
          CliffordAlgebra.involute
              (wedgeList (m.map fun x => pointDiff R x (f x)) : ExteriorAlgebra R (X → R)) =
            (-1 : R) ^ m.length • wedgeList (m.map fun x => pointDiff R x (f x)) := by
        intro f m
        induction m with
        | nil => simp
        | cons y m ihm => simp [ihm, pow_succ]
      rw [hlen (fun x => i (g x)), hlen (fun x => i (g' x)), mul_smul_comm, mul_smul_comm] at hinv
      have hu' : IsUnit ((-1 : R) ^ l.length) := isUnit_one.neg.pow _
      exact congrArg (ι R (pointDiff R x (i (g x))) * ·) (hu'.smul_left_cancel.1 hinv)
  simpa [pointCollapse, collapse_apply, extraDiffs, Function.comp_def] using
    key (Finset.univ.filter fun x => ∀ y, i y ≠ x).toList

end ChangeOfPoints

end KhovanovOdd
