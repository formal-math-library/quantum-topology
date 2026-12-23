/-
Cube complexes as CW complexes.
-/
import Canon.Lemmas.Topology.CubeComplex.Separation
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Cube complexes are the CW complexes whose cells are cubes glued along their faces

The characteristic maps of a cube complex, after the affine change from `[-1,1]ⁿ` to `[0,1]ⁿ`,
make the space a finite-dimensional CW complex in Mathlib's sense. Conversely a Hausdorff
finite-dimensional CW complex in which every facet of every cell is the characteristic map of a
cell after an isometry of the cube is a cube complex.
-/

noncomputable section

universe u

open Set Metric

namespace FurtherTheory.CubeComplexes

open CubeComplex

/-- The affine map of `ℝⁿ` that takes `[-1,1]ⁿ` to `[0,1]ⁿ`, made total by projection. -/
def toUnitCube {n : ℕ} (y : Fin n → ℝ) : Cube n :=
  fun i => projIcc 0 1 zero_le_one ((y i + 1) / 2)

/-- The affine map that takes `[0,1]ⁿ` to `[-1,1]ⁿ`. -/
def fromUnitCube {n : ℕ} (x : Cube n) : Fin n → ℝ :=
  fun i => 2 * (x i : ℝ) - 1

variable {n : ℕ}

/-- The change to `[0,1]ⁿ` is continuous. -/
theorem continuous_toUnitCube : Continuous (toUnitCube (n := n)) :=
  continuous_pi fun i => continuous_projIcc.comp (((continuous_apply i).add_const 1).div_const 2)

/-- The change to `[-1,1]ⁿ` is continuous. -/
theorem continuous_fromUnitCube : Continuous (fromUnitCube (n := n)) :=
  continuous_pi fun i => ((continuous_subtype_val.comp (continuous_apply i)).const_mul 2).sub
    continuous_const

/-- The two changes of coordinates undo each other on the cube. -/
theorem toUnitCube_fromUnitCube (x : Cube n) : toUnitCube (fromUnitCube x) = x := by
  funext i
  rw [toUnitCube, fromUnitCube, show (2 * (x i : ℝ) - 1 + 1) / 2 = x i by ring]
  exact projIcc_val zero_le_one (x i)

/-- The two changes of coordinates undo each other on `[-1,1]ⁿ`. -/
theorem fromUnitCube_toUnitCube {y : Fin n → ℝ} (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    fromUnitCube (toUnitCube y) = y := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hy
  funext i
  have := abs_le.1 (hy i)
  rw [fromUnitCube, toUnitCube, projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
  change 2 * ((y i + 1) / 2) - 1 = y i
  ring

/-- The cube `[0,1]ⁿ` goes into the closed ball of the maximum norm. -/
theorem fromUnitCube_mem_closedBall (x : Cube n) :
    fromUnitCube x ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => abs_le.2 ⟨by simp only [fromUnitCube]; linarith [(x i).2.1],
    by simp only [fromUnitCube]; linarith [(x i).2.2]⟩

/-- The open ball of the maximum norm is the open cube. -/
theorem fromUnitCube_mem_ball_iff (x : Cube n) :
    fromUnitCube x ∈ ball (0 : Fin n → ℝ) 1 ↔ IsInterior x := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  refine forall_congr' fun i => ?_
  simp only [fromUnitCube, Real.norm_eq_abs, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A point of the open ball is an interior point of the cube. -/
theorem isInterior_toUnitCube {y : Fin n → ℝ} (hy : y ∈ ball (0 : Fin n → ℝ) 1) :
    IsInterior (toUnitCube y) := by
  rwa [← fromUnitCube_mem_ball_iff, fromUnitCube_toUnitCube (ball_subset_closedBall hy)]

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- A characteristic map is injective on the open ball. -/
theorem injOn_ball {n : ℕ} (e : K.cell n) :
    InjOn (fun y => K.map e (toUnitCube y)) (ball (0 : Fin n → ℝ) 1) := by
  intro y hy z hz h
  have := K.eq_of_interior_eq (isInterior_toUnitCube hy) (isInterior_toUnitCube hz) h
  simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at this
  rw [← fromUnitCube_toUnitCube (ball_subset_closedBall hy), this,
    fromUnitCube_toUnitCube (ball_subset_closedBall hz)]

/-- The characteristic map of a cube as a map of the open ball. -/
def ballChart {n : ℕ} (e : K.cell n) : PartialEquiv (Fin n → ℝ) X :=
  (injOn_ball K e).toPartialEquiv _ _

/-- The underlying map of `ballChart`. -/
theorem ballChart_apply {n : ℕ} (e : K.cell n) (y : Fin n → ℝ) :
    ballChart K e y = K.map e (toUnitCube y) :=
  rfl

/-- The image of a closed ball is the closed cube. -/
theorem image_closedBall {n : ℕ} (e : K.cell n) :
    ballChart K e '' closedBall 0 1 = range (K.map e) :=
  Subset.antisymm (image_subset_iff.2 fun _ _ => ⟨_, rfl⟩) <| range_subset_iff.2 fun x =>
    ⟨fromUnitCube x, fromUnitCube_mem_closedBall x,
      by rw [ballChart_apply, toUnitCube_fromUnitCube]⟩

/-- Every point of a cube is an interior point of a cube of dimension at most its own. -/
theorem exists_isInterior_le : ∀ {n : ℕ} (e : K.cell n) (x : Cube n),
    ∃ (m : ℕ) (g : K.cell m) (z : Cube m), IsInterior z ∧ K.map g z = K.map e x ∧ m ≤ n := by
  intro n
  induction n with
  | zero => exact fun e x => ⟨0, e, x, fun i => i.elim0, rfl, le_rfl⟩
  | succ k ih =>
    intro e x
    by_cases hx : IsInterior x
    · exact ⟨_, e, x, hx, rfl, le_rfl⟩
    obtain ⟨i, b, y, rfl⟩ := exists_faceInclusion_eq hx
    obtain ⟨e', σ, hσ⟩ := K.exists_face e i b
    obtain ⟨m, g, z, hz, hgz, hm⟩ := ih e' (σ.apply y)
    exact ⟨m, g, z, hz, hgz.trans (hσ y).symm, hm.trans k.le_succ⟩

/-- A boundary point of a cube is an interior point of a cube of lower dimension. -/
theorem exists_isInterior_lt {n : ℕ} (e : K.cell n) {x : Cube n} (hx : ¬IsInterior x) :
    ∃ (m : ℕ) (g : K.cell m) (z : Cube m), IsInterior z ∧ K.map g z = K.map e x ∧ m < n := by
  cases n with
  | zero => exact absurd (fun i => i.elim0) hx
  | succ k =>
    obtain ⟨i, b, y, rfl⟩ := exists_faceInclusion_eq hx
    obtain ⟨e', σ, hσ⟩ := K.exists_face e i b
    obtain ⟨m, g, z, hz, hgz, hm⟩ := exists_isInterior_le K e' (σ.apply y)
    exact ⟨m, g, z, hz, hgz.trans (hσ y).symm, Nat.lt_succ_of_le hm⟩

open scoped Classical in
/-- **A cube complex is a CW complex**: the cubes, with their characteristic maps moved to the
balls of the maximum norm, are the cells of a CW structure on the whole space. -/
@[instance_reducible]
def cwComplex : Topology.CWComplex (univ : Set X) where
  cell := K.cell
  map n e := ballChart K e
  source_eq n e := rfl
  continuousOn n e :=
    ((K.map e).continuous.comp continuous_toUnitCube).continuousOn
  continuousOn_symm n e := by
    have := K.t2Space
    refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨ballChart K e '' (closedBall 0 1 ∩ t), (((isCompact_closedBall _ _).inter_right ht).image
        ((K.map e).continuous.comp continuous_toUnitCube)).isClosed, ?_⟩
    ext z
    refine ⟨fun ⟨hz, hzt⟩ => ⟨⟨(ballChart K e).symm z, ⟨ball_subset_closedBall
      ((ballChart K e).map_target hzt), hz⟩, (ballChart K e).right_inv hzt⟩, hzt⟩, ?_⟩
    rintro ⟨⟨y, ⟨hy, hyt⟩, rfl⟩, hzt⟩
    refine ⟨?_, hzt⟩
    obtain ⟨w, hw, hwy⟩ := hzt
    have hyint : IsInterior (toUnitCube y) := by
      by_contra hy'
      obtain ⟨m, g, u, hu, hgu, hlt⟩ := exists_isInterior_lt K e hy'
      have := congrArg Sigma.fst
        (K.eq_of_interior_eq hu (isInterior_toUnitCube hw) (hgu.trans hwy.symm))
      exact hlt.ne this
    have hyb : y ∈ ball (0 : Fin n → ℝ) 1 := by
      rwa [← fromUnitCube_toUnitCube hy, fromUnitCube_mem_ball_iff]
    show (ballChart K e).symm (ballChart K e y) ∈ t
    rwa [(ballChart K e).left_inv hyb]
  pairwiseDisjoint' := by
    rintro ⟨n, e⟩ - ⟨m, f⟩ - hne
    refine disjoint_left.2 ?_
    rintro z ⟨y, hy, rfl⟩ ⟨w, hw, hwy⟩
    have he := K.eq_of_interior_eq (isInterior_toUnitCube hw) (isInterior_toUnitCube hy) hwy
    exact hne (congrArg (fun p : Σ k, K.cell k × Cube k =>
      (⟨p.1, p.2.1⟩ : Σ k, K.cell k)) he).symm
  mapsTo' n e := by
    cases n with
    | zero =>
      refine ⟨fun _ => ∅, fun y hy => ?_⟩
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim y 0, norm_zero] at hy
      exact absurd hy zero_ne_one
    | succ k =>
      choose e' σ hσ using fun p : Fin (k + 1) × Bool => K.exists_face e p.1 p.2
      refine ⟨Function.update (fun m => (∅ : Finset (K.cell m))) k (Finset.univ.image e'),
        fun y hy => ?_⟩
      have hy' : ¬IsInterior (toUnitCube y) := fun hi => by
        rw [← fromUnitCube_mem_ball_iff, fromUnitCube_toUnitCube (sphere_subset_closedBall hy),
          mem_ball_zero_iff] at hi
        rw [mem_sphere_zero_iff_norm] at hy
        exact hi.ne hy
      obtain ⟨i, b, x, hx⟩ := exists_faceInclusion_eq hy'
      simp only [mem_iUnion]
      refine ⟨k, k.lt_succ_self, e' (i, b), by simp, ?_⟩
      rw [image_closedBall]
      exact ⟨(σ (i, b)).apply x, by rw [← hσ (i, b) x, hx]; rfl⟩
  closed' A _ h := K.isClosed_of_preimage A fun n e => by
    have := (h n e).preimage (K.map e).continuous
    rw [image_closedBall] at this
    rwa [preimage_inter, preimage_range, inter_univ] at this
  union' := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨n, e, y⟩, ⟨-, hy⟩, -⟩ := K.existsUnique_interior x
    simp only [mem_iUnion]
    exact ⟨n, e, by rw [image_closedBall]; exact ⟨y, hy⟩⟩

/-- The facets of every cell are the characteristic maps of cells after isometries of the cube:
the attaching maps are combinatorial. -/
def HasCombinatorialFacets (C : Topology.CWComplex (univ : Set X)) : Prop :=
  ∀ (n : ℕ) (e : C.cell (n + 1)) (i : Fin (n + 1)) (b : Bool),
    ∃ (e' : C.cell n) (σ : CubeIsometry n), ∀ x : Cube n,
      C.map (n + 1) e (fromUnitCube (faceInclusion i b x)) =
        C.map n e' (fromUnitCube (σ.apply x))

/-- **A space has a cube complex structure exactly when it is a Hausdorff finite-dimensional CW
complex whose cells are cubes with combinatorial attaching maps.** -/
theorem nonempty_iff_exists_cwComplex (X : Type u) [TopologicalSpace X] :
    Nonempty (CubeComplex X) ↔ T2Space X ∧ ∃ C : Topology.CWComplex (univ : Set X),
      (∃ N, ∀ n, N < n → IsEmpty (C.cell n)) ∧ HasCombinatorialFacets C := by
  constructor
  · rintro ⟨K⟩
    refine ⟨K.t2Space, cwComplex K, K.finiteDimensional, fun n e i b => ?_⟩
    obtain ⟨e', σ, h⟩ := K.exists_face e i b
    refine ⟨e', σ, fun x => ?_⟩
    change K.map e (toUnitCube (fromUnitCube _)) = K.map e' (toUnitCube (fromUnitCube _))
    rw [toUnitCube_fromUnitCube, toUnitCube_fromUnitCube]
    exact h x
  · rintro ⟨hT, C, hdim, hface⟩
    let f : ∀ {n : ℕ}, C.cell n → C(Cube n, X) := fun {n} e =>
      ⟨fun x => C.map n e (fromUnitCube x), (C.continuousOn n e).comp_continuous
        continuous_fromUnitCube fromUnitCube_mem_closedBall⟩
    have hint : ∀ (n : ℕ) (e : C.cell n) (x : Cube n), ∃ p : Σ k, C.cell k × Cube k,
        IsInterior p.2.2 ∧ f p.2.1 p.2.2 = f e x := by
      intro n
      induction n with
      | zero => exact fun e x => ⟨⟨0, e, x⟩, fun i => i.elim0, rfl⟩
      | succ k ih =>
        intro e x
        by_cases hx : IsInterior x
        · exact ⟨⟨_, e, x⟩, hx, rfl⟩
        obtain ⟨i, b, y, rfl⟩ := exists_faceInclusion_eq hx
        obtain ⟨e', σ, hσ⟩ := hface k e i b
        obtain ⟨p, hp, hpe⟩ := ih e' (σ.apply y)
        exact ⟨p, hp, hpe.trans (hσ y).symm⟩
    refine ⟨{
      cell := C.cell
      map := fun {n} e => f e
      exists_face := fun {n} e i b => hface n e i b
      existsUnique_interior := fun z => ?_
      isClosed_of_preimage := fun s hs => C.closed' s (subset_univ s) fun n e => ?_
      finiteDimensional := hdim }⟩
    · obtain ⟨n, e, y, hy, rfl⟩ : ∃ (n : ℕ) (e : C.cell n),
          ∃ y ∈ closedBall (0 : Fin n → ℝ) 1, C.map n e y = z := by
        have hz : z ∈ (univ : Set X) := trivial
        rw [← C.union'] at hz
        simpa [mem_iUnion] using hz
      obtain ⟨p, hp, hpe⟩ := hint n e (toUnitCube y)
      refine ⟨p, ⟨hp, hpe.trans ?_⟩, ?_⟩
      · change C.map n e (fromUnitCube (toUnitCube y)) = _
        rw [fromUnitCube_toUnitCube hy]
      rintro ⟨m, g, w⟩ ⟨hw, hwz⟩
      obtain ⟨k, h, v⟩ := p
      have hv : C.map k h (fromUnitCube v) = C.map m g (fromUnitCube w) := by
        refine Eq.trans (hpe.trans ?_) hwz.symm
        change C.map n e (fromUnitCube (toUnitCube y)) = _
        rw [fromUnitCube_toUnitCube hy]
      have hkm : (⟨k, h⟩ : Σ j, C.cell j) = ⟨m, g⟩ := by
        by_contra hne
        exact disjoint_left.1 (C.pairwiseDisjoint' (mem_univ (⟨k, h⟩ : Σ j, C.cell j))
            (mem_univ (⟨m, g⟩ : Σ j, C.cell j)) hne)
          (mem_image_of_mem _ ((fromUnitCube_mem_ball_iff v).2 hp))
          ⟨_, (fromUnitCube_mem_ball_iff w).2 hw, hv.symm⟩
      simp only [Sigma.mk.injEq] at hkm
      obtain ⟨rfl, hgh⟩ := hkm
      obtain rfl := eq_of_heq hgh
      have hmem : ∀ u : Cube k, IsInterior u → fromUnitCube u ∈ (C.map k h).source := fun u hu => by
        rw [C.source_eq]
        exact (fromUnitCube_mem_ball_iff u).2 hu
      have := (C.map k h).injOn (hmem v hp) (hmem w hw) hv
      rw [show w = v by rw [← toUnitCube_fromUnitCube v, this, toUnitCube_fromUnitCube]]
    · have hr : C.map n e '' closedBall 0 1 = range (f e) :=
        Subset.antisymm (image_subset_iff.2 fun y hy => ⟨toUnitCube y, by
          change C.map n e (fromUnitCube (toUnitCube y)) = _
          rw [fromUnitCube_toUnitCube hy]⟩) <| range_subset_iff.2 fun x =>
            ⟨_, fromUnitCube_mem_closedBall x, rfl⟩
      rw [hr, inter_comm, ← image_preimage_eq_range_inter]
      exact ((hs n e).isCompact.image (f e).continuous).isClosed

end FurtherTheory.CubeComplexes
