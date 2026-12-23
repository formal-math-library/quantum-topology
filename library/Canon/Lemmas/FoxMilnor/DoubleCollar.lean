/-
The complement of the double of a closed subset of the ball: folding, collar and pieces.
-/
import Canon.Lemmas.FoxMilnor.Double
import Canon.Lemmas.FoxMilnor.Collar

/-!
# The complement of a double

Let `D` be a closed subset of the closed unit ball of `ℝⁿ` and `double n D` its double in the unit
sphere of `ℝⁿ⁺¹`.  The complement of the double is invariant under the reflection in the equator;
it contains the complement, in the equator, of the part of `D` on the boundary sphere.

## Main definitions

* `FoxMilnor.reflectCompl D`: the reflection of the complement of the double.
* `FoxMilnor.foldUp D`: the retraction of the complement onto its closed upper half.
* `FoxMilnor.foldSqueeze D`: the retraction onto the closed upper half, after squeezing a collar
  of the equator onto the equator.
* `FoxMilnor.collarCompl D`: the collar of the equator in the complement.
* `FoxMilnor.upperPiece D`, `FoxMilnor.lowerPiece D`: the open upper and lower halves, each
  enlarged by the collar.
* `FoxMilnor.equatorCompl D`: the inclusion of the complement in the equator.
* `FoxMilnor.collarProj D`: the projection of the collar onto the equator.
* `FoxMilnor.collarSlide D`: the deformation of the collar onto the equator.
-/

open Metric Set TopManifold
open scoped unitInterval

namespace FoxMilnor

variable {n : ℕ}

/-- Multiplying `cons n a z` by a scalar multiplies both components. -/
theorem smul_cons (c a : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    c • cons n a z = cons n (c * a) (c • z) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · rfl

/-- Forgetting the coordinate of index `0` commutes with multiplication by scalars. -/
theorem dropZero_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    dropZero n (c • v) = c • dropZero n v :=
  rfl

variable (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- The fold map sends a point into `D` exactly when the vector of its later coordinates is one
of the vectors of `D`. -/
theorem fold_mem_iff (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    fold n x ∈ D ↔ dropZero n x ∈ (Subtype.val '' D : Set (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro h
    exact ⟨fold n x, h, rfl⟩
  · rintro ⟨d, hd, h⟩
    have : d = fold n x := Subtype.ext h
    rwa [← this]

/-- The vectors of a closed subset of the ball form a closed set. -/
theorem isClosed_image_val {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) : IsClosed (Subtype.val '' D : Set (EuclideanSpace ℝ (Fin n))) :=
  (isClosed_closedBall.isClosedEmbedding_subtypeVal).isClosedMap _ hD

/-- The reflection of the complement of the double. -/
noncomputable def reflectCompl : ↥(double n D)ᶜ ≃ₜ ↥(double n D)ᶜ :=
  (reflect n).subtype fun _ => Iff.rfl

/-- The reflection of the complement of the double is the restriction of the reflection. -/
@[simp]
theorem coe_reflectCompl (x : ↥(double n D)ᶜ) :
    (reflectCompl D x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = reflect n x :=
  rfl

/-- The reflection of the complement of the double is an involution. -/
@[simp]
theorem reflectCompl_reflectCompl (x : ↥(double n D)ᶜ) : reflectCompl D (reflectCompl D x) = x :=
  Subtype.ext (reflect_reflect _)

/-- The retraction of the complement of the double onto its closed upper half: the fold map
followed by the upper section. -/
noncomputable def foldUp (x : ↥(double n D)ᶜ) : ↥(double n D)ᶜ :=
  ⟨upper n (fold n x), by
    rw [mem_compl_iff, mem_double, fold_upper]
    exact x.2⟩

/-- The retraction onto the closed upper half is continuous. -/
theorem continuous_foldUp : Continuous (foldUp D) :=
  (continuous_upper.comp (continuous_fold.comp continuous_subtype_val)).subtype_mk _

/-- The retraction onto the closed upper half fixes the points with `x₀ ≥ 0`. -/
theorem foldUp_of_nonneg {x : ↥(double n D)ᶜ}
    (hx : 0 ≤ ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) 0) : foldUp D x = x :=
  Subtype.ext (upper_fold hx)

/-- The retraction onto the closed upper half has values with `x₀ ≥ 0`. -/
theorem foldUp_zero_nonneg (x : ↥(double n D)ᶜ) :
    0 ≤ ((foldUp D x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) 0 :=
  Real.sqrt_nonneg _

/-- The retraction of the complement of the double onto its closed upper half, after squeezing a
collar of the equator onto the equator: the fold map, followed by the squeezing map of the ball
away from `D`, followed by the upper section. -/
noncomputable def foldSqueeze (x : ↥(double n D)ᶜ) : ↥(double n D)ᶜ :=
  ⟨upper n ⟨squeeze (Subtype.val '' D) (dropZero n x),
      mem_closedBall_zero_iff.2 (norm_squeeze_le _ (mem_closedBall_zero_iff.1 (fold n x).2))⟩, by
    rw [mem_compl_iff, mem_double, fold_upper]
    intro h
    exact squeeze_notMem (mem_closedBall_zero_iff.1 (fold n x).2)
      (fun h' => x.2 ((fold_mem_iff D x).2 h')) ⟨_, h, rfl⟩⟩

/-- The squeezed retraction is continuous. -/
theorem continuous_foldSqueeze : Continuous (foldSqueeze D) :=
  (continuous_upper.comp (((continuous_squeeze _).comp
    (continuous_dropZero.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
      _)).subtype_mk _

/-- The squeezed retraction is invariant under the reflection. -/
@[simp]
theorem foldSqueeze_reflectCompl (x : ↥(double n D)ᶜ) :
    foldSqueeze D (reflectCompl D x) = foldSqueeze D x :=
  rfl

/-- The squeezed retraction fixes the points of the equator. -/
theorem foldSqueeze_of_zero_eq_zero {x : ↥(double n D)ᶜ}
    (hx : ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) 0 = 0) : foldSqueeze D x = x := by
  have h1 : ‖dropZero n (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)‖ = 1 :=
    (norm_fold_eq_one_iff _).2 hx
  apply Subtype.ext
  have h2 : (⟨squeeze (Subtype.val '' D) (dropZero n x),
      mem_closedBall_zero_iff.2 (norm_squeeze_le _ (mem_closedBall_zero_iff.1 (fold n x).2))⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = fold n x :=
    Subtype.ext (squeeze_of_norm_eq_one _ h1)
  change upper n _ = _
  rw [h2]
  exact upper_fold hx.ge

/-- The collar of the equator in the complement of the double: the points that the fold map
sends into the collar of the boundary sphere of the ball away from `D`. -/
def collarCompl : Set ↥(double n D)ᶜ :=
  {x | dropZero n (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∈
    collar (Subtype.val '' D : Set (EuclideanSpace ℝ (Fin n)))}

/-- A point lies in the collar exactly when the fold map sends it into the collar of the boundary
sphere of the ball. -/
theorem mem_collarCompl_iff {x : ↥(double n D)ᶜ} :
    x ∈ collarCompl D ↔ dropZero n (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∈
      collar (Subtype.val '' D : Set (EuclideanSpace ℝ (Fin n))) :=
  Iff.rfl

/-- The collar is open. -/
theorem isOpen_collarCompl : IsOpen (collarCompl D) := by
  have h : collarCompl D = (fun x : ↥(double n D)ᶜ =>
      dropZero n (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ⁻¹'
        {z | 1 - width (Subtype.val '' D) z / 2 < ‖z‖} := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, mem_closedBall_zero_iff.1 (fold n x).2⟩⟩
  rw [h]
  exact (isOpen_collar_aux _).preimage
    (continuous_dropZero.comp (continuous_subtype_val.comp continuous_subtype_val))

/-- The collar is invariant under the reflection. -/
@[simp]
theorem reflectCompl_mem_collarCompl {x : ↥(double n D)ᶜ} :
    reflectCompl D x ∈ collarCompl D ↔ x ∈ collarCompl D :=
  Iff.rfl

/-- The points of the equator outside the double of the closed nonempty set `D` lie in the
collar. -/
theorem mem_collarCompl_of_zero_eq_zero {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) (hne : D.Nonempty) {x : ↥(double n D)ᶜ}
    (hx : ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) 0 = 0) : x ∈ collarCompl D :=
  mem_collar_of_norm_eq_one (isClosed_image_val hD) (hne.image _)
    ((norm_fold_eq_one_iff _).2 hx) (fun h' => x.2 ((fold_mem_iff D x).2 h'))

/-- The open upper half of the complement of the double, enlarged by the collar of the
equator. -/
def upperPiece : Set ↥(double n D)ᶜ :=
  {x | 0 < ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1))) 0} ∪ collarCompl D

/-- The open lower half of the complement of the double, enlarged by the collar of the
equator. -/
def lowerPiece : Set ↥(double n D)ᶜ :=
  {x | ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1))) 0 < 0} ∪ collarCompl D

/-- The coordinate of index `0` is continuous on the complement of the double. -/
theorem continuous_zero_compl : Continuous fun x : ↥(double n D)ᶜ =>
    ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : EuclideanSpace ℝ (Fin (n + 1))) 0 :=
  ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- The upper piece is open. -/
theorem isOpen_upperPiece : IsOpen (upperPiece D) :=
  (isOpen_lt continuous_const (continuous_zero_compl D)).union (isOpen_collarCompl D)

/-- The lower piece is open. -/
theorem isOpen_lowerPiece : IsOpen (lowerPiece D) :=
  (isOpen_lt (continuous_zero_compl D) continuous_const).union (isOpen_collarCompl D)

/-- The two pieces cover the complement of the double of a closed nonempty set. -/
theorem upperPiece_union_lowerPiece {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) (hne : D.Nonempty) : upperPiece D ∪ lowerPiece D = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases lt_trichotomy (((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1))) 0) 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (mem_collarCompl_of_zero_eq_zero hD hne h))
  · exact Or.inl (Or.inl h)

/-- The two pieces meet in the collar. -/
theorem upperPiece_inter_lowerPiece : upperPiece D ∩ lowerPiece D = collarCompl D := by
  ext x
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd (lt_trans (show (0 : ℝ) < _ from h1) (show _ < (0 : ℝ) from h2)) (lt_irrefl _)
    · exact h2
    · exact h1
    · exact h1
  · intro h
    exact ⟨Or.inr h, Or.inr h⟩

/-- The reflection carries a point into the lower piece exactly when the point lies in the upper
piece. -/
theorem reflectCompl_mem_lowerPiece {x : ↥(double n D)ᶜ} :
    reflectCompl D x ∈ lowerPiece D ↔ x ∈ upperPiece D := by
  refine or_congr ?_ Iff.rfl
  change -(((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1))) 0) < 0 ↔
    0 < ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) 0
  exact neg_lt_zero

/-- The reflection carries the upper piece onto the lower piece. -/
theorem reflectCompl_image_upperPiece : reflectCompl D '' upperPiece D = lowerPiece D := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (reflectCompl_mem_lowerPiece D).2 hy
  · intro hx
    refine ⟨reflectCompl D x, ?_, reflectCompl_reflectCompl D x⟩
    rw [← reflectCompl_mem_lowerPiece, reflectCompl_reflectCompl]
    exact hx

/-- The inclusion of the complement of the double in the equator into the complement of the
double in the sphere. -/
noncomputable def equatorCompl (y : ↥(equator n ⁻¹' double n D)ᶜ) : ↥(double n D)ᶜ :=
  ⟨equator n y, y.2⟩

/-- The inclusion of the equator is continuous. -/
theorem continuous_equatorCompl : Continuous (equatorCompl D) :=
  (continuous_equator.comp continuous_subtype_val).subtype_mk _

/-- The reflection fixes the points of the equator. -/
@[simp]
theorem reflectCompl_equatorCompl (y : ↥(equator n ⁻¹' double n D)ᶜ) :
    reflectCompl D (equatorCompl D y) = equatorCompl D y :=
  Subtype.ext (reflect_equator _)

/-- The squeezed retraction fixes the points of the equator. -/
@[simp]
theorem foldSqueeze_equatorCompl (y : ↥(equator n ⁻¹' double n D)ᶜ) :
    foldSqueeze D (equatorCompl D y) = equatorCompl D y :=
  foldSqueeze_of_zero_eq_zero D rfl

/-- The points of the equator outside the double of the closed nonempty set `D` lie in the
collar. -/
theorem equatorCompl_mem_collarCompl {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) (hne : D.Nonempty) (y : ↥(equator n ⁻¹' double n D)ᶜ) :
    equatorCompl D y ∈ collarCompl D :=
  mem_collarCompl_of_zero_eq_zero hD hne rfl

/-- A point of the equator lies in the double of `D` exactly when it is one of the vectors of
`D`. -/
theorem equator_mem_double_iff (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    equator n y ∈ double n D ↔
      (y : EuclideanSpace ℝ (Fin n)) ∈ (Subtype.val '' D : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [mem_double, fold_mem_iff]
  rfl

/-- The points of the collar are sent by the fold map to vectors of norm at least `1/2`. -/
theorem half_le_norm_of_mem_collarCompl {x : ↥(double n D)ᶜ} (hx : x ∈ collarCompl D) :
    1 / 2 ≤ ‖dropZero n (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)‖ :=
  (half_lt_norm_of_mem_collar ((mem_collarCompl_iff D).1 hx)).le

/-- The direction of the image under the fold map of a point of the collar is not a vector of
`D`. -/
theorem dir_notMem_of_mem_collarCompl {x : ↥(double n D)ᶜ} (hx : x ∈ collarCompl D) :
    dir (dropZero n (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ∉
      (Subtype.val '' D : Set (EuclideanSpace ℝ (Fin n))) := by
  have hx' := (mem_collarCompl_iff D).1 hx
  have h2 := smul_dir_mem_collar hx' hx'.2 le_rfl
  rw [one_smul] at h2
  exact notMem_of_mem_collar h2

/-- The projection of the collar onto the equator along the meridians. -/
noncomputable def collarProj (x : ↥(collarCompl D)) : ↥(equator n ⁻¹' double n D)ᶜ :=
  ⟨⟨dir (dropZero n (x : ↥(double n D)ᶜ)),
      mem_sphere_zero_iff_norm.2 (norm_dir (half_le_norm_of_mem_collarCompl D x.2))⟩,
    fun h => dir_notMem_of_mem_collarCompl D x.2 ((equator_mem_double_iff D _).1 h)⟩

/-- The projection of the collar onto the equator is continuous. -/
theorem continuous_collarProj : Continuous (collarProj D) :=
  ((continuous_dir.comp (continuous_dropZero.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _).subtype_mk _

/-- On the collar, the squeezed retraction is the projection onto the equator. -/
theorem equatorCompl_collarProj (x : ↥(collarCompl D)) :
    equatorCompl D (collarProj D x) = foldSqueeze D x := by
  have h1 : squeeze (Subtype.val '' D) (dropZero n (x : ↥(double n D)ᶜ))
      = dir (dropZero n (x : ↥(double n D)ᶜ)) :=
    squeeze_of_mem_collar ((mem_collarCompl_iff D).1 x.2)
  have h2 : ‖dir (dropZero n (x : ↥(double n D)ᶜ))‖ = 1 :=
    norm_dir (half_le_norm_of_mem_collarCompl D x.2)
  apply Subtype.ext
  have h3 : (⟨squeeze (Subtype.val '' D) (dropZero n (x : ↥(double n D)ᶜ)),
      mem_closedBall_zero_iff.2 (norm_squeeze_le _
        (mem_closedBall_zero_iff.1 (fold n (x : ↥(double n D)ᶜ)).2))⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      = ⟨dir (dropZero n (x : ↥(double n D)ᶜ)), mem_closedBall_zero_iff.2 h2.le⟩ :=
    Subtype.ext h1
  change equator n _ = upper n _
  rw [h3, upper_eq_equator ⟨dir (dropZero n (x : ↥(double n D)ᶜ)),
    mem_closedBall_zero_iff.2 h2.le⟩ h2]
  rfl

/-- The projection of the collar onto the equator fixes the points of the equator. -/
theorem collarProj_equatorCompl (y : ↥(equator n ⁻¹' double n D)ᶜ)
    (hy : equatorCompl D y ∈ collarCompl D) : collarProj D ⟨equatorCompl D y, hy⟩ = y := by
  apply Subtype.ext
  apply Subtype.ext
  change dir (dropZero n (equator n y)) = _
  exact dir_of_norm_eq_one (norm_eq_of_mem_sphere (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- The point to which the deformation of the collar moves `v` at time `τ`: the unit vector in
the direction of `v` with its coordinate of index `0` multiplied by `1 - τ`. -/
noncomputable def slideVec (τ : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  dir (cons n ((1 - τ) * v 0) (dropZero n v))

/-- The deformation depends continuously on the time and the point. -/
theorem continuous_slideVec :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => slideVec p.1 p.2 :=
  continuous_dir.comp (continuous_cons.comp (((continuous_const.sub continuous_fst).mul
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd)).prodMk
      (continuous_dropZero.comp continuous_snd)))

/-- At time `0` the deformation fixes the unit vectors. -/
theorem slideVec_zero {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1) : slideVec 0 v = v := by
  rw [slideVec, sub_zero, one_mul, cons_dropZero, dir_of_norm_eq_one hv]

/-- At time `1` the deformation projects onto the equator. -/
theorem slideVec_one {v : EuclideanSpace ℝ (Fin (n + 1))} (hz : 1 / 2 ≤ ‖dropZero n v‖) :
    slideVec 1 v = cons n 0 (dir (dropZero n v)) := by
  have h : ‖cons n 0 (dropZero n v)‖ = ‖dropZero n v‖ := by
    have h2 := norm_cons_sq 0 (dropZero n v)
    rw [zero_pow two_ne_zero, zero_add] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  rw [slideVec, sub_self, zero_mul, dir_eq (by rw [h]; exact hz), h, smul_cons, mul_zero,
    dir_eq hz]

/-- During the deformation a unit vector `v` stays a unit vector, and the vector of its later
coordinates moves along its ray towards the unit sphere. -/
theorem slideVec_spec {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hz : 1 / 2 ≤ ‖dropZero n v‖) :
    ‖slideVec τ v‖ = 1 ∧ ∃ s : ℝ, ‖dropZero n v‖ ≤ s ∧ s ≤ 1 ∧
      dropZero n (slideVec τ v) = s • dir (dropZero n v) := by
  set w := cons n ((1 - τ) * v 0) (dropZero n v) with hw
  have hw2 : ‖w‖ ^ 2 = ((1 - τ) * v 0) ^ 2 + ‖dropZero n v‖ ^ 2 := norm_cons_sq _ _
  have hv2 : v 0 ^ 2 + ‖dropZero n v‖ ^ 2 = 1 := by
    rw [← norm_sq_eq_zero_sq_add, hv, one_pow]
  have hzw : ‖dropZero n v‖ ≤ ‖w‖ := norm_dropZero_le w
  have hw1 : ‖w‖ ≤ 1 := by
    have h1 : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
      have : ((1 - τ) * v 0) ^ 2 ≤ v 0 ^ 2 := by
        rw [mul_pow]
        have h1 : (1 - τ) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (v 0)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h1
  have hw0 : 0 < ‖w‖ := by linarith
  have hdir : slideVec τ v = ‖w‖⁻¹ • w := dir_eq (hz.trans hzw)
  refine ⟨norm_dir (hz.trans hzw), ‖dropZero n v‖ / ‖w‖, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hw0]
    nlinarith [norm_nonneg (dropZero n v)]
  · exact (div_le_one hw0).2 hzw
  · have hzw' : dropZero n w = dropZero n v := rfl
    rw [hdir, dropZero_smul, hzw', div_eq_inv_mul, mul_smul, norm_smul_dir hz]

/-- During the deformation, the image under the fold map of a unit vector stays in the collar of
the boundary sphere of the ball. -/
theorem dropZero_slideVec_mem_collar {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {D' : Set (EuclideanSpace ℝ (Fin n))}
    (hz : dropZero n v ∈ collar D') : dropZero n (slideVec τ v) ∈ collar D' := by
  obtain ⟨-, s, hs, hs1, h⟩ := slideVec_spec hv hτ0 hτ1 (half_lt_norm_of_mem_collar hz).le
  rw [h]
  exact smul_dir_mem_collar hz hs hs1

/-- The deformation moves the image under the fold map of a unit vector along its ray. -/
theorem dir_dropZero_slideVec {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hz : 1 / 2 ≤ ‖dropZero n v‖) :
    dir (dropZero n (slideVec τ v)) = dir (dropZero n v) := by
  obtain ⟨-, s, hs, -, h⟩ := slideVec_spec hv hτ0 hτ1 hz
  rw [h]
  exact dir_smul_dir hz (hz.trans hs)

/-- The deformation of the collar onto the equator along the meridians, with values in the
sphere. -/
noncomputable def collarSlideSphere (p : I × ↥(collarCompl D)) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨slideVec (p.1 : ℝ) ((p.2 : ↥(double n D)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
    mem_sphere_zero_iff_norm.2 (slideVec_spec (norm_eq_of_mem_sphere _) p.1.2.1 p.1.2.2
      (half_le_norm_of_mem_collarCompl D p.2.2)).1⟩

/-- During the deformation the image under the fold map stays in the collar of the boundary
sphere of the ball. -/
theorem dropZero_collarSlideSphere_mem (p : I × ↥(collarCompl D)) :
    dropZero n (collarSlideSphere D p) ∈
      collar (Subtype.val '' D : Set (EuclideanSpace ℝ (Fin n))) :=
  dropZero_slideVec_mem_collar (norm_eq_of_mem_sphere _) p.1.2.1 p.1.2.2
    ((mem_collarCompl_iff D).1 p.2.2)

/-- The deformation of the collar onto the equator along the meridians. -/
noncomputable def collarSlide (p : I × ↥(collarCompl D)) : ↥(collarCompl D) :=
  ⟨⟨collarSlideSphere D p, fun h =>
      notMem_of_mem_collar (dropZero_collarSlideSphere_mem D p) ((fold_mem_iff D _).1 h)⟩,
    dropZero_collarSlideSphere_mem D p⟩

/-- The deformation of the collar is continuous. -/
theorem continuous_collarSlide : Continuous (collarSlide D) := by
  have h : Continuous (collarSlideSphere D) := by
    unfold collarSlideSphere
    exact Continuous.subtype_mk (continuous_slideVec.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))) _
  unfold collarSlide
  exact Continuous.subtype_mk (Continuous.subtype_mk h _) _

/-- At time `0` the deformation is the identity. -/
@[simp]
theorem collarSlide_zero (x : ↥(collarCompl D)) : collarSlide D (0, x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact slideVec_zero (norm_eq_of_mem_sphere _)

/-- At time `1` the deformation is the projection onto the equator. -/
theorem collarSlide_one (x : ↥(collarCompl D)) :
    (collarSlide D (1, x) : ↥(double n D)ᶜ) = equatorCompl D (collarProj D x) := by
  apply Subtype.ext
  apply Subtype.ext
  exact slideVec_one (half_le_norm_of_mem_collarCompl D x.2)

/-- The deformation moves the points along the fibres of the projection onto the equator. -/
@[simp]
theorem collarProj_collarSlide (p : I × ↥(collarCompl D)) :
    collarProj D (collarSlide D p) = collarProj D p.2 := by
  apply Subtype.ext
  apply Subtype.ext
  exact dir_dropZero_slideVec (norm_eq_of_mem_sphere _) p.1.2.1 p.1.2.2
    (half_le_norm_of_mem_collarCompl D p.2.2)

/-- The upper piece contains the collar. -/
theorem collarCompl_subset_upperPiece : collarCompl D ⊆ upperPiece D :=
  subset_union_right

/-- The points with `x₀ ≥ 0` outside the double of the closed nonempty set `D` lie in the upper
piece. -/
theorem mem_upperPiece_of_zero_nonneg {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) (hne : D.Nonempty) {x : ↥(double n D)ᶜ}
    (hx : 0 ≤ ((x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) 0) : x ∈ upperPiece D := by
  rcases eq_or_lt_of_le hx with h | h
  · exact Or.inr (mem_collarCompl_of_zero_eq_zero hD hne h.symm)
  · exact Or.inl h

/-- Every point of the upper piece is joined inside the upper piece to a point of the equator,
when the complement of the double is path connected and the equator is not contained in the
double. -/
theorem exists_joinedIn_upperPiece {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) (hne : D.Nonempty) [PathConnectedSpace ↥(double n D)ᶜ]
    (y₀ : ↥(equator n ⁻¹' double n D)ᶜ) {x : ↥(double n D)ᶜ} (hx : x ∈ upperPiece D) :
    ∃ y : ↥(equator n ⁻¹' double n D)ᶜ, JoinedIn (upperPiece D) x (equatorCompl D y) := by
  rcases hx with hx | hx
  · -- fold a path of the complement onto the closed upper half
    let γ : Path x (equatorCompl D y₀) := PathConnectedSpace.somePath _ _
    refine ⟨y₀, (γ.map (continuous_foldUp D)).cast (foldUp_of_nonneg D hx.le).symm
      (foldUp_of_nonneg D (le_of_eq rfl)).symm, fun t => ?_⟩
    exact mem_upperPiece_of_zero_nonneg hD hne (foldUp_zero_nonneg D _)
  · refine ⟨collarProj D ⟨x, hx⟩, ⟨?_, fun t => ?_⟩⟩
    · exact
        { toFun := fun t => (collarSlide D (t, ⟨x, hx⟩) : ↥(double n D)ᶜ)
          continuous_toFun := continuous_subtype_val.comp ((continuous_collarSlide D).comp
            (continuous_id.prodMk continuous_const))
          source' := by rw [collarSlide_zero]
          target' := collarSlide_one D ⟨x, hx⟩ }
    · exact collarCompl_subset_upperPiece D (collarSlide D (t, ⟨x, hx⟩)).2

end FoxMilnor
