/-
The hemispheres of the 2-sphere and the classes of the disc and of the 3-ball.
-/
import Canon.Lemmas.SingularHomology.EuclideanDegree
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.TopManifold.BallClass

/-!
# The two hemispheres of the 2-sphere

The upper and lower hemisphere embed the closed disc in the bounding sphere of the 3-ball. For a
generator `z` of `H₃(D³, S²)` the image of `∂z` modulo the lower hemisphere is the image under
the upper one of a unique class of the disc, a generator; modulo the upper hemisphere it is the
negative of the image of that class under the lower one, as the reflection reverses `z`.

## Main results

* `HomologyCylinder.Disc.exists_classes`: the compatible generators of the disc and the ball.
-/

open CategoryTheory Set Metric AlgebraicTopology

noncomputable section

namespace HomologyCylinder.Disc

/-- The closed disc. -/
abbrev D2 : Type := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The closed 3-ball. -/
abbrev D3 : Type := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The height of the sphere over a point of the disc. -/
def height (y : D2) : ℝ := Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2)

/-- The height over a point is non-negative. -/
theorem height_nonneg (y : D2) : 0 ≤ height y := Real.sqrt_nonneg _

/-- The square of the height. -/
theorem height_sq (y : D2) :
    height y ^ 2 = 1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.2)))

/-- The squared norm in the plane. -/
theorem norm_sq_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The squared norm in space. -/
theorem norm_sq_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The point of the sphere over `y` on the side of the sign `ε`. -/
def hemispherePoint (ε : ℤˣ) (y : D2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(y : EuclideanSpace ℝ (Fin 2)) 0, (y : EuclideanSpace ℝ (Fin 2)) 1,
    ((ε : ℤ) : ℝ) * height y]

/-- Hemisphere points are unit vectors. -/
theorem norm_hemispherePoint (ε : ℤˣ) (y : D2) : ‖hemispherePoint ε y‖ = 1 := by
  have hε : ((ε : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have h : ‖hemispherePoint ε y‖ ^ 2 = 1 := by
    rw [norm_sq_three]
    change (y : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 +
      (((ε : ℤ) : ℝ) * height y) ^ 2 = 1
    rw [mul_pow, hε, height_sq, norm_sq_two]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- A hemisphere, as a map of the disc into the ball: the upper one for `ε = 1`. -/
def hemisphere (ε : ℤˣ) : C(D2, D3) :=
  ⟨fun y => ⟨hemispherePoint ε y, mem_closedBall_zero_iff.2 (norm_hemispherePoint ε y).le⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
    · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
    · exact continuous_const.mul
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).sqrt⟩

/-- The hemispheres lie on the sphere. -/
theorem hemisphere_mem_sphere (ε : ℤˣ) (y : D2) : hemisphere ε y ∈ ballSphere 3 :=
  norm_hemispherePoint ε y

/-- Each hemisphere map is injective. -/
theorem hemisphere_injective (ε : ℤˣ) : Function.Injective (hemisphere ε) := by
  intro a b h
  apply Subtype.ext
  refine PiLp.ext fun i => ?_
  have h' := congrArg Subtype.val h
  fin_cases i
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'

/-- Each hemisphere map is an embedding. -/
theorem isEmbedding_hemisphere (ε : ℤˣ) : Topology.IsEmbedding (hemisphere ε) :=
  ((hemisphere ε).continuous.isClosedEmbedding (hemisphere_injective ε)).isEmbedding

/-- The height vanishes exactly on the circle. -/
theorem height_eq_zero_iff (y : D2) : height y = 0 ↔ y ∈ ballSphere 2 := by
  rw [← sq_eq_zero_iff, height_sq, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  rfl

/-- On the circle the two hemisphere maps agree. -/
theorem hemisphere_eq_of_mem (ε ε' : ℤˣ) {y : D2} (hy : y ∈ ballSphere 2) :
    hemisphere ε y = hemisphere ε' y := by
  apply Subtype.ext
  change hemispherePoint ε y = hemispherePoint ε' y
  rw [hemispherePoint, hemispherePoint, (height_eq_zero_iff y).2 hy, mul_zero, mul_zero]

/-- A hemisphere consists of the points of the sphere on its side. -/
theorem mem_range_hemisphere_iff (ε : ℤˣ) (p : D3) :
    p ∈ range (hemisphere ε) ↔
      p ∈ ballSphere 3 ∧ 0 ≤ ((ε : ℤ) : ℝ) * (p : EuclideanSpace ℝ (Fin 3)) 2 := by
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨hemisphere_mem_sphere ε y, ?_⟩
    change 0 ≤ ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * height y)
    rw [← mul_assoc, hε, one_mul]
    exact height_nonneg y
  · rintro ⟨hp, hs⟩
    set a := (p : EuclideanSpace ℝ (Fin 3)) 0
    set b := (p : EuclideanSpace ℝ (Fin 3)) 1
    set c := (p : EuclideanSpace ℝ (Fin 3)) 2
    have h1 : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
      rw [← norm_sq_three, show ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 from hp, one_pow]
    have hn : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 :=
      norm_sq_two _
    have hm : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)), sq_nonneg c]
    refine ⟨⟨_, mem_closedBall_zero_iff.2 hm⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    · rfl
    · rfl
    · change ((ε : ℤ) : ℝ) * Real.sqrt (1 - _ ^ 2) = c
      rw [hn, show 1 - (a ^ 2 + b ^ 2) = (((ε : ℤ) : ℝ) * c) ^ 2 by
        rw [mul_pow, sq ((ε : ℤ) : ℝ), hε]; linarith, Real.sqrt_sq hs, ← mul_assoc, hε, one_mul]

/-- The hemispheres cover the sphere. -/
theorem range_hemisphere_union :
    range (hemisphere 1) ∪ range (hemisphere (-1)) = ballSphere 3 := by
  ext p
  simp only [mem_union, mem_range_hemisphere_iff]
  push_cast
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with h' | h'
    · exact Or.inl ⟨h, by simpa using h'⟩
    · exact Or.inr ⟨h, by simpa using h'⟩

/-- The hemispheres meet in the equator. -/
theorem range_hemisphere_inter :
    range (hemisphere 1) ∩ range (hemisphere (-1)) = hemisphere 1 '' ballSphere 2 := by
  ext p
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    refine ⟨y, (height_eq_zero_iff y).1 ?_, rfl⟩
    have h2 := ((mem_range_hemisphere_iff (-1) _).1 h).2
    have h3 : (hemisphere 1 y : EuclideanSpace ℝ (Fin 3)) 2 = height y := by
      simp [hemisphere, hemispherePoint]
    rw [h3] at h2
    push_cast at h2
    linarith [height_nonneg y]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, y, (hemisphere_eq_of_mem _ _ hy).symm⟩

/-- The reflection in the equatorial plane. -/
def reflection : C(D3, D3) :=
  ⟨fun p => ⟨WithLp.toLp 2 ![(p : EuclideanSpace ℝ (Fin 3)) 0, (p : EuclideanSpace ℝ (Fin 3)) 1,
      -(p : EuclideanSpace ℝ (Fin 3)) 2], by
    refine mem_closedBall_zero_iff.2 ?_
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_three]
    have := mem_closedBall_zero_iff.1 p.2
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_three] at this
    simpa using this⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
    · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
    · exact ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).neg⟩

/-- The reflection exchanges the hemisphere maps. -/
theorem reflection_hemisphere (ε : ℤˣ) : reflection.comp (hemisphere ε) = hemisphere (-ε) := by
  ext1 y
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · simp [reflection, hemisphere, hemispherePoint]

/-- The reflection keeps the sphere. -/
theorem mapsTo_reflection_sphere : MapsTo reflection (ballSphere 3) (ballSphere 3) := by
  intro p hp
  have h := norm_sq_three (reflection p : EuclideanSpace ℝ (Fin 3))
  have h' : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := hp
  have h'' := norm_sq_three (p : EuclideanSpace ℝ (Fin 3))
  rw [h', one_pow] at h''
  have : ‖(reflection p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    refine h.trans (Eq.trans ?_ h''.symm)
    simp [reflection]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- The reflection carries each hemisphere to the other. -/
theorem mapsTo_reflection_range (ε : ℤˣ) :
    MapsTo reflection (range (hemisphere ε)) (range (hemisphere (-ε))) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨y, (ContinuousMap.congr_fun (reflection_hemisphere ε) y).symm⟩

/-- The reflection reverses the classes of the ball modulo the sphere. -/
theorem map_reflection :
    relativeHomology.map ℤ reflection (subset_univ (ballSphere 3)) (subset_univ (ballSphere 3))
      (mapsTo_univ _ _) mapsTo_reflection_sphere 3 = -𝟙 _ := by
  let g₀ : C(Fin 3 → ℝ, Fin 3 → ℝ) :=
    ⟨fun x => Function.update x 2 (-x 2), continuous_id.update 2 (continuous_apply 2).neg⟩
  have hg₀ : MapsTo g₀ ({0}ᶜ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (Fin 3 → ℝ)) := by
    intro x hx h
    refine hx (funext fun j => ?_)
    have hj := congrFun (mem_singleton_iff.1 h) j
    by_cases h' : j = 2
    · subst h'; simpa [g₀] using hj
    · simpa [g₀, h'] using hj
  have e₀ : relativeHomology.map ℤ g₀ (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hg₀ 3 =
      -𝟙 _ := relativeHomology.map_neg_coord ℤ (ι := Fin 3) 2 (fun _ => rfl) hg₀
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph
  let g : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) :=
    ((e : C(Fin 3 → ℝ, EuclideanSpace ℝ (Fin 3))).comp g₀).comp (e.symm : C(_, Fin 3 → ℝ))
  have h0 : e 0 = 0 := map_zero (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hB : MapsTo e ({0}ᶜ : Set (Fin 3 → ℝ)) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun x hx h => hx (e.injective ((mem_singleton_iff.1 h).trans h0.symm))
  have hB' : MapsTo e.symm ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ({0}ᶜ : Set (Fin 3 → ℝ)) :=
    fun y hy h => hy (by
      rw [← e.apply_symm_apply y, mem_singleton_iff.1 h, h0]
      rfl)
  have hg : MapsTo g ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ({0}ᶜ : Set _) :=
    (hB.comp hg₀).comp hB'
  have e₁ := relativeHomology.map_eq_neg_of_semiconj ℤ e hB hB' g₀ g hg₀ hg
    (fun x => by simp [g]) 3 e₀
  have hinc := relativeHomology.isIso_map_ball_zero ℤ (n := 3) 3
  have hm : MapsTo (ballInclusion 3) (ballSphere 3) ({0}ᶜ : Set _) :=
    mapsTo_ballInclusion_sphere (n := 3) (x := 0) (by simp)
  have hcomm : (ballInclusion 3).comp reflection = g.comp (ballInclusion 3) := by
    ext1 p
    refine PiLp.ext fun i => ?_
    fin_cases i <;> rfl
  apply (cancel_mono (relativeHomology.map ℤ (ballInclusion 3) (subset_univ (ballSphere 3))
    (subset_univ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) (mapsTo_univ _ _) hm 3)).1
  rw [← relativeHomology.map_comp, Preadditive.neg_comp, Category.id_comp]
  refine (relativeHomology.map_congr ℤ hcomm _ _ _ _ (mapsTo_univ _ _) (hg.comp hm) 3).trans ?_
  rw [relativeHomology.map_comp ℤ (ballInclusion 3) g (subset_univ _) (subset_univ _)
    (subset_univ _) (mapsTo_univ _ _) hm (mapsTo_univ _ _) hg 3, e₁, Preadditive.comp_neg,
    Category.comp_id]

/-- Each hemisphere is contractible. -/
theorem contractibleSpace_range_hemisphere (ε : ℤˣ) :
    ContractibleSpace ↥(range (hemisphere ε)) := by
  have : ContractibleSpace D2 :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  exact (isEmbedding_hemisphere ε).toHomeomorph.symm.contractibleSpace

/-- A hemisphere is inside the sphere. -/
theorem range_hemisphere_subset (ε : ℤˣ) : range (hemisphere ε) ⊆ ballSphere 3 := by
  rintro _ ⟨y, rfl⟩
  exact hemisphere_mem_sphere ε y

/-- `H₃(D³, S²) → H₂(S², B)` is bijective for a hemisphere `B`. -/
theorem bijective_boundaryPart (ε : ℤˣ) :
    Function.Bijective fun z =>
      (relativeHomology.fromAbsolute ℤ (ballSphere 3) (range (hemisphere ε))
        (range_hemisphere_subset ε) 2).hom
      ((relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2).hom z) := by
  have hD : ContractibleSpace ↥(univ : Set D3) := by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    exact (Homeomorph.Set.univ _).contractibleSpace
  have := contractibleSpace_range_hemisphere ε
  have hU : ∀ k, k ≠ 0 → Subsingleton ((singularChainComplexB ℤ (univ : Set D3)).homology k) :=
    fun k hk => subsingleton_singularHomology_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) hk ↥(univ : Set D3)
  have hB : ∀ k, k ≠ 0 →
      Subsingleton ((singularChainComplexB ℤ (range (hemisphere ε))).homology k) :=
    fun k hk => subsingleton_singularHomology_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) hk ↥(range (hemisphere ε))
  refine (Function.Bijective.comp (g := (relativeHomology.fromAbsolute ℤ (ballSphere 3)
    (range (hemisphere ε)) (range_hemisphere_subset ε) 2).hom)
    (f := (relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2).hom)
    ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun w => ?_⟩
    ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩ :)
  · obtain ⟨b, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _
      (range_hemisphere_subset ε) 2 y).1 hy
    rw [@Subsingleton.elim _ (hB 2 two_ne_zero) b 0, map_zero]
  · exact (relativeHomology.boundary_eq_zero_iff ℤ _ _ (range_hemisphere_subset ε) 1 w).1
      (@Subsingleton.elim _ (hB 1 one_ne_zero) _ _)
  · obtain ⟨x, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ (subset_univ _) 2 z).1 hz
    rw [@Subsingleton.elim _ (hU 3 (by norm_num)) x 0, map_zero]
  · exact (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ (subset_univ _) 2 y).1
      (@Subsingleton.elim _ (hU 2 two_ne_zero) _ _)

/-- The circle goes into the other hemisphere. -/
theorem mapsTo_hemisphere_circle (ε : ℤˣ) :
    MapsTo (hemisphere ε) (ballSphere 2) (range (hemisphere (-ε))) :=
  fun y hy => ⟨y, (hemisphere_eq_of_mem ε (-ε) hy).symm⟩

/-- The disc goes into the sphere. -/
theorem mapsTo_hemisphere_univ (ε : ℤˣ) : MapsTo (hemisphere ε) univ (ballSphere 3) :=
  fun y _ => hemisphere_mem_sphere ε y

/-- A hemisphere, with values in the sphere. -/
def toSphere (ε : ℤˣ) : C(D2, ↥(ballSphere 3)) :=
  ⟨fun y => ⟨hemisphere ε y, hemisphere_mem_sphere ε y⟩,
    (hemisphere ε).continuous.subtype_mk _⟩

/-- The centre of the disc. -/
abbrev centre : D2 := ⟨0, mem_closedBall_self zero_le_one⟩

/-- The centre is inside the disc. -/
theorem norm_centre : ‖(centre : EuclideanSpace ℝ (Fin 2))‖ < 1 := by simp

/-- The other hemisphere, inside the sphere. -/
abbrev otherSide (ε : ℤˣ) : Set ↥(ballSphere 3) := {y | (y : D3) ∈ range (hemisphere (-ε))}

/-- The centre of a hemisphere is off the other one. -/
theorem toSphere_centre_notMem (ε : ℤˣ) : toSphere ε centre ∉ otherSide ε := by
  intro h
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have h2 := ((mem_range_hemisphere_iff (-ε) _).1 h).2
  have h3 : height centre = 1 := by simp [height]
  change 0 ≤ (((-ε : ℤˣ) : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * height centre) at h2
  rw [h3, mul_one] at h2
  push_cast at h2
  linarith

/-- The other hemisphere avoids the centre of this one. -/
theorem mapsTo_id_otherSide (ε : ℤˣ) :
    MapsTo (ContinuousMap.id ↥(ballSphere 3)) (otherSide ε) {toSphere ε centre}ᶜ :=
  fun _ hy h => toSphere_centre_notMem ε (mem_singleton_iff.1 h ▸ hy)

/-- Relative to a hemisphere the sphere has the homology relative to a punctured sphere. -/
theorem isIso_map_otherSide (ε : ℤˣ) (k : ℕ) :
    IsIso (relativeHomology.map ℤ (ContinuousMap.id ↥(ballSphere 3)) (subset_univ (otherSide ε))
      (subset_univ ({toSphere ε centre}ᶜ : Set _)) (mapsTo_univ _ _) (mapsTo_id_otherSide ε)
      k) := by
  have cL : ContractibleSpace ↥(otherSide ε) := by
    have := contractibleSpace_range_hemisphere (-ε)
    let e : ↥(otherSide ε) ≃ₜ ↥(range (hemisphere (-ε))) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun b => ⟨⟨b.1, range_hemisphere_subset (-ε) b.2⟩, b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.contractibleSpace
  let s : ↥(ballSphere 3) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun y => ⟨y.1.1, mem_sphere_zero_iff_norm.2 y.2⟩
      invFun := fun v => ⟨⟨v.1, sphere_subset_closedBall v.2⟩, mem_sphere_zero_iff_norm.1 v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have cN : ContractibleSpace ↥({toSphere ε centre}ᶜ : Set ↥(ballSphere 3)) := by
    have := contractibleSpace_sphere_compl_singleton (s (toSphere ε centre))
    exact (s.subtype (p := (· ∈ ({toSphere ε centre}ᶜ : Set _))) (q := (· ∈ ({s (toSphere ε centre)}ᶜ : Set _)))
      fun y => not_congr (s.injective.eq_iff).symm).contractibleSpace
  exact relativeHomology.isIso_map_of_quasiIso ℤ _ _ _ _ _
    (quasiIso_singularChainMap_restrictPair_id_self ℤ _)
    (quasiIso_singularChainMap_of_contractibleSpace ℤ _) k

/-- The circle goes into the other side of the sphere. -/
theorem mapsTo_toSphere_circle (ε : ℤˣ) : MapsTo (toSphere ε) (ballSphere 2) (otherSide ε) :=
  fun _ hy => mapsTo_hemisphere_circle ε hy

/-- The circle goes off the centre of the hemisphere. -/
theorem mapsTo_toSphere_centre (ε : ℤˣ) :
    MapsTo (toSphere ε) (ballSphere 2) ({toSphere ε centre}ᶜ : Set ↥(ballSphere 3)) :=
  (mapsTo_id_otherSide ε).comp (mapsTo_toSphere_circle ε)

/-- The hemisphere carries the class of the disc to the local class at its pole. -/
theorem bijective_map_toSphere_centre (ε : ℤˣ) (k : ℕ) :
    Function.Bijective (relativeHomology.map ℤ (toSphere ε) (subset_univ (ballSphere 2))
      (subset_univ ({toSphere ε centre}ᶜ : Set _)) (mapsTo_univ _ _) (mapsTo_toSphere_centre ε)
      k).hom := by
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have ho := norm_centre
  -- the open disc is an open neighbourhood of the pole
  let U : Set D2 := {y | ‖(y : EuclideanSpace ℝ (Fin 2))‖ < 1}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  let j : C(↥U, D2) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : Topology.IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  have hh' : Topology.IsEmbedding (toSphere ε) :=
    ((toSphere ε).continuous.isClosedEmbedding fun a b e =>
      hemisphere_injective ε (congrArg Subtype.val e)).isEmbedding
  have hrange : range ((toSphere ε).comp j) =
      {y : ↥(ballSphere 3) | 0 < ((ε : ℤ) : ℝ) * ((y : D3) : EuclideanSpace ℝ (Fin 3)) 2} := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      change 0 < ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * height u.1)
      rw [← mul_assoc, hε, one_mul]
      exact lt_of_le_of_ne (height_nonneg _) fun e =>
        (ne_of_lt u.2) ((height_eq_zero_iff u.1).1 e.symm)
    · intro hy
      obtain ⟨v, hv⟩ := (mem_range_hemisphere_iff ε y.1).2 ⟨y.2, le_of_lt hy⟩
      refine ⟨⟨v, lt_of_le_of_ne (mem_closedBall_zero_iff.1 v.2) fun e => ?_⟩, Subtype.ext hv⟩
      change 0 < ((ε : ℤ) : ℝ) * ((y : D3) : EuclideanSpace ℝ (Fin 3)) 2 at hy
      rw [← hv] at hy
      change 0 < ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * height v) at hy
      rw [(height_eq_zero_iff v).2 e, mul_zero, mul_zero] at hy
      exact lt_irrefl _ hy
  have hhj : Topology.IsOpenEmbedding ((toSphere ε).comp j) := by
    refine ⟨hh'.comp Topology.IsEmbedding.subtypeVal, ?_⟩
    rw [hrange]
    exact isOpen_lt continuous_const (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  have hm₁ : MapsTo j ({(⟨centre, ho⟩ : U)}ᶜ : Set U) ({centre}ᶜ : Set D2) := fun y hy h =>
    hy (Subtype.ext h)
  have hm₂ : MapsTo (toSphere ε) ({centre}ᶜ : Set D2) ({toSphere ε centre}ᶜ : Set _) := fun y hy h =>
    hy (hh'.injective h)
  have b₂ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ j hj ⟨centre, ho⟩
    isClosed_singleton hm₁ k
  have b₃ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ ((toSphere ε).comp j) hhj ⟨centre, ho⟩
    isClosed_singleton (hm₂.comp hm₁) k
  have e₃ : relativeHomology.map ℤ ((toSphere ε).comp j) (subset_univ ({(⟨centre, ho⟩ : U)}ᶜ : Set U))
      (subset_univ ({toSphere ε centre}ᶜ : Set _)) (mapsTo_univ _ _) (hm₂.comp hm₁) k =
      relativeHomology.map ℤ j (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm₁ k ≫
        relativeHomology.map ℤ (toSphere ε) (subset_univ ({centre}ᶜ : Set D2)) (subset_univ _) (mapsTo_univ _ _)
          hm₂ k :=
    relativeHomology.map_comp ℤ j (toSphere ε) (subset_univ _) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hm₁ (mapsTo_univ _ _) hm₂ k
  replace b₃ := e₃ ▸ b₃
  have b₄ := (Function.Bijective.of_comp_iff _ b₂).1 b₃
  have hm₅ : MapsTo (ContinuousMap.id D2) (ballSphere 2) ({centre}ᶜ : Set D2) := fun y hy h =>
    ho.ne ((show y = centre from h) ▸ hy :)
  have b₅ := relativeHomology.bijective_map_ball_restrict ℤ ho hm₅ k
  rw [show relativeHomology.map ℤ (toSphere ε) (subset_univ (ballSphere 2))
      (subset_univ ({toSphere ε centre}ᶜ : Set _)) (mapsTo_univ _ _) (mapsTo_toSphere_centre ε) k =
    relativeHomology.map ℤ (ContinuousMap.id D2) (subset_univ (ballSphere 2))
        (subset_univ ({centre}ᶜ : Set D2)) (mapsTo_univ _ _) hm₅ k ≫
      relativeHomology.map ℤ (toSphere ε) (subset_univ ({centre}ᶜ : Set D2)) (subset_univ _)
        (mapsTo_univ _ _) hm₂ k from
    relativeHomology.map_comp ℤ (ContinuousMap.id D2) (toSphere ε) _ _ _ (mapsTo_univ _ _) hm₅
      (mapsTo_univ _ _) hm₂ k]
  exact b₄.comp b₅

/-- A hemisphere carries the classes of the disc bijectively to those of the sphere modulo the
other hemisphere. -/
theorem bijective_map_hemisphere (ε : ℤˣ) (k : ℕ) :
    Function.Bijective (relativeHomology.map ℤ (hemisphere ε) (subset_univ (ballSphere 2))
      (range_hemisphere_subset (-ε)) (mapsTo_hemisphere_univ ε) (mapsTo_hemisphere_circle ε)
      k).hom := by
  have b₁ := isIso_map_otherSide ε k
  have b₈ := relativeHomology.isIso_map_subtype_val ℤ (range_hemisphere_subset (-ε)) k
  have b₆ := bijective_map_toSphere_centre ε k
  rw [show relativeHomology.map ℤ (toSphere ε) (subset_univ (ballSphere 2))
      (subset_univ ({toSphere ε centre}ᶜ : Set _)) (mapsTo_univ _ _) (mapsTo_toSphere_centre ε) k =
    relativeHomology.map ℤ (toSphere ε) (subset_univ (ballSphere 2)) (subset_univ (otherSide ε))
        (mapsTo_univ _ _) (mapsTo_toSphere_circle ε) k ≫
      relativeHomology.map ℤ (ContinuousMap.id ↥(ballSphere 3)) (subset_univ (otherSide ε))
        (subset_univ ({toSphere ε centre}ᶜ : Set _)) (mapsTo_univ _ _) (mapsTo_id_otherSide ε) k
    from relativeHomology.map_comp ℤ (toSphere ε) (ContinuousMap.id ↥(ballSphere 3)) _ _ _
      (mapsTo_univ _ _) (mapsTo_toSphere_circle ε) (mapsTo_univ _ _) (mapsTo_id_otherSide ε) k]
    at b₆
  have b₇ := (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (relativeHomology.map ℤ (ContinuousMap.id ↥(ballSphere 3)) (subset_univ (otherSide ε))
      (subset_univ ({toSphere ε centre}ᶜ : Set _)) (mapsTo_univ _ _) (mapsTo_id_otherSide ε) k))
    _).1 b₆
  have hfac := relativeHomology.map_comp ℤ (toSphere ε)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(ballSphere 3), D3)) (subset_univ (ballSphere 2))
    (subset_univ (otherSide ε)) (range_hemisphere_subset (-ε)) (mapsTo_univ _ _)
    (mapsTo_toSphere_circle ε) (fun y _ => y.2) (fun _ hy => hy) k
  have hcong := relativeHomology.map_congr ℤ (f := hemisphere ε)
    (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(ballSphere 3), D3)).comp (toSphere ε))
    (ContinuousMap.ext fun _ => rfl) (subset_univ (ballSphere 2)) (range_hemisphere_subset (-ε))
    (mapsTo_hemisphere_univ ε) (mapsTo_hemisphere_circle ε) (fun y _ => (toSphere ε y).2)
    (fun _ hy => mapsTo_toSphere_circle ε hy) k
  rw [hcong, hfac, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso
    (relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(ballSphere 3), D3))
      (subset_univ (otherSide ε)) (range_hemisphere_subset (-ε)) (fun y _ => y.2)
      (fun _ hy => hy) k)).comp b₇

end HomologyCylinder.Disc
