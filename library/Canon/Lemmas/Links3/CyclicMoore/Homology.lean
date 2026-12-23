/-
The homology of the Moore spaces of cyclic groups.
-/
import Canon.Lemmas.Links3.CyclicMoore.Collar
import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Lemmas.SingularHomology.TwoPieces
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Topology.MooreSpace
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The homology of the Moore space of a cyclic group

The Moore space of `ℤ / m`, for `m ≥ 1`, is the union of the collar of its boundary circle, which
is a circle up to homotopy, and of the disc of the points of norm at most `1 / 2`.  The two pieces
meet in a circle, which runs `m` times around the collar.  So the reduced integral homology is
`ℤ / m` in degree `1` and zero in the other degrees, by the Mayer–Vietoris sequence.

## Main results

* `Published3.CyclicMoore.isMooreSpace`: the space is a Moore space `M(ℤ / m, 1)`.
-/

open CategoryTheory AlgebraicTopology Metric Set Topology Function
open scoped unitInterval

noncomputable section

namespace Published3.CyclicMoore

variable (m : ℕ)

/-- The disc of the points of norm at most `1 / 2` of the Moore space. -/
def inner : C(closedBall (0 : ℂ) 1, Space m) :=
  ⟨fun z => proj m (clamp ((1 / 2 : ℝ) • (z : ℂ))), by fun_prop⟩

theorem norm_half_smul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (clamp ((1 / 2 : ℝ) • z) : ℂ) = (1 / 2 : ℝ) • z ∧
      ‖(clamp ((1 / 2 : ℝ) • z) : ℂ)‖ = 1 / 2 * ‖z‖ := by
  have h : ‖(1 / 2 : ℝ) • z‖ = 1 / 2 * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h' : (clamp ((1 / 2 : ℝ) • z) : ℂ) = (1 / 2 : ℝ) • z := coe_clamp (by rw [h]; linarith)
  exact ⟨h', (congrArg norm h').trans h⟩

theorem radius_inner (z : closedBall (0 : ℂ) 1) : radius m (inner m z) = 1 / 2 * ‖(z : ℂ)‖ :=
  (norm_half_smul (mem_closedBall_zero_iff.1 z.2)).2

theorem isClosedEmbedding_inner : IsClosedEmbedding (inner m) := by
  refine (inner m).continuous.isClosedEmbedding fun u v h => ?_
  have hu := norm_half_smul (mem_closedBall_zero_iff.1 u.2)
  have hv := norm_half_smul (mem_closedBall_zero_iff.1 v.2)
  rcases (proj_eq_iff m).1 h with h | ⟨h, -, -⟩
  · have h' := congrArg ((↑) : closedBall (0 : ℂ) 1 → ℂ) h
    rw [hu.1, hv.1] at h'
    exact Subtype.ext (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) h')
  · rw [hu.2] at h
    have := mem_closedBall_zero_iff.1 u.2
    linarith

/-- The circle of the points of norm `1 / 2`. -/
def seam : C(Circle, Collar m) :=
  ⟨fun u => ⟨inner m (ofCircle u), by rw [radius_inner, coe_ofCircle, u.norm_coe]; norm_num⟩,
    by fun_prop⟩

theorem isEmbedding_seam : IsEmbedding (seam m) :=
  ((seam m).continuous.isClosedEmbedding fun _ _ h => Circle.ext
    (congrArg ((↑) : closedBall (0 : ℂ) 1 → ℂ)
      ((isClosedEmbedding_inner m).injective (congrArg Subtype.val h)))).isEmbedding

/-- The seam runs `m` times around the collar. -/
theorem direction_seam (u : Circle) : direction m (seam m u) = u ^ m := by
  have h := norm_half_smul u.norm_coe.le
  refine Circle.ext ?_
  change (‖(clamp ((1 / 2 : ℝ) • (u : ℂ)) : ℂ) ^ m‖⁻¹ : ℝ) •
    (clamp ((1 / 2 : ℝ) • (u : ℂ)) : ℂ) ^ m = (u ^ m : Circle)
  rw [norm_pow, h.2, h.1, u.norm_coe, mul_one, smul_pow, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul, Circle.coe_pow]

theorem mem_range_ofCircle {z : closedBall (0 : ℂ) 1} :
    z ∈ range ofCircle ↔ ‖(z : ℂ)‖ = 1 :=
  ⟨fun ⟨u, hu⟩ => hu ▸ u.norm_coe, fun h => ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩

/-- The open collar of the seam in the disc deforms onto the seam. -/
theorem deformsInto_inside :
    DeformsInto {z : closedBall (0 : ℂ) 1 | 1 / 2 < ‖(z : ℂ)‖} (range ofCircle) := by
  refine ⟨⟨fun p => stretchDisc (p.1, p.2), by fun_prop⟩, fun z => ?_, fun p => ?_,
    fun t z hz => ?_, fun z => ?_⟩
  · exact Subtype.ext ((norm_stretchDisc z.2.le 0).1.trans (by simp))
  · obtain ⟨t, z, hz⟩ := p
    change 1 / 2 < ‖(stretchDisc (t, z) : ℂ)‖
    change 1 / 2 < ‖(z : ℂ)‖ at hz
    have hz1 := mem_closedBall_zero_iff.1 z.2
    rw [(norm_stretchDisc hz.le t).2]
    nlinarith [t.2.1, t.2.2]
  · refine Subtype.ext ((norm_stretchDisc z.2.le t).1.trans ?_)
    rw [mem_range_ofCircle.1 hz]
    simp
  · refine mem_range_ofCircle.2 ((norm_stretchDisc z.2.le 1).2.trans ?_)
    simp

/-- A point of the inside of the collar comes from a unique point of the disc. -/
theorem mem_range_seam {z : closedBall (0 : ℂ) 1} {h : 1 / 2 ≤ radius m (proj m z)} :
    (⟨proj m z, h⟩ : Collar m) ∈ range (seam m) ↔ ‖(z : ℂ)‖ = 1 / 2 := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 := congrArg (fun p : Collar m => radius m p) hu
    change radius m (inner m (ofCircle u)) = ‖(z : ℂ)‖ at h1
    rw [← h1, radius_inner, coe_ofCircle, u.norm_coe, mul_one]
  · intro hz
    have hn : ‖(2 : ℝ) • (z : ℂ)‖ = 1 := by
      rw [norm_smul, hz, Real.norm_of_nonneg zero_le_two]
      norm_num
    refine ⟨⟨(2 : ℝ) • (z : ℂ), mem_sphere_zero_iff_norm.2 hn⟩, Subtype.ext ?_⟩
    refine congrArg (proj m) (Subtype.ext ((norm_half_smul hn.le).1.trans ?_))
    rw [smul_smul]
    norm_num

/-- The point of the disc of a point of the inside of the collar. -/
def insidePoint : C({p : Collar m | radius m p < 1}, closedBall (0 : ℂ) 1) :=
  ⟨fun p => clamp ((1 - radius m p.1)⁻¹ • core m p.1), by
    have h : Continuous fun p : {p : Collar m | radius m p < 1} =>
        (1 - radius m p.1)⁻¹ • core m p.1 := by
      fun_prop (disch := exact fun p => (sub_pos.2 p.2).ne')
    exact clamp.continuous.comp h⟩

theorem proj_insidePoint (p : {p : Collar m | radius m p < 1}) :
    proj m (insidePoint m p) = p ∧ ‖(insidePoint m p : ℂ)‖ = radius m p.1 := by
  have h := (inside_eq p.2).2
  exact ⟨h, congrArg (radius m) h⟩

/-- The shrinking of the disc: at the end every point of norm at least `1 / 2` has norm
`1 / 2`. -/
def shrinkDisc : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun p => clamp (((1 - (p.1 : ℝ)) + p.1 * (2 * max (1 / 2) ‖(p.2 : ℂ)‖)⁻¹) • (p.2 : ℂ)), by
    have h : Continuous fun p : I × closedBall (0 : ℂ) 1 =>
        ((1 - (p.1 : ℝ)) + p.1 * (2 * max (1 / 2) ‖(p.2 : ℂ)‖)⁻¹) • (p.2 : ℂ) := by
      fun_prop (disch := intro; positivity)
    exact clamp.continuous.comp h⟩

theorem norm_shrinkDisc {z : closedBall (0 : ℂ) 1} (hz : 1 / 2 ≤ ‖(z : ℂ)‖) (t : I) :
    (shrinkDisc (t, z) : ℂ) = ((1 - (t : ℝ)) + t * (2 * ‖(z : ℂ)‖)⁻¹) • (z : ℂ) ∧
      ‖(shrinkDisc (t, z) : ℂ)‖ = (1 - t) * ‖(z : ℂ)‖ + t * (1 / 2) := by
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hz0 : 0 < ‖(z : ℂ)‖ := by linarith
  have ht := t.2
  have hpos : 0 ≤ (1 - (t : ℝ)) + t * (2 * ‖(z : ℂ)‖)⁻¹ :=
    add_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ht.1 (by positivity))
  have hn : ‖((1 - (t : ℝ)) + t * (2 * ‖(z : ℂ)‖)⁻¹) • (z : ℂ)‖ =
      (1 - t) * ‖(z : ℂ)‖ + t * (1 / 2) := by
    rw [norm_smul, Real.norm_of_nonneg hpos, add_mul, mul_inv, mul_assoc, mul_assoc,
      inv_mul_cancel₀ hz0.ne', mul_one, one_div]
  have h : (shrinkDisc (t, z) : ℂ) = ((1 - (t : ℝ)) + t * (2 * ‖(z : ℂ)‖)⁻¹) • (z : ℂ) := by
    change (clamp _ : ℂ) = _
    rw [max_eq_right hz, coe_clamp]
    rw [hn]
    nlinarith [ht.1, ht.2]
  exact ⟨h, (congrArg norm h).trans hn⟩

theorem radius_shrink (t : I) (p : {p : Collar m | radius m p < 1}) :
    radius m (proj m (shrinkDisc (t, insidePoint m p))) =
      (1 - t) * radius m p.1 + t * (1 / 2) := by
  have h := (proj_insidePoint m p).2
  rw [radius_proj, (norm_shrinkDisc (h ▸ p.1.2) t).2, h]

theorem half_le_radius_shrink (q : I × {p : Collar m | radius m p < 1}) :
    1 / 2 ≤ radius m (proj m (shrinkDisc (q.1, insidePoint m q.2))) := by
  rw [radius_shrink]
  nlinarith [q.2.1.2, q.1.2.1, q.1.2.2]

/-- The shrinking of the open collar of the seam. -/
def shrink : C(I × {p : Collar m | radius m p < 1}, Collar m) :=
  ⟨fun q => ⟨proj m (shrinkDisc (q.1, insidePoint m q.2)), half_le_radius_shrink m q⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

theorem shrink_eq {t : I} {p : {p : Collar m | radius m p < 1}}
    (h : (shrinkDisc (t, insidePoint m p) : ℂ) = insidePoint m p) : shrink m (t, p) = p :=
  Subtype.ext ((congrArg (proj m) (Subtype.ext h)).trans (proj_insidePoint m p).1)

/-- The open collar of the seam in the collar deforms onto the seam. -/
theorem deformsInto_outside :
    DeformsInto {p : Collar m | radius m p < 1} (range (seam m)) := by
  refine ⟨shrink m, fun p => shrink_eq m ?_, fun q => ?_, fun t p hp => shrink_eq m ?_,
    fun p => (mem_range_seam m).2 ?_⟩
  · rw [(norm_shrinkDisc ((proj_insidePoint m p).2 ▸ p.1.2) 0).1]
    simp
  · change radius m (proj m (shrinkDisc (q.1, insidePoint m q.2))) < 1
    rw [radius_shrink]
    have h1 : radius m q.2.1 < 1 := q.2.2
    nlinarith [q.2.1.2, q.1.2.1, q.1.2.2]
  · have h := proj_insidePoint m p
    have hp' : ‖(insidePoint m p : ℂ)‖ = 1 / 2 := by
      refine (mem_range_seam m (h := h.1 ▸ p.1.2)).1 ?_
      convert hp
      exact h.1
    rw [(norm_shrinkDisc hp'.ge t).1, hp']
    norm_num
  · rw [(norm_shrinkDisc ((proj_insidePoint m p).2 ▸ p.1.2) 1).2]
    simp

variable [NeZero m]

/-- The integral singular homology. -/
abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- The map induced on integral homology. -/
abbrev hmap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    H n X →ₗ[ℤ] H n Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)).hom

theorem subsingleton_circle (k : ℕ) : Subsingleton (H (k + 2) Circle) := by
  have h := TopCat.subsingleton_reducedSingularHomology_sphere ℤ (k := k + 2) (d := 1) (by omega)
  have h' := (TopCat.reducedSingularHomologySuccLinearEquiv ℤ
    (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (k + 1)).symm.toEquiv.subsingleton
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) (k + 2)
    Circle.homeomorphEuclideanSphere.toHomotopyEquiv).toEquiv.subsingleton

omit [NeZero m] in
/-- The Mayer–Vietoris sequence of the collar and the inner disc. -/
theorem mayerVietoris :
    (∀ n (u : H n (Collar m)) (v : H n (closedBall (0 : ℂ) 1)),
      hmap n (⟨Subtype.val, continuous_subtype_val⟩ : C(Collar m, Space m)) u =
        hmap n (inner m) v ↔ ∃ z, hmap n (seam m) z = u ∧ hmap n ofCircle z = v) ∧
      ∀ k, ∃ δ : H (k + 1) (Space m) →ₗ[ℤ] H k Circle,
        (∀ y, δ y = 0 ↔ ∃ u v,
          hmap (k + 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(Collar m, Space m)) u +
            hmap (k + 1) (inner m) v = y) ∧
          ∀ z, (∃ y, δ y = z) ↔ hmap k (seam m) z = 0 ∧ hmap k ofCircle z = 0 := by
  refine SingularHomology.mayerVietoris_of_pieces (ModuleCat.of ℤ ℤ)
    (e₁ := (⟨Subtype.val, continuous_subtype_val⟩ : C(Collar m, Space m))) (e₂ := inner m)
    (isClosed_le continuous_const (radius m).continuous).isClosedEmbedding_subtypeVal
    (isClosedEmbedding_inner m) ?_ (isEmbedding_seam m) (fun _ => rfl) ?_
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop)) ?_ ?_
    (deformsInto_outside m) deformsInto_inside
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨z, rfl⟩ := proj_surjective m p
    rcases le_total (1 / 2) ‖(z : ℂ)‖ with h | h
    · exact Or.inl ⟨⟨proj m z, h⟩, rfl⟩
    · have h2 : ‖(2 : ℝ) • (z : ℂ)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      refine Or.inr ⟨⟨(2 : ℝ) • (z : ℂ), mem_closedBall_zero_iff.2 h2⟩, ?_⟩
      refine congrArg (proj m) (Subtype.ext ((norm_half_smul h2).1.trans ?_))
      rw [smul_smul]
      norm_num
  · rintro ⟨x, hx⟩ y h
    obtain rfl : x = inner m y := h
    rw [radius_inner] at hx
    have hy : ‖(y : ℂ)‖ = 1 := by
      have := mem_closedBall_zero_iff.1 y.2
      linarith
    obtain ⟨u, rfl⟩ := mem_range_ofCircle.2 hy
    exact ⟨u, rfl, rfl⟩
  · rintro _ ⟨u, rfl⟩
    change radius m (inner m (ofCircle u)) < 1
    rw [radius_inner, coe_ofCircle, u.norm_coe]
    norm_num
  · rintro _ ⟨u, rfl⟩
    change 1 / 2 < ‖(ofCircle u : ℂ)‖
    rw [coe_ofCircle, u.norm_coe]
    norm_num

theorem subsingleton_disc (k : ℕ) : Subsingleton (H (k + 1) (closedBall (0 : ℂ) 1)) := by
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ ℤ)
    (Nat.succ_ne_zero k) _

/-- The homology of the collar is that of a circle. -/
def collarHomology (n : ℕ) : H n (Collar m) ≃ₗ[ℤ] H n Circle :=
  singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) n (collarEquiv m)

/-- The seam is `m` times the generator of the first homology of the collar. -/
theorem collarHomology_seam (z : H 1 Circle) :
    collarHomology m 1 (hmap 1 (seam m) z) = (m : ℤ) • z := by
  have h := Hurewicz.circle_zpow_map (LinearEquiv.refl ℤ ℤ) (A₀ := ModuleCat.of ℤ ℤ) (m : ℤ) z
  rw [← h]
  refine (SingularHomology.homology_map_comp_apply (ModuleCat.of ℤ ℤ) (direction m) (seam m) 1
    z).symm.trans ?_
  congr 3
  exact congrArg TopCat.ofHom (ContinuousMap.ext fun u => (direction_seam m u).trans
    (zpow_natCast u m).symm)

/-- The map of the integers to the first homology of the Moore space, by the class of the boundary
circle. -/
def boundaryClass : ℤ →ₗ[ℤ] H 1 (Space m) :=
  hmap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(Collar m, Space m)) ∘ₗ
    (collarHomology m 1).symm.toLinearMap ∘ₗ
      (Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ)
        (LinearEquiv.refl ℤ ℤ)).symm.toLinearMap

theorem boundaryClass_surjective : Surjective (boundaryClass m) := fun y => by
  obtain ⟨δ, h, h'⟩ := (mayerVietoris m).2 0
  have := (convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨u, v, rfl⟩ := (h y).1 (SingularHomology.injective_map_zero_of_pathConnectedSpace
    (ModuleCat.of ℤ ℤ) ofCircle (((h' _).1 ⟨y, rfl⟩).2.trans (map_zero _).symm))
  have := subsingleton_disc 0
  refine ⟨Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    (collarHomology m 1 u), ?_⟩
  rw [Subsingleton.elim v 0, map_zero, add_zero]
  simp [boundaryClass]

theorem boundaryClass_eq_zero_iff (a : ℤ) : boundaryClass m a = 0 ↔ (m : ℤ) ∣ a := by
  have := subsingleton_disc 0
  have h := (mayerVietoris m).1 1 ((collarHomology m 1).symm
    ((Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)).symm a)) 0
  rw [map_zero] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨z, hz, -⟩
    rw [LinearEquiv.eq_symm_apply, collarHomology_seam, LinearEquiv.eq_symm_apply, map_zsmul] at hz
    exact ⟨_, hz.symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨(Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ)).symm b, ?_, Subsingleton.elim _ _⟩
    rw [LinearEquiv.eq_symm_apply, collarHomology_seam, ← map_zsmul, smul_eq_mul]

/-- The first homology of the Moore space is cyclic of order `m`. -/
theorem nonempty_homology_one_addEquiv : Nonempty (H 1 (Space m) ≃+ ZMod m) := by
  have hker : (boundaryClass m).toAddMonoidHom.ker = AddSubgroup.zmultiples (m : ℤ) := by
    ext a
    exact (boundaryClass_eq_zero_iff m a).trans Int.mem_zmultiples_iff.symm
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective (boundaryClass m).toAddMonoidHom
    (boundaryClass_surjective m)).symm.trans ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (Int.quotientZMultiplesNatEquivZMod m))⟩

/-- The homology of the Moore space vanishes in the degrees above one. -/
theorem subsingleton_homology (k : ℕ) : Subsingleton (H (k + 2) (Space m)) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨δ, h, h'⟩ := (mayerVietoris m).2 (k + 1)
  have hδ : δ y = 0 := by
    cases k with
    | zero =>
      have hs := congrArg (collarHomology m 1) ((h' _).1 ⟨y, rfl⟩).1
      rw [collarHomology_seam, map_zero] at hs
      have e := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
      refine e.injective ?_
      have hs' := congrArg e hs
      rw [map_zsmul, map_zero, smul_eq_mul] at hs'
      rw [map_zero]
      exact (mul_eq_zero.1 hs').resolve_left (Nat.cast_ne_zero.2 (NeZero.ne m))
    | succ k =>
      have := subsingleton_circle k
      exact Subsingleton.elim _ _
  obtain ⟨u, v, rfl⟩ := (h y).1 hδ
  have h1 := subsingleton_disc (k + 1)
  have h2 := subsingleton_circle k
  have h3 : u = 0 := (collarHomology m (k + 2)).injective (Subsingleton.elim _ _)
  rw [h3, Subsingleton.elim v 0, map_zero, map_zero, add_zero]

/-- **The Moore space of a cyclic group is a Moore space.**  For `m ≥ 1` the quotient of the
closed disc is a Moore space `M(ℤ / m, 1)`. -/
theorem isMooreSpace : IsMooreSpace (ZMod m) 1 (Space m) := by
  have hp : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have : PathConnectedSpace (Space m) := (proj_surjective m).pathConnectedSpace (proj m).continuous
  obtain ⟨e⟩ := nonempty_homology_one_addEquiv m
  refine ⟨inferInstance, inferInstance, ⟨cwComplex m⟩,
    ⟨(TopCat.reducedSingularHomologySuccLinearEquiv ℤ (Space m) 0).toAddEquiv.trans e⟩,
    fun k hk => ?_, fun h => absurd h (lt_irrefl 1)⟩
  match k, hk with
  | 0, _ => exact TopCat.subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ (Space m)
  | k + 2, _ =>
    have := subsingleton_homology m k
    exact (TopCat.reducedSingularHomologySuccLinearEquiv ℤ (Space m) (k + 1)).toEquiv.subsingleton

end Published3.CyclicMoore

end
