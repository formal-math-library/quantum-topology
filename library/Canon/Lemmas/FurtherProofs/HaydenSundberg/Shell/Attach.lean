/-
The four-ball as a shell with a smaller ball inside, and homeomorphisms that respect it.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Surfaces in a shell with a cap inside

The four-ball is a shell of the radii `1 / 2` and `1`, which is the product of the sphere with an
interval of times, and a ball of half its size.  A set `A` in the product and a set `T` in the ball
give the set `attach A T`: the set `A` in the shell and inside it the set `T`, half as large.
Homeomorphisms of the two pieces which agree where they meet give a homeomorphism of the ball.

## Main definitions

* `FurtherProofs.HaydenSundberg.attach A T`.
* `FurtherProofs.HaydenSundberg.Carries β T T'`: a homeomorphism of the ball which is `β` on the
  sphere carries `T` to `T'`.

## Main results

* `FurtherProofs.HaydenSundberg.Carries.attach`: homeomorphisms of the two pieces.
* `FurtherProofs.HaydenSundberg.exists_rayMap`: homeomorphisms in polar coordinates.
-/

open Set Metric Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Two continuous maps of a compact space onto Hausdorff spaces with the same fibres differ by a
homeomorphism. -/
theorem exists_homeomorph_of_fibres {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] [T2Space Z] {f : X → Y} {g : X → Z}
    (hf : Continuous f) (hf' : Surjective f) (hg : Continuous g) (hg' : Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : ∃ R : Y ≃ₜ Z, ∀ x, R (f x) = g x := by
  have h1 : ∀ x, g (surjInv hf' (f x)) = g x := fun x => (h _ _).1 (surjInv_eq hf' _)
  have h2 : ∀ x, f (surjInv hg' (g x)) = f x := fun x => (h _ _).2 (surjInv_eq hg' _)
  refine ⟨⟨⟨fun y => g (surjInv hf' y), fun z => f (surjInv hg' z), fun y => ?_, fun z => ?_⟩,
    (IsQuotientMap.of_surjective_continuous hf' hf).continuous_iff.2 ?_,
    (IsQuotientMap.of_surjective_continuous hg' hg).continuous_iff.2 ?_⟩, h1⟩
  · exact (h2 _).trans (surjInv_eq hf' y)
  · exact (h1 _).trans (surjInv_eq hg' z)
  · exact hg.congr fun x => (h1 x).symm
  · exact hf.congr fun x => (h2 x).symm

section Points

/-- A point of the sphere as a point of the ball. -/
def spherePoint (u : S3) : B4 := ⟨u, sphere_subset_closedBall u.2⟩

/-- The point of the ball on the radius to `p.1`, at the distance `p.2` from the centre. -/
def rayPoint (p : S3 × unitInterval) : B4 :=
  ⟨(p.2 : ℝ) • (p.1 : E4), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_of_nonneg p.2.2.1]
    exact p.2.2.2⟩

theorem continuous_rayPoint : Continuous rayPoint :=
  Continuous.subtype_mk (by fun_prop) _

theorem norm_rayPoint (p : S3 × unitInterval) : ‖(rayPoint p : E4)‖ = p.2 := by
  show ‖(p.2 : ℝ) • (p.1 : E4)‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg p.2.2.1]

theorem rayPoint_one (u : S3) : rayPoint (u, 1) = spherePoint u :=
  Subtype.ext (one_smul ℝ (u : E4))

/-- Only the centre lies on several radii. -/
theorem rayPoint_eq_iff {p q : S3 × unitInterval} :
    rayPoint p = rayPoint q ↔ p = q ∨ p.2 = 0 ∧ q.2 = 0 := by
  constructor
  · intro h
    have h2 : p.2 = q.2 := Subtype.ext (by rw [← norm_rayPoint, ← norm_rayPoint, h])
    by_cases h0 : q.2 = 0
    · exact .inr ⟨h2.trans h0, h0⟩
    · refine .inl (Prod.ext (Subtype.ext ?_) h2)
      have h1 : (p.2 : ℝ) • (p.1 : E4) = (q.2 : ℝ) • (q.1 : E4) := congrArg Subtype.val h
      rw [h2] at h1
      exact smul_right_injective E4 (fun h => h0 (Subtype.ext h)) h1
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · refine Subtype.ext ?_
      show (p.2 : ℝ) • (p.1 : E4) = (q.2 : ℝ) • (q.1 : E4)
      rw [h, h', Icc.coe_zero, zero_smul, zero_smul]

theorem surjective_rayPoint : Surjective rayPoint := by
  intro x
  have hx := mem_closedBall_zero_iff.1 x.2
  by_cases h : (x : E4) = 0
  · obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E4)) (r := 1)).2 zero_le_one
    exact ⟨(⟨u, hu⟩, 0), Subtype.ext (by rw [h]; exact zero_smul ℝ u)⟩
  · have hn := norm_ne_zero_iff.2 h
    refine ⟨(⟨‖(x : E4)‖⁻¹ • (x : E4), mem_sphere_zero_iff_norm.2 ?_⟩, ⟨_, norm_nonneg _, hx⟩),
      Subtype.ext ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · show ‖(x : E4)‖ • ‖(x : E4)‖⁻¹ • (x : E4) = x
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

end Points

/-- **Polar coordinates.**  A homeomorphism of the product of the sphere with the radii which keeps
the radius `0` gives a homeomorphism of the ball. -/
theorem exists_rayMap (Ψ : S3 × unitInterval ≃ₜ S3 × unitInterval)
    (h : ∀ p, (Ψ p).2 = 0 ↔ p.2 = 0) : ∃ R : B4 ≃ₜ B4, ∀ p, R (rayPoint p) = rayPoint (Ψ p) :=
  exists_homeomorph_of_fibres continuous_rayPoint surjective_rayPoint
    (continuous_rayPoint.comp Ψ.continuous) (surjective_rayPoint.comp Ψ.surjective) fun p q => by
      rw [rayPoint_eq_iff, rayPoint_eq_iff, Ψ.injective.eq_iff, h, h]

section Attach

/-- The point of the shell over the point `p.1` of the sphere at the time `p.2`. -/
def shellPoint (p : S3 × unitInterval) : B4 :=
  ⟨(1 - (p.2 : ℝ) / 2) • (p.1 : E4), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_of_nonneg (by linarith [p.2.2.2])]
    linarith [p.2.2.1]⟩

/-- The point at half the distance from the centre. -/
def halfPoint (x : B4) : B4 :=
  ⟨(1 / 2 : ℝ) • (x : E4), by
    rw [mem_closedBall_zero_iff, norm_smul]
    have := mem_closedBall_zero_iff.1 x.2
    norm_num
    linarith⟩

theorem norm_shellPoint (p : S3 × unitInterval) : ‖(shellPoint p : E4)‖ = 1 - p.2 / 2 := by
  show ‖(1 - (p.2 : ℝ) / 2) • (p.1 : E4)‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
    Real.norm_of_nonneg (by linarith [p.2.2.2])]

theorem norm_halfPoint (x : B4) : ‖(halfPoint x : E4)‖ = ‖(x : E4)‖ / 2 := by
  show ‖(1 / 2 : ℝ) • (x : E4)‖ = _
  rw [norm_smul]
  norm_num
  ring

theorem injective_shellPoint : Injective shellPoint := by
  intro p q h
  have h2 : (p.2 : ℝ) = q.2 := by
    have := congrArg (fun x : B4 => ‖(x : E4)‖) h
    simp only [norm_shellPoint] at this
    linarith
  have h1 : (1 - (p.2 : ℝ) / 2) • (p.1 : E4) = (1 - (q.2 : ℝ) / 2) • (q.1 : E4) :=
    congrArg Subtype.val h
  rw [h2] at h1
  exact Prod.ext (Subtype.ext (smul_right_injective E4 (by linarith [q.2.2.2] :
    (1 - (q.2 : ℝ) / 2) ≠ 0) h1)) (Subtype.ext h2)

theorem injective_halfPoint : Injective halfPoint := fun x y h => Subtype.ext <|
  smul_right_injective E4 (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)

/-- The shell and the smaller ball meet in the sphere of the radius `1 / 2`. -/
theorem shellPoint_eq_halfPoint_iff {p : S3 × unitInterval} {x : B4} :
    shellPoint p = halfPoint x ↔ p.2 = 1 ∧ x = spherePoint p.1 := by
  constructor
  · intro h
    have h1 := congrArg (fun x : B4 => ‖(x : E4)‖) h
    simp only [norm_shellPoint, norm_halfPoint] at h1
    have h2 : p.2 = 1 := Subtype.ext (by
      have := mem_closedBall_zero_iff.1 x.2
      show (p.2 : ℝ) = 1
      linarith [p.2.2.2])
    refine ⟨h2, injective_halfPoint (h.symm.trans (Subtype.ext ?_))⟩
    show (1 - (p.2 : ℝ) / 2) • (p.1 : E4) = (1 / 2 : ℝ) • (p.1 : E4)
    rw [h2, Icc.coe_one]
    norm_num
  · rintro ⟨h, rfl⟩
    refine Subtype.ext ?_
    show (1 - (p.2 : ℝ) / 2) • (p.1 : E4) = (1 / 2 : ℝ) • (p.1 : E4)
    rw [h, Icc.coe_one]
    norm_num

/-- The shell and the smaller ball fill the ball. -/
theorem surjective_sumElim : Surjective (Sum.elim shellPoint halfPoint) := by
  intro x
  obtain ⟨⟨u, r⟩, rfl⟩ := surjective_rayPoint x
  rcases le_total (r : ℝ) (1 / 2) with h | h
  · refine ⟨.inr (rayPoint (u, ⟨2 * r, by linarith [r.2.1], by linarith⟩)), Subtype.ext ?_⟩
    show (1 / 2 : ℝ) • (2 * (r : ℝ)) • (u : E4) = (r : ℝ) • (u : E4)
    rw [smul_smul]
    congr 1
    ring
  · refine ⟨.inl (u, ⟨2 - 2 * r, by linarith [r.2.2], by linarith⟩), Subtype.ext ?_⟩
    show (1 - (2 - 2 * (r : ℝ)) / 2) • (u : E4) = (r : ℝ) • (u : E4)
    congr 1
    ring

/-- The part of the surface `A` at the times from `0` to `1` in the shell, and the set `T` in the
ball inside. -/
def attach (A : Set (S3 × ℝ)) (T : Set B4) : Set B4 :=
  shellPoint '' {p | (p.1, (p.2 : ℝ)) ∈ A} ∪ halfPoint '' T

variable {A A' : Set (S3 × ℝ)} {T T' : Set B4}

theorem shellPoint_mem_attach {p : S3 × unitInterval} :
    shellPoint p ∈ attach A T ↔ (p.1, (p.2 : ℝ)) ∈ A ∨ p.2 = 1 ∧ spherePoint p.1 ∈ T := by
  refine or_congr injective_shellPoint.mem_set_image ⟨?_, fun h => ⟨_, h.2, ?_⟩⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨h1, rfl⟩ := shellPoint_eq_halfPoint_iff.1 h.symm
    exact ⟨h1, hx⟩
  · exact (shellPoint_eq_halfPoint_iff.2 ⟨h.1, rfl⟩).symm

theorem halfPoint_mem_attach {x : B4} :
    halfPoint x ∈ attach A T ↔ (∃ u, x = spherePoint u ∧ (u, 1) ∈ A) ∨ x ∈ T := by
  refine or_congr ⟨?_, ?_⟩ injective_halfPoint.mem_set_image
  · rintro ⟨p, hp, h⟩
    obtain ⟨h1, rfl⟩ := shellPoint_eq_halfPoint_iff.1 h
    rw [mem_ofPred_eq, h1] at hp
    exact ⟨_, rfl, hp⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨(u, 1), hu, shellPoint_eq_halfPoint_iff.2 ⟨rfl, rfl⟩⟩

end Attach

/-- A homeomorphism of the ball that is `β` on the sphere carries the subset `T` to `T'`. -/
def Carries (β : S3 ≃ₜ S3) (T T' : Set B4) : Prop :=
  ∃ H : B4 ≃ₜ B4, (∀ u, H (spherePoint u) = spherePoint (β u)) ∧ ∀ x, x ∈ T ↔ H x ∈ T'

namespace Carries

variable {β γ : S3 ≃ₜ S3} {T T' T'' : Set B4}

protected theorem refl (T : Set B4) : Carries (Homeomorph.refl S3) T T :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => Iff.rfl⟩

theorem trans (h : Carries β T T') (h' : Carries γ T' T'') : Carries (β.trans γ) T T'' := by
  obtain ⟨H, hH, hT⟩ := h
  obtain ⟨H', hH', hT'⟩ := h'
  exact ⟨H.trans H', fun u => (congrArg H' (hH u)).trans (hH' _), fun x => (hT x).trans (hT' _)⟩

theorem symm (h : Carries β T T') : Carries β.symm T' T := by
  obtain ⟨H, hH, hT⟩ := h
  refine ⟨H.symm, fun u => ?_, fun x => ?_⟩
  · rw [H.symm_apply_eq, hH, β.apply_symm_apply]
  · rw [hT, H.apply_symm_apply]

/-- **Homeomorphisms of the two pieces.**  A homeomorphism of the shell and one of the ball inside
which agree where the two meet give a homeomorphism of the ball. -/
theorem attach {A A' : Set (S3 × ℝ)} (Ψ : S3 × unitInterval ≃ₜ S3 × unitInterval)
    (h0 : ∀ u, Ψ (u, 0) = (β u, 0)) (h1 : ∀ u, Ψ (u, 1) = (γ u, 1))
    (hA : ∀ p, (p.1, (p.2 : ℝ)) ∈ A ↔ ((Ψ p).1, ((Ψ p).2 : ℝ)) ∈ A') (h : Carries γ T T') :
    Carries β (attach A T) (attach A' T') := by
  obtain ⟨H, hH, hT⟩ := h
  have hc : Continuous (Sum.elim shellPoint halfPoint) :=
    (Continuous.subtype_mk (by fun_prop) _).sumElim (Continuous.subtype_mk (by fun_prop) _)
  have hi : ∀ p, (Ψ p).2 = 1 ↔ p.2 = 1 := fun p => by
    constructor
    · intro h
      have h2 : Ψ (γ.symm (Ψ p).1, 1) = Ψ p := by
        rw [h1, γ.apply_symm_apply, ← h]
      rw [← Ψ.injective h2]
    · intro h
      rw [show p = (p.1, 1) from Prod.ext rfl h, h1]
  have hm : ∀ p x, p.2 = 1 ∧ x = spherePoint p.1 ↔
      (Ψ p).2 = 1 ∧ H x = spherePoint (Ψ p).1 := fun p x => by
    rw [hi]
    refine and_congr_right fun h => ?_
    rw [show p = (p.1, 1) from Prod.ext rfl h, h1, ← hH, H.injective.eq_iff]
  obtain ⟨R, hR⟩ := exists_homeomorph_of_fibres hc surjective_sumElim
    (hc.comp (Ψ.sumCongr H).continuous) (surjective_sumElim.comp (Ψ.sumCongr H).surjective) (by
      rintro (p | x) (q | y)
      · exact injective_shellPoint.eq_iff.trans
          (Ψ.injective.eq_iff.symm.trans injective_shellPoint.eq_iff.symm)
      · exact shellPoint_eq_halfPoint_iff.trans
          ((hm p y).trans shellPoint_eq_halfPoint_iff.symm)
      · exact eq_comm.trans (shellPoint_eq_halfPoint_iff.trans
          ((hm q x).trans (shellPoint_eq_halfPoint_iff.symm.trans eq_comm)))
      · exact injective_halfPoint.eq_iff.trans
          (H.injective.eq_iff.symm.trans injective_halfPoint.eq_iff.symm))
  have hRs : ∀ p, R (shellPoint p) = shellPoint (Ψ p) := fun p => hR (.inl p)
  have hRh : ∀ x, R (halfPoint x) = halfPoint (H x) := fun x => hR (.inr x)
  have hs : ∀ u, spherePoint u = shellPoint (u, 0) := fun u => Subtype.ext (by
    show (u : E4) = (1 - ((0 : unitInterval) : ℝ) / 2) • (u : E4)
    simp)
  refine ⟨R, fun u => ?_, fun x => ?_⟩
  · rw [hs, hRs, h0, hs]
  · obtain ⟨p | y, rfl⟩ := surjective_sumElim x
    · show shellPoint p ∈ _ ↔ R (shellPoint p) ∈ _
      rw [hRs, shellPoint_mem_attach, shellPoint_mem_attach, hA, hi]
      refine or_congr_right (and_congr_right fun h => ?_)
      rw [hT, hH, show p = (p.1, 1) from Prod.ext rfl h, h1]
    · show halfPoint y ∈ _ ↔ R (halfPoint y) ∈ _
      rw [hRh, halfPoint_mem_attach, halfPoint_mem_attach, hT]
      refine or_congr_left ⟨?_, ?_⟩
      · rintro ⟨u, rfl, hu⟩
        refine ⟨γ u, hH u, ?_⟩
        have := (hA (u, 1)).1 hu
        rwa [h1] at this
      · rintro ⟨u, hu, hu'⟩
        obtain ⟨u, rfl⟩ := γ.surjective u
        rw [← hH] at hu
        refine ⟨u, H.injective hu, ?_⟩
        have := (hA (u, 1)).2
        rw [h1] at this
        exact this hu'

end Carries

section Stack

variable {A B : Set (S3 × ℝ)} {T : Set B4}

theorem spherePoint_eq_shellPoint (u : S3) : spherePoint u = shellPoint (u, 0) :=
  Subtype.ext (by
    show (u : E4) = (1 - ((0 : unitInterval) : ℝ) / 2) • (u : E4)
    simp)

theorem spherePoint_mem_attach {u : S3} : spherePoint u ∈ attach A T ↔ (u, 0) ∈ A := by
  rw [spherePoint_eq_shellPoint, shellPoint_mem_attach]
  simp

/-- The surface `A` at the times up to `1 / 2` and then the surface `B`, both twice as fast. -/
def stackSet (A B : Set (S3 × ℝ)) : Set (S3 × ℝ) :=
  {p | p.2 ≤ 1 / 2 ∧ (p.1, 2 * p.2) ∈ A} ∪ {p | 1 / 2 ≤ p.2 ∧ (p.1, 2 * p.2 - 1) ∈ B}

/-- The increasing homeomorphism of the radii which maps `1 / 2` to `1 / 4` and `3 / 4` to
`1 / 2`. -/
private def stackRadius : unitInterval ≃ₜ unitInterval where
  toFun r := ⟨max (r / 2) (max (r - 1 / 4) (2 * r - 1)), by
    have := r.2.1; have := r.2.2
    exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (max_le (by linarith)
      (by linarith))⟩⟩
  invFun r := ⟨min (2 * r) (min (r + 1 / 4) ((r + 1) / 2)), by
    have := r.2.1; have := r.2.2
    exact ⟨le_min (by linarith) (le_min (by linarith) (by linarith)),
      min_le_of_right_le (min_le_of_right_le (by linarith))⟩⟩
  left_inv r := Subtype.ext (by
    have := r.2.1; have := r.2.2
    show min (2 * max ((r : ℝ) / 2) (max (r - 1 / 4) (2 * r - 1)))
      (min (max ((r : ℝ) / 2) (max (r - 1 / 4) (2 * r - 1)) + 1 / 4)
        ((max ((r : ℝ) / 2) (max (r - 1 / 4) (2 * r - 1)) + 1) / 2)) = r
    rcases le_total (r : ℝ) (1 / 2) with h | h
    · rw [max_eq_left (max_le (by linarith) (by linarith)),
        min_eq_left (le_min (by linarith) (by linarith))]
      ring
    · rcases le_total (r : ℝ) (3 / 4) with h' | h'
      · rw [max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith),
          min_eq_right (min_le_of_left_le (by linarith)), min_eq_left (by linarith)]
        ring
      · rw [max_eq_right (le_max_of_le_left (by linarith)), max_eq_right (by linarith),
          min_eq_right (min_le_of_right_le (by linarith)), min_eq_right (by linarith)]
        ring)
  right_inv r := Subtype.ext (by
    have := r.2.1; have := r.2.2
    show max (min (2 * (r : ℝ)) (min (r + 1 / 4) ((r + 1) / 2)) / 2)
      (max (min (2 * (r : ℝ)) (min (r + 1 / 4) ((r + 1) / 2)) - 1 / 4)
        (2 * min (2 * (r : ℝ)) (min (r + 1 / 4) ((r + 1) / 2)) - 1)) = r
    rcases le_total (r : ℝ) (1 / 4) with h | h
    · rw [min_eq_left (le_min (by linarith) (by linarith)),
        max_eq_left (max_le (by linarith) (by linarith))]
      ring
    · rcases le_total (r : ℝ) (1 / 2) with h' | h'
      · rw [min_eq_right (min_le_of_left_le (by linarith)), min_eq_left (by linarith),
          max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith)]
        ring
      · rw [min_eq_right (min_le_of_right_le (by linarith)), min_eq_right (by linarith),
          max_eq_right (le_max_of_le_right (by linarith)), max_eq_right (by linarith)]
        ring)
  continuous_toFun := continuous_induced_rng.2 (show Continuous fun r : unitInterval =>
    max ((r : ℝ) / 2) (max ((r : ℝ) - 1 / 4) (2 * r - 1)) by fun_prop)
  continuous_invFun := continuous_induced_rng.2 (show Continuous fun r : unitInterval =>
    min (2 * (r : ℝ)) (min ((r : ℝ) + 1 / 4) ((r + 1) / 2)) by fun_prop)

private theorem stackRadius_apply (r : unitInterval) :
    (stackRadius r : ℝ) = max ((r : ℝ) / 2) (max ((r : ℝ) - 1 / 4) (2 * r - 1)) := rfl

/-- **Stacks.**  A stack of two surfaces with a cap is the first surface with a cap that consists of
the second surface and the cap. -/
theorem carries_attach_stackSet (A B : Set (S3 × ℝ)) (T : Set B4) :
    Carries (Homeomorph.refl S3) (attach (stackSet A B) T) (attach A (attach B T)) := by
  have h0 : stackRadius 0 = 0 := Subtype.ext (by rw [stackRadius_apply]; norm_num)
  obtain ⟨R, hR⟩ := exists_rayMap ((Homeomorph.refl S3).prodCongr stackRadius) fun p => by
    show stackRadius p.2 = 0 ↔ _
    conv_lhs => rw [← h0, stackRadius.injective.eq_iff]
  have hr : ∀ (u : S3) (r s : ℝ) (x y : B4), 0 ≤ r → r ≤ 1 →
      max (r / 2) (max (r - 1 / 4) (2 * r - 1)) = s → (x : E4) = r • (u : E4) →
      (y : E4) = s • (u : E4) → R x = y := fun u r s x y h0 h1 hs hx hy => by
    rw [show x = rayPoint (u, ⟨r, h0, h1⟩) from Subtype.ext hx, hR]
    refine Subtype.ext (Eq.trans ?_ hy.symm)
    rw [← hs]
    rfl
  refine ⟨R, fun u => ?_, fun x => ?_⟩
  · exact hr u 1 1 _ _ zero_le_one le_rfl (by norm_num) (one_smul ℝ (u : E4)).symm
      (one_smul ℝ (u : E4)).symm
  obtain ⟨⟨u, t⟩ | y, rfl⟩ := surjective_sumElim x
  · have ht0 := t.2.1
    have ht1 := t.2.2
    show shellPoint (u, t) ∈ _ ↔ R (shellPoint (u, t)) ∈ _
    have hone : ∀ s : unitInterval, s = 1 ↔ (s : ℝ) = 1 := fun s =>
      ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · rw [hr u (1 - t / 2) (1 - t) _ (shellPoint (u, ⟨2 * t, by linarith, by linarith⟩))
        (by linarith) (by linarith)
        (by rw [max_eq_right (le_max_of_le_left (by linarith)), max_eq_right (by linarith)]; ring)
        rfl (by show (1 - 2 * (t : ℝ) / 2) • (u : E4) = _; congr 1; ring),
        shellPoint_mem_attach, shellPoint_mem_attach, spherePoint_mem_attach, hone, hone]
      constructor
      · rintro ((⟨-, h1⟩ | ⟨h1, h2⟩) | ⟨h1, -⟩)
        · exact .inl h1
        · have h3 : (t : ℝ) = 1 / 2 := le_antisymm h h1
          refine .inr ⟨by show 2 * (t : ℝ) = 1; linarith, ?_⟩
          simpa [h3] using h2
        · exact absurd (h1 : (t : ℝ) = 1) (by linarith)
      · rintro (h1 | ⟨h1, h2⟩)
        · exact .inl (.inl ⟨h, h1⟩)
        · have h3 : (t : ℝ) = 1 / 2 := by linarith [(h1 : 2 * (t : ℝ) = 1)]
          refine .inl (.inr ⟨h3.ge, ?_⟩)
          simpa [h3] using h2
    · rw [hr u (1 - t / 2) (3 / 4 - t / 2) _
        (halfPoint (shellPoint (u, ⟨2 * t - 1, by linarith, by linarith⟩)))
        (by linarith) (by linarith)
        (by rw [max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith)]; ring)
        rfl (by
          show (1 / 2 : ℝ) • (1 - (2 * (t : ℝ) - 1) / 2) • (u : E4) = _
          rw [smul_smul]
          congr 1
          ring),
        shellPoint_mem_attach, halfPoint_mem_attach, shellPoint_mem_attach, hone, hone]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨-, h2⟩) | ⟨h1, h2⟩)
        · have h3 : (t : ℝ) = 1 / 2 := le_antisymm h1 h
          refine .inl ⟨u, ?_, by simpa [h3] using h2⟩
          rw [spherePoint_eq_shellPoint]
          congr 2
          exact Subtype.ext (by show 2 * (t : ℝ) - 1 = 0; linarith)
        · exact .inr (.inl h2)
        · exact .inr (.inr ⟨by show 2 * (t : ℝ) - 1 = 1; linarith [(h1 : (t : ℝ) = 1)], h2⟩)
      · rintro (⟨v, h1, h2⟩ | h1 | ⟨h1, h2⟩)
        · rw [spherePoint_eq_shellPoint] at h1
          obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 (injective_shellPoint h1)
          have h4 : (t : ℝ) = 1 / 2 := by
            have : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val h3
            linarith
          exact .inl (.inl ⟨h4.le, by simpa [h4] using h2⟩)
        · exact .inl (.inr ⟨h, h1⟩)
        · exact .inr ⟨by show (t : ℝ) = 1; linarith [(h1 : 2 * (t : ℝ) - 1 = 1)], h2⟩
  · show halfPoint y ∈ _ ↔ R (halfPoint y) ∈ _
    obtain ⟨⟨u, s⟩, rfl⟩ := surjective_rayPoint y
    have hs0 := s.2.1
    have hs1 := s.2.2
    rw [hr u (s / 2) (s / 4) _ (halfPoint (halfPoint (rayPoint (u, s)))) (by linarith)
      (by linarith) (by rw [max_eq_left (max_le (by linarith) (by linarith))]; ring)
      (by show (1 / 2 : ℝ) • (s : ℝ) • (u : E4) = _; rw [smul_smul]; congr 1; ring)
      (by
        show (1 / 2 : ℝ) • (1 / 2 : ℝ) • (s : ℝ) • (u : E4) = _
        rw [smul_smul, smul_smul]
        congr 1
        ring), halfPoint_mem_attach, halfPoint_mem_attach, halfPoint_mem_attach]
    constructor
    · rintro (⟨v, h1, ⟨h2, -⟩ | ⟨-, h2⟩⟩ | h1)
      · norm_num at h2
      · exact .inr (.inl ⟨v, h1, by norm_num at h2; exact h2⟩)
      · exact .inr (.inr h1)
    · rintro (⟨v, h1, -⟩ | ⟨v, h1, h2⟩ | h1)
      · have := congrArg (fun x : B4 => ‖(x : E4)‖) h1
        simp only [norm_halfPoint, norm_rayPoint] at this
        have h2 : ‖(v : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
        rw [show ((spherePoint v : B4) : E4) = v from rfl, h2] at this
        linarith
      · exact .inl ⟨v, h1, .inr ⟨by norm_num, by norm_num; exact h2⟩⟩
      · exact .inr h1

end Stack

end FurtherProofs.HaydenSundberg
