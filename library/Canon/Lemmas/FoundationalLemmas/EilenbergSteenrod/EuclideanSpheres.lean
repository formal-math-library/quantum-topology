import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.Spheres

/-!
# The values of an Eilenberg–Steenrod theory on the Euclidean spheres

With `M = H^0(pt)`: `H^0(S^0) = M × M`, `H^q(S^0) = 0` for `q ≠ 0`; for `n ≥ 1`,
`H^0(S^n) = H^n(S^n) = M` and every other group is zero.
-/

open CategoryTheory Opposite

noncomputable section

namespace FoundationalLemmas.EilenbergSteenrodValues

open TopPair

/-- The sphere `S^n` in `ℝ^{n+1}`. -/
abbrev sphere (n : ℕ) : TopCat.{0} := unitSphere (EuclideanSpace ℝ (Fin (n + 1)))

/-- The sphere of `ℝ × ℝ^{n+1}` is `S^{n+1}`. -/
def sphereSuccIso (n : ℕ) : bigSphere (EuclideanSpace ℝ (Fin (n + 1))) ≅ sphere (n + 1) :=
  let V := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))
  let L : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr (by
      rw [show Module.finrank ℝ V = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1))) from
        (WithLp.linearEquiv 2 ℝ _).finrank_eq]
      simp; omega))).repr
  TopCat.isoOfHomeo (L.toHomeomorph.subtype fun x => by simp)

variable {R : Type} [Ring R] (T : EilenbergSteenrodCohomology.{0} R)

/-- A homeomorphism induces an isomorphism. -/
def absoluteEquiv (q : ℕ) {X Y : TopCat.{0}} (e : X ≅ Y) :
    absolute T q Y ≃ₗ[R] absolute T q X :=
  ((T.H q).mapIso (incl.mapIso e).op).toLinearEquiv

/-- The point of `S^0` with positive coordinate, and the complementary point. -/
def positiveHalf : Set (sphere 0) := {v | 0 < (v : EuclideanSpace ℝ (Fin 1)) 0}

/-- The coordinate of a point of `S^0` is `1` or `-1`. -/
theorem sphere_zero_coord (v : sphere 0) :
    (v : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (v : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  have h : ‖(v : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  rw [EuclideanSpace.norm_eq] at h
  simpa [Real.sqrt_sq_eq_abs, abs_eq] using h

/-- The positive half of `S^0` is clopen. -/
theorem isClopen_positiveHalf : IsClopen positiveHalf := by
  have hc : Continuous fun v : sphere 0 => (v : EuclideanSpace ℝ (Fin 1)) 0 := by fun_prop
  refine ⟨?_, isOpen_lt continuous_const hc⟩
  have : positiveHalf = {v : sphere 0 | (v : EuclideanSpace ℝ (Fin 1)) 0 = 1} := by
    ext v
    rcases sphere_zero_coord v with h | h <;> simp [positiveHalf, h]; norm_num
  rw [this]
  exact isClosed_eq hc continuous_const

/-- The points `1` and `-1` of `S^0`. -/
def sphereZeroPoint (t : ℝ) (ht : |t| = 1) : sphere 0 :=
  ⟨!₂[t], mem_sphere_zero_iff_norm.2 (by simp [EuclideanSpace.norm_eq, ht])⟩

/-- Two points of `S^0` with coordinates of the same sign are equal. -/
theorem sphere_zero_ext {v w : sphere 0}
    (h : (0 < (v : EuclideanSpace ℝ (Fin 1)) 0) ↔ 0 < (w : EuclideanSpace ℝ (Fin 1)) 0) :
    v = w := by
  apply Subtype.ext
  ext i
  rw [Fin.fin_one_eq_zero i]
  rcases sphere_zero_coord v with hv | hv <;> rcases sphere_zero_coord w with hw | hw <;>
    rw [hv, hw] <;> rw [hv, hw] at h <;> norm_num at h

/-- The two halves of `S^0` are points. -/
theorem halves_restrict_toPoint_bijective (q : ℕ) :
    Function.Bijective (restrict T q (toPoint (TopCat.of positiveHalf))) ∧
      Function.Bijective (restrict T q (toPoint (TopCat.of ↥positiveHalfᶜ))) := by
  constructor
  · refine restrict_toPoint_bijective T q
      (⟨sphereZeroPoint 1 abs_one, by simp [positiveHalf, sphereZeroPoint]⟩ : positiveHalf) ?_
    rw [show ContinuousMap.id positiveHalf = ContinuousMap.const positiveHalf
        (⟨sphereZeroPoint 1 abs_one, by simp [positiveHalf, sphereZeroPoint]⟩ : positiveHalf) from
      ContinuousMap.ext fun v => Subtype.ext
        (sphere_zero_ext (iff_of_true v.2 (by simp [sphereZeroPoint])))]
    exact ContinuousMap.Homotopy.refl _
  · refine restrict_toPoint_bijective T q
      (⟨sphereZeroPoint (-1) (by simp), by simp [positiveHalf, sphereZeroPoint]⟩ :
        ↥positiveHalfᶜ) ?_
    rw [show ContinuousMap.id ↥positiveHalfᶜ = ContinuousMap.const ↥positiveHalfᶜ
        (⟨sphereZeroPoint (-1) (by simp), by simp [positiveHalf, sphereZeroPoint]⟩ :
          ↥positiveHalfᶜ) from
      ContinuousMap.ext fun v => Subtype.ext
        (sphere_zero_ext (iff_of_false v.2 (by simp [sphereZeroPoint])))]
    exact ContinuousMap.Homotopy.refl _

/-- `H^q(S^0) = H^q(pt) × H^q(pt)`, with the constants on the diagonal. -/
theorem exists_sphere_zero_equiv (q : ℕ) :
    ∃ e : absolute T q (sphere 0) ≃ₗ[R] absolute T q point × absolute T q point,
      ∀ m, e (restrict T q (toPoint (sphere 0)) m) = (m, m) := by
  obtain ⟨h₁, h₂⟩ := halves_restrict_toPoint_bijective T q
  refine ⟨(LinearEquiv.ofBijective _
      (restrict_prod_bijective_of_isClopen T positiveHalf isClopen_positiveHalf q)).trans
    ((LinearEquiv.ofBijective _ h₁).symm.prodCongr (LinearEquiv.ofBijective _ h₂).symm),
    fun m => ?_⟩
  refine Prod.ext ((LinearEquiv.symm_apply_eq _).2 ?_) ((LinearEquiv.symm_apply_eq _).2 ?_)
  · exact (restrict_comp_apply T q (subsetIncl positiveHalf) (toPoint (sphere 0)) m).symm
  · exact (restrict_comp_apply T q (subsetIncl positiveHalfᶜ) (toPoint (sphere 0)) m).symm

/-- A point of `S^n`. -/
def spherePole (n : ℕ) : sphere n :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- For `n ≥ 1` every class in `H^0(S^n)` is constant. -/
theorem sphere_succ_zero_bijective (n : ℕ) :
    Function.Bijective (restrict T 0 (toPoint (sphere (n + 1)))) := by
  have h := bigSphere_zero_bijective (EuclideanSpace ℝ (Fin (n + 1))) T (spherePole n)
  have e : toPoint (bigSphere (EuclideanSpace ℝ (Fin (n + 1)))) =
      (sphereSuccIso n).hom ≫ toPoint (sphere (n + 1)) := rfl
  have hfun : ⇑(restrict T 0 (toPoint (bigSphere (EuclideanSpace ℝ (Fin (n + 1)))))) =
      absoluteEquiv T 0 (sphereSuccIso n) ∘ restrict T 0 (toPoint (sphere (n + 1))) := by
    funext m
    rw [e, restrict_comp_apply]
    rfl
  rw [hfun] at h
  exact ((absoluteEquiv T 0 (sphereSuccIso n)).bijective.of_comp_iff' _).1 h

/-- `H^1(S^1) = H^0(pt)`. -/
theorem nonempty_circle_equiv :
    Nonempty (absolute T 1 (sphere 1) ≃ₗ[R] absolute T 0 point) := by
  obtain ⟨e, he⟩ := exists_sphere_zero_equiv T 0
  obtain ⟨k⟩ := nonempty_bigSphere_one_equiv (EuclideanSpace ℝ (Fin 1)) T
    ((LinearMap.fst R (absolute T 0 point) (absolute T 0 point) -
      LinearMap.snd R (absolute T 0 point) (absolute T 0 point)).comp e.toLinearMap)
    (fun m => ⟨e.symm (m, 0), by simp⟩) (by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero,
        LinearMap.mem_range]
      exact ⟨fun h => ⟨(e x).1, e.injective ((he _).trans (Prod.ext rfl h))⟩,
        fun ⟨m, hm⟩ => by rw [← hm, he]⟩)
  exact ⟨(absoluteEquiv T 1 (sphereSuccIso 0)).trans k⟩

/-- For `n ≥ 1` the group `H^1(S^{n+1})` is zero. -/
theorem subsingleton_sphere_one (n : ℕ) : Subsingleton (absolute T 1 (sphere (n + 2))) := by
  obtain ⟨k⟩ := nonempty_bigSphere_one_equiv (EuclideanSpace ℝ (Fin (n + 2))) T
    (0 : absolute T 0 (sphere (n + 1)) →ₗ[R] PUnit.{1}) (fun y => ⟨0, Subsingleton.elim _ _⟩)
    (by rw [LinearMap.ker_zero, LinearMap.range_eq_top.2 (sphere_succ_zero_bijective T n).2])
  exact ((absoluteEquiv T 1 (sphereSuccIso (n + 1))).trans k).toEquiv.subsingleton

/-- `H^{q+2}(S^{n+1}) = H^{q+1}(S^n)`. -/
theorem nonempty_sphere_suspension (n q : ℕ) :
    Nonempty (absolute T (q + 2) (sphere (n + 1)) ≃ₗ[R] absolute T (q + 1) (sphere n)) := by
  obtain ⟨k⟩ := nonempty_bigSphere_equiv (EuclideanSpace ℝ (Fin (n + 1))) T q.succ_ne_zero
  exact ⟨(absoluteEquiv T (q + 2) (sphereSuccIso n)).trans k⟩

/-- **The spheres.** For `n ≥ 1`, `H^0(S^n)` and `H^n(S^n)` are `H^0(pt)`. -/
theorem nonempty_sphere_equiv (n : ℕ) :
    Nonempty (absolute T 0 (sphere (n + 1)) ≃ₗ[R] absolute T 0 point) ∧
      Nonempty (absolute T (n + 1) (sphere (n + 1)) ≃ₗ[R] absolute T 0 point) := by
  refine ⟨⟨(LinearEquiv.ofBijective _ (sphere_succ_zero_bijective T n)).symm⟩, ?_⟩
  induction n with
  | zero => exact nonempty_circle_equiv T
  | succ n ih =>
    obtain ⟨k⟩ := nonempty_sphere_suspension T (n + 1) n
    exact ⟨k.trans ih.some⟩

/-- `H^q(S^n) = 0` unless `q = 0` or `q = n`. -/
theorem subsingleton_sphere (n q : ℕ) (h0 : q ≠ 0) (hn : q ≠ n) :
    Subsingleton (absolute T q (sphere n)) := by
  induction n generalizing q with
  | zero =>
    obtain ⟨e, -⟩ := exists_sphere_zero_equiv T q
    have := subsingleton_point T h0
    exact e.toEquiv.subsingleton
  | succ n ih =>
    rcases q with _ | _ | q
    · exact absurd rfl h0
    · rcases n with _ | n
      · exact absurd rfl hn
      · exact subsingleton_sphere_one T n
    · obtain ⟨k⟩ := nonempty_sphere_suspension T n q
      have := ih (q + 1) q.succ_ne_zero (by omega)
      exact k.toEquiv.subsingleton

end FoundationalLemmas.EilenbergSteenrodValues
