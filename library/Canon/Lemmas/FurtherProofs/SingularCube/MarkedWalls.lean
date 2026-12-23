/-
The orbifold of all changes of a cube on a marked ground is marked.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedMap
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.SingularCube.Realization
import Canon.Lemmas.FurtherProofs.SingularForms.MarkedLink

/-!
# The marking of a cube

If the ground of a cube is marked by the arc, then the orbifold of all changes is marked by the line
times the arc.  Where and when the balls show the pictures of a link, the lift is that of the
link.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isMarked`
-/

open Metric Set Filter
open scoped Manifold ContDiff Topology Quaternion

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

namespace SaddleCube.Realization

variable {N : ℕ} {X : SaddleCube N} {m : ℕ} (R : X.Realization m)

/-- The points of the slices which are not singular are regular. -/
private theorem lift_mem_regular (v : Fin N → Fin 3) {y : (R.slice v).Space}
    (hy : y ∉ singularSet (𝓡 3) (R.slice v).Space) :
    (lift y : Cover (𝓡 3) (R.slice v).Space) ∈ regular := by
  obtain ⟨j, e, he, -⟩ := R.isLocalDiffeomorphAt v y
  rw [← he.mem_regular_iff he.lift_mem_source, he.apply_lift, ConeManifold.mem_regular_iff,
    proj_lift, ← ConeManifold.singularSet_eq]
  exact mt he.mem_singularSet_iff.1 hy

/-- The slices lie over the 3-sphere. -/
private theorem isOverSphere (v : Fin N → Fin 3) : (R.slice v).frame.IsOverSphere (R.homeo v) := by
  obtain ⟨S, B, hB, h⟩ := R.isSlice v
  let r : ConeManifold (R.equations.cone v) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => x
  have hS : S.IsOverSphere r := fun y hy =>
    ⟨ConeManifold.contMDiff_proj y, (R.base_ground ▸ hB.isPositiveOver) y hy⟩
  intro y hy
  obtain ⟨j, hx, hjq, hj⟩ := (h (proj y)).1
  obtain ⟨e, he⟩ := hj (proj y) hx
  have h1 : R.homeo v ∘ proj =ᶠ[𝓝 (lift (proj y))] (r ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      continuous_proj.continuousAt.eventually (by rwa [proj_lift])] with z hz hz'
    exact hz'.symm.trans (he.proj_apply hz).symm
  have h2 := (he.mem_regular_iff he.lift_mem_source).2 (lift_mem_regular_iff.2 hy)
  have h3 : (R.slice v).frame.cover.derivMatrix S.cover e (lift (proj y)) = 1 :=
    S.cover.eq_of_sum_smul_frame_eq (x := e (lift (proj y))) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ S.cover e _ i).symm.trans
        ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans
          (by simp [Matrix.one_apply]))
  have h4 := ((hS _ h2).1.comp _ (he.contMDiffAt he.lift_mem_source)).congr_of_eventuallyEq h1
  have h5 : 0 < ((R.slice v).frame.cover.derivMatrix sphereFrame (R.homeo v ∘ proj)
      (lift (proj y))).det := by
    rw [InstantonKnot.MetricFrame.derivMatrix_congr h1,
      InstantonKnot.MetricFrame.derivMatrix_comp (T' := S.cover)
        ((hS _ h2).1.mdifferentiableAt (by simp))
        ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)), h3, one_mul]
    exact (hS _ h2).2
  -- the other points over the same point
  have h6 := isMatched_base y
  have h7 : y ∈ (move (base y)).target := by
    simpa only [move_base] using (move (base y)).map_source h6.1
  have h8 : (move (base y)).symm y = lift (proj y) := by
    simpa only [move_base] using (move (base y)).left_inv h6.1
  rw [← h8] at h4
  have h9 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (R.homeo v ∘ proj) y := by
    refine (h4.comp y ((contMDiffOn_move_symm _).contMDiffAt
      ((move _).open_target.mem_nhds h7))).congr_of_eventuallyEq ?_
    filter_upwards [(move (base y)).open_target.mem_nhds h7] with z hz
    have h9 := proj_move (base y) ((move (base y)).map_target hz)
    rw [(move (base y)).right_inv hz] at h9
    exact congrArg (R.homeo v) h9
  have h10 := (R.slice v).frame.derivMatrix_move sphereFrame h6 (r := R.homeo v)
    (by rw [move_base]; exact h9.mdifferentiableAt (by simp))
  rw [move_base] at h10
  exact ⟨h9, by rwa [h10]⟩

variable {R}
  {c : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
    (Remodel c (ConeManifold (R.equations.surface X.isSaddleCube m))) 4} {F : QuaternionBundle T}
  {U : Remodel c (ConeManifold (R.equations.surface X.isSaddleCube m)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : R.ground.Space → ℍ[ℝ]}

/-- **The orbifold of all changes of a cube on a marked ground is marked.**  Where and when the balls
show the pictures of a link, the lift is that of the link. -/
theorem exists_isMarked (hf : R.ground.IsMarkedBy w f)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (R.bundle.remodel c).IsCovered F.toMetricBundle (.refl _) U) :
    ∃ (O : Unit ⊕ Unit → Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (p : Unit ⊕ Unit → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ]),
      F.IsMarked (univ ×ˢ w : Set (ℝ × _)) O p ∧
        ∀ (v : Fin N → Fin (m + 1)) (t : ℝ) (y : (R.slice (pictures v)).Space),
          (t, R.homeo _ y) ∈ stillRegion X.ball v → ∀ k,
            ((t, R.homeo _ y) ∈ O k ↔ y ∈ R.ground.liftSet w (R.homeo _) k) ∧
            (y ∈ R.ground.liftSet w (R.homeo _) k → U (t, R.homeo _ y) = .refl ℝ ℍ[ℝ] →
              p k (t, R.homeo _ y) =
                R.ground.liftFrame f (R.slice (pictures v)).frame (R.homeo _) k y) := by
  have h1 := R.isTotal.isMarked R.base_ground hf
  have h2 := (R.bundle.isIdentification_remodel c).isCovered.trans hF
  have h3 (x) : ∃ u : ℍ[ℝ], ‖u‖ = 1 ∧ (∀ q, U x q = u * q * u⁻¹) ∧
      (U x = .refl ℝ ℍ[ℝ] → u = 1) := by
    by_cases hx : U x = .refl ℝ ℍ[ℝ]
    · exact ⟨1, norm_one, by simp [hx], fun _ => rfl⟩
    · obtain ⟨f, -, hf⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => U x) (fun _ => hU x) fun _ => contDiffOn_const
      exact ⟨f 0, (hf 0 (mem_univ 0)).1, (hf 0 (mem_univ 0)).2, fun h => absurd h hx⟩
  choose u hu hUu hu1 using h3
  have h4 := h1.map (g := u) (F' := F) (j := (OpenPartialHomeomorph.refl _).trans (.refl _))
    (eq_univ_of_forall fun _ => ⟨mem_univ _, mem_univ _⟩)
    ⟨hu, _, h2, fun x p q => hU x p q, fun x _ q => hUu x q⟩
  refine ⟨_, _, h4, fun v t y h5 k => ?_⟩
  let i := (R.equations.surface X.isSaddleCube m).part ((Homeomorph.refl ℝ).prodCongr
    (R.homeo (pictures v))) (isOpen_stillRegion X.isSaddleCube v)
  have h6 : (t, y) ∈ i.source := ⟨mem_univ _, h5⟩
  obtain ⟨e, he⟩ := R.isStill v (t, y) h6
  have h7 := he.toIsLift.mem_singularSet_iff
  rw [singularSet_prod, ConeManifold.singularSet_eq] at h7
  have h8 (hy : y ∉ singularSet (𝓡 3) (R.slice (pictures v)).Space) :=
    cylinderRotor_eq (R.isOverSphere (pictures v)) (R.isStill v).toIsIdentification
      (r := fun q : ConeManifold (R.equations.surface X.isSaddleCube m) => q) (a := 0)
        (fun p hp => Prod.ext (add_zero _).symm rfl) h6 (R.lift_mem_regular _ hy)
  refine ⟨?_, fun hy hUy => ?_⟩
  · cases k <;> exact and_congr (and_iff_right (mem_univ t))
      (not_congr (h7.trans (and_iff_right (mem_univ t))))
  · refine (congrArg (· * _) (hu1 _ hUy)).trans ((one_mul _).trans ?_)
    cases k with
    | inl k => exact Eq.refl (f (R.ground.point.symm (R.homeo (pictures v) y)))
    | inr k => exact h8 hy.2

end SaddleCube.Realization

end FurtherProofs.SingularCube
