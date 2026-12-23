/-
Two parallel circles in the 3-sphere that the antipodal map exchanges.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Knot.ParallelExistence
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeParallelField

/-!
# Two parallel circles in the 3-sphere

Parallel to a great circle of the 3-sphere, on opposite sides, run two circles with the same
direction.  The antipodal map exchanges them.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.antipode`: the antipodal map.
* `FurtherTheorems.LinksInSpheres.exists_exchanged`: a link whose two components it exchanges.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric Lasagna Function

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The antipodal map of the 3-sphere. -/
def antipode : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := Equiv.neg S3
  contMDiff_toFun := contMDiff_neg_sphere
  contMDiff_invFun := contMDiff_neg_sphere

/-- The two circles as parametrised curves: the first moved by half a turn is antipodal to the
second. -/
theorem antipode_tubeMap (t : ℝ) (w : ℂ) :
    antipode (Knot.SphereTube.tubeMap 0 (t, w)) = Knot.SphereTube.tubeMap 0 (t + Real.pi, -w) := by
  refine Subtype.ext ?_
  change -(Knot.SphereTube.tubeFun 0 (t, w)) = Knot.SphereTube.tubeFun 0 (t + Real.pi, -w)
  ext i
  fin_cases i <;> simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist, Knot.SphereTube.rho]

/-- The antipodal map on the fields along these curves. -/
theorem antipode_parallelField (t : ℝ) (w v : ℂ) :
    tangentMap (𝓡 3) (𝓡 3) antipode ((Knot.SphereTube.tube 0).parallelField w v 0 t) =
      (Knot.SphereTube.tube 0).parallelField (-w) (-v) 0 (t + Real.pi) := by
  have hT : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Knot.SphereTube.tube 0 0) :=
    ((Knot.SphereTube.tube 0).contMDiff 0).mdifferentiable (by simp)
  have hm₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + Real.pi) t (.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).add_const Real.pi)
  have hm₂ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => -w) w (-.id ℝ ℂ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_id w).neg
  have hm := HasMFDerivAt.prodMap (p := (t, w)) hm₁ hm₂
  let p : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ) := ⟨(t, w), ((0 : ℝ), v)⟩
  have h1 : tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (antipode ∘ Knot.SphereTube.tube 0 0) p = _ :=
    tangentMap_comp_at p ((antipode.contMDiff _).mdifferentiableAt (by simp)) (hT _)
  have h2 : tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Knot.SphereTube.tube 0 0 ∘
      Prod.map (fun s : ℝ => s + Real.pi) fun w : ℂ => -w) p = _ :=
    tangentMap_comp_at p (hT _) hm.mdifferentiableAt
  have h3 : antipode ∘ Knot.SphereTube.tube 0 0 = Knot.SphereTube.tube 0 0 ∘
      Prod.map (fun s : ℝ => s + Real.pi) fun w : ℂ => -w :=
    funext fun p => antipode_tubeMap p.1 p.2
  have h4 : tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (Prod.map (fun s : ℝ => s + Real.pi) fun w : ℂ => -w) p =
      ⟨(t + Real.pi, -w), ((0 : ℝ), -v)⟩ :=
    congrArg (Bundle.TotalSpace.mk (t + Real.pi, -w)) ((DFunLike.congr_fun hm.mfderiv
      ((0 : ℝ), v)).trans (Prod.ext (DFunLike.congr_fun hm₁.mfderiv (0 : ℝ))
        (DFunLike.congr_fun hm₂.mfderiv v)))
  rw [h3, h2, h4] at h1
  exact h1.symm

/-- There is a framed oriented link in the 3-sphere which the antipodal map carries to itself, with
its framing, but which has a point that no path in the link joins to its antipode. -/
theorem exists_exchanged : ∃ K : SphereLink,
    tangentMap (𝓡 3) (𝓡 3) antipode '' K.tangents = K.tangents ∧
    tangentMap (𝓡 3) (𝓡 3) antipode '' K.framing = K.framing ∧
    ∃ x ∈ K.carrier, ¬ JoinedIn K.carrier x (antipode x) := by
  let side : Fin 2 → ℂ := fun j => if j = 0 then 1 else -1
  have hside : ∀ j, side (1 - j) = -side j := fun j => by fin_cases j <;> simp [side]
  have hI : ∀ j, side j * Complex.I ≠ 0 := fun j => by fin_cases j <;> simp [side]
  have hinj : Injective side := fun i j h => by
    have h1 : (1 : ℂ) ≠ -1 := by norm_num
    fin_cases i <;> fin_cases j <;> simp_all [side, eq_comm]
  obtain ⟨D, hD⟩ := (Knot.SphereTube.tube 0).exists_constLink side hinj
  replace hD : ∀ j t, D j t = Knot.SphereTube.tubeMap 0 (t, side j) := hD
  have hsm : ∀ j, MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) (D j) := fun j =>
    (D.contMDiff j).mdifferentiable (by simp)
  have hT : ∀ j t (a : ℝ), (⟨D j t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D j) t (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) S3) = tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (D j) ⟨t, a⟩ := fun j t a => by
    refine congrArg (Bundle.TotalSpace.mk (D j t)) ?_
    exact (map_smul _ _ _).symm.trans (congrArg _ (mul_one a))
  have he : ∀ i, (fun s => Knot.SphereTube.tube 0 0 (1 * s, side i)) = D i := fun i =>
    funext fun s => by rw [one_mul]; exact (hD i s).symm
  let K : SphereLink := ⟨{v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨D i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D i) t (1 : ℝ)⟩},
    {v | ∃ i t, v = (Knot.SphereTube.tube 0).parallelField (side i) (side i * Complex.I) 0 t}, 2, D,
    fun i t => (Knot.SphereTube.tube 0).parallelField (side i) (side i * Complex.I) 0 t,
    fun i => (Knot.SphereTube.tube 0).contMDiff_parallelField _ _ _,
    fun i => (Knot.SphereTube.tube 0).periodic_parallelField _ _ _, fun i t => (hD i t).symm,
    fun i t c h => (Knot.SphereTube.tube 0).parallelField_ne (hI i) (side i) 0 1 t c (by
      rw [he i, one_mul]
      exact h.trans (by rw [hD i t]; rfl)), rfl, rfl⟩
  have hj : ∀ j t, antipode (D j t) = D (1 - j) (t + Real.pi) := fun j t => by
    rw [hD, hD, antipode_tubeMap, hside]
  have hi : ∀ v : TangentBundle (𝓡 3) S3,
      tangentMap (𝓡 3) (𝓡 3) antipode (tangentMap (𝓡 3) (𝓡 3) antipode v) = v := fun v => by
    have hd : MDifferentiable (𝓡 3) (𝓡 3) antipode := antipode.mdifferentiable (by simp)
    rw [← tangentMap_comp_at _ (hd _) (hd _), show antipode ∘ antipode = id from funext neg_neg,
      tangentMap_id]
    rfl
  have hm : ∀ {V : Set (TangentBundle (𝓡 3) S3)},
      (∀ v ∈ V, tangentMap (𝓡 3) (𝓡 3) antipode v ∈ V) → tangentMap (𝓡 3) (𝓡 3) antipode '' V = V :=
    fun h => Set.Subset.antisymm (Set.image_subset_iff.2 h) fun v hv => ⟨_, h v hv, hi v⟩
  refine ⟨K, hm ?_, hm ?_, D 0 0, ⟨_, ⟨0, 0, 1, one_pos, rfl⟩, rfl⟩, ?_⟩
  · rintro _ ⟨j, t, a, ha, rfl⟩
    refine ⟨1 - j, t + Real.pi, a, ha, ?_⟩
    rw [hT, hT]
    have h1 := tangentMap_comp_at (⟨t, a⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
      ((antipode.contMDiff _).mdifferentiableAt (by simp)) (hsm j t)
    have h2 := tangentMap_comp_at (f := fun s : ℝ => s + Real.pi)
      (⟨t, a⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) (hsm (1 - j) (t + Real.pi))
      ((differentiableAt_id.add_const Real.pi).mdifferentiableAt)
    rw [← h1, show antipode ∘ D j = D (1 - j) ∘ fun s : ℝ => s + Real.pi from funext (hj j), h2]
    exact congrArg _ (congrArg (Bundle.TotalSpace.mk (t + Real.pi)) (DFunLike.congr_fun
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).add_const Real.pi)).mfderiv a))
  · rintro _ ⟨j, t, rfl⟩
    refine ⟨1 - j, t + Real.pi, ?_⟩
    rw [hside, neg_mul]
    exact antipode_parallelField t (side j) _
  · rintro ⟨γ, hγ⟩
    have hc : ∀ j t, (D j t : EuclideanSpace ℝ (Fin 4)) 2 = (side j).re / √2 := fun j t => by
      rw [hD]
      change Knot.SphereTube.tubeFun 0 (t, side j) 2 = _
      have : ‖side j‖ = 1 := by fin_cases j <;> simp [side]
      simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist, Knot.SphereTube.rho, this]
      ring_nf
    have hcont : Continuous fun s => (γ s : EuclideanSpace ℝ (Fin 4)) 2 := by fun_prop
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := 0)
      ⟨1, by
        rw [γ.target, hj, hc]
        simp [side, neg_div]⟩ ⟨0, by
        rw [γ.source, hc]
        simp [side]⟩
    obtain ⟨v, ⟨j, t, a, -, rfl⟩, hv⟩ := hγ s
    change (γ s : EuclideanSpace ℝ (Fin 4)) 2 = 0 at hs
    rw [← hv, hc, div_eq_zero_iff] at hs
    rcases hs with h | h
    · fin_cases j <;> simp [side] at h
    · exact absurd h (by positivity)

end FurtherTheorems.LinksInSpheres

end
