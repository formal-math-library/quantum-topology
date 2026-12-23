import Canon.Other.Proofs.Lemmas.TQFT.Collar.SolidTorus
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The open solid torus of revolution

The open solid torus `Canon.SolidTorusCollar.solidTorus` consists of the points of space at distance
less than `1` from the circle of radius `2` about the third axis. The open solid torus
`SolidTorus` of the Kauffman bracket is the product of a circle and a plane.

## Main results

* `Published3.Links.OpenSolidTorus.exists_diffeomorph`: the two are diffeomorphic, by a map that
  takes the core circle of the one to that of the other.
-/

open Canon.SolidTorusCollar Metric OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.OpenSolidTorus

/-- The place of a point in the half-plane through it that ends at the third axis, seen from the
point of the core circle in that half-plane. -/
def place (p : V) : ℂ := ⟨axisDist p - 2, p 2⟩

theorem norm_place (p : V) : ‖place p‖ = coreDist p := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  rfl

theorem axisDist_point {w : ℂ} (hw : ‖w‖ < 1) (u : Circle) : axisDist (point 1 w u) = 2 + w.re := by
  have h := neg_le_of_abs_le ((Complex.abs_re_le_norm w).trans hw.le)
  rw [axisDist, Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)]
  simp [point]
  linear_combination (2 + w.re) ^ 2 * normSq_circle u

theorem place_point {w : ℂ} (hw : ‖w‖ < 1) (u : Circle) : place (point 1 w u) = w := by
  rw [place, axisDist_point hw]
  exact Complex.ext (by simp) (by simp [point])

theorem along_point {w : ℂ} (hw : ‖w‖ < 1) (u : Circle) : along (point 1 w u) = u := by
  have h := neg_lt_of_abs_lt ((Complex.abs_re_le_norm w).trans_lt hw)
  have h' : 2 + w.re ≠ 0 := by linarith
  rw [along, axisDist_point hw]
  exact Complex.ext (by simp [point, h']) (by simp [point, h'])

theorem norm_along {p : V} (hp : coreDist p < 1) : ‖along p‖ = 1 := by
  have h := axisDist_pos hp
  have h' : axisDist p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, along]
  field_simp
  exact h'.symm

theorem point_place {p : V} (hp : coreDist p < 1) : point 1 (place p) (along p) = p := by
  have h := (axisDist_pos hp).ne'
  ext i
  fin_cases i <;> simp [point, place, along] <;> field_simp

theorem contDiffAt_axisDist {p : V} (hp : coreDist p < 1) : ContDiffAt ℝ ∞ axisDist p := by
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun x : V => x i) p :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt
  refine (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt fun h => ?_
  have := axisDist_pos hp
  simp [axisDist, h] at this

theorem contDiffAt_mk {f g : V → ℝ} {p : V} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun x => (⟨f x, g x⟩ : ℂ)) p :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p (hf.prodMk hg)

theorem contMDiff_along : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun p : solidTorus => along p.1 := fun p => by
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun x : V => x i) p.1 :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt
  have ha := contDiffAt_axisDist p.2
  have h0 := (axisDist_pos p.2).ne'
  exact (contDiffAt_mk ((hc 0).div ha h0) ((hc 1).div ha h0)).contMDiffAt.comp p
    contMDiff_subtype_val.contMDiffAt

theorem contMDiff_place : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
    fun p : solidTorus => univUnitBall.symm (place p.1) := fun p => by
  have hc : ContDiffAt ℝ ∞ (fun x : V => x 2) p.1 :=
    (EuclideanSpace.proj 2 : V →L[ℝ] ℝ).contDiff.contDiffAt
  have hp : ContDiffAt ℝ ∞ place p.1 :=
    contDiffAt_mk ((contDiffAt_axisDist p.2).sub contDiffAt_const) hc
  have hu : ContDiffAt ℝ ∞ (univUnitBall (E := ℂ)).symm (place p.1) :=
    contDiffOn_univUnitBall_symm.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 ((norm_place p.1).trans_lt p.2)))
  exact (hu.comp p.1 hp).contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt

theorem norm_univUnitBall (w : ℂ) : ‖univUnitBall w‖ < 1 :=
  mem_ball_zero_iff.1 (univUnitBall.map_source (Set.mem_univ w))

/-- The open solid torus of revolution is the product of the core circle and a plane. -/
def diffeomorph : solidTorus ≃ₘ^∞⟮𝓡 3, SolidTorus.model⟯ SolidTorus where
  toFun p := (⟨along p.1, mem_sphere_zero_iff_norm.2 (norm_along p.2)⟩,
    Complex.equivRealProdCLM (univUnitBall.symm (place p.1)))
  invFun q := ⟨point 1 (univUnitBall (Complex.equivRealProdCLM.symm q.2)) q.1, by
    change coreDist _ < 1
    rw [← norm_place, place_point (norm_univUnitBall _)]
    exact norm_univUnitBall _⟩
  left_inv p := Subtype.ext <| by
    have h : place p.1 ∈ univUnitBall.target :=
      mem_ball_zero_iff.2 ((norm_place p.1).trans_lt p.2)
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [univUnitBall.right_inv h]
    exact point_place p.2
  right_inv q := by
    refine Prod.ext (Circle.ext (along_point (norm_univUnitBall _) q.1)) ?_
    simp only [place_point (norm_univUnitBall _)]
    rw [univUnitBall.left_inv (Set.mem_univ _), ContinuousLinearEquiv.apply_symm_apply]
  contMDiff_toFun := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact (contMDiff_along.codRestrict_sphere _).prodMk
      (Complex.equivRealProdCLM.contDiff.contMDiff.comp contMDiff_place)
  contMDiff_invFun := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact contDiff_point.contMDiff.comp (contMDiff_const.prodMk_space
      ((contDiff_univUnitBall.contMDiff.comp
        (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_snd)).prodMk_space
          (contMDiff_coe_sphere.comp contMDiff_fst)))

/-- **The two open solid tori** are diffeomorphic, by a map that takes the points at distance `0`
from the core circle to the core circle. -/
theorem exists_diffeomorph : ∃ e : solidTorus ≃ₘ^∞⟮𝓡 3, SolidTorus.model⟯ SolidTorus,
    ∀ p, (e p).2 = 0 ↔ coreDist p.1 = 0 := by
  refine ⟨diffeomorph, fun p => ?_⟩
  change Complex.equivRealProdCLM (univUnitBall.symm (place p.1)) = 0 ↔ _
  rw [map_eq_zero_iff _ Complex.equivRealProdCLM.injective, ← norm_place, norm_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, univUnitBall_symm_apply_zero]⟩
  have hp : place p.1 ∈ univUnitBall.target :=
    mem_ball_zero_iff.2 ((norm_place p.1).trans_lt p.2)
  rw [← univUnitBall.right_inv hp, h, univUnitBall_apply_zero]

end Published3.Links.OpenSolidTorus
