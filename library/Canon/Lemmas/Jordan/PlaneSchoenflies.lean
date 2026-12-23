/-
The Schoenflies theorem in global form: a homeomorphism between two Jordan curves of the plane
extends to a homeomorphism of the plane.
-/
import Canon.Lemmas.Jordan.DiscNormal

/-!
# The Schoenflies theorem, global form

A homeomorphism between two Jordan curves of the plane extends to a homeomorphism of the plane
(`Jordan.exists_homeomorph_plane`).

Every Jordan curve is carried onto the unit circle by a homeomorphism of the plane
(`Jordan.IsJordanCurve.exists_homeomorph_image_eq_sphere`): the curve bounds an embedded disc
(`Jordan.exists_isEmbedding_closedBall`), whose interior a homeomorphism of the plane carries
onto the open unit disc (`Jordan.exists_homeomorph_image_ball`), and the curve is the frontier of
its inside.  So the statement reduces to a homeomorphism of the unit circle, which extends to the
plane as its cone `z ↦ ‖z‖ • h (z / ‖z‖)` (`Jordan.circleCone`,
`Jordan.exists_homeomorph_circleCone`).

## Main definitions and statements

* `Jordan.circleCone`: the cone of a map of the unit circle.
* `Jordan.exists_homeomorph_circleCone`: the cone of a homeomorphism of the unit circle is a
  homeomorphism of the plane.
* `Jordan.IsJordanCurve.exists_homeomorph_image_eq_sphere`: a homeomorphism of the plane carries
  a given Jordan curve onto the unit circle.
* `Jordan.exists_homeomorph_plane`: the Schoenflies theorem in global form.
-/

open Set Metric Topology

noncomputable section

namespace Jordan

/-! ### The cone of a map of the unit circle -/

/-- The *cone* of a map `h` of the unit circle: the map `z ↦ ‖z‖ • h (z / ‖z‖)` of the plane,
which sends `0` to `0`. -/
def circleCone (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * h (z / (‖z‖ : ℂ))

variable {h k : ℂ → ℂ}

@[simp]
theorem circleCone_zero (h : ℂ → ℂ) : circleCone h 0 = 0 := by
  simp [circleCone]

/-- A nonzero complex number divided by its norm lies on the unit circle. -/
theorem div_norm_mem_sphere {z : ℂ} (hz : z ≠ 0) : z / (‖z‖ : ℂ) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hz)]

/-- On the unit circle the cone of a map is the map. -/
theorem circleCone_of_mem_sphere (h : ℂ → ℂ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    circleCone h z = h z := by
  simp [circleCone, mem_sphere_zero_iff_norm.1 hz]

/-- The cone of a map of the unit circle to itself preserves the norm. -/
theorem norm_circleCone (hm : MapsTo h (sphere 0 1) (sphere 0 1)) (z : ℂ) :
    ‖circleCone h z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [circleCone, norm_mul, Complex.norm_real, norm_norm,
      mem_sphere_zero_iff_norm.1 (hm (div_norm_mem_sphere hz)), mul_one]

/-- The cone of a continuous map of the unit circle to itself is continuous. -/
theorem continuous_circleCone (hc : ContinuousOn h (sphere 0 1))
    (hm : MapsTo h (sphere 0 1) (sphere 0 1)) : Continuous (circleCone h) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = 0
  · -- at the origin: the cone preserves the norm
    subst hz
    rw [ContinuousAt, circleCone_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_circleCone hm]
    exact continuous_norm.tendsto' (0 : ℂ) 0 norm_zero
  · -- off the origin: a composition of continuous maps
    have hn : ContinuousOn (fun w : ℂ => (‖w‖ : ℂ)) {w : ℂ | w ≠ 0} :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    have hdiv : ContinuousOn (fun w : ℂ => w / (‖w‖ : ℂ)) {w : ℂ | w ≠ 0} :=
      continuousOn_id.div hn fun w hw => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    have hcone : ContinuousOn (circleCone h) {w : ℂ | w ≠ 0} :=
      hn.mul (hc.comp hdiv fun w hw => div_norm_mem_sphere hw)
    exact hcone.continuousAt (isOpen_ne.mem_nhds hz)

/-- The cones of two maps of the unit circle to itself, one a left inverse of the other, are
left inverse to each other. -/
theorem circleCone_circleCone (hm : MapsTo h (sphere 0 1) (sphere 0 1))
    (hkh : ∀ z ∈ sphere (0 : ℂ) 1, k (h z) = z) (z : ℂ) :
    circleCone k (circleCone h z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have h1 : circleCone h z / (‖z‖ : ℂ) = h (z / (‖z‖ : ℂ)) := by
      rw [circleCone, mul_div_cancel_left₀ _ hn]
    rw [circleCone, norm_circleCone hm, h1, hkh _ (div_norm_mem_sphere hz),
      mul_div_cancel₀ _ hn]

/-- **The cone of a homeomorphism of the unit circle** is a homeomorphism of the plane: two
continuous maps of the unit circle to itself that are inverse to each other extend to inverse
homeomorphisms of the plane. -/
theorem exists_homeomorph_circleCone (hc : ContinuousOn h (sphere 0 1))
    (kc : ContinuousOn k (sphere 0 1)) (hm : MapsTo h (sphere 0 1) (sphere 0 1))
    (km : MapsTo k (sphere 0 1) (sphere 0 1)) (hkh : ∀ z ∈ sphere (0 : ℂ) 1, k (h z) = z)
    (hhk : ∀ z ∈ sphere (0 : ℂ) 1, h (k z) = z) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn G h (sphere 0 1) ∧ EqOn G.symm k (sphere 0 1) :=
  ⟨{  toFun := circleCone h
      invFun := circleCone k
      left_inv := circleCone_circleCone hm hkh
      right_inv := circleCone_circleCone km hhk
      continuous_toFun := continuous_circleCone hc hm
      continuous_invFun := continuous_circleCone kc km },
    fun _ hz => circleCone_of_mem_sphere h hz, fun _ hz => circleCone_of_mem_sphere k hz⟩

/-! ### Jordan curves and the unit circle -/

/-- **Every Jordan curve of the plane is the unit circle up to a homeomorphism of the plane.** -/
theorem IsJordanCurve.exists_homeomorph_image_eq_sphere {J : Set ℂ} (hJ : IsJordanCurve J) :
    ∃ Ψ : ℂ ≃ₜ ℂ, Ψ '' J = sphere 0 1 := by
  classical
  have hfr := hJ.frontier_inside
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨f, hf, hfS, -⟩ := exists_isEmbedding_closedBall hγ hinj
  -- the embedded disc as a map of the plane
  set g : ℂ → ℂ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else 0 with hg
  have hgf : ∀ z : closedBall (0 : ℂ) 1, g z = f z := fun z => by
    simp only [hg, dif_pos z.2]
  have hgc : ContinuousOn g (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun z => (hgf z).symm
  have hginj : InjOn g (closedBall 0 1) := fun x hx y hy hxy => by
    have h1 : f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
      rw [← hgf ⟨x, hx⟩, ← hgf ⟨y, hy⟩]
      exact hxy
    exact congrArg Subtype.val (hf.injective h1)
  -- its image lies in a round disc
  obtain ⟨R, h1R, hR⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hgc).isBounded.subset_ball_lt 1 0
  obtain ⟨Ψ, -, hΨ⟩ := exists_homeomorph_image_ball (γ := g) one_pos h1R hgc hginj
    fun z hz => hR (mem_image_of_mem g hz)
  -- the curve is the image of the unit circle
  have hrange : range γ = g '' sphere 0 1 := by
    rw [← hfS]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, hgf z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz,
        (hgf ⟨z, sphere_subset_closedBall hz⟩).symm⟩
  refine ⟨Ψ, ?_⟩
  rw [← hfr, hrange, inside_image_sphere hgc hginj, Ψ.image_frontier, hΨ,
    frontier_ball (0 : ℂ) one_ne_zero]

/-! ### The theorem -/

/-- **The Schoenflies theorem, global form.**  A homeomorphism between two Jordan curves of the
plane extends to a homeomorphism of the plane. -/
theorem exists_homeomorph_plane {J J' : Set ℂ} {h₀ : ℂ → ℂ} (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J)
    (himg : h₀ '' J = J') : ∃ G : ℂ ≃ₜ ℂ, EqOn G h₀ J := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  obtain ⟨Ψ', hΨ'⟩ := hJ'.exists_homeomorph_image_eq_sphere
  -- the two curves and the unit circle
  have hΨmem : ∀ z ∈ sphere (0 : ℂ) 1, Ψ.symm z ∈ J := fun z hz => by
    rw [← hΨ] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [Ψ.symm_apply_apply]
  have hΨ'mem : ∀ z ∈ sphere (0 : ℂ) 1, Ψ'.symm z ∈ J' := fun z hz => by
    rw [← hΨ'] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [Ψ'.symm_apply_apply]
  have hΨS : ∀ w ∈ J, Ψ w ∈ sphere (0 : ℂ) 1 := fun w hw => by
    rw [← hΨ]
    exact mem_image_of_mem Ψ hw
  have hΨ'S : ∀ w ∈ J', Ψ' w ∈ sphere (0 : ℂ) 1 := fun w hw => by
    rw [← hΨ']
    exact mem_image_of_mem Ψ' hw
  -- the inverse of the homeomorphism of the curves
  have hsurj : ∀ w ∈ J', ∃ a ∈ J, h₀ a = w := fun w hw => by
    rw [← himg] at hw
    exact hw
  have hk₀c : ContinuousOn (Function.invFunOn h₀ J) J' := by
    rw [← himg]
    exact continuousOn_invFunOn hJ.isCompact hc hinj
  have hk₀mem : ∀ w ∈ J', Function.invFunOn h₀ J w ∈ J := fun w hw =>
    Function.invFunOn_mem (hsurj w hw)
  have hk₀r : ∀ w ∈ J', h₀ (Function.invFunOn h₀ J w) = w := fun w hw =>
    Function.invFunOn_eq (hsurj w hw)
  have hk₀l : ∀ w ∈ J, Function.invFunOn h₀ J (h₀ w) = w := fun w hw =>
    hinj.leftInvOn_invFunOn hw
  -- the cone of the homeomorphism of the unit circle
  obtain ⟨G₀, hG₀, -⟩ := exists_homeomorph_circleCone (h := fun z => Ψ' (h₀ (Ψ.symm z)))
    (k := fun z => Ψ (Function.invFunOn h₀ J (Ψ'.symm z)))
    (Ψ'.continuous.comp_continuousOn (hc.comp Ψ.symm.continuous.continuousOn hΨmem))
    (Ψ.continuous.comp_continuousOn (hk₀c.comp Ψ'.symm.continuous.continuousOn hΨ'mem))
    (fun z hz => hΨ'S _ (himg ▸ mem_image_of_mem h₀ (hΨmem z hz)))
    (fun z hz => hΨS _ (hk₀mem _ (hΨ'mem z hz)))
    (fun z hz => by
      show Ψ (Function.invFunOn h₀ J (Ψ'.symm (Ψ' (h₀ (Ψ.symm z))))) = z
      rw [Ψ'.symm_apply_apply, hk₀l _ (hΨmem z hz), Ψ.apply_symm_apply])
    (fun z hz => by
      show Ψ' (h₀ (Ψ.symm (Ψ (Function.invFunOn h₀ J (Ψ'.symm z))))) = z
      rw [Ψ.symm_apply_apply, hk₀r _ (hΨ'mem z hz), Ψ'.apply_symm_apply])
  refine ⟨Ψ.trans (G₀.trans Ψ'.symm), fun z hz => ?_⟩
  show Ψ'.symm (G₀ (Ψ z)) = h₀ z
  rw [hG₀ (hΨS z hz)]
  show Ψ'.symm (Ψ' (h₀ (Ψ.symm (Ψ z)))) = h₀ z
  rw [Ψ'.symm_apply_apply, Ψ.symm_apply_apply]

end Jordan
