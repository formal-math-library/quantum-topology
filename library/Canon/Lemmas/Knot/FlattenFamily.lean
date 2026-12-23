/-
Flattening a surface with boundary near a point of the link.
-/
import Canon.Lemmas.Knot.FlatEdge
import Canon.Lemmas.Knot.SeifertCap

/-!
# Flattening a surface at a point of its boundary link

Let `F` be a set which near the point `p = L j t₀` of the link `L` is a smooth surface with
boundary curve the link.  A smooth family of diffeomorphisms of `ℝ³`, starting at the identity
and ending at a diffeomorphism supported in a small ball about `p`, carries `F` to a set which
near `p` is a half-plane with edge the link, the component `j` passing through `p` with its
direction unchanged (`Knot.exists_flatten_family`).

The end of the family is read off a chart `φ` of the surface at `p`: the map
`H x = p + B (φ x - φ p)`, with `B` the inverse of the derivative `A` of `φ` at `p`, fixes `p`,
has the identity as derivative there, and carries the surface to the half-plane
`p + {w | (A w)₀ = 0, (A w)₁ ≥ 0}` and the link to its edge.  The family is the segment
`x ↦ x + s χ x (H x - x)`, `0 ≤ s ≤ 1`, for a cut-off `χ` at `p`: a perturbation of the identity
with Lipschitz constant less than one.

* `PlaneDiffeo.exists_lipschitz_interpolation`: the cut-off displacement `χ • (H - id)` is smooth
  with Lipschitz constant less than one.
* `Knot.exists_diffeoFamily_of_lipschitzWith`: the segment from the identity to a small
  perturbation of it is a smooth family of diffeomorphisms.
* `Knot.exists_halfPlane_of_linear_of_unit`: the half-plane cut out by a linear chart which
  carries a unit vector into the third coordinate axis.
-/

open Set Metric
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace PlaneDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Straightening near a fixed point, as a small perturbation.**  Let `H` be smooth near `a`,
with `H a = a` and derivative the identity at `a`.  Then there are arbitrarily small `δ > 0` and
a function `χ` with values in `[0, 1]`, equal to `1` on the closed ball of radius `δ` about `a`
and to `0` outside the ball of radius `2 δ`, such that the displacement `z ↦ χ z • (H z - z)` is
smooth with Lipschitz constant less than one. -/
theorem exists_lipschitz_interpolation {H : E → E} {a : E}
    (hH : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ H z) (ha : H a = a)
    (hd : fderiv ℝ H a = ContinuousLinearMap.id ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∃ (χ : E → ℝ) (c : ℝ≥0), c < 1 ∧
      LipschitzWith c (fun z => χ z • (H z - z)) ∧ ContDiff ℝ ∞ (fun z => χ z • (H z - z)) ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z, dist z a ≤ δ → χ z = 1) ∧
      ∀ z, 2 * δ ≤ dist z a → χ z = 0 := by
  obtain ⟨χ, K, hχ, hK, h1, h0, hb⟩ := exists_lipschitz_cutoff (E := E) one_pos one_lt_two
  have hDs : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ (fun z => H z - z) z :=
    hH.mono fun z hz => hz.sub contDiffAt_id
  have hDa : (fun z => H z - z) a = 0 := by simp [ha]
  have hfD : fderiv ℝ (fun z => H z - z) a = 0 := by
    have h : HasFDerivAt (fun z => H z - z) (fderiv ℝ H a - ContinuousLinearMap.id ℝ E) a :=
      (hH.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id a)
    rw [h.fderiv, hd, sub_self]
  have hcpos : 0 < (2 + 4 * K)⁻¹ := by positivity
  have hcont : ContinuousAt (fderiv ℝ fun z => H z - z) a :=
    (hDs.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  have hsmall : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ (fun z => H z - z) z‖₊ ≤ (2 + 4 * K)⁻¹ := by
    have h : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ (fun z => H z - z) z‖₊ < (2 + 4 * K)⁻¹ := by
      refine hcont.nnnorm.eventually_lt continuousAt_const ?_
      rw [hfD, nnnorm_zero]
      exact hcpos
    exact h.mono fun z hz => hz.le
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hDs.and hsmall)
  have hδ : 0 < min ε (r₁ / 3) := lt_min hε (by positivity)
  have hδr : min ε (r₁ / 3) ≤ r₁ / 3 := min_le_right _ _
  have hsub : closedBall a (2 * min ε (r₁ / 3)) ⊆ ball a r₁ := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hLip : LipschitzOnWith (2 + 4 * K)⁻¹ (fun z => H z - z)
      (closedBall a (2 * min ε (r₁ / 3))) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => ((hball z (hsub hz)).1).differentiableAt (by simp))
      (fun z hz => (hball z (hsub hz)).2) (convex_closedBall a _)
  have hL := lipschitzWith_cutoff_smul_of_lipschitzOnWith (D := fun z => H z - z) hδ hK h0 hb
    hDa hLip
  have hc1 : (2 + 4 * K)⁻¹ * (1 + 2 * K) < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hK0 : (0 : ℝ) ≤ K := K.2
    linarith
  have hzero : ∀ z : E, 2 * min ε (r₁ / 3) ≤ dist z a →
      χ ((min ε (r₁ / 3))⁻¹ • (z - a)) = 0 := by
    intro z hz
    refine h0 _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, le_inv_mul_iff₀ hδ]
    linarith
  have hg : ContDiff ℝ ∞ fun z => χ ((min ε (r₁ / 3))⁻¹ • (z - a)) • (H z - z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases lt_or_ge (dist z a) r₁ with hz | hz
    · exact ((hχ.comp ((contDiff_id.sub contDiff_const).const_smul _)).contDiffAt).smul
        (hball z hz).1
    · have hopen : IsOpen {z' : E | 2 * min ε (r₁ / 3) < dist z' a} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hz' : z ∈ {z' : E | 2 * min ε (r₁ / 3) < dist z' a} := by
        change 2 * min ε (r₁ / 3) < dist z a
        linarith
      have hev : (fun z => χ ((min ε (r₁ / 3))⁻¹ • (z - a)) • (H z - z)) =ᶠ[𝓝 z]
          fun _ => (0 : E) := by
        filter_upwards [hopen.mem_nhds hz'] with z' hz'
        rw [hzero z' (le_of_lt hz'), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨min ε (r₁ / 3), hδ, min_le_left _ _, fun z => χ ((min ε (r₁ / 3))⁻¹ • (z - a)), _,
    hc1, hL, hg, fun z => hb _, fun z hz => ?_, hzero⟩
  refine h1 _ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, inv_mul_le_iff₀ hδ]
  linarith

omit [FiniteDimensional ℝ E] in
/-- A multiple, by a factor in `[0, 1]`, of a Lipschitz map has the same Lipschitz constant. -/
theorem lipschitzWith_smul_of_mem_Icc {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : LipschitzWith c fun z => s • g z := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm]
  calc s * dist (g z) (g z') ≤ 1 * dist (g z) (g z') :=
        mul_le_mul_of_nonneg_right hs1 dist_nonneg
    _ = dist (g z) (g z') := one_mul _
    _ ≤ c * dist z z' := hL.dist_le_mul z z'

end PlaneDiffeo

namespace Knot

variable {n : ℕ}

/-! ### The segment from the identity to a small perturbation -/

/-- The segment from the identity to a smooth perturbation `x ↦ x + g x` of it with Lipschitz
constant less than one is a smooth family of diffeomorphisms, which ends at the perturbation. -/
theorem exists_diffeoFamily_of_lipschitzWith
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {c : ℝ≥0} (hL : LipschitzWith c g)
    (hc : c < 1) (hg : ContDiff ℝ ∞ g) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3), IsDiffeoFamily ψ ∧ ∀
        x, ψ 1 x = x + g x := by
  refine ⟨fun u => SmoothPerturbation.diffeomorph (fun z => Real.smoothTransition u • g z)
    (PlaneDiffeo.lipschitzWith_smul_of_mem_Icc hL (Real.smoothTransition.nonneg u)
      (Real.smoothTransition.le_one u)) hc (hg.const_smul _), ⟨?_, ?_⟩, fun x => ?_⟩
  · change ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 + Real.smoothTransition q.1 • g
      q.2
    exact contDiff_snd.add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hg.comp contDiff_snd))
  · ext x : 1
    change x + Real.smoothTransition 0 • g x = x
    rw [Real.smoothTransition.zero, zero_smul, add_zero]
  · change x + Real.smoothTransition 1 • g x = x + g x
    rw [Real.smoothTransition.one, one_smul]

/-! ### The half-plane of a linear chart -/

/-- **The half-plane cut out by a linear chart.**  Let `A` be an invertible linear map of `ℝ³`
which carries the unit vector `T` into the third coordinate axis.  Then the vectors `w` with
`(A w)₀ = 0` and `(A w)₁ = 0` are the multiples of `T`, and the vectors `w` with `(A w)₀ = 0`
and `(A w)₁ ≥ 0` form the half-plane spanned by `T` and the non-negative multiples of a unit
vector `W` orthogonal to `T`. -/
theorem exists_halfPlane_of_linear_of_unit
    (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) (hBA : ∀ x, B (A x) = x)
    (hAB : ∀ x, A (B x) = x) {T : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1) (h0 : A T 0 = 0)
        (h1 : A T 1 = 0) :
    ∃ W : EuclideanSpace ℝ (Fin 3), ‖W‖ = 1 ∧ inner ℝ T W = 0 ∧
      (∀ w, (A w 0 = 0 ∧ A w 1 = 0) ↔ ∃ b : ℝ, w = b • T) ∧
      ∀ w, (A w 0 = 0 ∧ 0 ≤ A w 1) ↔ ∃ a b : ℝ, 0 ≤ a ∧ w = a • W + b • T := by
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he₁
  set f₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hf₂
  obtain ⟨c, hAT⟩ : ∃ c : ℝ, A T = c • f₂ := ⟨_, eq_smul_single_two h0 h1⟩
  have hne : c ≠ 0 := by
    intro h
    have h2 : A T = 0 := by rw [hAT, h, zero_smul]
    have h3 : T = 0 := by rw [← hBA T, h2, map_zero]
    rw [h3, norm_zero] at hT
    exact zero_ne_one hT
  -- the kernel of the two functionals is the line of `T`
  have key : ∀ w, A w 0 = 0 → A w 1 = 0 → w = (A w 2 / c) • T := by
    intro w hw0 hw1
    have hAw : A w = A w 2 • f₂ := eq_smul_single_two hw0 hw1
    have h2 : A ((A w 2 / c) • T) = A w := by
      rw [map_smul, hAT, smul_smul, div_mul_cancel₀ _ hne]
      exact hAw.symm
    calc w = B (A w) := (hBA w).symm
      _ = B (A ((A w 2 / c) • T)) := by rw [h2]
      _ = (A w 2 / c) • T := hBA _
  -- the inward direction of the half-plane, made orthogonal to `T`
  set d : EuclideanSpace ℝ (Fin 3) := B e₁ with hd
  have hAd : A d = e₁ := hAB e₁
  have hAd0 : A d 0 = 0 := by rw [hAd]; simp [he₁]
  have hAd1 : A d 1 = 1 := by rw [hAd]; simp [he₁]
  set w₁ : EuclideanSpace ℝ (Fin 3) := d - inner ℝ T d • T with hw₁
  have hAw0 : A w₁ 0 = 0 := by
    rw [hw₁, map_sub, map_smul]
    simp [hAd0, h0]
  have hAw1 : A w₁ 1 = 1 := by
    rw [hw₁, map_sub, map_smul]
    simp [hAd1, h1]
  have hw₁0 : w₁ ≠ 0 := by
    intro h
    rw [h, map_zero] at hAw1
    simp at hAw1
  have hnpos : 0 < ‖w₁‖ := norm_pos_iff.2 hw₁0
  have hTw : inner ℝ T w₁ = 0 := by
    rw [hw₁, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hT]
    ring
  refine ⟨‖w₁‖⁻¹ • w₁, ?_, ?_, fun w => ⟨fun h => ⟨_, key w h.1 h.2⟩, ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
  · rw [inner_smul_right, hTw, mul_zero]
  · rintro ⟨b, rfl⟩
    rw [map_smul]
    simp [h0, h1]
  · rintro ⟨hw0, hw1⟩
    have h2 : A (w - A w 1 • w₁) 0 = 0 := by
      rw [map_sub, map_smul]
      simp [hw0, hAw0]
    have h3 : A (w - A w 1 • w₁) 1 = 0 := by
      rw [map_sub, map_smul]
      simp [hAw1]
    have h4 := key _ h2 h3
    refine ⟨A w 1 * ‖w₁‖, A (w - A w 1 • w₁) 2 / c, mul_nonneg hw1 hnpos.le, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnpos.ne', mul_one, ← h4]
    abel
  · rintro ⟨a, b, ha, rfl⟩
    rw [map_add, map_smul, map_smul, map_smul]
    constructor
    · simp [hAw0, h0]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAw1, h1, mul_zero, add_zero,
        mul_one]
      positivity

/-! ### Flattening at a point of the link -/

/-- **Flattening at a point of the link.**  Let `F` be a set which near the point `L j t₀` of the
link `L` is a smooth surface with boundary curve the link.  Then for every `ε > 0` a smooth
family of diffeomorphisms of `ℝ³`, starting at the identity and ending at a diffeomorphism which
fixes the points outside the ball of radius `ε` about `L j t₀`, carries `F` and `L` to a set and
a link with a flat edge at `L j t₀`, in the direction of the unit tangent vector of the
component `j` of `L` there. -/
theorem exists_flatten_family {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (j : Fin n) (t₀ : ℝ)
    (hF : IsSurfaceWithEdgeAt F L.carrier (L j t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
        (W : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), IsDiffeoFamily ψ ∧
      (∀ x ∉ ball (L j t₀) ε, ψ 1 x = x) ∧ ρ ≤ ε ∧
      IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) j (L j t₀)
        (‖deriv (L j) t₀‖⁻¹ • deriv (L j) t₀) W ρ := by
  set p : EuclideanSpace ℝ (Fin 3) := L j t₀ with hp
  set v : EuclideanSpace ℝ (Fin 3) := deriv (L j) t₀ with hv
  have hv0 : v ≠ 0 := L.deriv_ne_zero j t₀
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set T : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v with hT
  have hTnorm : ‖T‖ = 1 := by
    rw [hT, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  have hvT : v = ‖v‖ • T := by rw [hT, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  have hmem : p ∈ L.carrier := L.apply_mem_carrier j t₀
  have hcar : ∀ t, L j t ∈ L.carrier := fun t => L.apply_mem_carrier j t
  obtain ⟨φ, hφ, hpφ, hφF, hφK⟩ := hF
  have hφs : ContDiffOn ℝ ∞ φ φ.source := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := fderiv ℝ φ p with hA
  set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := fderiv ℝ φ.symm (φ p) with hB
  have hBA : ∀ x, B (A x) = x := fderiv_chart_symm_comp hφ hpφ
  have hAB : ∀ x, A (B x) = x := fderiv_chart_comp_symm hφ hpφ
  have hφd : HasFDerivAt φ A p := (differentiableAt_chart hφ hpφ).hasFDerivAt
  -- membership in the surface and in the link, read in the chart
  have hmemF : ∀ x ∈ φ.source, x ∈ F ↔ φ x 0 = 0 ∧ 0 ≤ φ x 1 := by
    intro x hx
    constructor
    · intro hxF
      exact (hφF ▸ mem_image_of_mem φ ⟨hx, hxF⟩ :
        φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}).2
    · intro h
      obtain ⟨x', ⟨hx', hx'F⟩, hxx'⟩ := (hφF ▸ (⟨φ.map_source hx, h⟩ :
        φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}) : φ x ∈ φ ''
            (φ.source ∩ F))
      rwa [← φ.injOn hx' hx hxx']
  have hmemK : ∀ x ∈ φ.source, x ∈ L.carrier ↔ φ x 0 = 0 ∧ φ x 1 = 0 := by
    intro x hx
    constructor
    · intro hxK
      exact (hφK ▸ mem_image_of_mem φ ⟨hx, hxK⟩ :
        φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}).2
    · intro h
      obtain ⟨x', ⟨hx', hx'K⟩, hxx'⟩ := (hφK ▸ (⟨φ.map_source hx, h⟩ :
        φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}) : φ x ∈ φ ''
            (φ.source ∩ L.carrier))
      rwa [← φ.injOn hx' hx hxx']
  have hc0 : φ p 0 = 0 := ((hmemK p hpφ).1 hmem).1
  have hc1 : φ p 1 = 0 := ((hmemK p hpφ).1 hmem).2
  -- the component `j` stays in the domain of the chart near the parameter `t₀`
  have hLc : Continuous (L j) := (L.contDiff j).continuous
  have hLd : HasDerivAt (L j) v t₀ := ((L.contDiff j).differentiable (by simp) t₀).hasDerivAt
  have hnear : ∀ᶠ t in 𝓝 t₀, L j t ∈ φ.source :=
    hLc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hpφ)
  -- the tangent vector of the link is carried into the third axis
  have hg : HasDerivAt (fun t => φ (L j t)) (A v) t₀ := hφd.comp_hasDerivAt t₀ hLd
  have hcoord : ∀ i : Fin 3, (∀ x ∈ φ.source, x ∈ L.carrier → φ x i = 0) → A v i = 0 := by
    intro i hi
    have h1 : HasDerivAt (fun t => φ (L j t) i) (A v i) t₀ :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ hg
    have h2 : (fun t => φ (L j t) i) =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) :=
      hnear.mono fun t ht => hi _ ht (hcar t)
    have h3 : HasDerivAt (fun t => φ (L j t) i) 0 t₀ :=
      (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq h2
    exact h1.unique h3
  have hAv0 : A v 0 = 0 := hcoord 0 fun x hx hxK => ((hmemK x hx).1 hxK).1
  have hAv1 : A v 1 = 0 := hcoord 1 fun x hx hxK => ((hmemK x hx).1 hxK).2
  have hAT0 : A T 0 = 0 := by
    rw [hT, map_smul]
    simp [hAv0]
  have hAT1 : A T 1 = 0 := by
    rw [hT, map_smul]
    simp [hAv1]
  obtain ⟨W, hWnorm, hTW, hedge, hP⟩ :=
    exists_halfPlane_of_linear_of_unit A B hBA hAB hTnorm hAT0 hAT1
  -- the straightening map
  set H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => p + B (φ x - φ p) with hH
  have hHsm : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ H z := by
    filter_upwards [φ.open_source.mem_nhds hpφ] with z hz
    exact contDiffAt_const.add (B.contDiff.contDiffAt.comp z
      ((hφs.contDiffAt (φ.open_source.mem_nhds hz)).sub contDiffAt_const))
  have hHp : H p = p := by
    show p + B (φ p - φ p) = p
    rw [sub_self, map_zero, add_zero]
  have hHd' : HasFDerivAt H (B.comp A) p :=
    (B.hasFDerivAt.comp p (hφd.sub_const (φ p))).const_add p
  have hBAid : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    ext x : 1
    exact hBA x
  have hHd : fderiv ℝ H p = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by rw
      [hHd'.fderiv, hBAid]
  have hAH : ∀ x, A (H x - p) = φ x - φ p := by
    intro x
    show A (p + B (φ x - φ p) - p) = φ x - φ p
    rw [add_sub_cancel_left]
    exact hAB _
  have hAH0 : ∀ x, A (H x - p) 0 = φ x 0 := by
    intro x
    rw [hAH]
    simp [hc0]
  have hAH1 : ∀ x, A (H x - p) 1 = φ x 1 := by
    intro x
    rw [hAH]
    simp [hc1]
  -- the family: the segment from the identity to the cut-off straightening map
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 φ.open_source p hpφ
  obtain ⟨δ, hδ, hδε, χ, c, hc, hLip, hgsm, -, hχ1, hχ0⟩ :=
    PlaneDiffeo.exists_lipschitz_interpolation hHsm hHp hHd (ε := min (ε / 2) (r / 3))
      (lt_min (by positivity) (by positivity))
  have hδε2 : 2 * δ ≤ ε := by
    have := min_le_left (ε / 2) (r / 3)
    linarith
  have hδr : δ < r := by
    have := min_le_right (ε / 2) (r / 3)
    linarith
  obtain ⟨ψ, hψ, hψ1⟩ := exists_diffeoFamily_of_lipschitzWith hLip hc hgsm
  have hsrc : ∀ x, dist x p ≤ δ → x ∈ φ.source := fun x hx =>
    hrsub (mem_ball.2 (lt_of_le_of_lt hx hδr))
  have hΨH : ∀ x, dist x p ≤ δ → ψ 1 x = H x := by
    intro x hx
    rw [hψ1, hχ1 x hx, one_smul, add_sub_cancel]
  have hΨp : ψ 1 p = p := by rw [hΨH p (by simpa using hδ.le), hHp]
  -- a ball in the image of the ball on which the end of the family is the straightening map
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ : ∃ ρ₀ > 0, ball p ρ₀ ⊆ ψ 1 '' ball p δ := by
    have hopen : IsOpen (ψ 1 '' ball p δ) := (ψ 1).toHomeomorph.isOpenMap _ isOpen_ball
    have hpmem : p ∈ ψ 1 '' ball p δ := ⟨p, mem_ball_self hδ, hΨp⟩
    exact Metric.isOpen_iff.1 hopen p hpmem
  have hρsub : ball p (min ρ₀ ε) ⊆ ψ 1 '' ball p δ :=
    (ball_subset_ball (min_le_left _ _)).trans hρ₀sub
  have hpre : ∀ x, ψ 1 x ∈ ball p (min ρ₀ ε) → dist x p ≤ δ := by
    intro x hx
    obtain ⟨x', hx', hxx'⟩ := hρsub hx
    rw [← (ψ 1).injective hxx']
    exact (mem_ball.1 hx').le
  -- the surface and the link near `p`, read through the straightening map
  have hHF : ∀ x, dist x p ≤ δ → (x ∈ F ↔ H x ∈ halfPlane p T W) := by
    intro x hx
    rw [hmemF x (hsrc x hx), ← hAH0, ← hAH1, hP]
    constructor
    · rintro ⟨a, b, ha, hab⟩
      exact ⟨a, b, ha, by rw [add_assoc, ← hab, add_sub_cancel]⟩
    · rintro ⟨a, b, ha, hab⟩
      exact ⟨a, b, ha, by rw [hab, add_assoc, add_sub_cancel_left]⟩
  have hHK : ∀ x, dist x p ≤ δ → (x ∈ L.carrier ↔ ∃ b : ℝ, H x = p + b • T) := by
    intro x hx
    rw [hmemK x (hsrc x hx), ← hAH0, ← hAH1, hedge]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, by rw [← hb, add_sub_cancel]⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, by rw [hb, add_sub_cancel_left]⟩
  refine ⟨ψ, W, min ρ₀ ε, hψ, fun x hx => ?_, min_le_right _ _,
    ⟨lt_min hρ₀ hε, hTnorm, hWnorm, hTW, ?_, ?_, ?_⟩⟩
  · -- the end of the family fixes the points off the ball
    rw [mem_ball, not_lt] at hx
    rw [hψ1, hχ0 x (hδε2.trans hx), zero_smul, add_zero]
  · -- the surface near `p`
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hxF, rfl⟩, hx⟩
      have hx1 := hpre x hx
      refine ⟨?_, hx⟩
      rw [hΨH x hx1]
      exact (hHF x hx1).1 hxF
    · rintro y ⟨hy, hyb⟩
      obtain ⟨x, hx, rfl⟩ := hρsub hyb
      have hx1 : dist x p ≤ δ := (mem_ball.1 hx).le
      rw [hΨH x hx1] at hy
      exact ⟨⟨x, (hHF x hx1).2 hy, rfl⟩, hyb⟩
  · -- the link near `p`
    rw [Link.carrier_mapDiffeo]
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hxK, rfl⟩, hx⟩
      have hx1 := hpre x hx
      refine ⟨?_, hx⟩
      show ∃ b : ℝ, ψ 1 x = p + b • T
      rw [hΨH x hx1]
      exact (hHK x hx1).1 hxK
    · rintro y ⟨hy, hyb⟩
      obtain ⟨x, hx, rfl⟩ := hρsub hyb
      have hx1 : dist x p ≤ δ := (mem_ball.1 hx).le
      have hy' : ∃ b : ℝ, ψ 1 x = p + b • T := hy
      rw [hΨH x hx1] at hy'
      exact ⟨⟨x, (hHK x hx1).2 hy', rfl⟩, hyb⟩
  · -- the component `j` passes through `p` with its velocity unchanged
    refine ⟨t₀, ‖v‖, hvpos, hΨp, ?_⟩
    have h1 : HasDerivAt (fun t => H (L j t)) ((B.comp A) v) t₀ := hHd'.comp_hasDerivAt t₀ hLd
    rw [hBAid] at h1
    have h2 : (fun t => ψ 1 (L j t)) =ᶠ[𝓝 t₀] fun t => H (L j t) := by
      have h3 : ∀ᶠ t in 𝓝 t₀, L j t ∈ ball p δ :=
        hLc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
      exact h3.mono fun t ht => hΨH _ (mem_ball.1 ht).le
    have h4 : HasDerivAt (fun t => ψ 1 (L j t)) v t₀ := h1.congr_of_eventuallyEq h2
    rw [← hvT]
    exact h4.deriv

end Knot
