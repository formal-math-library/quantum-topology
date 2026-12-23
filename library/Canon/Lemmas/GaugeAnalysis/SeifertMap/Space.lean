/-
A circle-valued map of the complement of a knot of Euclidean space with a Seifert surface as the
regular fibre over `1`.
-/
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.TubeFlip
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Seifert maps in Euclidean space

Every knot of `ℝ³` with a tube whose parallel does not link it has a Seifert surface `F` and a map
`θ` of its complement to the unit circle of `ℂ` that is smooth, takes the value `1` exactly on `F`
and regularly there, is constant far away, and is, in the tube of radius `2`, a collapse of the
angle of the disc coordinate.

The angle map of `Knot.exists_isOrientedSpan` has the Seifert surface as one component of a
regular level; the collapse makes the map constant outside a neighbourhood of that component, so
that no other component of the level is left over `1`.

## Main results

* `GaugeAnalysis.exists_seifertMap_space`: the map.
-/

open Set Filter
open scoped Real Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace GaugeAnalysis

/-- The angle relative to the level `c` of a map to the circle `ℝ / 4π`, as a point of `ℂ`. -/
def levelMap {X : Type*} (ψ : X → AddCircle (4 * π)) (c : AddCircle (4 * π)) (x : X) : ℂ :=
  AddCircle.toCircle (ψ x - c)

/-- The values of the angle relative to a level have modulus one. -/
theorem norm_levelMap {X : Type*} (ψ : X → AddCircle (4 * π)) (c : AddCircle (4 * π)) (x : X) :
    ‖levelMap ψ c x‖ = 1 :=
  Circle.norm_coe _

/-- The angle relative to a level in terms of a real representative. -/
theorem levelMap_eq_exp {X : Type*} {ψ : X → AddCircle (4 * π)} {c₀ s : ℝ} {x : X}
    (h : ψ x = (s : AddCircle (4 * π))) :
    levelMap ψ c₀ x = Complex.exp (((s - c₀) / 2 : ℝ) * Complex.I) := by
  rw [levelMap, h, ← AddCircle.coe_sub, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 2
  field_simp
  ring_nf

/-- The level is where the angle relative to it is `1`. -/
theorem levelMap_eq_one_iff {X : Type*} {ψ : X → AddCircle (4 * π)} {c : AddCircle (4 * π)}
    {x : X} : levelMap ψ c x = 1 ↔ ψ x = c := by
  have h4 : (4 * π) ≠ 0 := by positivity
  rw [levelMap, ← Circle.coe_one, Circle.coe_inj, ← AddCircle.toCircle_zero (T := 4 * π),
    (AddCircle.injective_toCircle h4).eq_iff, sub_eq_zero]

/-- The angle relative to a level is smooth, and its differential is `i/2` times its value times
that of a local real lift. -/
theorem exists_hasFDerivAt_levelMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → AddCircle (4 * π)} {c₀ : ℝ} {U : Set E} {f : E → ℝ} {x : E} (hU : IsOpen U)
    (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hfψ : ∀ y ∈ U, (f y : AddCircle (4 * π)) = ψ y) :
    ContDiffAt ℝ ∞ (levelMap ψ c₀) x ∧
      ∀ v, fderiv ℝ (levelMap ψ c₀) x v =
        levelMap ψ c₀ x * ((fderiv ℝ f x v / 2 : ℝ) * Complex.I) := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  set g : E → ℂ := fun y => Complex.exp (((f y - c₀) / 2 : ℝ) * Complex.I) with hg
  have heq : levelMap ψ c₀ =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact levelMap_eq_exp (hfψ y hy).symm
  have hgd : ContDiffAt ℝ ∞ g x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((hfx.sub contDiffAt_const).div_const 2)).mul contDiffAt_const).cexp
  refine ⟨hgd.congr_of_eventuallyEq heq, fun v => ?_⟩
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp x
    (((hfx.differentiableAt (by simp)).hasFDerivAt.sub_const c₀).mul_const (2 : ℝ)⁻¹)).mul_const
      Complex.I).cexp
  have hd' : HasFDerivAt g _ x := hd.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [hg, div_eq_mul_inv])
  rw [heq.fderiv_eq, hd'.fderiv, heq.eq_of_nhds]
  simp [hg, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- A tube composed with the multiplication of the disc coordinate by a complex number. -/
def discMul {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (a : ℂ) (ha : a ≠ 0) : Knot.Tube L where
  toFun i p := T i ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)) p)
  contMDiff' i := Knot.Tube.contMDiff_comp_cle (T.contMDiff i) _
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p :=
    Knot.Tube.mfderiv_comp_cle_injective (T.contMDiff i) _ p (T.mfderiv_injective i _)
  injective' i j s t w w' h := by
    obtain ⟨hij, hw, hk⟩ := T.injective h
    exact ⟨hij, mul_left_cancel₀ ha hw, hk⟩
  core' i t := by
    change T i (t, a * 0) = L i t
    rw [mul_zero, T.core]

/-- The formula of the tube with the disc coordinate multiplied. -/
theorem discMul_apply {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {a : ℂ} (ha : a ≠ 0) (i : Fin n) (t : ℝ) (w : ℂ) :
    discMul T a ha i (t, w) = T i (t, a * w) :=
  rfl

/-- The unit complex number of an argument. -/
theorem exp_arg_mul_I {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (Complex.arg w * Complex.I) = w / ‖w‖ := by
  have h : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  rw [eq_div_iff h, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- A map that is twice the angle of a tube up to sign, less a level `c₀`, is the direction of
the disc coordinate in a tube turned by the level, which differs from the given one by a linear
map `A` of the discs. -/
theorem exists_levelMap_tube {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : Knot.Tube K) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * π)}
    (hψ : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
      ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * π))) (c₀ : ℝ) :
    ∃ (T' : Knot.Tube K) (A : ℂ ≃L[ℝ] ℂ), (∀ t w, T' 0 (t, w) = T 0 (t, A w)) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → levelMap ψ c₀ (T' 0 (t, w)) = w / ‖w‖ := by
  set e : ℂ := Complex.exp ((c₀ / 2 : ℝ) * Complex.I) with he
  have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hz : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 → levelMap ψ c₀ (T 0 (t, w)) * e =
      Complex.exp ((σ * Complex.arg w : ℝ) * Complex.I) := by
    intro t w hw hw1
    rw [levelMap_eq_exp (hψ t w hw hw1), he, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨T₁, A, hA, hT₁⟩ : ∃ (T₁ : Knot.Tube K) (A : ℂ ≃L[ℝ] ℂ),
      (∀ t w, T₁ 0 (t, w) = T 0 (t, A w)) ∧ ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
        levelMap ψ c₀ (T₁ 0 (t, w)) * e = w / ‖w‖ := by
    rcases hσ with rfl | rfl
    · refine ⟨T, .refl ℝ ℂ, fun _ _ => rfl, fun t w hw hw1 => ?_⟩
      rw [hz t w hw hw1, Int.cast_one, one_mul, exp_arg_mul_I hw]
    · refine ⟨T.conj, Complex.conjCLE, fun _ _ => rfl, fun t w hw hw1 => ?_⟩
      have hw' : conj w ≠ 0 := by simpa using hw
      rw [Knot.Tube.conj_apply, hz t _ hw' (by rwa [Complex.norm_conj])]
      have h := congrArg conj (exp_arg_mul_I hw')
      rw [← Complex.exp_conj, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_conj, Complex.norm_conj] at h
      rw [← h]
      congr 1
      push_cast
      ring
  have ha : e / 2 ≠ 0 := div_ne_zero he0 two_ne_zero
  refine ⟨discMul T₁ (e / 2) ha, (ContinuousLinearEquiv.smulLeft (Units.mk0 _ ha)).trans A,
    fun t w => hA t _, fun t w hw hw2 => ?_⟩
  have hn : ‖e / 2 * w‖ = ‖w‖ / 2 := by
    rw [norm_mul, norm_div, hen, Complex.norm_ofNat]
    ring
  have h := hT₁ t (e / 2 * w) (mul_ne_zero ha hw) (by rw [hn]; linarith)
  rw [hn] at h
  rw [discMul_apply]
  apply mul_right_cancel₀ he0
  rw [h]
  have h' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  push_cast
  field_simp

/-- A connected component of a set that is near each of its points a surface, with or without a
boundary curve, is relatively open in the set. -/
theorem exists_isOpen_inter_eq_connectedComponentIn {C G : Set (EuclideanSpace ℝ (Fin 3))}
    (h1 : ∀ p ∈ G \ C, Knot.IsSurfaceAt G p) (h2 : ∀ p ∈ C, Knot.IsSurfaceWithEdgeAt G C p)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ W, IsOpen W ∧ G ∩ W = connectedComponentIn G x₀ := by
  set F := connectedComponentIn G x₀ with hF
  refine ⟨⋃₀ {U | IsOpen U ∧ F ∩ U = G ∩ U}, isOpen_sUnion fun U hU => hU.1, ?_⟩
  refine Subset.antisymm ?_ fun p hp => ⟨connectedComponentIn_subset G x₀ hp, ?_⟩
  · rintro p ⟨hpG, U, ⟨-, hUG⟩, hpU⟩
    exact (hUG.symm ▸ ⟨hpG, hpU⟩ : p ∈ F ∩ U).1
  · by_cases hpC : p ∈ C
    · obtain ⟨φ, -, hpφ, hφ, -⟩ := h2 p hpC
      obtain ⟨U, hU, hpU, hUG⟩ :=
        Knot.exists_isOpen_connectedComponentIn_inter_eq Knot.convex_halfPlane hpφ hp hφ
      exact ⟨U, ⟨hU, hUG⟩, hpU⟩
    · obtain ⟨φ, -, hpφ, hφ⟩ := h1 p ⟨connectedComponentIn_subset G x₀ hp, hpC⟩
      obtain ⟨U, hU, hpU, hUG⟩ :=
        Knot.exists_isOpen_connectedComponentIn_inter_eq Knot.convex_plane hpφ hp hφ
      exact ⟨U, ⟨hU, hUG⟩, hpU⟩

/-- Numbers in `(1, 4π - 1)` moved by less than one are, halved, away from the multiples of
`2π`. -/
theorem cos_lt_one_of_mem_Icc {c₀ r : ℝ} (hc : c₀ ∈ Ioo (1 : ℝ) (4 * π - 1))
    (hr : r ∈ Icc ((c₀ - 1) / 2) ((c₀ + 1) / 2)) : Real.cos r < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one r) fun h => ?_
  rw [Real.cos_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hr1, hr2⟩ := hr
  have h1 : (0 : ℝ) < m := by nlinarith
  have h2 : (m : ℝ) < 1 := by nlinarith
  have h1' : (0 : ℤ) < m := by exact_mod_cast h1
  have h2' : m < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- A knot is the range of its parametrization. -/
theorem carrier_eq_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (K : Knot.Link (𝓡 3) M 1) :
    K.carrier = range (K 0) :=
  ciSup_unique

/-- A knot is compact. -/
theorem isCompact_carrier {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (K : Knot.Link (𝓡 3) M 1) :
    IsCompact K.carrier := by
  rw [carrier_eq_range, ← Function.Periodic.image_Icc (K.periodic 0) Real.two_pi_pos 0]
  exact isCompact_Icc.image (K.contMDiff 0).continuous

/-- **Seifert maps in `ℝ³`**: a knot with a tube `T` whose parallel does not link it has a Seifert
surface and a smooth map of the complement to the circle with the surface as the regular fibre over
`1`, equal to a collapse of the angle in the tube of radius `2` and to `-1` far away.  This tube
differs from `T` by a linear map `A` of the discs. -/
theorem exists_seifertMap_space {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Knot.Tube K)
    (hT : Knot.linkingIntegral (K 0) (fun t => T 0 (t, 1)) = 0) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3))) (T' : Knot.Tube K) (A : ℂ ≃L[ℝ] ℂ) (δ : ℝ)
      (θ : EuclideanSpace ℝ (Fin 3) → ℂ),
      (∀ t w, T' 0 (t, w) = T 0 (t, A w)) ∧
      Knot.IsSeifertSurface K F ∧ 0 < δ ∧ δ ≤ 1 ∧ ContDiffOn ℝ ∞ θ K.carrierᶜ ∧
      (∀ x ∉ K.carrier, ‖θ x‖ = 1) ∧ (∀ x ∉ K.carrier, θ x = 1 ↔ x ∈ F) ∧
      (∀ x ∉ K.carrier, θ x = 1 → ∃ v, (fderiv ℝ θ x v).im ≠ 0) ∧
      (∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T' 0 (t, w)) = collapse δ (w / ‖w‖)) ∧
      ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → θ x = -1 := by
  classical
  have hKr : K.carrier = range (K 0) := carrier_eq_range K
  have hC : ContDiff ℝ ∞ (K 0) := contMDiff_iff_contDiff.1 (K.contMDiff 0)
  have hKc : IsCompact K.carrier := isCompact_carrier K
  have h1 : AddCircle.HasSmoothLiftsOn (Knot.solidAngleAt (K 0)) K.carrierᶜ :=
    hKr ▸ Knot.hasSmoothLiftsOn_solidAngleAt hC (K.periodic 0)
  obtain ⟨σ, hσ, u, hu, hΩu⟩ := T.exists_continuousOn_solidAngleAt_eq_arg_add hT
  have hu' := T.contDiffOn_of_eq_arg_add (h1.mono (by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact hKr ▸ T.apply_mem_compl_range 0 t hw)) hu hΩu
  obtain ⟨ψ, hψ, hψT, hψfar⟩ := T.exists_angleMap_of_eq_arg_add h1 hu' hΩu
  obtain ⟨R₀, hR₀⟩ := Knot.exists_forall_solidAngleAt_eq_coe_of_le_norm
    (hC.of_le (by simp)) (K.periodic 0) one_pos
  obtain ⟨R₁, hR₁⟩ :=
    (T.isCompact_image_prod 0 (isCompact_closedBall (0 : ℂ) 2)).isBounded.subset_closedBall 0
  set R : ℝ := max R₀ (R₁ + 1) with hR
  have hfar : ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ →
      ∃ s : ℝ, |s| < 1 ∧ ψ x = (s : AddCircle (4 * π)) := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := hR₀ x (le_of_max_le_left hx)
    refine ⟨s, hs, (hψfar x fun hmem => ?_).trans hsx.symm⟩
    have h := hR₁ hmem
    rw [mem_closedBall_zero_iff] at h
    linarith [le_of_max_le_right hx]
  obtain ⟨c, ⟨c₀, hc₀, rfl⟩, hc⟩ := AddCircle.exists_mem_isRegularValueOn hψ
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (4 * π)) _
      (isOpen_Ioo (a := (1 : ℝ)) (b := 4 * π - 1)))
    ((nonempty_Ioo.2 (by linarith [Real.pi_gt_three])).image _)
  -- far away the relative angle stays away from `1`
  have hzfar : ∀ x, R ≤ ‖x‖ →
      ((levelMap ψ c₀) x).re ∈ Real.cos '' Icc ((c₀ - 1) / 2) ((c₀ + 1) / 2) := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := hfar x hx
    rw [abs_lt] at hs
    refine ⟨(c₀ - s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [levelMap_eq_exp hsx, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
    congr 1
    ring
  have hzfar1 : ∀ x, R ≤ ‖x‖ → (levelMap ψ c₀) x ≠ 1 := by
    intro x hx h
    obtain ⟨r, hr, hr'⟩ := hzfar x hx
    have := cos_lt_one_of_mem_Icc hc₀ hr
    rw [hr', h, Complex.one_re] at this
    exact lt_irrefl _ this
  -- the level with the knot, and the component of the knot
  set G : Set (EuclideanSpace ℝ (Fin 3)) :=
    K.carrier ∪ {x | ψ x = (c₀ : AddCircle (4 * π))} with hG
  have hGc : IsCompact G := by
    refine Metric.isCompact_of_isClosed_isBounded
      (Knot.isClosed_union_levelSet_of_hasSmoothLiftsOn hKc.isClosed hψ _)
      (hKc.isBounded.union ((Metric.isBounded_ball (x := 0) (r := R)).subset fun x hx => ?_))
    rw [mem_ball_zero_iff]
    by_contra! hle
    exact hzfar1 x hle (levelMap_eq_one_iff.2 hx)
  have hint : ∀ p ∈ G \ K.carrier, Knot.IsSurfaceAt G p := fun p hp =>
    Knot.isSurfaceAt_levelSet_of_isRegularValueOn hKc.isClosed hψ hc hp
  have hedge : ∀ p ∈ K.carrier, Knot.IsSurfaceWithEdgeAt G K.carrier p := fun p hp =>
    T.isSurfaceWithEdgeAt_of_angleMap hσ one_pos hψT _ hp
  obtain ⟨ν, hν, hν1, hνo⟩ := T.exists_normal_of_angleMap hσ one_pos hψ hψT hc
  set F := connectedComponentIn G (K 0 0) with hF
  have hspan := Knot.IsOrientedSpan.of_connectedComponentIn hGc hint hedge hν hν1 hνo
  have hKF : K.carrier ⊆ F :=
    Knot.carrier_subset_connectedComponentIn subset_union_left
  obtain ⟨T', L, hL, hT'⟩ := exists_levelMap_tube T hσ hψT c₀
  obtain ⟨W, hW, hWF⟩ := exists_isOpen_inter_eq_connectedComponentIn hint hedge (K 0 0)
  -- the solid torus meets the level in the component only
  set D := T' 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2) with hD
  have hDG : ∀ x ∈ D, x ∈ G → x ∈ F := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ hxG
    rw [mem_closedBall_zero_iff] at hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hKF (hKr ▸ ⟨t, (T'.core 0 t).symm⟩)
    have hK' : T' 0 (t, w) ∉ K.carrier := hKr ▸ T'.apply_mem_compl_range 0 t hw0
    have h1 : (levelMap ψ c₀) (T' 0 (t, w)) = 1 := levelMap_eq_one_iff.2 (hxG.resolve_left hK')
    rw [hT' t w hw0 hw] at h1
    set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => T' 0 (t, (s : ℂ) * w) with hγ
    have hγc : Continuous γ := (T'.contMDiff 0).continuous.comp
      (continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const))
    have hsub : γ '' Icc (0 : ℝ) 1 ⊆ G := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rcases hs0.eq_or_lt with rfl | hs0
      · exact Or.inl (hKr ▸ ⟨t, by simp [hγ, T'.core]⟩)
      refine Or.inr (levelMap_eq_one_iff.1 ?_)
      have hn : ‖(s : ℂ) * w‖ = s * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      rw [hγ, hT' t _ (mul_ne_zero (by exact_mod_cast hs0.ne') hw0)
        (by rw [hn]; nlinarith [norm_nonneg w]), hn, Complex.ofReal_mul,
        mul_div_mul_left _ _ (by exact_mod_cast hs0.ne'), h1]
    have h0 : γ 0 = K 0 t := by simp [hγ, T'.core]
    have hKt : K 0 t ∈ F := hKF (hKr ▸ mem_range_self t)
    rw [hF, connectedComponentIn_eq hKt]
    refine (isPreconnected_Icc.image γ hγc.continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, h0⟩ hsub ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    simp [hγ]
  obtain ⟨U, V, hU, hV, hFU, hCV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hspan.isCompact.union (T'.isCompact_image_prod 0 (isCompact_closedBall (0 : ℂ) 2)))
    (hGc.diff hW) (disjoint_left.2 fun x hx hx' => by
      rcases hx with hx | hx
      · exact hx'.2 (hWF.ge hx).2
      · exact hx'.2 (hWF.ge (hDG x hx hx'.1)).2)
  have hFG : F ⊆ G := connectedComponentIn_subset G _
  have hGU : ∀ x ∈ U, x ∈ G → x ∈ F := fun x hxU hxG => by
    by_contra hxF
    exact disjoint_left.1 hUV hxU (hCV ⟨hxG, fun hxW => hxF (hWF.le ⟨hxG, hxW⟩)⟩)
  have hGUV : G ⊆ U ∪ V := fun x hx => by
    by_cases hxW : x ∈ W
    · exact Or.inl (hFU (Or.inl (hWF.le ⟨hx, hxW⟩)))
    · exact Or.inr (hCV ⟨hx, hxW⟩)
  have hzd : ∀ x ∉ K.carrier, ContDiffAt ℝ ∞ (levelMap ψ c₀) x := by
    intro x hx
    obtain ⟨O, hO, hxO, f, hf, hfψ⟩ := hψ x hx
    exact (exists_hasFDerivAt_levelMap hO hxO hf hfψ).1
  -- how far from `1` the relative angle stays outside `U ∪ V`
  set S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 R \ (U ∪ V) with hS
  have hSK : ∀ x ∈ S, x ∉ K.carrier := fun x hx hxK => hx.2 (hGUV (Or.inl hxK))
  set A : Set ℝ := insert 0 ((fun x => ((levelMap ψ c₀) x).re) '' S ∪
    Real.cos '' Icc ((c₀ - 1) / 2) ((c₀ + 1) / 2)) with hA
  have hAc : IsCompact A := ((((isCompact_closedBall 0 R).diff (hU.union hV)).image_of_continuousOn
    fun x hx => (Complex.continuous_re.continuousAt.comp
      (hzd x (hSK x hx)).continuousAt).continuousWithinAt).union
    (isCompact_Icc.image Real.continuous_cos)).insert 0
  have hA1 : ∀ r ∈ A, r < 1 := by
    rintro r (rfl | ⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact zero_lt_one
    · refine lt_of_le_of_ne ((Complex.re_le_norm _).trans (norm_levelMap _ _ x).le) fun h => ?_
      have hz1 : (levelMap ψ c₀) x = 1 := by
        refine Complex.ext (by simpa using h) ?_
        have h2 := Complex.normSq_apply ((levelMap ψ c₀) x)
        rw [Complex.normSq_eq_norm_sq, norm_levelMap, show ((levelMap ψ c₀) x).re = 1 from h] at h2
        simp only [Complex.one_im]
        nlinarith [sq_nonneg ((levelMap ψ c₀) x).im]
      exact hx.2 (hGUV (Or.inr (levelMap_eq_one_iff.1 hz1)))
    · exact cos_lt_one_of_mem_Icc hc₀ hs
  obtain ⟨m, hmA, hmax⟩ := hAc.exists_isGreatest (insert_nonempty _ _)
  set δ : ℝ := (1 - m) / 2 with hδdef
  have hδ : 0 < δ := by linarith [hA1 m hmA]
  have hδ1 : δ ≤ 1 := by linarith [hmax (mem_insert (0 : ℝ) _)]
  have hout : ∀ x, x ∉ U ∪ V → ((levelMap ψ c₀) x).re < 1 - δ := by
    intro x hx
    have hm : ((levelMap ψ c₀) x).re ≤ m := by
      rcases le_or_gt R ‖x‖ with h | h
      · exact hmax (Or.inr (Or.inr (hzfar x h)))
      · exact hmax (Or.inr (Or.inl ⟨x, ⟨mem_closedBall_zero_iff.2 h.le, hx⟩, rfl⟩))
    linarith
  -- the map
  set θ : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
    if x ∈ U then collapse δ ((levelMap ψ c₀) x) else -1
    with hθ
  have hθU : ∀ x ∈ U, θ x = collapse δ ((levelMap ψ c₀) x) := fun x hx => if_pos hx
  have hθloc : ∀ x ∉ K.carrier, x ∉ U → θ =ᶠ[𝓝 x] fun _ => -1 := by
    intro x hxK hxU
    by_cases hxV : x ∈ V
    · filter_upwards [hV.mem_nhds hxV] with y hy
      exact if_neg fun hyU => disjoint_left.1 hUV hyU hy
    · have hlt : ∀ᶠ y in 𝓝 x, ((levelMap ψ c₀) y).re < 1 - δ :=
        (Complex.continuous_re.continuousAt.comp (hzd x hxK).continuousAt).eventually_lt
          continuousAt_const (hout x (by simp [hxU, hxV]))
      filter_upwards [hlt] with y hy
      by_cases hyU : y ∈ U
      · rw [hθU y hyU, collapse_of_re_le hδ hy.le]
      · exact if_neg hyU
  have hθ1 : ∀ x ∉ K.carrier, θ x = 1 ↔ x ∈ F := by
    intro x hxK
    by_cases hxU : x ∈ U
    · rw [hθU x hxU, collapse_eq_one_iff hδ hδ1 (norm_levelMap _ _ x), levelMap_eq_one_iff]
      exact ⟨fun h => hGU x hxU (Or.inr h), fun h => (hFG h).resolve_left hxK⟩
    · simp only [hθ, if_neg hxU]
      exact ⟨fun h => absurd h (by norm_num), fun h => absurd (hFU (Or.inl h)) hxU⟩
  refine ⟨F, T', L, δ, θ, hL, hspan.isSeifertSurface, hδ, hδ1, fun x hx => ?_, fun x _ => ?_, hθ1,
    fun x hx h => ?_, fun t w hw hw2 => ?_, R, fun x hx => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    by_cases hxU : x ∈ U
    · refine ((contDiffAt_collapse hδ hδ1 (norm_levelMap _ _ x)).comp x (hzd x hx))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact hθU y hy
    · exact contDiffAt_const.congr_of_eventuallyEq (hθloc x hx hxU)
  · by_cases hxU : x ∈ U
    · rw [hθU x hxU, norm_collapse hδ hδ1 (norm_levelMap _ _ x)]
    · simp [hθ, hxU]
  · have hxF := (hθ1 x hx).1 h
    have hxU : x ∈ U := hFU (Or.inl hxF)
    have hxc : ψ x = (c₀ : AddCircle (4 * π)) := (hFG hxF).resolve_left hx
    obtain ⟨O, f, hO, hxO, hf, hfψ, hne⟩ := hc.exists_lift hψ hx hxc
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f x v ≠ 0 := by
      by_contra! hall
      exact hne (ContinuousLinearMap.ext hall)
    obtain ⟨hzs, hzv⟩ := exists_hasFDerivAt_levelMap (c₀ := c₀) hO hxO hf hfψ
    have hz1 : (levelMap ψ c₀) x = 1 := levelMap_eq_one_iff.2 hxc
    have hd : DifferentiableAt ℝ (levelMap ψ c₀) x := hzs.differentiableAt (by simp)
    have hc1 : DifferentiableAt ℝ (collapse δ) ((levelMap ψ c₀) x) :=
      (contDiffAt_collapse hδ hδ1 (norm_levelMap _ _ x)).differentiableAt (by simp)
    have heq : θ =ᶠ[𝓝 x] collapse δ ∘ (levelMap ψ c₀) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact hθU y hy
    refine ⟨v, ?_⟩
    rw [heq.fderiv_eq, fderiv_comp x hc1 hd, ContinuousLinearMap.comp_apply, hz1]
    have hc2 : DifferentiableAt ℝ (collapse δ) 1 := hz1 ▸ hc1
    have him : Complex.imCLM.comp (fderiv ℝ (collapse δ) 1) = Complex.imCLM :=
      (Complex.imCLM.hasFDerivAt.comp 1 hc2.hasFDerivAt).unique
        (hasFDerivAt_im_collapse hδ)
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.comp_apply Complex.imCLM, him,
      Complex.imCLM_apply, hzv, show levelMap ψ (c₀ : AddCircle (4 * π)) x = 1 from hz1]
    simpa using hv
  · have hmem : T' 0 (t, w) ∈ U :=
      hFU (Or.inr ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw2⟩, rfl⟩)
    rw [hθU _ hmem, hT' t w hw hw2]
  · by_cases hxU : x ∈ U
    · rw [hθU x hxU, collapse_of_re_le hδ]
      linarith [hmax (Or.inr (Or.inr (hzfar x hx)))]
    · simp [hθ, hxU]

end GaugeAnalysis

end
