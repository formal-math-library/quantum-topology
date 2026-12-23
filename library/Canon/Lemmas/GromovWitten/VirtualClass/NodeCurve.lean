/-
The curves `z w = b`.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.HolomorphicLimit
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexMap

/-!
# The curves `z w = b`

For small `b` the curve `z w = b` is near the curve `z w = 0`, which consists of two spheres with a
node.  What lies between the circles `|z| = r` and `|w| = r` is a neck.

## Main results

* `GromovWitten.IsNodeMap.toFun_zero`, `GromovWitten.IsNodeMap.toFun_one`: the map in coordinates.
* `GromovWitten.IsNodeMap.isNeck`: the neck.
* `GromovWitten.IsNodeMap.isNearlyWithinBy`: the curves are near.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint StableMappingClass.Recon Polynomial
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.IsNodeMap

variable {μ : Fin 2 → ℕ} {p q : ℂ[X]} {b c : ℂ} {P : PolarMap μ} {t : Fin 2 → ℂ}
  {j : Fin 2 → OnePoint ℂ → P.curve.carrier}

theorem toFun_infty (h : IsNodeMap p q b c P t j) (k : Fin 2) :
    P.toFun (j k ∞) = (∞ : OnePoint ℂ) := by
  rw [← h.mark, P.toFun_eq_infty_iff]
  exact mem_range_self k

/-- The map in the coordinate of the first sphere. -/
theorem toFun_zero (h : IsNodeMap p q b c P t j) {x : OnePoint ℂ}
    (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    P.toFun (j 0 x) = laurentMap p (q.comp (C b * X) + C c) x := by
  induction x using OnePoint.rec with
  | infty => rw [h.toFun_infty, laurentMap_infty]
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (by rw [h])
    rw [h.toFun_left z fun _ => hz, laurentMap_coe hz]
    simp [div_eq_mul_inv, add_assoc]

/-- The map in the coordinate of the second sphere. -/
theorem toFun_one (h : IsNodeMap p q b c P t j) {x : OnePoint ℂ}
    (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    P.toFun (j 1 x) = laurentMap q (p.comp (C b * X) + C c) x := by
  induction x using OnePoint.rec with
  | infty => rw [h.toFun_infty, laurentMap_infty]
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (by rw [h])
    rw [h.toFun_right z fun _ => hz, laurentMap_coe hz]
    simp [div_eq_mul_inv, add_assoc, add_left_comm]

/-- For `b ≠ 0` the point `0` of the first sphere is the pole of the second one. -/
theorem apply_zero (h : IsNodeMap p q b c P t j) (hb : b ≠ 0) :
    j 0 ((0 : ℂ) : OnePoint ℂ) = j 1 ∞ :=
  (h.apply_eq_iff _ _).2 ⟨hb, by simp⟩

/-- For `b ≠ 0` the coordinates of the two spheres have the product `b`. -/
theorem apply_mul (h : IsNodeMap p q b c P t j) (hb : b ≠ 0) (w : ℂ) :
    j 0 ((b * w : ℂ) : OnePoint ℂ) = j 1 (sphereInv w) :=
  (h.apply_eq_iff _ _).2 ⟨hb, by rw [sphereInv_sphereInv, OnePoint.map_some]⟩

/-- For `b ≠ 0` the map in the coordinate of the first sphere. -/
theorem toFun_eq_laurentMap (h : IsNodeMap p q b c P t j) (hb : b ≠ 0) (x : OnePoint ℂ) :
    P.toFun (j 0 x) = laurentMap p (q.comp (C b * X) + C c) x := by
  rcases eq_or_ne x ((0 : ℂ) : OnePoint ℂ) with rfl | hx
  · rw [h.apply_zero hb, h.toFun_infty, laurentMap_zero]
  · exact h.toFun_zero hx

theorem bijective (h : IsNodeMap p q b c P t j) (hb : b ≠ 0) : Bijective (j 0) := by
  refine ⟨h.injective 0, fun y => ?_⟩
  obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
  obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
  · exact ⟨x, rfl⟩
  · exact ⟨_, (h.apply_eq_iff _ x).2 ⟨hb, rfl⟩⟩

theorem nodes (h : IsNodeMap p q b c P t j) (hb : b ≠ 0) : P.curve.nodes = 0 := by
  by_contra h0
  exact hb ((h.mem_nodePairs _).1 ⟨⟨0, Nat.pos_of_ne_zero h0⟩, rfl⟩).1

/-- The points of the curve in the two coordinates. -/
theorem apply_eq_iff_of_ne (h : IsNodeMap p q b c P t j) {k k' : Fin 2} (hk : k ≠ k')
    {x y : OnePoint ℂ} :
    j k x = j k' y ↔ b ≠ 0 ∧ x = OnePoint.map (b * ·) (sphereInv y) := by
  have h1 : b ≠ 0 → ∀ x : OnePoint ℂ,
      OnePoint.map (b * ·) (sphereInv (OnePoint.map (b * ·) (sphereInv x))) = x := fun hb x => by
      induction x using OnePoint.rec with
      | infty => simp
      | coe z =>
        rcases eq_or_ne z 0 with rfl | hz
        · simp
        · rw [sphereInv_coe_of_ne hz, OnePoint.map_some,
            sphereInv_coe_of_ne (mul_ne_zero hb (inv_ne_zero hz)), OnePoint.map_some, mul_inv,
            inv_inv, mul_inv_cancel_left₀ hb]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0 := by omega
  · exact h.apply_eq_iff x y
  · rw [eq_comm, h.apply_eq_iff]
    exact and_congr_right fun hb => ⟨fun h2 => by rw [h2, h1 hb], fun h2 => by rw [h2, h1 hb]⟩

/-- Points with finite coordinates. -/
theorem coe_eq_coe_iff (h : IsNodeMap p q b c P t j) {k k' : Fin 2} (hk : k ≠ k') {z w : ℂ} :
    j k z = j k' w ↔ b ≠ 0 ∧ z * w = b := by
  rw [h.apply_eq_iff_of_ne hk]
  refine and_congr_right fun hb => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hb.symm]
  · rw [sphereInv_coe_of_ne hw, OnePoint.map_some, OnePoint.coe_eq_coe, ← div_eq_mul_inv,
      eq_div_iff hw]

theorem mem_branchSet (h : IsNodeMap p q b c P t j) {x : P.curve.carrier} :
    x ∈ P.curve.branchSet ↔ b = 0 ∧ ∃ k, x = j k ((0 : ℂ) : OnePoint ℂ) := by
  simp only [NodalCurve.mem_branchSet_iff, h.mem_nodePairs, and_assoc, exists_and_left,
    exists_eq_left, Sym2.mem_iff, Fin.exists_fin_two]

/-- The points whose coordinates have absolute values of at most `r` are a neck. -/
theorem isNeck (h : IsNodeMap p q b c P t j) {r : ℝ} (hr : 0 < r) (hb : ‖b‖ < r ^ 2) {k k' : Fin 2}
    (hk : k ≠ k') : P.curve.unmarked.IsNeck ((fun w : ℂ => j k w) '' sphere 0 r)
      ((fun w : ℂ => j k' w) '' sphere 0 r)
      {x | ∀ k y, j k y = x → ∃ z : ℂ, ‖z‖ ≤ r ∧ (z : OnePoint ℂ) = y} := by
  have hcont : ∀ k, Continuous fun w : ℂ => j k w := fun k =>
    (h.mdifferentiable k).continuous.comp OnePoint.continuous_coe
  have hinj : ∀ k, Injective fun w : ℂ => j k w := fun k =>
    (h.injective k).comp OnePoint.coe_injective
  have hkk : ∀ l, l = k ∨ l = k' := fun l => by omega
  rcases eq_or_ne b 0 with rfl | hb0
  · have hdisc : ∀ k, P.curve.unmarked.IsMarkedDisc ((fun w : ℂ => j k w) '' sphere 0 r)
        (j k ((0 : ℂ) : OnePoint ℂ)) ((fun w : ℂ => j k w) '' closedBall 0 r) := fun k => by
      refine NodalCurve.isMarkedDisc_image hr (hcont k).continuousOn (hinj k).injOn ?_
      rw [NodalCurve.specialSet_unmarked]
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨⟨0, mem_closedBall_self hr.le, rfl⟩, h.mem_branchSet.2 ⟨rfl, k, rfl⟩⟩)
      rintro _ ⟨⟨z, -, rfl⟩, hz⟩
      obtain ⟨-, l, hl⟩ := h.mem_branchSet.1 hz
      rcases eq_or_ne k l with rfl | hkl
      · exact hl
      · exact absurd rfl ((h.coe_eq_coe_iff hkl).1 hl).1
    refine .inr ⟨_, _, _, _, (h.mem_nodePairs _).2 ⟨rfl, ?_⟩, ?_, ?_, hdisc k, hdisc k'⟩
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0 := by omega
      exacts [rfl, Sym2.eq_swap]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, -, rfl⟩ ⟨w, -, hw⟩
      exact absurd rfl ((h.coe_eq_coe_iff hk.symm).1 hw).1
    · ext x
      constructor
      · have h1 : ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ∀ l y, j l y = j k z →
            ∃ z : ℂ, ‖z‖ ≤ r ∧ (z : OnePoint ℂ) = y := fun k z hz l y hy => by
          rcases eq_or_ne l k with rfl | hlk
          · exact ⟨z, mem_closedBall_zero_iff.1 hz, (h.injective l hy).symm⟩
          · exact absurd rfl ((h.apply_eq_iff_of_ne hlk).1 hy).1
        rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        exacts [h1 k z hz, h1 k' z hz]
      · intro hx
        obtain ⟨l, y, rfl⟩ := h.exists_apply_eq x
        obtain ⟨z, hz, rfl⟩ := hx l y rfl
        have hz' := mem_closedBall_zero_iff.2 hz
        obtain rfl | rfl := hkk l
        exacts [.inl ⟨z, hz', rfl⟩, .inr ⟨z, hz', rfl⟩]
  · have hbp : 0 < ‖b‖ := norm_pos_iff.2 hb0
    have hbr : ‖b‖ / r < r := by rwa [div_lt_iff₀ hr, ← sq]
    have h1 := NodalCurve.isNeck_image (C := P.curve.unmarked) (f := fun w : ℂ => j k w)
      (div_pos hbp hr) hbr (hcont k).continuousOn (hinj k).injOn (by
        rw [NodalCurve.specialSet_unmarked]
        exact Set.disjoint_right.2 fun x hx => absurd (h.mem_branchSet.1 hx).1 hb0)
    have hdiv : ∀ {z : ℂ}, z ≠ 0 → j k z = j k' (b / z : ℂ) := fun hz =>
      (h.coe_eq_coe_iff hk).2 ⟨hb0, mul_div_cancel₀ _ hz⟩
    have h2 : (fun w : ℂ => j k w) '' sphere 0 (‖b‖ / r) = (fun w : ℂ => j k' w) '' sphere 0 r := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ div_pos hbp hr)
        refine ⟨b / z, mem_sphere_zero_iff_norm.2 ?_, (hdiv hz0).symm⟩
        rw [norm_div, hz, div_div_cancel₀ hbp.ne']
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hr)
        refine ⟨b / w, mem_sphere_zero_iff_norm.2 (by rw [norm_div, hw]), ?_⟩
        exact (h.coe_eq_coe_iff hk).2 ⟨hb0, div_mul_cancel₀ _ hw0⟩
    rw [h2] at h1
    convert h1 using 1
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ : ∃ y, j k y = x := by
        obtain ⟨l, y, rfl⟩ := h.exists_apply_eq x
        obtain rfl | rfl := hkk l
        exacts [⟨y, rfl⟩, ⟨_, (h.apply_eq_iff_of_ne hk).2 ⟨hb0, rfl⟩⟩]
      obtain ⟨z, hz, rfl⟩ := hx k y rfl
      have hz0 : z ≠ 0 := fun h0 => by
        obtain ⟨w, -, hw⟩ := hx k' ∞ ((h.apply_eq_iff_of_ne hk).2 ⟨hb0, by simp [h0]⟩).symm
        exact OnePoint.coe_ne_infty w hw
      obtain ⟨w, hw, hwz⟩ := hx k' _ (hdiv hz0).symm
      rw [OnePoint.coe_injective hwz, norm_div, div_le_iff₀ (norm_pos_iff.2 hz0)] at hw
      exact ⟨z, ⟨by rwa [div_le_iff₀ hr, mul_comm], hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩ l y hy
      have hz0 : z ≠ 0 := norm_pos_iff.1 ((div_pos hbp hr).trans_le hz)
      obtain rfl | rfl := hkk l
      · exact ⟨z, hz', (h.injective _ hy).symm⟩
      · refine ⟨b / z, ?_, (h.injective _ (hy.trans (hdiv hz0))).symm⟩
        rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hz0)]
        rwa [div_le_iff₀ hr, mul_comm] at hz

theorem isOpenEmbedding (h : IsNodeMap p q b c P t j) (k : Fin 2) : IsOpenEmbedding (j k) :=
  .of_continuous_injective_isOpenMap (h.mdifferentiable k).continuous (h.injective k) fun _ hU =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hU
      (h.mdifferentiable k).mdifferentiableOn (h.injective k).injOn

theorem isLocalDiffeomorphAt (h : IsNodeMap p q b c P t j) (k : Fin 2) (x : OnePoint ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (j k) x :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ (h.mdifferentiable k).mdifferentiableOn
    (h.injective k).injOn (mem_univ x)

variable {p₀ q₀ : ℂ[X]} {c₀ : ℂ} {P₀ : PolarMap μ} {t₀ : Fin 2 → ℂ}
  {j₀ : Fin 2 → OnePoint ℂ → P₀.curve.carrier} {f : P₀.curve.carrier → P.curve.carrier}

/-- The map of the spheres is holomorphic. -/
theorem mdifferentiable_of_apply {b₀ : ℂ} (h₀ : IsNodeMap p₀ q₀ b₀ c₀ P₀ t₀ j₀)
    (h : IsNodeMap p q b c P t j) (hf : ∀ k x, f (j₀ k x) = j k x) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x => by
  obtain ⟨k, y, rfl⟩ := h₀.exists_apply_eq x
  have hj := h₀.isLocalDiffeomorphAt k y
  refine ((h.mdifferentiable k _).comp _ (hj.localInverse_mdifferentiableAt
    (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [hj.localInverse_eventuallyEq_right] with w hw
  rw [comp_apply, ← hf]
  exact congrArg f hw.symm

/-- **The curves are near**: the map of the two spheres to the curve `z w = b`. -/
theorem isNearlyWithinBy (h₀ : IsNodeMap p₀ q₀ 0 c₀ P₀ t₀ j₀) (h : IsNodeMap p q b c P t j)
    (hf : ∀ k x, f (j₀ k x) = j k x)
    {z : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ}
    {κ : Fin P₀.curve.nodes × Bool → Fin 2} (hκ : Bijective κ)
    (hz : ∀ s (w : ℂ), (z s).symm w = j₀ (κ s) w) {r ε : ℝ} (hr : 0 < r) (hb : ‖b‖ < r ^ 2)
    (hε : 0 ≤ ε) : P.curve.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε f := by
  have hinj : ∀ {k k' x y}, j₀ k x = j₀ k' y → k = k' ∧ x = y := fun {k k' x y} hxy => by
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, h₀.injective k hxy⟩
    · exact absurd rfl ((h₀.apply_eq_iff_of_ne hk).1 hxy).1
  have hrim : ∀ s, f '' rim (z s) r = (fun w : ℂ => j (κ s) w) '' sphere 0 r := fun s => by
    simp only [rim, image_image, hz, hf]
  have hcore : ∀ {k y}, j₀ k y ∈ core z r ↔ ∀ w : ℂ, (w : OnePoint ℂ) = y → r ≤ ‖w‖ := by
    intro k y
    refine ⟨fun hy w hw => not_lt.1 fun hwr => ?_, fun hy s ⟨w, hw, he⟩ => ?_⟩
    · obtain ⟨s, rfl⟩ := hκ.2 k
      exact hy s ⟨w, mem_ball_zero_iff.2 hwr, by rw [hz, hw]⟩
    · rw [hz] at he
      exact (hy w (hinj he).2).not_gt (mem_ball_zero_iff.1 hw)
  set s := √‖b‖
  have hsr : s < r := (Real.sqrt_lt_sqrt (norm_nonneg b) hb).trans_eq (Real.sqrt_sq hr.le)
  set V : Set (OnePoint ℂ) := ((fun w : ℂ => (w : OnePoint ℂ)) '' closedBall (0 : ℂ) s)ᶜ with hV
  have hVo : IsOpen V :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hVs : ∀ {w : ℂ}, (w : OnePoint ℂ) ∈ V → s < ‖w‖ := fun {w} hw => not_le.1 fun h =>
    hw ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
  refine NodalCurve.isNearlyWithinBy_of_injOn (U := ⋃ k, j₀ k '' V) ?_ ?_
    (h₀.mdifferentiable_of_apply h hf).mdifferentiableOn ?_ hε ?_
    (neck := fun _ => {x | ∀ k y, j k y = x → ∃ z : ℂ, ‖z‖ ≤ r ∧ (z : OnePoint ℂ) = y})
    (fun k => ⟨?_, ?_⟩) ?_ ?_
  · exact isOpen_iUnion fun k => (h₀.isOpenEmbedding k).isOpenMap V hVo
  · intro x hx
    obtain ⟨k, y, rfl⟩ := h₀.exists_apply_eq x
    refine mem_iUnion.2 ⟨k, y, ?_, rfl⟩
    rintro ⟨w, hw, rfl⟩
    exact ((hcore.1 hx w rfl).trans (mem_closedBall_zero_iff.1 hw)).not_gt hsr
  · intro x hx x' hx' hxx
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨k', y', hy', rfl⟩ := mem_iUnion.1 hx'
    rw [hf, hf] at hxx
    rcases eq_or_ne k k' with rfl | hk
    · rw [h.injective k hxx]
    · exfalso
      obtain ⟨hb0, rfl⟩ := (h.apply_eq_iff_of_ne hk).1 hxx
      induction y' using OnePoint.rec with
      | infty =>
        rw [sphereInv_infty, OnePoint.map_some, mul_zero] at hy
        exact ((hVs hy).trans_eq norm_zero).not_ge (Real.sqrt_nonneg _)
      | coe w =>
        have h1 := hVs hy'
        have hw : w ≠ 0 := norm_pos_iff.1 ((Real.sqrt_nonneg _).trans_lt h1)
        rw [sphereInv_coe_of_ne hw, OnePoint.map_some] at hy
        have h2 := mul_lt_mul'' (hVs hy) h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← norm_mul, inv_mul_cancel_right₀ hw, Real.mul_self_sqrt (norm_nonneg b)] at h2
        exact h2.false
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hxb
    obtain ⟨k, y, rfl⟩ := h₀.exists_apply_eq x
    obtain ⟨rfl, l, hl⟩ := h.mem_branchSet.1 hxb
    rw [hf] at hl
    rcases eq_or_ne k l with rfl | hk
    · have h1 := hcore.1 hx 0 (h.injective k hl).symm
      rw [norm_zero] at h1
      exact h1.not_gt hr
    · exact ((h.apply_eq_iff_of_ne hk).1 hl).1 rfl
  · rw [hrim, hrim]
    exact h.isNeck hr hb (hκ.1.ne (by simp))
  · rw [hrim, hrim]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, x, hxc, rfl⟩
      obtain ⟨l, y, rfl⟩ := h₀.exists_apply_eq x
      obtain ⟨w, hw, rfl⟩ := hx l y (hf l y).symm
      have hw' : w ∈ sphere (0 : ℂ) r :=
        mem_sphere_zero_iff_norm.2 (hw.antisymm (hcore.1 hxc w rfl))
      rw [hf]
      have h1 := hκ.1.ne (show (k, false) ≠ (k, true) by simp)
      obtain h2 | h2 : l = κ (k, false) ∨ l = κ (k, true) := by omega
      exacts [.inl ⟨w, hw', by rw [h2]⟩, .inr ⟨w, hw', by rw [h2]⟩]
    · have h1 : ∀ l, ∀ w ∈ sphere (0 : ℂ) r, j l w ∈
          {x | ∀ k y, j k y = x → ∃ z : ℂ, ‖z‖ ≤ r ∧ (z : OnePoint ℂ) = y} ∩ f '' core z r := by
        intro l w hw
        rw [mem_sphere_zero_iff_norm] at hw
        refine ⟨fun k y hy => ?_, j₀ l w, hcore.2 fun w' hw' => ?_, hf l w⟩
        · rcases eq_or_ne k l with rfl | hk
          · exact ⟨w, hw.le, (h.injective k hy).symm⟩
          · obtain ⟨-, rfl⟩ := (h.apply_eq_iff_of_ne hk).1 hy
            have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hr)
            refine ⟨b * w⁻¹, ?_, by rw [sphereInv_coe_of_ne hw0, OnePoint.map_some]⟩
            rw [← div_eq_mul_inv, norm_div, hw, div_le_iff₀ hr, ← sq]
            exact hb.le
        · rw [OnePoint.coe_injective hw', hw]
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [h1 _ w hw, h1 _ w hw]
  · intro k k' hk
    have h1 := hκ.1.ne (show (k, false) ≠ (k, true) by simp)
    have h2 := hκ.1.ne (show (k, false) ≠ (k', false) by simpa using hk)
    have h3 := hκ.1.ne (show (k, true) ≠ (k', false) by simp)
    omega
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : ∃ k y, j k y = x ∧ ∀ w : ℂ, (w : OnePoint ℂ) = y → r ≤ ‖w‖
    · obtain ⟨k, y, rfl, hy⟩ := hx
      exact .inl ⟨j₀ k y, hcore.2 hy, hf k y⟩
    · push Not at hx
      obtain ⟨s, -⟩ := hκ.2 0
      refine .inr (mem_iUnion.2 ⟨s.1, fun k y hy => ?_⟩)
      obtain ⟨w, hw, hwr⟩ := hx k y hy
      exact ⟨w, hwr.le, hw⟩

/-- Maps on two spheres with a node are given by two maps. -/
theorem exists_map (h₀ : IsNodeMap p₀ q₀ 0 c₀ P₀ t₀ j₀) {Y : Type*}
    (g : Fin 2 → OnePoint ℂ → Y) : ∃ f : P₀.curve.carrier → Y, ∀ k x, f (j₀ k x) = g k x := by
  have hb : Bijective fun y : Fin 2 × OnePoint ℂ => j₀ y.1 y.2 := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨k, x⟩ ⟨k', x'⟩ (hx : j₀ k x = j₀ k' x')
      rcases eq_or_ne k k' with rfl | hk
      · rw [h₀.injective k hx]
      · exact absurd rfl ((h₀.apply_eq_iff_of_ne hk).1 hx).1
    · obtain ⟨k, y, rfl⟩ := h₀.exists_apply_eq x
      exact ⟨(k, y), rfl⟩
  exact ⟨fun x => g ((Equiv.ofBijective _ hb).symm x).1 ((Equiv.ofBijective _ hb).symm x).2,
    fun k x => congrArg (fun y : Fin 2 × OnePoint ℂ => g y.1 y.2)
      ((Equiv.ofBijective _ hb).symm_apply_apply (k, x))⟩

/-- Coordinates at the node. -/
theorem exists_isCoordinateSystem {t₀ : Fin 2 → ℂ}
    (h₀ : IsNodeMap p₀ q₀ 0 c₀ P₀ t₀ j₀) :
    ∃ (z : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ)
      (κ : Fin P₀.curve.nodes × Bool → Fin 2),
      IsCoordinateSystem P₀.curve.branch z ∧ Bijective κ ∧
        ∀ s (w : ℂ), (z s).symm w = j₀ (κ s) w := by
  choose κ hκ using fun s => (h₀.mem_branchSet.1 (mem_range_self s)).2
  have hκi : Injective κ := fun s s' h => P₀.curve.injective_branch <| by
    have h1 := hκ s
    rw [h, ← hκ s'] at h1
    exact h1
  have hne : ∀ {k k' x y}, k ≠ k' → j₀ k x ≠ j₀ k' y := fun hk h =>
    ((h₀.apply_eq_iff_of_ne hk).1 h).1 rfl
  obtain ⟨z, hz, hzf⟩ := exists_isCoordinateSystem_of_discs (f := fun s (w : ℂ) => j₀ (κ s) w)
    (fun s => (h₀.mdifferentiable _).comp CFT.mdifferentiable_coe_onePoint)
    (fun s => (h₀.injective _).comp OnePoint.coe_injective) fun s s' hs => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨w, -, rfl⟩ ⟨v, -, he⟩
      exact hne (hκi.ne hs.symm) he
  refine ⟨z, κ, ?_, ⟨hκi, fun l => ?_⟩, fun s w => by rw [hzf]⟩
  · rwa [show P₀.curve.branch = _ from funext hκ]
  · obtain ⟨s, hs⟩ := h₀.mem_branchSet.2 ⟨rfl, l, rfl⟩
    exact ⟨s, by_contra fun h => hne h ((hκ s).symm.trans hs)⟩

end GromovWitten.IsNodeMap
