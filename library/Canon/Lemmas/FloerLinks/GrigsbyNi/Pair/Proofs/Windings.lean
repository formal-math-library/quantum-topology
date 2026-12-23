/-
Lemmas only: a map to the circle that winds once about each component of a twisted closure.
-/
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceAngle
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TwistedTubes
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree

/-!
# Windings about a twisted closure

The product of maps winding once about each component of a twisted closure with the axis winds
once on every meridian.  Its degree along the parallel of the axis is the sum of the linking
numbers of the closed strands with the axis, which is `n` up to the direction of the axis.

## Main results

* `FloerLinks.GrigsbyNi.IsTwistedClosure.range_axis`, `FloerLinks.GrigsbyNi.exists_winding`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- The angle of the first two coordinates. -/
def axisAngle (x : SphereThree) : Circle :=
  Circle.exp (SphereTube.zCoord (x : EuclideanSpace ℝ (Fin 4))).arg

/-- The angle is continuous off the axis. -/
theorem continuousOn_axisAngle : ContinuousOn axisAngle offAxis :=
  (show ContinuousOn (fun v : ℂ => Circle.exp v.arg) {v | v ≠ 0} from fun v hv =>
    ((continuousOn_exchangeCircles (1, v) hv).fst.comp
      (f := fun v : ℂ => ((1 : Circle), v)) (continuous_const.prodMk continuous_id).continuousWithinAt
      fun _ h => h)).comp
    (SphereTube.differentiable_zCoord.continuous.comp continuous_subtype_val).continuousOn
    fun _ h => h

/-- The angle of a point of the cover is the height. -/
theorem axisAngle_torusProj (a : ℤ) (p : ℂ × ℝ) :
    axisAngle (torusProj a p) = Circle.exp (2 * π * p.2) := by
  have hx : (torusProj a p : EuclideanSpace ℝ (Fin 4)) = SphereTube.tubeFun a (angleCoords p) :=
    SphereTube.coe_tubeMap a _
  refine Circle.ext ?_
  rw [axisAngle, hx, SphereTube.zCoord_tubeFun,
    Complex.arg_real_mul _ (inv_pos.2 (SphereTube.rho_pos _)), ← Circle.coe_exp, Circle.exp_arg]
  rfl

/-- The angle of a point of the tube of the axis is the angle of the disc. -/
theorem axisAngle_axisTube (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s) (θ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (axisAngle (axisTube A s hA hs 0 (θ, w)) : ℂ) = w / (‖w‖ : ℂ) := by
  have hc : 0 < (√(1 + s * Complex.normSq w))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [Complex.normSq_nonneg w]))
  rw [axisAngle, (coords_axisTube A s hA hs θ w).1,
    Complex.arg_real_mul _ (inv_pos.2 (SphereTube.rho_pos _)), Complex.arg_real_mul _ hA,
    show radialShrink s w = (√(1 + s * Complex.normSq w))⁻¹ • w from rfl, Complex.real_smul,
    Complex.arg_real_mul _ hc, Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2
      (norm_ne_zero_iff.2 hw)), mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- A power of the angle turned by the exponential of a continuous function has the power as its
degree. -/
theorem degree_eq_of_eq_zpow_mul_exp {f : C(Circle, Circle)} {l : ℤ} {Λ : Circle → ℝ}
    (hΛ : Continuous Λ) (h : ∀ z : Circle, f z = z ^ l * Circle.exp (Λ z)) : Circle.degree f = l := by
  refine Circle.degree_eq_of_lift (F := fun t => (l : ℝ) * t + Λ (Circle.exp t)) (by fun_prop)
    (fun t => ?_) (t := 0) ?_
  · rw [h, Circle.exp_add, Circle.exp_intCast_mul]
  · rw [Circle.exp_add_two_pi]
    ring

variable {m : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A tube lies off another component, and off its own component away from the core. -/
theorem circleTube_mem_compl_range (T : Tube L) {i j : Fin m} (z : Circle) {w : ℂ}
    (h : i ≠ j ∨ w ≠ 0) : T.circleTube j (z, w) ∈ (range (L i))ᶜ := by
  intro hcore
  rw [← T.range_circleTube_core i] at hcore
  obtain ⟨y, hy⟩ := hcore
  rcases eq_or_ne i j with rfl | hij
  · exact h.resolve_left (by simp) (congrArg Prod.snd (T.injective_circleTube i hy)).symm
  · exact disjoint_left.1 (T.disjoint_range_circleTube hij) ⟨_, rfl⟩ ⟨_, hy.symm⟩

/-- Twisting a tube by `k` adds `k` to the degree along the parallel of a map that winds once along
the meridian. -/
theorem degree_twist_parallel (T : Tube L) {χ : SphereThree → Circle}
    (hχ : ContinuousOn χ (L.complement : Set SphereThree)) {j : Fin m}
    (hmer : ∀ f : C(Circle, Circle),
      (∀ u : Circle, f u = χ (T.circleTube j (1, (u : ℂ)))) → Circle.degree f = 1)
    (k : Fin m → ℤ) (c : C(Circle, Circle)) (hc : ∀ z, c z = χ (T.circleTube j (z, 1)))
    (g : C(Circle, Circle)) (hg : ∀ z, g z = χ ((T.twist k).circleTube j (z, 1))) :
    Circle.degree g = Circle.degree c + k j := by
  have hmem : ∀ (z u : Circle), T.circleTube j (z, (u : ℂ)) ∈ (L.complement : Set SphereThree) :=
    fun z u => (L.mem_complement _).2 fun i t h =>
      circleTube_mem_compl_range T (i := i) z (.inr (Circle.coe_ne_zero u)) ⟨t, h⟩
  let q : C(Circle × Circle, Circle) := ⟨fun p => χ (T.circleTube j (p.1, (p.2 : ℂ))),
    hχ.comp_continuous ((T.isOpenEmbedding_circleTube j).continuous.comp (by fun_prop))
      fun p => hmem p.1 p.2⟩
  obtain ⟨l, Λ, hΛ⟩ := Detection.exists_log_torus_of_degree_one q fun f hf => hmer f hf
  have h1 : Circle.degree c = l :=
    degree_eq_of_eq_zpow_mul_exp (Λ := fun z => Λ (z, 1)) (Λ.continuous.comp (by fun_prop))
      fun z => by
        rw [hc, ← Circle.coe_one]
        exact (hΛ (z, 1)).trans (by simp)
  rw [h1]
  refine degree_eq_of_eq_zpow_mul_exp (Λ := fun z => Λ (z, z ^ k j))
    (Λ.continuous.comp (continuous_id.prodMk (continuous_zpow _))) fun z => ?_
  rw [hg, Detection.circleTube_twist, mul_one]
  exact (hΛ (z, z ^ k j)).trans (by rw [zpow_add])

/-- A product of maps winding about the components has, along a circle in their complement, the
sum of their degrees. -/
theorem degree_prod_comp {θ : Fin m → SphereThree → Circle}
    (hθ : ∀ i, ContinuousOn (θ i) (range (L i))ᶜ) {c : Circle → SphereThree} (hc : Continuous c)
    (hmem : ∀ i z, c z ∈ (range (L i))ᶜ) (f : C(Circle, Circle))
    (hf : ∀ z, f z = ∏ i, θ i (c z)) :
    Circle.degree f =
      ∑ i, Circle.degree ⟨fun z => θ i (c z), (hθ i).comp_continuous hc (hmem i)⟩ := by
  rw [← Detection.degree_prod]
  congr 1
  ext z
  simp [hf]

variable {n : ℕ} {E : StrandFamily n} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- The axis of a twisted closure is the great circle on which the first two coordinates
vanish. -/
theorem IsTwistedClosure.range_axis {a : ℤ} {rev : Bool}
    {L : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (hL : IsTwistedClosure E a rev L) :
    range (L 0) = offAxisᶜ := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨θ, rfl⟩
    refine not_not.2 ?_
    rw [hL.axis]
    apply Complex.ext <;> simp [SphereTube.zCoord]
  · set y : EuclideanSpace ℝ (Fin 4) := (x : EuclideanSpace ℝ (Fin 4))
    have hz : SphereTube.zCoord y = 0 := not_not.1 hx
    have h0 : y 0 = 0 := congrArg Complex.re hz
    have h1 : y 1 = 0 := congrArg Complex.im hz
    have hw : ‖SphereTube.wCoord y‖ = 1 := by
      have h2 : ‖y‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h0, h1] at h2
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, SphereTube.wCoord,
        Complex.normSq_mk]
      linarith
    have he := Complex.norm_mul_exp_arg_mul_I (SphereTube.wCoord y)
    rw [hw, Complex.ofReal_one, one_mul] at he
    refine ⟨bif rev then -(SphereTube.wCoord y).arg else (SphereTube.wCoord y).arg,
      Subtype.ext (PiLp.ext fun i => ?_)⟩
    rw [hL.axis]
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    rw [Complex.exp_ofReal_mul_I_re] at hre
    rw [Complex.exp_ofReal_mul_I_im] at him
    fin_cases i <;> cases rev <;> simp [hre, him] <;> first | exact h0.symm | exact h1.symm | rfl

/-- **A map winds once about every component of a twisted closure, and on the parallels of suitably
twisted tubes not at all; the twist on the axis is its linking with the strands.** -/
theorem exists_winding {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) {a : ℤ} {rev : Bool}
    {L : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (hL : IsTwistedClosure E a rev L)
    (T : Tube L) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT0 : ∀ θ w, T 0 (θ, w) =
      axisTube A s hA hs 0 (bif rev then Tube.halfTurn (θ, w) else (θ, w))) :
    ∃ (k : Fin (numCycles E.next + 1) → ℤ) (χ : SphereThree → Circle),
      k 0 = (bif rev then (n : ℤ) else -n) ∧
      ContinuousOn χ (L.complement : Set SphereThree) ∧
      (∀ i (f : C(Circle, Circle)),
        (∀ u : Circle, f u = χ ((T.twist k).circleTube i (1, (u : ℂ)))) → Circle.degree f = 1) ∧
      ∀ i (f : C(Circle, Circle)),
        (∀ z : Circle, f z = χ ((T.twist k).circleTube i (z, 1))) → Circle.degree f = 0 := by
  classical
  have haxis := hL.range_axis
  choose θ₀ hθ₀ hdeg₀ using Detection.exists_meridianAngle T
  let θ : Fin (numCycles E.next + 1) → SphereThree → Circle :=
    Fin.cons (fun x => bif rev then (axisAngle x)⁻¹ else axisAngle x) fun j => θ₀ j.succ
  have hθ : ∀ i, ContinuousOn (θ i) (range (L i))ᶜ := Fin.cases
    (by
      rw [haxis, compl_compl]
      cases rev
      · exact continuousOn_axisAngle
      · exact continuousOn_axisAngle.inv) fun j => hθ₀ j.succ
  have hT0' : ∀ (z : Circle) (w : ℂ), w ≠ 0 →
      (θ 0 (T.circleTube 0 (z, w)) : ℂ) = w / (‖w‖ : ℂ) := fun z w hw => by
    have hu : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero _).2 hw
    show ((bif rev then (axisAngle (T 0 ((z : ℂ).arg, w)))⁻¹
      else axisAngle (T 0 ((z : ℂ).arg, w)) : Circle) : ℂ) = _
    rw [hT0]
    cases rev
    · exact axisAngle_axisTube A s hA hs _ hw
    · simp only [cond_true, Tube.halfTurn_apply, Circle.coe_inv_eq_conj,
        axisAngle_axisTube A s hA hs _ hu, map_div₀, Complex.conj_conj, Complex.norm_conj,
        Complex.conj_ofReal]
  have hcont := fun i => (T.isOpenEmbedding_circleTube i).continuous
  -- degrees on the meridians
  have hone : ∀ i (f : C(Circle, Circle)),
      (∀ u : Circle, f u = θ i (T.circleTube i (1, (u : ℂ)))) → Circle.degree f = 1 := Fin.cases
    (fun f hf => by
      rw [show f = ContinuousMap.id Circle from ContinuousMap.ext fun u => Circle.ext (by
        rw [hf, hT0' 1 _ (Circle.coe_ne_zero u), Circle.norm_coe, Complex.ofReal_one, div_one]
        rfl)]
      exact Circle.degree_id)
    fun j => hdeg₀ j.succ
  have hother : ∀ i j, i ≠ j → ∀ f : C(Circle, Circle),
      (∀ u : Circle, f u = θ i (T.circleTube j (1, (u : ℂ)))) → Circle.degree f = 0 :=
    fun i j hij f hf => (Circle.degree_eq_of_homotopic (g := ContinuousMap.const Circle
      (θ i (T.circleTube j (1, 0)))) ⟨{
      toFun := fun p => θ i (T.circleTube j (1, (((1 : ℝ) - p.1 : ℝ) : ℂ) * (p.2 : ℂ)))
      continuous_toFun := (hθ i).comp_continuous ((hcont j).comp (by fun_prop)) fun p =>
        circleTube_mem_compl_range T 1 (.inl hij)
      map_zero_left := fun u => by simp [hf]
      map_one_left := fun u => by simp }⟩).trans (Circle.degree_const _)
  -- linking of a closed strand with the axis
  have hlink : ∀ j : Fin (numCycles E.next), L.sphereLinkingNumber j.succ 0 =
      bif rev then -(Function.minimalPeriod E.next (cycleMin E.next j) : ℤ)
      else (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ) := fun j => by
    rw [Link.sphereLinkingNumber_symm]
    refine SkeinStructure.NullType.sphereLinkingNumber_eq_degree (Fin.succ_ne_zero j).symm
      (T.componentTube 0) (fun _ p => hT 0 p) (hθ 0) (fun f hf => hone 0 f fun u => ?_) fun g hg => ?_
    · rw [hf, ← Circle.exp_zero, T.circleTube_exp]
      rfl
    · have hper : ∀ t, θ 0 (L j.succ t) = (bif rev then Circle.exp
          (-(2 * π * (closedLift E (cycleMin E.next j) t).2))
          else Circle.exp (2 * π * (closedLift E (cycleMin E.next j) t).2)) := fun t => by
        show (bif rev then (axisAngle (L j.succ t))⁻¹ else axisAngle (L j.succ t)) = _
        rw [show L j.succ t = torusProj a (closedLift E (cycleMin E.next j) t) from hL.strand j t,
          axisAngle_torusProj]
        cases rev
        · rfl
        · exact (Circle.exp_neg _).symm
      refine Circle.degree_eq_of_lift (F := fun t => (bif rev then (-1 : ℝ) else 1) *
          (2 * π * (closedLift E (cycleMin E.next j) t).2))
        (continuous_const.mul (continuous_const.mul (contDiff_closedLift E _).continuous.snd))
        (fun t => ?_) (t := 0) ?_
      · rw [hg, Knot.apply_arg_exp_eq (L.periodic j.succ), hper]
        cases rev <;> simp
      · rw [closedLift_add_two_pi]
        cases rev <;> simp <;> ring
  let χ : SphereThree → Circle := fun x => ∏ i, θ i x
  have hχ : ContinuousOn χ (L.complement : Set SphereThree) :=
    continuousOn_finsetProd _ fun i _ => (hθ i).mono fun x hx ⟨t, ht⟩ =>
      (L.mem_complement _).1 hx i t ht
  have hmer : ∀ i (f : C(Circle, Circle)),
      (∀ u : Circle, f u = χ (T.circleTube i (1, (u : ℂ)))) → Circle.degree f = 1 := fun i f hf => by
    rw [degree_prod_comp hθ ((hcont i).comp (by fun_prop : Continuous fun u : Circle =>
        ((1 : Circle), (u : ℂ))))
      (fun l u => circleTube_mem_compl_range T 1 (.inr (Circle.coe_ne_zero u))) f hf,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun l _ hl => hother l i hl _ fun u => rfl]
    exact hone i _ fun u => rfl
  let c : Fin (numCycles E.next + 1) → C(Circle, Circle) := fun i =>
    ⟨fun z => χ (T.circleTube i (z, 1)), hχ.comp_continuous
      ((hcont i).comp (continuous_id.prodMk continuous_const)) fun z =>
        (L.mem_complement _).2 fun l t h =>
          circleTube_mem_compl_range T (i := l) z (.inr one_ne_zero) ⟨t, h⟩⟩
  have hc0 : Circle.degree (c 0) = bif rev then -(n : ℤ) else (n : ℤ) := by
    rw [degree_prod_comp hθ (c := fun z => T.circleTube 0 (z, (1 : ℂ)))
      ((hcont 0).comp (continuous_id.prodMk continuous_const))
      (fun l z => circleTube_mem_compl_range T z (.inr one_ne_zero)) (c 0) fun z => rfl,
      Fin.sum_univ_succ]
    have h0 : Circle.degree (⟨fun z => θ 0 (T.circleTube 0 (z, (1 : ℂ))), (hθ 0).comp_continuous
        ((hcont 0).comp (continuous_id.prodMk continuous_const)) fun z =>
          circleTube_mem_compl_range T z (.inr one_ne_zero)⟩ : C(Circle, Circle)) = 0 := by
      rw [show (⟨_, _⟩ : C(Circle, Circle)) = ContinuousMap.const Circle 1 from
        ContinuousMap.ext fun z => Circle.ext (by simp [hT0' z 1 one_ne_zero])]
      exact Circle.degree_const _
    have hj : ∀ j : Fin (numCycles E.next), Circle.degree (⟨fun z => θ j.succ
        (T.circleTube 0 (z, (1 : ℂ))), (hθ j.succ).comp_continuous
        ((hcont 0).comp (continuous_id.prodMk continuous_const)) fun z =>
          circleTube_mem_compl_range T z (.inr one_ne_zero)⟩ : C(Circle, Circle)) =
        bif rev then -(Function.minimalPeriod E.next (cycleMin E.next j) : ℤ)
        else (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ) := fun j => by
      rw [← hlink j]
      let g : C(Circle, Circle) := ⟨fun z => θ j.succ (T.circleTube 0 (z, 0)),
        (hθ j.succ).comp_continuous ((hcont 0).comp (continuous_id.prodMk continuous_const))
          fun z => circleTube_mem_compl_range T z (.inl (Fin.succ_ne_zero j))⟩
      rw [Circle.degree_eq_of_homotopic (g := g) ⟨{
        toFun := fun p => θ j.succ (T.circleTube 0 (p.2, (((1 : ℝ) - p.1 : ℝ) : ℂ)))
        continuous_toFun := (hθ j.succ).comp_continuous ((hcont 0).comp (by fun_prop)) fun p =>
          circleTube_mem_compl_range T p.2 (.inl (Fin.succ_ne_zero j))
        map_zero_left := fun u => by simp
        map_one_left := fun u => by simp [g] }⟩]
      refine (SkeinStructure.NullType.sphereLinkingNumber_eq_degree (Fin.succ_ne_zero j)
        (T.componentTube j.succ) (fun _ p => hT j.succ p) (hθ j.succ)
        (fun f hf => hone j.succ f fun u => ?_) fun f hf => congrArg Circle.degree
          (ContinuousMap.ext fun z => ?_)).symm
      · rw [hf, ← Circle.exp_zero, T.circleTube_exp]
        rfl
      · rw [hf]
        show θ j.succ (L 0 _) = θ j.succ (T 0 (_, 0))
        rw [T.core]
    rw [h0, zero_add, Finset.sum_congr rfl fun j _ => hj j]
    have hsum := Braid.sum_minimalPeriod E.next (cycleMin E.next)
      (existsUnique_sameCycle_cycleMin E.next)
    cases rev <;> simp [← Nat.cast_sum, hsum]
  refine ⟨fun i => -Circle.degree (c i), χ, ?_, hχ, fun i f hf => hmer i f fun u => ?_,
    fun i f hf => ?_⟩
  · simp only [hc0]
    cases rev <;> simp
  · rw [hf, Detection.circleTube_twist]
    simp
  · rw [degree_twist_parallel T hχ (hmer i) _ (c i) (fun z => rfl) f hf, add_neg_cancel]

end FloerLinks.GrigsbyNi

end
