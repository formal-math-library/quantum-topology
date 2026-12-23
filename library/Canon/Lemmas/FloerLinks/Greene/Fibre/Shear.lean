/-
Twists of the torus with one puncture and their action on the loops of its two circles.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Basis
import Canon.Lemmas.FloerLinks.Greene.Fibre.CrossInjective
import Canon.Lemmas.Topology.PeriodicLoop

/-!
# Twists of the punctured torus

For every pair `v`, `w` of vectors of determinant one the punctured torus has a diffeomorphism
fixing the base point which takes the loops of the two coordinate circles to a free basis with
exponent sums `v` and `w`.  It is a composite of twists `(u, v) ↦ (u + n g v, v)`, where
`g v = v + π (1 - cos v) / 2` takes `π` to `2π`, so that the puncture is kept, and quarter turns.

## Main definitions

* `FloerLinks.Greene.Fibre.IsTorusMap`: a periodic map of the punctured plane, based at `0`.
* `FloerLinks.Greene.Fibre.axisClass`: the classes of its two circles.
* `FloerLinks.Greene.Fibre.IsPlaneChange`: changes of coordinates of the punctured torus.

## Main results

* `FloerLinks.Greene.Fibre.exists_planeChange`: the diffeomorphism with given classes.
-/

open Set Function unitInterval
open scoped ContDiff Topology Real

noncomputable section

namespace FloerLinks.Greene.Fibre

variable {Y : Type*} [TopologicalSpace Y] {F : ℝ × ℝ → Y} {y : Y}

/-! ### Changes of coordinates -/

/-- A change of coordinates of the torus with one puncture, fixing the base point. -/
structure IsPlaneChange (T : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ T
  injective_fderiv : ∀ p, Injective (fderiv ℝ T p)
  mem_iff : ∀ p, T p ∈ puncturedPlane ↔ p ∈ puncturedPlane
  map_zero : T 0 = 0
  lattice_iff : ∀ p q,
    (∃ m n, T p = latticeShift m n (T q)) ↔ ∃ m n, p = latticeShift m n q

/-- The identity is a change of coordinates. -/
theorem IsPlaneChange.id : IsPlaneChange (id : ℝ × ℝ → ℝ × ℝ) :=
  ⟨contDiff_id, fun p => by rw [fderiv_id]; exact fun _ _ h => h, fun _ => Iff.rfl, rfl,
    fun _ _ => Iff.rfl⟩

/-- Changes of coordinates compose. -/
theorem IsPlaneChange.comp {S T : ℝ × ℝ → ℝ × ℝ} (hS : IsPlaneChange S) (hT : IsPlaneChange T) :
    IsPlaneChange (S ∘ T) := by
  refine ⟨hS.contDiff.comp hT.contDiff, fun p => ?_, fun p => (hS.mem_iff _).trans (hT.mem_iff p),
    by rw [comp_apply, hT.map_zero, hS.map_zero],
    fun p q => (hS.lattice_iff _ _).trans (hT.lattice_iff p q)⟩
  rw [fderiv_comp p (hS.contDiff.differentiable (by simp) _)
    (hT.contDiff.differentiable (by simp) _)]
  exact (hS.injective_fderiv _).comp (hT.injective_fderiv p)

/-- A smooth map with a smooth left inverse is an immersion. -/
theorem injective_fderiv_of_leftInverse {S T : ℝ × ℝ → ℝ × ℝ} (hS : ContDiff ℝ ∞ S)
    (hT : ContDiff ℝ ∞ T) (h : LeftInverse S T) (p : ℝ × ℝ) : Injective (fderiv ℝ T p) := by
  have hc := fderiv_comp p (hS.differentiable (by simp) (T p)) (hT.differentiable (by simp) p)
  rw [h.comp_eq_id, fderiv_id] at hc
  refine Injective.of_comp (f := fderiv ℝ S (T p)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← hc]
  exact fun _ _ h => h

/-- The step of a twist. -/
def stepMap (v : ℝ) : ℝ := v + π * (1 - Real.cos v) / 2

/-- The step of a twist is smooth. -/
theorem contDiff_stepMap : ContDiff ℝ ∞ stepMap :=
  contDiff_id.add ((contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).div_const 2)

/-- The step of a twist commutes with the shifts by multiples of `2π`. -/
theorem stepMap_shift (v : ℝ) (n : ℤ) : stepMap (v + n * (2 * π)) = stepMap v + n * (2 * π) := by
  simp only [stepMap, Real.cos_add_int_mul_two_pi]
  ring

/-- The step of a twist fixes `0`. -/
theorem stepMap_zero : stepMap 0 = 0 := by simp [stepMap]

/-- The step of a twist carries `π` to `2π`. -/
theorem stepMap_pi : stepMap π = 2 * π := by
  simp [stepMap]
  ring

/-- The twist `n` times. -/
def planeShear (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + n * stepMap p.2, p.2)

/-- A twist is smooth. -/
theorem contDiff_planeShear (n : ℤ) : ContDiff ℝ ∞ (planeShear n) :=
  (contDiff_fst.add (contDiff_const.mul (contDiff_stepMap.comp contDiff_snd))).prodMk contDiff_snd

/-- The twists `n` and `-n` times are inverse to each other. -/
theorem planeShear_neg (n : ℤ) : LeftInverse (planeShear (-n)) (planeShear n) := fun p => by
  simp [planeShear]

/-- A twist shears the lattice. -/
theorem planeShear_latticeShift (n a b : ℤ) (p : ℝ × ℝ) :
    planeShear n (latticeShift a b p) = latticeShift (a + n * b) b (planeShear n p) := by
  simp only [planeShear, latticeShift, stepMap_shift, Int.cast_add, Int.cast_mul, Prod.mk.injEq,
    and_true]
  ring

/-- A twist carries punctures to punctures. -/
theorem planeShear_mem_of_not_mem (n : ℤ) {p : ℝ × ℝ} (hp : p ∉ puncturedPlane) :
    planeShear n p ∉ puncturedPlane := by
  simp only [puncturedPlane, mem_ofPred_eq, not_not] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 h2
  refine ⟨?_, h2⟩
  rw [planeShear, ← hk, stepMap_shift, stepMap_pi,
    show p.1 + (n : ℝ) * (2 * π + k * (2 * π)) = p.1 + ((n * (1 + k) : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, Real.cos_add_int_mul_two_pi, h1]

/-- A twist is a change of coordinates. -/
theorem isPlaneChange_planeShear (n : ℤ) : IsPlaneChange (planeShear n) := by
  refine ⟨contDiff_planeShear n,
    injective_fderiv_of_leftInverse (contDiff_planeShear (-n)) (contDiff_planeShear n)
      (planeShear_neg n), fun p => ?_, by simp [planeShear, stepMap_zero], fun p q => ⟨?_, ?_⟩⟩
  · refine ⟨fun h => by_contra fun hp => planeShear_mem_of_not_mem n hp h,
      fun h => by_contra fun hp => ?_⟩
    have := planeShear_mem_of_not_mem (-n) hp
    rw [planeShear_neg n p] at this
    exact this h
  · rintro ⟨a, b, h⟩
    refine ⟨a + -n * b, b, ?_⟩
    have h' := congrArg (planeShear (-n)) h
    rwa [planeShear_neg n p, planeShear_latticeShift, planeShear_neg n q] at h'
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, _, planeShear_latticeShift n a b q⟩

/-- The quarter turn. -/
def planeTurn (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

/-- The quarter turn is a change of coordinates. -/
theorem isPlaneChange_planeTurn : IsPlaneChange planeTurn := by
  have hT : ContDiff ℝ ∞ planeTurn := contDiff_snd.neg.prodMk contDiff_fst
  refine ⟨hT, injective_fderiv_of_leftInverse (S := fun p => (p.2, -p.1))
    (contDiff_snd.prodMk contDiff_fst.neg) hT (fun p => by simp [planeTurn]),
    fun p => by simp [puncturedPlane, planeTurn]; tauto, by simp [planeTurn],
    fun p q => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, h⟩
    simp only [planeTurn, latticeShift, Prod.mk.injEq] at h
    exact ⟨b, -a, Prod.ext h.2 (by simp [latticeShift]; linarith [h.1])⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨-b, a, ?_⟩
    simp only [planeTurn, latticeShift, Int.cast_neg, Prod.mk.injEq]
    exact ⟨by ring, trivial⟩

/-! ### The classes of the two circles -/

/-- A periodic map of the punctured plane taking `0` to `y`. -/
structure IsTorusMap (F : ℝ × ℝ → Y) (y : Y) : Prop where
  continuousOn : ContinuousOn F puncturedPlane
  periodic : ∀ m n p, F (latticeShift m n p) = F p
  base : F 0 = y

/-- A map of the punctured torus stays one after a change of coordinates. -/
theorem IsTorusMap.comp (hF : IsTorusMap F y) {T : ℝ × ℝ → ℝ × ℝ} (hT : IsPlaneChange T) :
    IsTorusMap (F ∘ T) y := by
  refine ⟨hF.continuousOn.comp hT.contDiff.continuous.continuousOn fun p hp => (hT.mem_iff p).2 hp,
    fun m n p => ?_, by rw [comp_apply, hT.map_zero, hF.base]⟩
  obtain ⟨a, b, h⟩ := (hT.lattice_iff (latticeShift m n p) p).2 ⟨m, n, rfl⟩
  rw [comp_apply, comp_apply, h, hF.periodic]

/-- The point at time `t` on the circle `i`. -/
def axisPoint (i : Fin 2) (t : ℝ) : ℝ × ℝ := ![((2 * π * t, 0) : ℝ × ℝ), (0, 2 * π * t)] i

/-- The two circles lie in the punctured plane. -/
theorem axisPoint_mem (i : Fin 2) (t : ℝ) : axisPoint i t ∈ puncturedPlane := by
  fin_cases i <;> norm_num [axisPoint, puncturedPlane]

/-- The two circles are continuous. -/
theorem continuous_axisPoint (i : Fin 2) : Continuous (axisPoint i) := by
  fin_cases i
  · exact (continuous_const.mul continuous_id).prodMk continuous_const
  · exact continuous_const.prodMk (continuous_const.mul continuous_id)

/-- The two circles start at the base point. -/
theorem axisPoint_zero (i : Fin 2) : axisPoint i 0 = 0 := by
  fin_cases i <;> simp [axisPoint, Prod.mk_eq_zero]

/-- After one round a circle comes back up to the lattice. -/
theorem exists_axisPoint_shift (i : Fin 2) (t : ℝ) :
    ∃ m n, axisPoint i (t + 1) = latticeShift m n (axisPoint i t) := by
  fin_cases i
  · exact ⟨1, 0, by simp [axisPoint, latticeShift]; ring⟩
  · exact ⟨0, 1, by simp [axisPoint, latticeShift]; ring⟩

/-- Under a map of the punctured torus the two circles become loops of period one. -/
theorem IsTorusMap.axis_periodic (hF : IsTorusMap F y) (i : Fin 2) :
    Periodic (fun t => F (axisPoint i t)) 1 := fun t => by
  obtain ⟨m, n, h⟩ := exists_axisPoint_shift i t
  show F (axisPoint i (t + 1)) = _
  rw [h, hF.periodic]

/-- The loop of the circle `i`. -/
def axisLoop (hF : IsTorusMap F y) (i : Fin 2) : Path y y where
  toFun t := F (axisPoint i t)
  continuous_toFun := hF.continuousOn.comp_continuous
    ((continuous_axisPoint i).comp continuous_subtype_val) fun _ => axisPoint_mem i _
  source' := by simp [axisPoint_zero, hF.base]
  target' := by
    obtain ⟨m, n, h⟩ := exists_axisPoint_shift i 0
    rw [Icc.coe_one, show (1 : ℝ) = 0 + 1 by norm_num, h, hF.periodic, axisPoint_zero, hF.base]

/-- Its class. -/
def axisClass (hF : IsTorusMap F y) (i : Fin 2) : FundamentalGroup Y y :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (axisLoop hF i))

/-- The twist adds the first circle `n` times to the second. -/
theorem axisClass_comp_planeShear (hF : IsTorusMap F y) (n : ℤ) :
    axisClass (hF.comp (isPlaneChange_planeShear n)) 0 = axisClass hF 0 ∧
      axisClass (hF.comp (isPlaneChange_planeShear n)) 1 =
        axisClass hF 1 * axisClass hF 0 ^ n := by
  have h0 : axisLoop (hF.comp (isPlaneChange_planeShear n)) 0 = axisLoop hF 0 := by
    ext t
    show F (planeShear n (axisPoint 0 t)) = F (axisPoint 0 t)
    simp [planeShear, axisPoint, stepMap_zero]
  refine ⟨by rw [axisClass, h0, axisClass], ?_⟩
  let G : C(ℝ, Y) := ⟨fun t => F (axisPoint 0 t),
    hF.continuousOn.comp_continuous (continuous_axisPoint 0) fun _ => axisPoint_mem 0 _⟩
  let runs : ℤ → Path y y := fun m =>
    { toFun := fun t => G ((m : ℝ) * t)
      continuous_toFun := G.continuous.comp (by fun_prop)
      source' := by simp [G, axisPoint_zero, hF.base]
      target' := by
        rw [Icc.coe_one, mul_one, show (m : ℝ) = 0 + m * 1 by simp,
          Periodic.int_mul (show Periodic G 1 from hF.axis_periodic 0) m 0]
        simp [G, axisPoint_zero, hF.base] }
  have h1 : runs 1 = axisLoop hF 0 := by
    ext t
    simp [runs, G, axisLoop]
  have hpow : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (runs n)) =
      axisClass hF 0 ^ n := by
    rw [Periodic.fromPath_eq_zpow (g := G) (hF.axis_periodic 0) runs (fun m u => rfl) n, h1,
      axisClass]
  rw [← hpow, axisClass, axisClass, FundamentalGroup.mul_def,
    ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
  let H : ℝ × ℝ → ℝ × ℝ := fun z =>
    (n * ((1 - min (2 * z.1) 1) * stepMap (2 * π * z.2) +
        min (2 * z.1) 1 * (2 * π * min (2 * z.2) 1)),
      2 * π * ((1 - max (2 * z.1 - 1) 0) * z.2 + max (2 * z.1 - 1) 0 * max (2 * z.2 - 1) 0))
  have hHc : Continuous H := by
    have := contDiff_stepMap.continuous
    fun_prop
  have hH : ∀ (s : I) (t : I), H (s, t) ∈ puncturedPlane := by
    rintro ⟨s, hs0, hs1⟩ ⟨t, ht0, ht1⟩ ⟨hu, hv⟩
    simp only [H] at hu hv
    set w := max (2 * s - 1) 0
    have hw0 : 0 ≤ w := le_max_right _ _
    have hw1 : w ≤ 1 := max_le (by linarith) one_pos.le
    have hm0 : 0 ≤ max (2 * t - 1) 0 := le_max_right _ _
    have hmt : max (2 * t - 1) 0 ≤ t := max_le (by linarith) ht0
    set r := (1 - w) * t + w * max (2 * t - 1) 0
    have hr0 : 0 ≤ r := by positivity
    have hrt : r ≤ t := by nlinarith
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hv
    have hk0 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk' : k = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast hk1))
      (Int.le_sub_one_iff.2 (by exact_mod_cast hk0) |> fun h => by omega)
    subst hk'
    have hr : r = 1 / 2 := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hk
      nlinarith [Real.pi_pos]
    have ht : 1 / 2 ≤ t := hr ▸ hrt
    rw [min_eq_right (by linarith : (1 : ℝ) ≤ 2 * t), mul_one] at hu
    have hcos : Real.cos ((n : ℝ) * (2 * π)) = -1 := by
      rcases le_total (2 * s) 1 with hs | hs
      · have : w = 0 := max_eq_right (by linarith)
        have ht' : t = 1 / 2 := by simpa [r, this] using hr
        rw [ht', show 2 * π * (1 / 2) = π by ring, stepMap_pi] at hu
        rw [← hu]
        congr 1
        ring
      · rw [min_eq_right hs] at hu
        rw [← hu]
        congr 1
        ring
    rw [Real.cos_int_mul_two_pi] at hcos
    norm_num at hcos
  have hbase : ∀ s : ℝ, F (H (s, 0)) = y := fun s => by
    have : H (s, 0) = 0 := by simp [H, stepMap_zero]
    rw [this, hF.base]
  have hend : ∀ s : ℝ, F (H (s, 1)) = y := fun s => by
    have hg : stepMap (2 * π * 1) = 2 * π := by
      have := stepMap_shift 0 1
      simpa [stepMap_zero] using this
    have : H (s, 1) = latticeShift n 1 0 := by
      simp only [H, hg, latticeShift, Prod.fst_zero, Prod.snd_zero, Int.cast_one]
      norm_num
      exact Or.inl (by ring)
    rw [this, hF.periodic, hF.base]
  exact ⟨{
    toFun := fun z => F (H (z.1, z.2))
    continuous_toFun := hF.continuousOn.comp_continuous (hHc.comp (by fun_prop))
      fun z => hH z.1 z.2
    map_zero_left := fun t => by
      show F (H (((0 : I) : ℝ), t)) = F (planeShear n (axisPoint 1 t))
      simp [H, planeShear, axisPoint]
    map_one_left := fun t => by
      rw [Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs with h
      · show F (H (((1 : I) : ℝ), t)) = F (axisPoint 0 (n * (2 * (t : ℝ))))
        norm_num [H, axisPoint, min_eq_left (show 2 * (t : ℝ) ≤ 1 by linarith),
          max_eq_right (show 2 * (t : ℝ) - 1 ≤ 0 by linarith)]
        ring_nf
      · show F (H (((1 : I) : ℝ), t)) = F (axisPoint 1 (2 * (t : ℝ) - 1))
        rw [← hF.periodic n 0 (axisPoint 1 (2 * (t : ℝ) - 1))]
        norm_num [H, axisPoint, latticeShift, min_eq_right (show 1 ≤ 2 * (t : ℝ) by linarith),
          max_eq_left (show 0 ≤ 2 * (t : ℝ) - 1 by linarith)]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · exact (hbase s).trans (axisLoop (hF.comp (isPlaneChange_planeShear n)) 1).source.symm
      · exact (hend s).trans (axisLoop (hF.comp (isPlaneChange_planeShear n)) 1).target.symm }⟩

/-- The quarter turn exchanges the circles, one of them reversed. -/
theorem axisClass_comp_planeTurn (hF : IsTorusMap F y) :
    axisClass (hF.comp isPlaneChange_planeTurn) 0 = axisClass hF 1 ∧
      axisClass (hF.comp isPlaneChange_planeTurn) 1 = (axisClass hF 0)⁻¹ := by
  constructor
  · rw [axisClass, axisClass]
    congr 2
    ext t
    show F (planeTurn (axisPoint 0 t)) = F (axisPoint 1 t)
    simp [planeTurn, axisPoint]
  · rw [axisClass, axisClass, FundamentalGroup.inv_def, ← Path.Homotopic.Quotient.mk_symm]
    congr 2
    ext t
    show F (planeTurn (axisPoint 1 t)) = F (axisPoint 0 (1 - (t : ℝ)))
    rw [← hF.periodic 1 0 (planeTurn (axisPoint 1 t))]
    simp [planeTurn, axisPoint, latticeShift]
    ring_nf

/-! ### All bases -/

/-- The twist on words. -/
def shearWord (n : ℤ) : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 ^ n])
    (FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 ^ (-n)])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [mul_assoc])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [mul_assoc])

/-- The quarter turn on words. -/
def turnWord : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![FreeGroup.of 1, (FreeGroup.of 0)⁻¹])
    (FreeGroup.lift ![(FreeGroup.of 1)⁻¹, FreeGroup.of 0])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

/-- The exponent sums of a sheared word are sheared. -/
theorem exponentSums_shearWord (n : ℤ) (z : FreeGroup (Fin 2)) :
    exponentSums (shearWord n z) = Multiplicative.ofAdd (shear n (exponentSums z).toAdd) := by
  let f : ℤ × ℤ →+ ℤ × ℤ :=
    AddMonoidHom.mk' (shear n) fun p q => Prod.ext (by simp [shear]; ring) (by simp [shear])
  have h : exponentSums.comp (shearWord n).toMonoidHom =
      (AddMonoidHom.toMultiplicative f).comp exponentSums := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i <;> simp [shearWord, f, shear, ← ofAdd_zsmul, ← ofAdd_add]
  exact DFunLike.congr_fun h z

/-- The exponent sums of a turned word are turned. -/
theorem exponentSums_turnWord (z : FreeGroup (Fin 2)) :
    exponentSums (turnWord z) = Multiplicative.ofAdd (turn (exponentSums z).toAdd) := by
  let f : ℤ × ℤ →+ ℤ × ℤ :=
    AddMonoidHom.mk' turn fun p q => Prod.ext (by simp [turn]; ring) (by simp [turn])
  have h : exponentSums.comp turnWord.toMonoidHom =
      (AddMonoidHom.toMultiplicative f).comp exponentSums := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i <;> simp [turnWord, f, turn, ← ofAdd_neg]
  exact DFunLike.congr_fun h z

/-- For every pair of vectors of determinant one a change of coordinates takes the loops of the two
circles to a free basis with these exponent sums. -/
theorem exists_planeChange {v w : ℤ × ℤ} (h : v.1 * w.2 - v.2 * w.1 = 1) :
    ∃ (T : ℝ × ℝ → ℝ × ℝ) (hT : IsPlaneChange T) (φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)),
      exponentSums (φ (FreeGroup.of 0)) = Multiplicative.ofAdd v ∧
        exponentSums (φ (FreeGroup.of 1)) = Multiplicative.ofAdd w ∧
        ∀ {Y : Type} [TopologicalSpace Y] {F : ℝ × ℝ → Y} {y : Y} (hF : IsTorusMap F y)
          (i : Fin 2), axisClass (hF.comp hT) i =
            FreeGroup.lift (axisClass hF) (φ (FreeGroup.of i)) := by
  refine basis_induction (P := fun v w => ∃ (T : ℝ × ℝ → ℝ × ℝ) (hT : IsPlaneChange T)
    (φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)),
      exponentSums (φ (FreeGroup.of 0)) = Multiplicative.ofAdd v ∧
        exponentSums (φ (FreeGroup.of 1)) = Multiplicative.ofAdd w ∧
        ∀ {Y : Type} [TopologicalSpace Y] {F : ℝ × ℝ → Y} {y : Y} (hF : IsTorusMap F y)
          (i : Fin 2), axisClass (hF.comp hT) i =
            FreeGroup.lift (axisClass hF) (φ (FreeGroup.of i)))
    ⟨id, .id, MulEquiv.refl _, by simp, by simp, fun hF i => by
      simp only [MulEquiv.refl_apply, FreeGroup.lift_apply_of, comp_id]⟩ ?_ ?_ h
  · rintro n v w ⟨T, hT, φ, hv, hw, hφ⟩
    refine ⟨_, (isPlaneChange_planeShear n).comp hT, φ.trans (shearWord n),
      by simp [exponentSums_shearWord, hv], by simp [exponentSums_shearWord, hw],
        fun {Y _ F y} hF i => ?_⟩
    obtain ⟨e0, e1⟩ := axisClass_comp_planeShear hF n
    have he : FreeGroup.lift (axisClass (hF.comp (isPlaneChange_planeShear n))) =
        (FreeGroup.lift (axisClass hF)).comp (shearWord n).toMonoidHom := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      fin_cases j <;> simp [shearWord, e0, e1]
    exact (hφ (hF.comp (isPlaneChange_planeShear n)) i).trans (DFunLike.congr_fun he _)
  · rintro v w ⟨T, hT, φ, hv, hw, hφ⟩
    refine ⟨_, isPlaneChange_planeTurn.comp hT, φ.trans turnWord,
      by simp [exponentSums_turnWord, hv], by simp [exponentSums_turnWord, hw],
        fun {Y _ F y} hF i => ?_⟩
    obtain ⟨e0, e1⟩ := axisClass_comp_planeTurn hF
    have he : FreeGroup.lift (axisClass (hF.comp isPlaneChange_planeTurn)) =
        (FreeGroup.lift (axisClass hF)).comp turnWord.toMonoidHom := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      fin_cases j <;> simp [turnWord, e0, e1]
    exact (hφ (hF.comp isPlaneChange_planeTurn) i).trans (DFunLike.congr_fun he _)

end FloerLinks.Greene.Fibre

end
