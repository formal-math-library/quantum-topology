/-
The product of the volume forms of the wheel.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.EdgeMaps
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Frame

/-!
# The product of the forms of the wheel

Three bulk points are joined in a circle and each of them with one of three boundary points.  The
product of the volume forms of the maps of these edges and of the last boundary field is triangular
on a frame in which the higher points are carried along by the lower ones.

## Main definitions

* `FurtherProofs.SeamWheel.wheelForm`: the factors of the product.
* `FurtherProofs.SeamWheel.wheelFrame`: the frame.

## Main results

* `FurtherProofs.SeamWheel.wheelFactor_wheelFrame_eq_zero`: on the frame the factors are
  triangular.
* `FurtherProofs.SeamWheel.det_middleLow` and others: their determinants.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

section Degenerate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The volume form of a map with dependent components is zero. -/
theorem coordinateDet_eq_zero {π : V →L[ℝ] (Fin 3 → ℝ)} (x y : ℝ)
    (h : ∀ e, π e 0 = x * π e 1 + y * π e 2) : coordinateDet π = 0 := by
  ext v
  rw [← wedgeValue_singleton_apply, wedgeValue_coordinateDet_singleton, Matrix.det_fin_three]
  simp only [Matrix.of_apply, h]
  show _ = (0 : ℝ)
  ring

/-- Where a nonnegative component vanishes, so does its derivative. -/
theorem fderiv_apply_zero_of_nonneg {g : V → Fin 3 → ℝ} (hg : ∀ w, 0 ≤ g w 0) {z : V}
    (hz : g z 0 = 0) (e : V) : fderiv ℝ g z e 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ g z
  · have h := hasFDerivAt_pi'.1 hd.hasFDerivAt 0
    have h0 : (ContinuousLinearMap.proj 0).comp (fderiv ℝ g z) = 0 :=
      IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall fun w => hz.trans_le (hg w)) h
    exact DFunLike.congr_fun h0 e
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

end Degenerate

/-- The differential of the map `g` of two points of a configuration. -/
def pairFactor (g : E₄ × E₄ → Fin 3 → ℝ) (p p' : Fin 3 ⊕ Fin 3) (P : ConfigurationVector 3 3 3) :
    ConfigurationVector 3 3 3 →L[ℝ] (Fin 3 → ℝ) :=
  (fderiv ℝ g (configurationPosition p P, configurationPosition p' P)).comp
    ((configurationPosition p).prod (configurationPosition p'))

/-- The differentials of the maps of the third boundary field and the six edges, the lowest, middle
and highest points being `ρ 0`, `ρ 1`, `ρ 2` and the boundary fields joined with `r 0`, `r 1`,
`r 2`. -/
def wheelFactor (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → Fin 3) (P : ConfigurationVector 3 3 3) :
    Fin 7 → ConfigurationVector 3 3 3 →L[ℝ] (Fin 3 → ℝ) :=
  ![(fderiv ℝ fieldMap (configurationPosition (Sum.inr 2) P)).comp
      (configurationPosition (Sum.inr 2)),
    pairFactor (leafMap 0) (Sum.inl (r 0)) (Sum.inr 0) P,
    pairFactor (leafMap 1) (Sum.inl (r 1)) (Sum.inr 1) P,
    pairFactor middleLowMap (Sum.inl (ρ 1)) (Sum.inl (ρ 0)) P,
    pairFactor highMiddleMap (Sum.inl (ρ 2)) (Sum.inl (ρ 1)) P,
    pairFactor highLowMap (Sum.inl (ρ 2)) (Sum.inl (ρ 0)) P,
    pairFactor lastMap (Sum.inl (r 2)) (Sum.inr 2) P]

/-- The product of the volume forms of these maps. -/
def wheelForm (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → Fin 3) (P : ConfigurationVector 3 3 3) :
    List (HomForm (ConfigurationVector 3 3 3)) :=
  (List.finRange 7).map fun t => ⟨3, coordinateDet (wheelFactor ρ r P t)⟩

/-! ### Values on the frame -/

variable {ρ : Equiv.Perm (Fin 3)} {r : Fin 3 → Fin 3} {P : ConfigurationVector 3 3 3}

theorem horizontalLift_unit (i : Fin 3) : horizontalLift 3 (unit i) = unit i.succ := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [horizontalLift_apply_zero]
  · simp [horizontalLift_apply_succ]

section Values

variable {A B : E₄ →L[ℝ] E₄} {e : E₄}

theorem position_lowVector (k : Fin 3) :
    configurationPosition (Sum.inl (ρ k)) (lowVector ρ A B e) = ![e, A e, B (A e)] k := by
  simp [configurationPosition_inl, lowVector]

theorem position_middleVector (k : Fin 3) :
    configurationPosition (Sum.inl (ρ k)) (middleVector ρ B e) = ![0, e, B e] k := by
  simp [configurationPosition_inl, middleVector]

theorem position_highVector (k : Fin 3) :
    configurationPosition (Sum.inl (ρ k)) (highVector ρ e) = ![0, 0, e] k := by
  simp [configurationPosition_inl, highVector]

end Values

variable (ρ P) in
/-- The frame at a configuration, in which the higher points are carried along by the lower. -/
def wheelFrame : Fin 7 → Fin 3 → ConfigurationVector 3 3 3 :=
  frameBlock ρ (carry (P.1 (ρ 1)) (P.1 (ρ 0))) (carry (P.1 (ρ 2)) (P.1 (ρ 1)))

/-- The edge from the lowest to the middle point only sees the motion of the middle one. -/
theorem middleLow_apply (h0 : 0 < P.1 (ρ 0) 0) (h : middleLowMap (P.1 (ρ 1), P.1 (ρ 0)) 0 ≠ 0)
    (h1 : ∀ v k, |P.1 v k| < 100) (δ : ConfigurationVector 3 3 3) {m : E₄}
    (hm : (P.1 (ρ 0) 0)⁻¹ • (δ.1 (ρ 1) - carry (P.1 (ρ 1)) (P.1 (ρ 0)) (δ.1 (ρ 0))) = m) :
    wheelFactor ρ r P 3 δ = ![fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) m, m 2, m 3] := by
  refine (fderiv_cornerMap_apply (σ := fun _ => 1) (c := ![2, 1, 0, 0]) (a := ![10, 5, 10, 10])
    contDiff_const (h1 _) (h1 _) h0.ne' (fun k => (of_cornerMap_ne_zero h k).2.2)
    (δ.1 (ρ 1), δ.1 (ρ 0)) hm).trans ?_
  simp

theorem highMiddle_apply (h0 : 0 < P.1 (ρ 1) 0) (h : highMiddleMap (P.1 (ρ 2), P.1 (ρ 1)) 0 ≠ 0)
    (h1 : ∀ v k, |P.1 v k| < 100) (δ : ConfigurationVector 3 3 3) {m : E₄}
    (hm : (P.1 (ρ 1) 0)⁻¹ • (δ.1 (ρ 2) - carry (P.1 (ρ 2)) (P.1 (ρ 1)) (δ.1 (ρ 1))) = m) :
    wheelFactor ρ r P 4 δ = ![fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
      (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) m, m 1, m 3] := by
  refine (fderiv_cornerMap_apply (σ := fun _ => 1) (c := ![8, 0, 0, 0]) (a := ![2, 100, 1, 10])
    contDiff_const (h1 _) (h1 _) h0.ne' (fun k => (of_cornerMap_ne_zero h k).2.2)
    (δ.1 (ρ 2), δ.1 (ρ 1)) hm).trans ?_
  simp

theorem highLow_apply (h0 : 0 < P.1 (ρ 0) 0) (h : highLowMap (P.1 (ρ 2), P.1 (ρ 0)) 0 ≠ 0)
    (h1 : ∀ v k, |P.1 v k| < 100) (δ : ConfigurationVector 3 3 3) {m : E₄}
    (hm : (P.1 (ρ 0) 0)⁻¹ • (δ.1 (ρ 2) - carry (P.1 (ρ 2)) (P.1 (ρ 0)) (δ.1 (ρ 0))) = m) :
    wheelFactor ρ r P 5 δ = ![Real.smoothTransition (P.1 (ρ 0) 1) *
        fderiv ℝ (boxPlateau ![35 / 2, 1, 3, 0] ![10, 20, 1, 1])
          (relativePosition (P.1 (ρ 2)) (P.1 (ρ 0))) m +
      boxPlateau ![35 / 2, 1, 3, 0] ![10, 20, 1, 1] (relativePosition (P.1 (ρ 2)) (P.1 (ρ 0))) *
        (deriv Real.smoothTransition (P.1 (ρ 0) 1) * δ.1 (ρ 0) 1), m 0, m 1] := by
  have hσ : ContDiff ℝ ∞ fun u : E₄ => Real.smoothTransition (u 1) :=
    Real.smoothTransition.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (3 + 1))).contDiff
  refine (fderiv_cornerMap_apply (σ := fun u => Real.smoothTransition (u 1))
    (c := ![35 / 2, 1, 3, 0]) (a := ![10, 20, 1, 1])
    hσ (h1 _) (h1 _) h0.ne' (fun k => (of_cornerMap_ne_zero h k).2.2)
    (δ.1 (ρ 2), δ.1 (ρ 0)) hm).trans ?_
  have h2 : HasFDerivAt (fun u : E₄ => Real.smoothTransition (u 1))
      (deriv Real.smoothTransition (P.1 (ρ 0) 1) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (3 + 1)) : E₄ →L[ℝ] ℝ)) (P.1 (ρ 0)) :=
    HasDerivAt.comp_hasFDerivAt (P.1 (ρ 0))
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (3 + 1))).hasFDerivAt
  rw [h2.fderiv]
  rfl

theorem field_apply (δ : ConfigurationVector 3 3 3) :
    wheelFactor ρ r P 0 δ = ![fderiv ℝ (outerBox 2) (horizontalLift 3 (P.2 2))
      (horizontalLift 3 (δ.2 2)), δ.2 2 1, δ.2 2 2] := by
  refine (fderiv_fieldMap_apply (w := horizontalLift 3 (P.2 2)) (horizontalLift 3 (δ.2 2))).trans ?_
  rw [show (2 : Fin (3 + 1)) = Fin.succ 1 from rfl, show (3 : Fin (3 + 1)) = Fin.succ 2 from rfl,
    horizontalLift_apply_succ, horizontalLift_apply_succ]

theorem firstLeaf_apply (h1 : ∀ v k, |P.1 v k| < 200) (δ : ConfigurationVector 3 3 3) :
    wheelFactor ρ r P 1 δ = ![fderiv ℝ (outerBox 0) (horizontalLift 3 (P.2 0))
      (horizontalLift 3 (δ.2 0)), δ.2 0 1, δ.2 0 2] := by
  refine (fderiv_leafMap_apply (z := (P.1 (r 0), horizontalLift 3 (P.2 0))) (h1 _)
    (δ.1 (r 0), horizontalLift 3 (δ.2 0))).trans ?_
  rw [show (2 : Fin (3 + 1)) = Fin.succ 1 from rfl, show (3 : Fin (3 + 1)) = Fin.succ 2 from rfl,
    horizontalLift_apply_succ, horizontalLift_apply_succ]

theorem secondLeaf_apply (h1 : ∀ v k, |P.1 v k| < 200) (δ : ConfigurationVector 3 3 3) :
    wheelFactor ρ r P 2 δ = ![fderiv ℝ (outerBox 1) (horizontalLift 3 (P.2 1))
      (horizontalLift 3 (δ.2 1)), δ.2 1 1, δ.2 1 2] := by
  refine (fderiv_leafMap_apply (z := (P.1 (r 1), horizontalLift 3 (P.2 1))) (h1 _)
    (δ.1 (r 1), horizontalLift 3 (δ.2 1))).trans ?_
  rw [show (2 : Fin (3 + 1)) = Fin.succ 1 from rfl, show (3 : Fin (3 + 1)) = Fin.succ 2 from rfl,
    horizontalLift_apply_succ, horizontalLift_apply_succ]

theorem lastLeaf_apply {δ : ConfigurationVector 3 3 3} (hδ : δ.2 = 0) :
    wheelFactor ρ r P 6 δ = ![slopeBox 2 (horizontalLift 3 (P.2 2)) *
      fderiv ℝ scaleBox (P.1 (r 2)) (δ.1 (r 2)), δ.1 (r 2) 2, δ.1 (r 2) 3] := by
  refine (fderiv_lastMap_apply (z := (P.1 (r 2), horizontalLift 3 (P.2 2)))
    (δ.1 (r 2), horizontalLift 3 (δ.2 2))).trans ?_
  simp [hδ]

theorem carry_self {u : E₄} (hu : u 0 ≠ 0) (e : E₄) : carry u u e = e := by
  have h0 : relativePosition u u = unit 0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [relativePosition_apply_zero, hu]
    · simp [relativePosition_apply (Fin.succ_ne_zero j)]
  rw [carry_apply, h0, horizontalLift_add_vertical]

/-- A point moves with the lowest one as it is carried along. -/
theorem lowVector_apply (h : ∀ v, 0 < P.1 v 0) (e : E₄) (v : Fin 3) :
    (lowVector ρ (carry (P.1 (ρ 1)) (P.1 (ρ 0))) (carry (P.1 (ρ 2)) (P.1 (ρ 1))) e).1 v =
      carry (P.1 v) (P.1 (ρ 0)) e := by
  obtain ⟨k, rfl⟩ := ρ.surjective v
  refine (position_lowVector k).trans ?_
  fin_cases k
  · exact (carry_self (h _).ne' e).symm
  · rfl
  · exact carry_carry (h _).ne' (h _).ne' e

/-- **On the frame the factors are triangular.** -/
theorem wheelFactor_wheelFrame_eq_zero (hpos : ∀ v, 0 < P.1 v 0) (h1 : ∀ v k, |P.1 v k| < 100)
    (hml : middleLowMap (P.1 (ρ 1), P.1 (ρ 0)) 0 ≠ 0)
    (hhm : highMiddleMap (P.1 (ρ 2), P.1 (ρ 1)) 0 ≠ 0)
    (hhl : highLowMap (P.1 (ρ 2), P.1 (ρ 0)) 0 ≠ 0)
    (hH : fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 1) = 0)
    (hK : fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
      (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) (unit 0) = 0)
    (s t : Fin 7) (hst : s < t) (i : Fin 3) : wheelFactor ρ r P s (wheelFrame ρ P t i) = 0 := by
  set A := carry (P.1 (ρ 1)) (P.1 (ρ 0)) with hA
  set B := carry (P.1 (ρ 2)) (P.1 (ρ 1)) with hB
  have h2 : ∀ v k, |P.1 v k| < 200 := fun v k => (h1 v k).trans (by norm_num)
  have z0 : ∀ δ : ConfigurationVector 3 3 3, δ.2 2 = 0 → wheelFactor ρ r P 0 δ = 0 := fun δ h => by
    rw [field_apply, h]
    funext k
    fin_cases k <;> simp
  have z1 : ∀ δ : ConfigurationVector 3 3 3, δ.2 0 = 0 → wheelFactor ρ r P 1 δ = 0 := fun δ h => by
    rw [firstLeaf_apply h2, h]
    funext k
    fin_cases k <;> simp
  have z2 : ∀ δ : ConfigurationVector 3 3 3, δ.2 1 = 0 → wheelFactor ρ r P 2 δ = 0 := fun δ h => by
    rw [secondLeaf_apply h2, h]
    funext k
    fin_cases k <;> simp
  have z3 : ∀ (δ : ConfigurationVector 3 3 3) (x : ℝ), δ.1 (ρ 1) - A (δ.1 (ρ 0)) = x • unit 1 →
      wheelFactor ρ r P 3 δ = 0 := fun δ x h => by
    rw [middleLow_apply (hpos _) hml h1 δ rfl, h]
    funext k
    fin_cases k <;> simp [hH]
  have z4 : ∀ (δ : ConfigurationVector 3 3 3) (x : ℝ), δ.1 (ρ 2) - B (δ.1 (ρ 1)) = x • unit 0 →
      wheelFactor ρ r P 4 δ = 0 := fun δ x h => by
    rw [highMiddle_apply (hpos _) hhm h1 δ rfl, h]
    funext k
    fin_cases k <;> simp [hK]
  have z5 : ∀ i : Fin (3 + 1), i ≠ 1 → wheelFactor ρ r P 5 (lowVector ρ A B (unit i)) = 0 :=
    fun i hi => by
    rw [highLow_apply (hpos _) hhl h1 _ rfl, lowVector_apply hpos, lowVector_apply hpos,
      carry_self (hpos _).ne', sub_self]
    funext k
    fin_cases k <;> simp [hi.symm]
  have el : ∀ e k, (lowVector ρ A B e).1 (ρ k) = ![e, A e, B (A e)] k := fun e k =>
    position_lowVector k
  have em : ∀ e k, (middleVector ρ B e).1 (ρ k) = ![0, e, B e] k := fun e k =>
    position_middleVector k
  have eh : ∀ e k, (highVector ρ e).1 (ρ k) = ![0, 0, e] k := fun e k => position_highVector k
  have l3 : ∀ e, wheelFactor ρ r P 3 (lowVector ρ A B e) = 0 := fun e =>
    z3 _ 0 (by rw [el, el]; simp)
  have h3 : ∀ e, wheelFactor ρ r P 3 (highVector ρ e) = 0 := fun e =>
    z3 _ 0 (by rw [eh, eh]; simp)
  have l4 : ∀ e, wheelFactor ρ r P 4 (lowVector ρ A B e) = 0 := fun e =>
    z4 _ 0 (by rw [el, el]; simp)
  have m4 : ∀ e, wheelFactor ρ r P 4 (middleVector ρ B e) = 0 := fun e =>
    z4 _ 0 (by rw [em, em]; simp)
  have m3 : wheelFactor ρ r P 3 (middleVector ρ B (unit 1)) = 0 := z3 _ 1 (by rw [em, em]; simp)
  have h4 : wheelFactor ρ r P 4 (highVector ρ (unit 0)) = 0 := z4 _ 1 (by rw [eh, eh]; simp)
  have hb : ∀ b b' e, b ≠ b' → (boundaryVector b e).2 b' = 0 := fun b b' e h =>
    Pi.single_eq_of_ne h.symm _
  fin_cases s <;> fin_cases t
  all_goals first
    | exact absurd hst (by decide)
    | skip
  · exact z0 _ (hb 0 2 _ (by decide))
  · exact z0 _ (hb 1 2 _ (by decide))
  all_goals try first
    | exact z1 _ (hb 1 0 _ (by decide))
    | (fin_cases i <;> exact z0 _ rfl)
    | (fin_cases i <;> exact z1 _ rfl)
    | (fin_cases i <;> exact z2 _ rfl)
  · fin_cases i <;> exact h3 _
  · fin_cases i
    exacts [l3 _, h3 _, m3]
  · fin_cases i <;> exact l3 _
  · fin_cases i
    exacts [l4 _, h4, m4 _]
  · fin_cases i <;> exact l4 _
  · fin_cases i
    exacts [z5 0 (by decide), z5 2 (by decide), z5 3 (by decide)]

/-! ### Determinants -/

/-- The determinant of a factor of a boundary point. -/
theorem det_boundary {π : ConfigurationVector 3 3 3 →L[ℝ] (Fin 3 → ℝ)} {D : E₄ →L[ℝ] ℝ} (b : Fin 3)
    (h : ∀ δ, π δ = ![D (horizontalLift 3 (δ.2 b)), δ.2 b 1, δ.2 b 2]) :
    (Matrix.of fun i => π (boundaryVector b (unit i))).det = D (unit 1) := by
  have hb : ∀ i, (boundaryVector b (unit i)).2 b = unit i := fun i => Pi.single_eq_same b _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, h, hb, horizontalLift_unit]
  simp

theorem det_middleLow (hpos : ∀ v, 0 < P.1 v 0) (h1 : ∀ v k, |P.1 v k| < 100)
    (hml : middleLowMap (P.1 (ρ 1), P.1 (ρ 0)) 0 ≠ 0) :
    (Matrix.of fun i => wheelFactor ρ r P 3 (wheelFrame ρ P 3 i)).det =
      (P.1 (ρ 0) 0)⁻¹ ^ 3 * fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
        (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 0) := by
  have h : ∀ e, wheelFactor ρ r P 3 (middleVector ρ (carry (P.1 (ρ 2)) (P.1 (ρ 1))) e) =
      ![(P.1 (ρ 0) 0)⁻¹ * fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
        (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) e, (P.1 (ρ 0) 0)⁻¹ * e 2,
          (P.1 (ρ 0) 0)⁻¹ * e 3] := fun e => by
    rw [middleLow_apply (hpos _) hml h1 _ rfl]
    simp [middleVector]
  have hf : (fun i => wheelFactor ρ r P 3 (wheelFrame ρ P 3 i)) =
      fun i => ![(P.1 (ρ 0) 0)⁻¹ * fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
        (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (![unit 0, unit 2, unit 3] i),
          (P.1 (ρ 0) 0)⁻¹ * (![unit 0, unit 2, unit 3] i : E₄) 2,
          (P.1 (ρ 0) 0)⁻¹ * (![unit 0, unit 2, unit 3] i : E₄) 3] := by
    funext i
    fin_cases i <;> exact h _
  rw [hf, Matrix.det_fin_three]
  simp
  ring

theorem det_highMiddle (hpos : ∀ v, 0 < P.1 v 0) (h1 : ∀ v k, |P.1 v k| < 100)
    (hhm : highMiddleMap (P.1 (ρ 2), P.1 (ρ 1)) 0 ≠ 0) :
    (Matrix.of fun i => wheelFactor ρ r P 4 (wheelFrame ρ P 4 i)).det =
      (P.1 (ρ 1) 0)⁻¹ ^ 3 * fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) (unit 2) := by
  have h : ∀ e, wheelFactor ρ r P 4 (highVector ρ e) =
      ![(P.1 (ρ 1) 0)⁻¹ * fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) e, (P.1 (ρ 1) 0)⁻¹ * e 1,
          (P.1 (ρ 1) 0)⁻¹ * e 3] := fun e => by
    rw [highMiddle_apply (hpos _) hhm h1 _ rfl]
    simp [highVector]
  have hf : (fun i => wheelFactor ρ r P 4 (wheelFrame ρ P 4 i)) =
      fun i => ![(P.1 (ρ 1) 0)⁻¹ * fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) (![unit 2, unit 1, unit 3] i),
          (P.1 (ρ 1) 0)⁻¹ * (![unit 2, unit 1, unit 3] i : E₄) 1,
          (P.1 (ρ 1) 0)⁻¹ * (![unit 2, unit 1, unit 3] i : E₄) 3] := by
    funext i
    fin_cases i <;> exact h _
  rw [hf, Matrix.det_fin_three]
  simp
  ring

theorem det_highLow (hpos : ∀ v, 0 < P.1 v 0) (h1 : ∀ v k, |P.1 v k| < 100)
    (hhl : highLowMap (P.1 (ρ 2), P.1 (ρ 0)) 0 ≠ 0) :
    (Matrix.of fun i => wheelFactor ρ r P 5 (wheelFrame ρ P 5 i)).det =
      (P.1 (ρ 0) 0)⁻¹ ^ 2 * (boxPlateau ![35 / 2, 1, 3, 0] ![10, 20, 1, 1]
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 0))) *
          deriv Real.smoothTransition (P.1 (ρ 0) 1)) := by
  set A := carry (P.1 (ρ 1)) (P.1 (ρ 0)) with hA
  set B := carry (P.1 (ρ 2)) (P.1 (ρ 1)) with hB
  have hl : wheelFactor ρ r P 5 (lowVector ρ A B (unit 1)) =
      ![boxPlateau ![35 / 2, 1, 3, 0] ![10, 20, 1, 1]
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 0))) *
          deriv Real.smoothTransition (P.1 (ρ 0) 1), 0, 0] := by
    rw [highLow_apply (hpos _) hhl h1 _ rfl, lowVector_apply hpos, lowVector_apply hpos,
      carry_self (hpos _).ne', sub_self]
    simp
  obtain ⟨x, hh⟩ : ∃ x, wheelFactor ρ r P 5 (highVector ρ (unit 0)) =
      ![x, (P.1 (ρ 0) 0)⁻¹, 0] :=
    ⟨_, by
      rw [highLow_apply (hpos _) hhl h1 _ rfl]
      simp [highVector]
      rfl⟩
  obtain ⟨y, hm⟩ : ∃ y, wheelFactor ρ r P 5 (middleVector ρ B (unit 1)) =
      ![y, 0, (P.1 (ρ 0) 0)⁻¹] :=
    ⟨_, by
      rw [highLow_apply (hpos _) hhl h1 _ rfl]
      simp [middleVector, hB, carry_apply_of_apply_zero]
      rfl⟩
  have hf : (fun i => wheelFactor ρ r P 5 (wheelFrame ρ P 5 i)) =
      ![![boxPlateau ![35 / 2, 1, 3, 0] ![10, 20, 1, 1]
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 0))) *
          deriv Real.smoothTransition (P.1 (ρ 0) 1), 0, 0], ![x, (P.1 (ρ 0) 0)⁻¹, 0],
        ![y, 0, (P.1 (ρ 0) 0)⁻¹]] := by
    funext i
    fin_cases i
    exacts [hl, hh, hm]
  rw [hf, Matrix.det_fin_three]
  simp
  ring

theorem det_last (hpos : ∀ v, 0 < P.1 v 0) :
    (Matrix.of fun i => wheelFactor ρ r P 6 (wheelFrame ρ P 6 i)).det =
      slopeBox 2 (horizontalLift 3 (P.2 2)) *
        (relativePosition (P.1 (r 2)) (P.1 (ρ 0)) 0 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 0) +
          relativePosition (P.1 (r 2)) (P.1 (ρ 0)) 1 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 1)) := by
  set q := relativePosition (P.1 (r 2)) (P.1 (ρ 0))
  have h : ∀ e, wheelFactor ρ r P 6 (lowVector ρ (carry (P.1 (ρ 1)) (P.1 (ρ 0)))
      (carry (P.1 (ρ 2)) (P.1 (ρ 1))) e) = ![slopeBox 2 (horizontalLift 3 (P.2 2)) *
        fderiv ℝ scaleBox (P.1 (r 2)) (carry (P.1 (r 2)) (P.1 (ρ 0)) e),
          carry (P.1 (r 2)) (P.1 (ρ 0)) e 2, carry (P.1 (r 2)) (P.1 (ρ 0)) e 3] := fun e => by
    rw [lastLeaf_apply rfl, lowVector_apply hpos]
  have hf : (fun i => wheelFactor ρ r P 6 (wheelFrame ρ P 6 i)) =
      fun i => ![slopeBox 2 (horizontalLift 3 (P.2 2)) *
        fderiv ℝ scaleBox (P.1 (r 2)) (![q, unit 2, unit 3] i),
          (![q, unit 2, unit 3] i : E₄) 2, (![q, unit 2, unit 3] i : E₄) 3] := by
    funext i
    fin_cases i
    · exact (h _).trans (by rw [carry_apply_unit_zero]; rfl)
    · exact (h _).trans (by rw [carry_apply_of_apply_zero (by simp)]; rfl)
    · exact (h _).trans (by rw [carry_apply_of_apply_zero (by simp)]; rfl)
  have hq : q = q 0 • unit 0 + q 1 • unit 1 + q 2 • unit 2 + q 3 • unit 3 := by
    ext i
    fin_cases i <;> simp
  have hD : fderiv ℝ scaleBox (P.1 (r 2)) q = q 0 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 0) +
      q 1 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 1) + q 2 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 2) +
        q 3 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 3) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hf, Matrix.det_fin_three]
  simp [hD]
  ring

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
