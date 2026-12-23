/-
The integral winding cochain of a circle-valued function with a chosen section.
-/
import Canon.Lemmas.GordonLitherland.Increments
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationCochains
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Winding cochains

For a function `Φ` with values in `ℝ / p` and a section `s` of `ℝ → ℝ / p`, the winding cochain
assigns to a singular `1`-simplex the increase of a lift of `Φ` along it less the change of
`s ∘ Φ`, in multiples of `p`.  On a set on which `Φ` is continuous it is a cocycle, and on a
loop it is the winding number.

For the argument of `z - z₀` in the plane, cut along the ray to the left of `z₀`, only the
segments crossing the cut have a nonzero value; so the coboundary takes the value `1` on a
positive triangle around `z₀`.

## Main results

* `AddCircle.isVanishingOn_coboundary_windingCochain`: the cocycle property.
* `AddCircle.mul_windingCochain_ofPath_loop`: the values on loops.
* `Knot.GordonLitherland.coboundary_argCochain_triangle`: the value on the triangle
  `(0, 0), (1, 0), (1, 1)` around an inner point.
-/

open CategoryTheory Simplicial Opposite SingularSimplex AlgebraicTopology Set

noncomputable section

namespace AddCircle

variable {X : Type} [TopologicalSpace X] {p : ℝ}

/-- The winding cochain of `Φ` relative to the section `s`: the increase of a lift of `Φ` along
a `1`-simplex less the change of `s ∘ Φ`, divided by the period and rounded. -/
def windingCochain (Φ : X → AddCircle p) (s : AddCircle p → ℝ) : singularCochain X ℤ 1 :=
  fun σ => round ((liftIncrease (fun t => Φ ((edgePath σ).extend t)) 0 1 -
    (s (Φ (toMap σ (stdSimplex.vertex 1))) - s (Φ (toMap σ (stdSimplex.vertex 0))))) / p)

/-- The winding cochain on the simplex of a path. -/
theorem windingCochain_ofPath (Φ : X → AddCircle p) (s : AddCircle p → ℝ) {a b : X}
    (γ : Path a b) :
    windingCochain Φ s (ofPath γ) =
      round ((liftIncrease (fun t => Φ (γ.extend t)) 0 1 - (s (Φ b) - s (Φ a))) / p) := by
  have hv : ∀ t : unitInterval, (edgePath (ofPath γ)) t = γ t := fun t => by
    change toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t
    rw [toMap_ofPath]
    exact congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)
  have h0 : toMap (ofPath γ) (stdSimplex.vertex 0) = a := by
    have h := hv 0
    rwa [(edgePath (ofPath γ)).source, γ.source] at h
  have h1 : toMap (ofPath γ) (stdSimplex.vertex 1) = b := by
    have h := hv 1
    rwa [(edgePath (ofPath γ)).target, γ.target] at h
  simp only [windingCochain, h0, h1]
  congr 3
  refine liftIncrease_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Path.extend_apply _ ht, hv]

variable {Φ : X → AddCircle p} {s : AddCircle p → ℝ} {D : Set X}

/-- Along a path in a set of continuity, `p` times the winding cochain is the increase of a lift
less the change of `s ∘ Φ`. -/
theorem mul_windingCochain_ofPath (hp : p ≠ 0) (hs : ∀ c, (s c : AddCircle p) = c)
    (hΦ : ContinuousOn Φ D) {a b : X} (γ : Path a b) (hγ : ∀ t, γ t ∈ D) :
    p * windingCochain Φ s (ofPath γ) =
      liftIncrease (fun t => Φ (γ.extend t)) 0 1 - (s (Φ b) - s (Φ a)) := by
  have hc : ContinuousOn (fun t => Φ (γ.extend t)) (uIcc 0 1) :=
    hΦ.comp γ.continuous_extend.continuousOn fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [Path.extend_apply γ ht]
      exact hγ _
  have h := coe_liftIncrease hc
  rw [Path.extend_one, Path.extend_zero] at h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff p).1
    (show ((liftIncrease (fun t => Φ (γ.extend t)) 0 1 - (s (Φ b) - s (Φ a)) : ℝ) :
      AddCircle p) = 0 by rw [AddCircle.coe_sub, AddCircle.coe_sub, h, hs, hs, sub_self])
  rw [windingCochain_ofPath, ← hk, zsmul_eq_mul, mul_div_cancel_right₀ _ hp, round_intCast,
    mul_comm]

/-- On a loop in a set of continuity, `p` times the winding cochain is the increase of a lift. -/
theorem mul_windingCochain_ofPath_loop (hp : p ≠ 0) (hs : ∀ c, (s c : AddCircle p) = c)
    (hΦ : ContinuousOn Φ D) {a : X} (γ : Path a a) (hγ : ∀ t, γ t ∈ D) :
    p * windingCochain Φ s (ofPath γ) = liftIncrease (fun t => Φ (γ.extend t)) 0 1 := by
  rw [mul_windingCochain_ofPath hp hs hΦ γ hγ, sub_self, sub_zero]

/-- Along a path in a set with a continuous lift `θ`, `p` times the winding cochain is the
change of `θ - s ∘ Φ`. -/
theorem mul_windingCochain_ofPath_eq_of_lift (hp : p ≠ 0) (hs : ∀ c, (s c : AddCircle p) = c)
    {θ : X → ℝ} (hθ : ContinuousOn θ D) (hθΦ : ∀ x ∈ D, (θ x : AddCircle p) = Φ x)
    (hΦ : ContinuousOn Φ D) {a b : X} (γ : Path a b) (hγ : ∀ t, γ t ∈ D) :
    p * windingCochain Φ s (ofPath γ) = θ b - s (Φ b) - (θ a - s (Φ a)) := by
  rw [mul_windingCochain_ofPath hp hs hΦ γ hγ,
    liftIncrease_comp_eq (c := 0) hθ (fun x hx => by rw [hθΦ x hx, add_zero])
      γ.continuous_extend.continuousOn (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [Path.extend_apply γ ht]
        exact hγ _), Path.extend_one, Path.extend_zero]
  ring

/-- The value on a path in a set with a lift which is there the composite `s ∘ Φ` is zero. -/
theorem windingCochain_ofPath_eq_zero (hp : p ≠ 0) (hs : ∀ c, (s c : AddCircle p) = c)
    (hsc : ContinuousOn (fun x => s (Φ x)) D) (hΦ : ContinuousOn Φ D) {a b : X} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ D) : windingCochain Φ s (ofPath γ) = 0 := by
  have h := mul_windingCochain_ofPath_eq_of_lift hp hs hsc (fun x _ => hs _) hΦ γ hγ
  rw [sub_self, sub_self, sub_zero, mul_eq_zero] at h
  exact_mod_cast h.resolve_left hp

/-- **The winding cochain is a cocycle on a set of continuity.** -/
theorem isVanishingOn_coboundary_windingCochain (hp : p ≠ 0)
    (hs : ∀ c, (s c : AddCircle p) = c) (hΦ : ContinuousOn Φ D) :
    IsVanishingOn (singularCoboundary ℤ X ℤ 1 (windingCochain Φ s)) D := by
  intro σ hσ
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
  let f : C(stdSimplex ℝ (Fin 3), AddCircle p) :=
    ⟨fun t => Φ (toMap σ t), hΦ.comp_continuous (toMap σ).continuous hσ⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f (stdSimplex.vertex 0))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts f (stdSimplex.vertex 0) e he
  have hθ' : ∀ t, (θ t : AddCircle p) = Φ (toMap σ t) := congrFun hθ
  -- the value on an edge
  have key : ∀ i j : Fin 3, p * windingCochain Φ s
      (ofPath ((SingularCochain.stdEdge i j).map (toMap σ).continuous)) =
        θ (stdSimplex.vertex j) - s (Φ (toMap σ (stdSimplex.vertex j))) -
          (θ (stdSimplex.vertex i) - s (Φ (toMap σ (stdSimplex.vertex i)))) := by
    intro i j
    rw [mul_windingCochain_ofPath hp hs hΦ _ fun t => hσ _,
      liftIncrease_eq (c := 0) (θ := fun t => θ ((SingularCochain.stdEdge i j).extend t))
        (θ.continuous.comp (Path.continuous_extend _)).continuousOn fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht
          rw [add_zero, Path.extend_apply _ ht, Path.extend_apply _ ht, hθ']
          rfl]
    simp only [Path.extend_one, Path.extend_zero]
    ring
  rw [singularCoboundary_apply, Fin.sum_univ_three,
    SingularCochain.δ_eq_ofPath_map_stdEdge σ 0 1 2 (by funext i; fin_cases i <;> rfl),
    SingularCochain.δ_eq_ofPath_map_stdEdge σ 1 0 2 (by funext i; fin_cases i <;> rfl),
    SingularCochain.δ_eq_ofPath_map_stdEdge σ 2 0 1 (by funext i; fin_cases i <;> rfl)]
  refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ hp ?_)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
    neg_one_smul, Int.cast_add, Int.cast_neg, Int.cast_zero, mul_add, mul_neg, mul_zero, key]
  ring

end AddCircle

namespace Knot.GordonLitherland

/-- The angle of a complex number, modulo `2π`. -/
def angleOf (z : ℂ) : AddCircle (2 * Real.pi) := (Complex.arg z : AddCircle (2 * Real.pi))

/-- The angle is continuous away from `0`. -/
theorem continuousAt_angleOf {z : ℂ} (hz : z ≠ 0) : ContinuousAt angleOf z :=
  Complex.continuousAt_arg_coe_angle hz

/-- The representative in `(-π, π]`. -/
def angleSection (c : AddCircle (2 * Real.pi)) : ℝ :=
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) c : ℝ)

/-- The representative is one. -/
theorem coe_angleSection (c : AddCircle (2 * Real.pi)) :
    (angleSection c : AddCircle (2 * Real.pi)) = c := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact AddCircle.coe_equivIoc

/-- The representative of the angle is the argument. -/
theorem angleSection_angleOf (z : ℂ) : angleSection (angleOf z) = Complex.arg z := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [angleSection, angleOf, AddCircle.equivIoc_coe_of_mem]
  exact ⟨Complex.neg_pi_lt_arg z, by linarith [Complex.arg_le_pi z]⟩

/-- The winding cochain of the plane around `z₀`, cut to the left of `z₀`. -/
def argCochain (z₀ : ℂ) : singularCochain ℂ ℤ 1 :=
  AddCircle.windingCochain (fun z => angleOf (z - z₀)) angleSection

/-- The winding cochain around `z₀` is a cocycle off `z₀`. -/
theorem isVanishingOn_coboundary_argCochain (z₀ : ℂ) :
    IsVanishingOn (singularCoboundary ℤ ℂ ℤ 1 (argCochain z₀)) {z₀}ᶜ :=
  AddCircle.isVanishingOn_coboundary_windingCochain Real.two_pi_pos.ne' coe_angleSection
    fun z (hz : z ≠ z₀) => ((continuousAt_angleOf (sub_ne_zero.2 hz)).comp (f := fun z => z - z₀)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt

/-- The value of the winding cochain around `z₀` on a circle around `z₀`. -/
theorem argCochain_ofPath_circle (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) {a : ℂ} (γ : Path a a)
    (hγ : ∀ t : unitInterval,
      γ t = z₀ + δ * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) :
    argCochain z₀ (ofPath γ) = 1 := by
  have hne : ∀ t, γ t ∈ ({z₀}ᶜ : Set ℂ) := fun t h => by
    rw [Set.mem_singleton_iff, hγ, add_eq_left, mul_eq_zero] at h
    exact h.elim (Complex.ofReal_ne_zero.2 hδ.ne') (Complex.exp_ne_zero _)
  have hc : ContinuousOn (fun z => angleOf (z - z₀)) {z₀}ᶜ :=
    fun z (hz : z ≠ z₀) => ((continuousAt_angleOf (sub_ne_zero.2 hz)).comp (f := fun z => z - z₀)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have h := AddCircle.mul_windingCochain_ofPath_loop Real.two_pi_pos.ne' coe_angleSection hc γ hne
  rw [AddCircle.liftIncrease_eq (c := 0) (θ := fun t => 2 * Real.pi * t)
    (by fun_prop) (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [add_zero, Path.extend_apply γ ht, hγ, add_sub_cancel_left, angleOf,
        Complex.arg_real_mul _ hδ, Complex.arg_exp_mul_I]
      exact (Real.Angle.coe_toIocMod _ _).symm)] at h
  rw [mul_zero, sub_zero, mul_one] at h
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans (mul_one _).symm)


/-- The segment between two complex numbers as a path. -/
def segmentPath (P Q : ℂ) : Path P Q where
  toFun t := (1 - (t : ℝ)) • P + (t : ℝ) • Q
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The simplex of a segment is the simplex of its path. -/
theorem seg_id_eq_ofPath_segmentPath (P Q : ℂ) :
    SingularSimplex.seg (ContinuousMap.id ℂ) P Q = ofPath (segmentPath P Q) :=
  seg_eq_ofPath _ _ _ _ fun _ => rfl

/-- The winding cochain vanishes on a segment off the cut. -/
theorem argCochain_seg_eq_zero (z₀ P Q : ℂ)
    (h : ∀ t : unitInterval, segmentPath P Q t - z₀ ∈ Complex.slitPlane) :
    argCochain z₀ (SingularSimplex.seg (ContinuousMap.id ℂ) P Q) = 0 := by
  rw [seg_id_eq_ofPath_segmentPath]
  refine AddCircle.windingCochain_ofPath_eq_zero Real.two_pi_pos.ne' coe_angleSection
    (D := {z | z - z₀ ∈ Complex.slitPlane}) ?_ ?_ _ h
  · simp only [angleSection_angleOf]
    exact fun z hz => ((Complex.continuousAt_arg hz).comp (f := fun z => z - z₀)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  · exact fun z hz => ((continuousAt_angleOf (Complex.slitPlane_ne_zero hz)).comp
      (f := fun z => z - z₀) (continuousAt_id.sub continuousAt_const)).continuousWithinAt

/-- **The winding cochain on a positive triangle.**  For `0 < Im z₀ < Re z₀ < 1` the coboundary
of the winding cochain around `z₀` takes the value `1` on the triangle `0, 1, 1 + i`. -/
theorem coboundary_argCochain_triangle {z₀ : ℂ} (h0 : 0 < z₀.im) (h1 : z₀.im < z₀.re)
    (h2 : z₀.re < 1) :
    singularCoboundary ℤ ℂ ℤ 1 (argCochain z₀)
      (SingularSimplex.tri (ContinuousMap.id ℂ) 0 1 (1 + Complex.I)) = 1 := by
  have hre : ∀ (P Q : ℂ) (t : unitInterval), (segmentPath P Q t - z₀).re =
      (1 - (t : ℝ)) * P.re + t * Q.re - z₀.re := fun P Q t => by simp [segmentPath]
  have him : ∀ (P Q : ℂ) (t : unitInterval), (segmentPath P Q t - z₀).im =
      (1 - (t : ℝ)) * P.im + t * Q.im - z₀.im := fun P Q t => by simp [segmentPath]
  have e0 : argCochain z₀ (SingularSimplex.seg (ContinuousMap.id ℂ) 1 (1 + Complex.I)) = 0 :=
    argCochain_seg_eq_zero _ _ _ fun t => Complex.mem_slitPlane_iff.2 (Or.inl (by
      rw [hre]; simp; linarith))
  have e2 : argCochain z₀ (SingularSimplex.seg (ContinuousMap.id ℂ) 0 1) = 0 :=
    argCochain_seg_eq_zero _ _ _ fun t => Complex.mem_slitPlane_iff.2 (Or.inr (by
      rw [him]; simp; linarith))
  have e1 : argCochain z₀ (SingularSimplex.seg (ContinuousMap.id ℂ) 0 (1 + Complex.I)) = -1 := by
    rw [seg_id_eq_ofPath_segmentPath]
    set D : Set ℂ := (fun z => -(z - z₀)) ⁻¹' Complex.slitPlane
    have hmem : ∀ t, segmentPath 0 (1 + Complex.I) t ∈
        D := fun t => by
      refine Complex.mem_slitPlane_iff.2 ?_
      rw [Complex.neg_re, Complex.neg_im, hre, him]
      rcases eq_or_ne (t : ℝ) z₀.im with h | h
      · left
        simp
        linarith
      · right
        simp [sub_eq_zero, h.symm]
    have hθ : ContinuousOn (fun z => Complex.arg (-(z - z₀)) + Real.pi)
        D := fun z hz =>
      (((Complex.continuousAt_arg hz).comp (f := fun z => -(z - z₀))
        (continuousAt_id.sub continuousAt_const).neg).add continuousAt_const).continuousWithinAt
    have hne : ∀ z ∈ D, z - z₀ ≠ 0 := fun z hz =>
      neg_ne_zero.1 (Complex.slitPlane_ne_zero hz)
    have h := AddCircle.mul_windingCochain_ofPath_eq_of_lift (Φ := fun z => angleOf (z - z₀))
      Real.two_pi_pos.ne' coe_angleSection hθ
      (fun z hz => by
        change (((Complex.arg (-(z - z₀)) + Real.pi : ℝ)) : Real.Angle) =
          (Complex.arg (z - z₀) : Real.Angle)
        rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle (hne z hz), add_assoc,
          Real.Angle.coe_pi_add_coe_pi, add_zero])
      (fun z hz => ((continuousAt_angleOf (hne z hz)).comp (f := fun z => z - z₀)
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt)
      (segmentPath 0 (1 + Complex.I)) hmem
    simp only [angleSection_angleOf] at h
    have ha : (0 - z₀).im < 0 := by simp; linarith
    have hb : 0 < (1 + Complex.I - z₀).im := by simp; linarith
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg ha, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hb]
      at h
    have h' : 2 * Real.pi * (argCochain z₀ (ofPath (segmentPath 0 (1 + Complex.I))) : ℝ) =
        2 * Real.pi * (-1) := h.trans (by ring)
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h'
  rw [singularCoboundary_apply, Fin.sum_univ_three, SingularSimplex.δ_zero_tri,
    SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri, e0, e1, e2]
  simp

end Knot.GordonLitherland
