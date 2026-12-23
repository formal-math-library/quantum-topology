/-
The cochain of a map to three-space, as the obstruction cocycle of the bundle of its unit spinors.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.Links2.CircleBundle.Angle
import Canon.Published2.CircleBundle.Obstruction

/-!
# The cochain of a map to three-space is an obstruction cocycle

A map `G` of a space to `ℝ × ℂ` pulls back the circle bundle of the three-sphere over the
two-sphere to the open set where `G` is not zero.  The total space consists of the unit spinors of
the values of `G`.  The chosen lifts of paths in `SpinorCocycle.cochain` are a section of it over
the 1-skeleton, and the cochain is the obstruction cocycle of this section, extended by zero to the
triangles on which `G` has a zero.

## Main definitions

* `Published2.Links.CircleBundle.SpinorBundle G`: the bundle of the unit spinors.
* `Published2.Links.CircleBundle.SpinorBundle.edgeSection`: the section over the 1-skeleton.

## Main results

* `Published2.Links.CircleBundle.SpinorBundle.isObstructionCocycle_cochain`: the comparison.
-/

namespace Published2.Links.CircleBundle

open AlgebraicTopology SingularSimplex stdSimplex PoleDegree EulerVect FloerAnalysis.SpinClass
  SpinorCocycle CategoryTheory Simplicial

noncomputable section

/-- The unit vector in the direction of a pair of complex numbers. -/
def unitPair (s : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.sqrt (Complex.normSq s.1 + Complex.normSq s.2) : ℂ)⁻¹ * s.1,
    (Real.sqrt (Complex.normSq s.1 + Complex.normSq s.2) : ℂ)⁻¹ * s.2)

/-- The unit vector has length one. -/
theorem normSq_unitPair {s : ℂ × ℂ} (hs : s ≠ 0) :
    Complex.normSq (unitPair s).1 + Complex.normSq (unitPair s).2 = 1 := by
  have h := normSq_add_pos hs
  simp only [unitPair, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt h.le]
  field_simp

/-- The unit vector depends continuously on the pair. -/
theorem continuousOn_unitPair : ContinuousOn unitPair {s | s ≠ 0} := by
  have h : ContinuousOn (fun s : ℂ × ℂ =>
      (Real.sqrt (Complex.normSq s.1 + Complex.normSq s.2) : ℂ)⁻¹) {s | s ≠ 0} :=
    ContinuousOn.inv₀ (by fun_prop) fun s hs =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (normSq_add_pos hs)).ne'
  exact (h.mul continuousOn_fst).prodMk (h.mul continuousOn_snd)

variable {X : Type*} [TopologicalSpace X]

/-- The unit spinors of the values of `G` at the points where `G` is not zero. -/
def SpinorBundle (G : C(X, ℝ × ℂ)) : Type _ :=
  {q : {x // G x ≠ 0} × ℂ × ℂ //
    IsSpinor (G q.1) q.2 ∧ Complex.normSq q.2.1 + Complex.normSq q.2.2 = 1}

namespace SpinorBundle

/-- The topology of a subspace of the product. -/
instance (G : C(X, ℝ × ℂ)) : TopologicalSpace (SpinorBundle G) :=
  inferInstanceAs (TopologicalSpace {q : {x // G x ≠ 0} × ℂ × ℂ //
    IsSpinor (G q.1) q.2 ∧ Complex.normSq q.2.1 + Complex.normSq q.2.2 = 1})

variable {G : C(X, ℝ × ℂ)}

/-- The projection to the points where `G` is not zero. -/
def proj (q : SpinorBundle G) : {x // G x ≠ 0} := q.1.1

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj (G := G)) :=
  continuous_fst.comp continuous_subtype_val

/-- The circle acts so that `z⁻¹ • q`, the right action of `z`, is multiplication by `z`. -/
instance : MulAction Circle (SpinorBundle G) where
  smul z q := ⟨(q.1.1, ((z⁻¹ : Circle) : ℂ) * q.1.2.1, ((z⁻¹ : Circle) : ℂ) * q.1.2.2),
    q.2.1.mul _, by simpa [Complex.normSq_mul] using q.2.2⟩
  one_smul q := Subtype.ext (by
    show (q.1.1, ((1⁻¹ : Circle) : ℂ) * q.1.2.1, ((1⁻¹ : Circle) : ℂ) * q.1.2.2) = q.1
    simp)
  mul_smul z w q := Subtype.ext (by
    show (q.1.1, (((z * w)⁻¹ : Circle) : ℂ) * q.1.2.1, (((z * w)⁻¹ : Circle) : ℂ) * q.1.2.2) =
      (q.1.1, ((z⁻¹ : Circle) : ℂ) * (((w⁻¹ : Circle) : ℂ) * q.1.2.1),
        ((z⁻¹ : Circle) : ℂ) * (((w⁻¹ : Circle) : ℂ) * q.1.2.2))
    rw [mul_inv, Circle.coe_mul, mul_assoc, mul_assoc])

/-! ### Local trivialisations -/

/-- A choice of a unit spinor at every point, which need not be continuous. -/
structure Choice (G : C(X, ℝ × ℂ)) where
  /-- The pair of complex numbers. -/
  spinor : {x // G x ≠ 0} → ℂ × ℂ
  /-- The pair is a spinor. -/
  isSpinor : ∀ x : {x // G x ≠ 0}, IsSpinor (G x) (spinor x)
  /-- The spinor has length one. -/
  normSq : ∀ x, Complex.normSq (spinor x).1 + Complex.normSq (spinor x).2 = 1

/-- Unit spinors are not zero. -/
theorem Choice.ne_zero (σ : Choice G) (x : {x // G x ≠ 0}) : σ.spinor x ≠ 0 := fun h => by
  simpa [h] using σ.normSq x

/-- The factor from the chosen unit spinor to another one, as a point of the circle. -/
def Choice.factor (σ : Choice G) (q : SpinorBundle G) : Circle :=
  ⟨spinorFactor (σ.spinor (proj q)) q.1.2, mem_sphere_zero_iff_norm.2 (by
    have e := eq_spinorFactor (proj q).2 (σ.isSpinor _) (σ.ne_zero _) q.2.1
    have h1 := q.2.2
    rw [e] at h1
    simp only [Complex.normSq_mul] at h1
    rw [← mul_add, σ.normSq, mul_one, Complex.normSq_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)⟩

/-- The trivialisation over an open set on which the choice is continuous. -/
def Choice.trivialization (σ : Choice G) {U : Set {x // G x ≠ 0}} (hU : IsOpen U)
    (hσ : ContinuousOn σ.spinor U) : Bundle.Trivialization Circle (proj (G := G)) where
  toFun q := (proj q, σ.factor q)
  invFun y := ⟨(y.1, (y.2 : ℂ) * (σ.spinor y.1).1, (y.2 : ℂ) * (σ.spinor y.1).2),
    (σ.isSpinor _).mul _, by simpa [Complex.normSq_mul] using σ.normSq y.1⟩
  source := proj ⁻¹' U
  target := U ×ˢ Set.univ
  map_source' q hq := ⟨hq, Set.mem_univ _⟩
  map_target' y hy := hy.1
  left_inv' q hq := Subtype.ext <| Prod.ext rfl
    (eq_spinorFactor (proj q).2 (σ.isSpinor _) (σ.ne_zero _) q.2.1).symm
  right_inv' y hy := Prod.ext rfl <| Circle.ext <| spinorFactor_mul (σ.ne_zero _) _
  open_source := hU.preimage continuous_proj
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := continuous_proj.continuousOn.prodMk <|
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
    continuousOn_spinorFactor (hσ.comp continuous_proj.continuousOn fun _ h => h)
      (continuous_snd.comp continuous_subtype_val).continuousOn fun _ _ => σ.ne_zero _
  continuousOn_invFun := by
    have h : ContinuousOn (fun y : {x // G x ≠ 0} × Circle => σ.spinor y.1) (U ×ˢ Set.univ) :=
      hσ.comp continuousOn_fst fun _ h => h.1
    have hc : Continuous fun y : {x // G x ≠ 0} × Circle => (y.2 : ℂ) := by fun_prop
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
      continuousOn_fst.prodMk ((hc.continuousOn.mul h.fst).prodMk (hc.continuousOn.mul h.snd))
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun q hq := rfl

/-- The unit spinors are a principal circle bundle. -/
theorem isPrincipalBundle_proj : IsPrincipalBundle Circle (proj (G := G)) := by
  classical
  intro x₀
  let U : Set {x // G x ≠ 0} := {x | snap (G x) (spinorAt (G x₀)) ≠ 0}
  have hc : Continuous fun x : {x // G x ≠ 0} => snap (G x) (spinorAt (G x₀)) :=
    continuousOn_univ.1 (continuousOn_snap (by fun_prop) continuousOn_const fun x _ => x.2)
  let r : {x // G x ≠ 0} → ℂ × ℂ := fun x =>
    if x ∈ U then snap (G x) (spinorAt (G x₀)) else spinorAt (G x)
  have hr : ∀ x : {x // G x ≠ 0}, IsSpinor (G x) (r x) ∧ r x ≠ 0 := fun x => by
    by_cases h : x ∈ U
    · simp only [r, if_pos h]
      exact ⟨isSpinor_snap _ _, h⟩
    · simp only [r, if_neg h]
      exact ⟨isSpinor_spinorAt _, spinorAt_ne_zero _⟩
  let σ : Choice G := ⟨fun x => unitPair (r x), fun x => (hr x).1.mul _,
    fun x => normSq_unitPair (hr x).2⟩
  have hU : IsOpen U := isOpen_ne_fun hc continuous_const
  have hσ : ContinuousOn σ.spinor U := by
    have e : Set.EqOn σ.spinor (fun x => unitPair (snap (G x) (spinorAt (G x₀)))) U :=
      fun x hx => congrArg unitPair (if_pos hx)
    exact (continuousOn_unitPair.comp hc.continuousOn fun x hx => hx).congr e
  refine ⟨σ.trivialization hU hσ, ?_, fun q hq g => ⟨hq, ?_⟩⟩
  · show snap (G x₀) (spinorAt (G x₀)) ≠ 0
    rw [snap_eq_self x₀.2 (isSpinor_spinorAt _)]
    exact spinorAt_ne_zero _
  · refine Prod.ext rfl <| Circle.ext ?_
    show spinorFactor (σ.spinor (proj q)) (((g⁻¹ : Circle) : ℂ) * q.1.2.1,
      ((g⁻¹ : Circle) : ℂ) * q.1.2.2) = spinorFactor (σ.spinor (proj q)) q.1.2 * (g⁻¹ : Circle)
    simp only [spinorFactor]
    ring

/-! ### The section over the 1-skeleton and its obstruction -/

/-- The inclusion of the points where `G` is not zero. -/
def incl (G : C(X, ℝ × ℂ)) : C({x // G x ≠ 0}, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The chosen lifts of the paths, made unit spinors. -/
def edgeSection (γ : C(stdSimplex ℝ (Fin 2), {x // G x ≠ 0})) :
    C(stdSimplex ℝ (Fin 2), SpinorBundle G) :=
  have h := edgeLift_spec (p := (G.comp (incl G)).comp γ) fun t => (γ t).2
  ⟨fun t => ⟨(γ t, unitPair (edgeLift ((G.comp (incl G)).comp γ) t)),
    (h.2.1 t).1.mul _, normSq_unitPair (h.2.1 t).2⟩,
    Continuous.subtype_mk (γ.continuous.prodMk
      (continuousOn_unitPair.comp_continuous h.1 fun t => (h.2.1 t).2)) _⟩

/-- The value of the cochain is the sum of the turns of any lift over the triangle. -/
theorem cast_cochain {σ : C(stdSimplex ℝ (Fin 3), X)} {M : stdSimplex ℝ (Fin 3) → ℂ × ℂ}
    (h0 : ∀ t, G (σ t) ≠ 0) (hM : Continuous M) (hx : ∀ t, IsSpinor (G (σ t)) (M t) ∧ M t ≠ 0) :
    (cochain G (ofMap σ) : ℝ) = triangleTurn (G.comp σ) M := by
  let a : Fin 3 → ℝ := fun j =>
    Complex.arg (spinorFactor (spinorAt (G (σ (vertex j)))) (M (vertex j))) / (2 * Real.pi)
  have hv (i : Fin 3) (j : Fin 2) : stdFace i (vertex j) = vertex (S := ℝ) (i.succAbove j) :=
    map_vertex _ _
  have key (i : Fin 3) : ∃ k : ℤ, edgeTurn ((G.comp σ).comp (stdFace i)) (M ∘ stdFace i) =
      k + (a (i.succAbove 1) - a (i.succAbove 0)) := by
    obtain ⟨he, hex, hev⟩ := edgeLift_spec (p := (G.comp σ).comp (stdFace i)) fun t => h0 _
    obtain ⟨k, hk⟩ := exists_logTurn_sub_arg (continuousOn_univ.1 (continuousOn_spinorFactor
        he.continuousOn (hM.comp (stdFace i).continuous).continuousOn fun t _ => (hex t).2))
      (fun t => spinorFactor_ne_zero (h0 _) (hex t).1 (hex t).2 (hx _).1 (hx _).2)
      (vertex 0) (vertex 1)
    refine ⟨k, ?_⟩
    rw [hk, hev, hev]
    simp only [Function.comp_apply, ContinuousMap.comp_apply, hv]
    exact (sub_add_cancel _ _).symm
  choose k hk using key
  have hsum : triangleTurn (G.comp σ) M = ((∑ i : Fin 3, (-1) ^ (i : ℕ) * k i : ℤ) : ℝ) := by
    have := Published2.CircleBundle.sum_vertex_sub a
    simp only [triangleTurn, hk, zsmul_eq_mul, mul_add, Finset.sum_add_distrib]
    push_cast
    rw [this, add_zero]
  have h0' : ∀ t, G.comp (toMap (ofMap σ)) t ≠ 0 := by rwa [toMap_ofMap]
  obtain ⟨hc, hcx⟩ := (exists_simplexLift _ h0').choose_spec
  have e : triangleTurn (G.comp (toMap (ofMap σ))) (exists_simplexLift _ h0').choose =
      triangleTurn (G.comp σ) M := by
    rw [triangleTurn_eq h0' hM hc (by rwa [toMap_ofMap]) hcx, toMap_ofMap]
  rw [cochain, dif_pos h0', e, hsum, round_intCast]

/-- The turn of a lift of a path from which the chosen lift differs by an angle. -/
theorem edgeTurn_eq {p : C(stdSimplex ℝ (Fin 2), ℝ × ℂ)} (h0 : ∀ t, p t ≠ 0)
    {M : stdSimplex ℝ (Fin 2) → ℂ × ℂ} {θ : C(stdSimplex ℝ (Fin 2), ℝ)}
    (h : ∀ t, unitPair (edgeLift p t) = (((Circle.exp (2 * Real.pi * θ t))⁻¹ : Circle) * (M t).1,
      ((Circle.exp (2 * Real.pi * θ t))⁻¹ : Circle) * (M t).2)) :
    edgeTurn p M = θ (vertex 1) - θ (vertex 0) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  obtain ⟨he, hex, -⟩ := edgeLift_spec h0
  let N : stdSimplex ℝ (Fin 2) → ℝ := fun t =>
    Real.sqrt (Complex.normSq (edgeLift p t).1 + Complex.normSq (edgeLift p t).2)
  have hN (t) : 0 < N t := Real.sqrt_pos.2 (normSq_add_pos (hex t).2)
  have hNc : Continuous N := by
    have h1 := he.fst
    have h2 := he.snd
    fun_prop
  have hM (t) : M t = (Complex.exp ((2 * Real.pi * θ t : ℝ) * Complex.I - (Real.log (N t) : ℝ)) *
      (edgeLift p t).1, Complex.exp ((2 * Real.pi * θ t : ℝ) * Complex.I - (Real.log (N t) : ℝ)) *
      (edgeLift p t).2) := by
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (hN t), ← Circle.coe_exp]
    have e1 := congrArg (fun s => (Circle.exp (2 * Real.pi * θ t) : ℂ) * s.1) (h t)
    have e2 := congrArg (fun s => (Circle.exp (2 * Real.pi * θ t) : ℂ) * s.2) (h t)
    simp only [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul] at e1 e2
    rw [← Prod.mk.eta (p := M t), ← e1, ← e2]
    simp only [unitPair, div_eq_mul_inv, mul_assoc, N]
  rw [edgeTurn, logTurn_eq (l := fun t => (2 * Real.pi * θ t : ℝ) * Complex.I -
    (Real.log (N t) : ℝ))]
  · have := Real.pi_ne_zero
    simp
    field_simp
  · have : Continuous fun t => Real.log (N t) := hNc.log fun t => (hN t).ne'
    fun_prop
  · intro t
    rw [hM t, spinorFactor_mul (hex t).2]

/-- The cochain of `G` is the obstruction cocycle of the chosen lifts of paths on the triangles on
which `G` has no zero, and it is zero on all others. -/
theorem isObstructionCocycle_cochain (G : C(X, ℝ × ℂ)) :
    Published2.CircleBundle.IsObstructionCocycle (proj (G := G)) edgeSection
        (fun σ => cochain G (ofMap ((incl G).comp (toMap σ)))) ∧
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌, (∃ t, G (toMap σ t) = 0) →
        cochain G σ = 0 := by
  refine ⟨⟨isPrincipalBundle_proj, fun γ t => rfl, fun γ γ' i j h => ?_, fun τ L hL θ hθ => ?_⟩,
    fun σ ⟨t, ht⟩ => dif_neg fun h => h t ht⟩
  · have e (γ : C(stdSimplex ℝ (Fin 2), {x // G x ≠ 0})) (i : Fin 2) :
        (edgeSection γ (vertex i)).1 = (γ (vertex i), unitPair (spinorAt (G (γ (vertex i))))) :=
      Prod.ext rfl (congrArg unitPair ((edgeLift_spec (p := (G.comp (incl G)).comp γ)
        fun t => (γ t).2).2.2 i))
    exact Subtype.ext (by rw [e, e, h])
  · have hx (t : stdSimplex ℝ (Fin 3)) : IsSpinor (G (τ t)) (L t).1.2 ∧ (L t).1.2 ≠ 0 :=
      ⟨by rw [← hL]; exact (L t).2.1, fun h => by simpa [h] using (L t).2.2⟩
    rw [toMap_ofMap, cast_cochain (M := fun t => (L t).1.2) (fun t => (τ t).2)
      ((continuous_snd.comp continuous_subtype_val).comp L.continuous) hx, triangleTurn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    push_cast
    congr 1
    exact edgeTurn_eq (fun t => (τ _).2) fun t => congrArg (fun q => q.1.2) (hθ i t)

end SpinorBundle

end

end Published2.Links.CircleBundle
