/-
The linking number of a component of a framed link in Euclidean 3-space with its small push-offs.
-/
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Diagram.VerticalSelfLinking
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.TrefoilProjection
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking

/-!
# The linking number of a framed link with its small push-offs

A component of a framed link in `ℝ³` and its push-off by a small `ε > 0` along the field are the
two components of a link, and their Gauss linking integral is `4π` times an integer that does not
depend on `ε` (`Knot.FramedLink.exists_int_forall_linkingIntegral_pushoff`).  This file passes
between the linking integrals and the linking numbers `Knot.Link.linkingNumber` of these links
with two components, and collects facts on the push-offs: the opposite field, the plane circle
with the fields that turn around it, and the trefoils with the blackboard framing.

## Main results

* `Knot.Link.linkingIntegral_eq_four_pi_mul_linkingNumber`: the Gauss linking integral of two
  different components of a link is `4π` times their linking number.
* `Knot.FramedLink.exists_pos_forall_link_pushoff`: from the linking integrals with the push-offs
  to the linking numbers of the links formed by a component and its push-offs.
* `Knot.FramedLink.isotopic_negFraming`: a framed link is isotopic to the same link with the
  opposite field; `Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_neg`: pushing off
  against the field gives the same linking integral.
* `Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot`: the plane circle with the
  field that turns `k` times around it has linking integral `-4πk` with its push-offs.
-/

open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Knot

/-- The Gauss linking integral of two curves in the plane `z = 0` is zero. -/
theorem linkingIntegral_eq_zero_of_flat {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∀ s, c₁ s 2 = 0) (h₂ : ∀ t, c₂ t 2 = 0) : linkingIntegral c₁ c₂ = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0)
    (fun s => by simpa [coords3_apply] using h₁ s) (fun t => by simpa [coords3_apply] using h₂ t)

/-- Two closed curves on different sides of a horizontal plane have Gauss linking integral zero:
the first curve is shrunk to one of its points on its side of the plane. -/
theorem linkingIntegral_eq_zero_of_apply_two_lt {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) {a : ℝ} (hlt₁ : ∀ s, c₁ s 2 < a)
    (hlt₂ : ∀ t, a < c₂ t 2) : linkingIntegral c₁ c₂ = 0 := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hs : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => (1 - Real.smoothTransition u) • c₁ s + Real.smoothTransition u • c₁ 0)
    (g₂ := fun _ t => c₂ t)
    (((contDiff_const.sub hs).smul (h₁.comp contDiff_snd)).add (hs.smul contDiff_const))
    (h₂.comp contDiff_snd) (fun u s => by simp only [hp₁ s]) (fun _ => hp₂)
    (fun u s t h => by
      have h3 : (1 - Real.smoothTransition u) * c₁ s 2 + Real.smoothTransition u * c₁ 0 2 =
          c₂ t 2 := by
        simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      have hx := hlt₁ s
      have hy := hlt₁ 0
      have ht := hlt₂ t
      have hσ0 := (hσ u).1
      have hσ1 := (hσ u).2
      rcases le_or_gt (Real.smoothTransition u) (1 / 2) with hle | hgt
      · nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - Real.smoothTransition u) (sub_pos.2 hx),
          mul_nonneg hσ0 (sub_nonneg.2 hy.le)]
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition u)
          (sub_nonneg.2 hx.le), mul_pos (by linarith : (0 : ℝ) < Real.smoothTransition u)
          (sub_pos.2 hy)]) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at key
  rw [key]
  exact GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => coords3 (c₂ t))
    (coords3 (c₁ 0))

namespace Link

/-- A component of a link is not a constant curve: the points of parameters `0` and `1`, which
differ by less than a period, are different. -/
theorem apply_zero_ne_apply_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} (L : Link I M n) (i : Fin n) :
    L i 0 ≠ L i 1 := by
  intro h
  obtain ⟨-, k, hk⟩ := L.injective h
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    nlinarith
  · rw [hk0] at hk
    norm_num at hk
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith

/-- The Gauss linking integral of two different components of a link in `ℝ³` is `4π` times their
linking number. -/
theorem linkingIntegral_eq_four_pi_mul_linkingNumber {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n} (hij : i ≠ j) :
    linkingIntegral (L i) (L j) = 4 * Real.pi * L.linkingNumber i j := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [L.linkingNumber_cast hij, mul_div_cancel₀ _ hpi]

end Link

namespace FramedLink

variable {n : ℕ}

/-! ### Links of a component and its push-off -/

/-- **From the linking integrals to the links.**  If the Gauss linking integral of the component
`i` of a framed link in `ℝ³` with its push-off by `ε` along the field is `4π z` for all
`0 < ε ≤ ε₀`, then for every small `ε > 0` the component and its push-off are the two components
of a link, whose linking number is `z`. -/
theorem exists_pos_forall_link_pushoff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    {z : ℤ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun i) (K.pushoff i ε) = 4 * Real.pi * z) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        P 0 = K.toFun i ∧ P 1 = K.pushoff i ε ∧ P.linkingNumber 0 1 = z := by
  obtain ⟨k, ε₂, hε₂, h2⟩ := K.exists_int_forall_linkingIntegral_pushoff
  refine ⟨min ε₀ ε₂, lt_min hε₀ hε₂, fun ε h0 hle => ?_⟩
  obtain ⟨P, hP0, hP1⟩ := (h2 ε h0 (hle.trans (min_le_right _ _)) i).2
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨P, hP0, hP1, P.linkingNumber_eq_of_linkingIntegral_eq h01 ?_⟩
  rw [hP0, hP1]
  exact h ε h0 (hle.trans (min_le_left _ _))

/-- The push-off of a component of a framed link has period `2π`. -/
theorem periodic_pushoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : FramedLink F n)
    (i : Fin n) (ε : ℝ) : Function.Periodic (K.pushoff i ε) (2 * Real.pi) := fun t => by
  show K.toFun i (t + 2 * Real.pi) + ε • K.framing i (t + 2 * Real.pi) =
    K.toFun i t + ε • K.framing i t
  rw [K.toLink.periodic i t, K.periodic_framing i t]

/-- Running the push-off of a component backwards changes the sign of its Gauss linking integral
with the component. -/
theorem linkingIntegral_pushoff_comp_neg (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (ε : ℝ) :
    linkingIntegral (K.toFun i) (fun t => K.toFun i (-t) + ε • K.framing i (-t)) =
      -linkingIntegral (K.toFun i) (K.pushoff i ε) :=
  linkingIntegral_comp_neg_right (c₂ := K.pushoff i ε) (K.toFun i) (K.periodic_pushoff i ε)

/-! ### The opposite field -/

/-- The framed link `K` with the opposite field: the same curves, and the field `-v` in place of
the field `v` of `K`. -/
def negFraming (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  withFraming K.toLink (fun i t => -K.framing i t) (fun i => (K.contDiff_framing i).neg)
    (fun i t => by simp only [K.periodic_framing i t])
    (fun i t c h => K.not_tangent i t (-c) (by rw [neg_smul, ← h, neg_neg]))

/-- The framed link with the opposite field has the same underlying link. -/
@[simp] theorem negFraming_toLink (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    K.negFraming.toLink = K.toLink := rfl

/-- The field of the framed link with the opposite field. -/
theorem negFraming_framing (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    K.negFraming.framing i t = -K.framing i t := rfl

/-- The push-offs along the opposite field are the push-offs against the field. -/
theorem pushoff_negFraming (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (ε : ℝ) :
    K.negFraming.pushoff i ε = K.pushoff i (-ε) := by
  funext t
  simp [pushoff, negFraming_framing]

/-- **The opposite field gives an isotopic framed link.**  A framed link in `ℝ³` with its field
replaced by the opposite field is isotopic to it, as a framed link: the field is turned by half a
turn about the link. -/
theorem isotopic_negFraming (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    K.negFraming.IsotopicB K := by
  have hφ : ∀ i : Fin n, ContDiff ℝ ∞ ((fun _ _ => Real.pi : Fin n → ℝ → ℝ) i) :=
    fun _ => contDiff_const
  have hper : ∀ i : Fin n, ∃ k : ℤ, ∀ t : ℝ,
      (fun _ _ => Real.pi : Fin n → ℝ → ℝ) i (t + 2 * Real.pi) =
        (fun _ _ => Real.pi : Fin n → ℝ → ℝ) i t + k * (2 * Real.pi) :=
    fun _ => ⟨0, fun _ => by simp⟩
  have h1 : K.negFraming.IsotopicB (K.turn (fun _ _ => Real.pi) hφ hper) := by
    refine K.isotopic_turn_of_inner_pos K.negFraming (fun _ _ => rfl) hφ hper fun i t => ?_
    have hturn : turnedField K (fun _ _ => Real.pi) i t =
        -normalPart (deriv (K.toFun i) t) (K.framing i t) := by
      simp [turnedField, normalRot]
    have hpos : 0 < ⟪normalPart (deriv (K.toFun i) t) (K.framing i t),
        normalPart (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ :=
      real_inner_self_pos.2 (K.normalPart_framing_ne_zero i t)
    have hsplit : ⟪K.framing i t, normalPart (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ =
        ⟪normalPart (deriv (K.toFun i) t) (K.framing i t),
          normalPart (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ :=
      (inner_normalPart_of_inner_eq_zero
        (by rw [real_inner_comm]; exact K.inner_normalPart_framing i t) (K.framing i t)).symm
    rw [hturn, negFraming_framing, inner_neg_neg, hsplit]
    exact hpos
  have h2 : (K.turn (fun _ _ => Real.pi) hφ hper).IsotopicB (K.twist 0) :=
    K.isotopic_turn_turn (φ₂ := fun i t => ((0 : Fin n → ℤ) i : ℝ) * t) hφ
      (fun _ => contDiff_const.mul contDiff_id) hper
      (fun i => ⟨(0 : Fin n → ℤ) i, fun t => by ring⟩) 0 (fun _ _ => by simp)
      (fun i t => by simp)
  exact (h1.trans h2).trans K.isotopic_twist_zero.symm

/-- **Pushing off against the field.**  For every small `ε > 0`, the Gauss linking integral of a
component of a framed link in `ℝ³` with its push-off by `ε` against the field is the linking
integral with its push-off by `ε` along the field. -/
theorem exists_pos_forall_linkingIntegral_pushoff_neg
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) (K.pushoff i (-ε)) =
        linkingIntegral (K.toFun i) (K.pushoff i ε) := by
  obtain ⟨ε₀, hε₀, h⟩ := K.isotopic_negFraming.exists_pos_forall_linkingIntegral_pushoff_eq
  refine ⟨ε₀, hε₀, fun ε hε hle i => ?_⟩
  rw [← pushoff_negFraming]
  exact h ε hε hle i

/-! ### The plane circle with a field that turns around it -/

/-- The field of the plane circle with the outward field and `k` more twists: at the point
`(cos t, sin t, 0)` it is `cos (k t) (cos t, sin t, 0) - sin (k t) (0, 0, 1)`. -/
theorem twist_outwardUnknot_framing (k : Fin 1 → ℤ) (i : Fin 1) (t : ℝ) :
    (Diagram.outwardUnknot.twist k).framing i t =
      !₂[Real.cos (k i * t) * Real.cos t, Real.cos (k i * t) * Real.sin t,
        -Real.sin (k i * t)] := by
  have hT : deriv (Diagram.outwardUnknot.toFun i) t = !₂[-Real.sin t, Real.cos t, 0] :=
    Diagram.deriv_unknot i t
  have hv : Diagram.outwardUnknot.framing i t = !₂[Real.cos t, Real.sin t, 0] := rfl
  have hn : ‖(!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
  have hperp : ⟪(!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)),
      (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [inner_eq_three]
    simp
    ring
  rw [twist_framing]
  unfold turnedField
  rw [hT, hv, normalPart_of_inner_eq_zero hperp]
  ext j
  fin_cases j
  · simp [normalRot, normalQuarter, cross, hn]
  · simp [normalRot, normalQuarter, cross, hn]
  · simp [normalRot, normalQuarter, cross, hn]
    linear_combination (-Real.sin (k i * t)) * Real.sin_sq_add_cos_sq t

/-- For every integer `k` there is a framed knot on the plane circle whose field at the point
`(cos t, sin t, 0)` is `cos (k t) (cos t, sin t, 0) + sin (k t) (0, 0, 1)`: the field turns `k`
times around the circle. -/
theorem exists_unknot_twisted (k : ℤ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = unknot ∧ ∀ t : ℝ,
      K.framing 0 t = !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t,
        Real.sin (k * t)] := by
  refine ⟨Diagram.outwardUnknot.twist fun _ => -k, rfl, fun t => ?_⟩
  rw [twist_outwardUnknot_framing]
  simp

/-- **The plane circle with a field that turns `k` times around it.**  Let `K` be a framed knot
on the plane circle whose field at the point `(cos t, sin t, 0)` is
`cos (k t) (cos t, sin t, 0) + sin (k t) (0, 0, 1)`.  For every small `ε > 0` the Gauss linking
integral of the circle with its push-off by `ε` along the field is `-4πk`. -/
theorem exists_pos_forall_linkingIntegral_pushoff_unknot (k : ℤ)
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.toLink = unknot)
    (hv : ∀ t : ℝ, K.framing 0 t =
      !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)]) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * ((-k : ℤ) : ℝ) := by
  have hKeq : K = Diagram.outwardUnknot.twist fun _ => -k := by
    refine ext' (fun i t => ?_) fun i t => ?_
    · show K.toLink.toFun i t = unknot.toFun i t
      rw [hK]
    · rw [Subsingleton.elim i 0, hv t, twist_outwardUnknot_framing]
      simp
  obtain ⟨ε₀, hε₀, h⟩ :=
    Diagram.outwardUnknot.exists_pos_forall_linkingIntegral_pushoff_twist fun _ => -k
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  have h0 : linkingIntegral (Diagram.outwardUnknot.toFun 0) (Diagram.outwardUnknot.pushoff 0 ε) =
      0 :=
    Diagram.outwardUnknot.linkingIntegral_pushoff_eq_zero_of_flat 0
      (fun t => by simp [Diagram.outwardUnknot, unknot, Link.ofContDiff, unknotCurve])
      (fun t => by simp [Diagram.outwardUnknot_framing]) ε
  rw [hKeq]
  have h1 := h ε hε hle 0
  rw [h0, zero_add] at h1
  exact h1

/-! ### The blackboard framing: the writhe, and the trefoils -/

/-- The self-linking integral of the blackboard framing of a knot is the writhe: if a framed knot
`K` in `ℝ³` has the constant vertical field and the knot diagram `D` is the vertical projection of
its knot, then for every small `ε > 0` the Gauss linking integral of the knot and of its push-off
by `ε` along the field is `4π` times the writhe of `D`. -/
theorem exists_pos_linkingIntegral_pushoff_of_isBlackboard
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsBlackboard)
    {D : Diagram.PlaneDiagram 1} (hD : D.IsProjectionOf K.toLink) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * (D.writhe : ℝ) := by
  obtain ⟨u₀, hu₀, h⟩ := hD.exists_pos_linkingIntegral_add_vertical
  refine ⟨u₀, hu₀, fun ε hε hε' => ?_⟩
  have e : (fun t => K.toFun 0 t + ε • K.framing 0 t) =
      fun t => K.toLink 0 t + ε • Diagram.vertical := by
    funext t
    rw [hK 0 t]
    rfl
  rw [e]
  exact h ε hε hε'

/-- Every crossing of the plane diagram of the left trefoil is negative. -/
theorem trefoilPlane_localWrithe_eq_neg_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Diagram.Example.trefoilPlane.crossings) :
    Diagram.Example.trefoilPlane.localWrithe p = -1 := by
  obtain ⟨i, j, s, t, rfl, h2, hne, ho, hu⟩ :=
    Diagram.Example.trefoilPlane.exists_over_of_mem_crossings hp
  have hne' : ¬ ∃ k : ℤ, t - s = k * (2 * Real.pi) := fun ⟨k, hk⟩ =>
    hne ⟨Subsingleton.elim i j, -k, by push_cast; linarith⟩
  obtain ⟨h0, ⟨k, hk⟩, -, -⟩ := Diagram.Example.trefoilPlaneCurve_double_point h2 hne'
  refine Diagram.Example.trefoilPlane.localWrithe_eq_neg_one h2.symm ho hu ?_
  show Diagram.planeDet (deriv Diagram.Example.trefoilPlaneCurve s)
    (deriv Diagram.Example.trefoilPlaneCurve t) < 0
  rw [Diagram.Example.planeDet_deriv_trefoilPlaneCurve, TrefoilProjection.det_over_under h0 ho hk]
  norm_num

/-- The plane diagram of the left trefoil has writhe `-3`: three crossings, all negative. -/
theorem trefoilPlane_writhe_eq_neg_three : Diagram.Example.trefoilPlane.writhe = -3 := by
  rw [Diagram.PlaneDiagram.writhe_eq_sum, Finset.sum_congr rfl fun p hp =>
    trefoilPlane_localWrithe_eq_neg_one ((Set.Finite.mem_toFinset _).1 hp), Finset.sum_const,
    ← Diagram.PlaneDiagram.crossingNumber_eq_card, Diagram.Example.trefoilPlane_crossingNumber]
  rfl

/-- The left trefoil with the constant vertical field has self-linking integral `4π · (-3)`: for
every small `ε > 0` this is the Gauss linking integral of the knot and of its push-off by `ε`. -/
theorem exists_pos_linkingIntegral_pushoff_leftTrefoil_of_isBlackboard
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsBlackboard)
    (hL : K.toLink = leftTrefoil) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * (-3) := by
  have hD : Diagram.Example.trefoilPlane.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.Example.trefoilPlane_isProjectionOf
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_linkingIntegral_pushoff_of_isBlackboard hK hD
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  rw [h ε hε hε', trefoilPlane_writhe_eq_neg_three]
  norm_num

/-- The right trefoil with the constant vertical field has self-linking integral `4π · 3`. -/
theorem exists_pos_linkingIntegral_pushoff_rightTrefoil_of_isBlackboard
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsBlackboard)
    (hL : K.toLink = rightTrefoil) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * 3 := by
  have hD : Diagram.Example.trefoilPlane.mirror.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.Example.trefoilPlane_isProjectionOf.mirror
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_linkingIntegral_pushoff_of_isBlackboard hK hD
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  rw [h ε hε hε', Diagram.PlaneDiagram.writhe_mirror, trefoilPlane_writhe_eq_neg_three]
  norm_num

/-- The left trefoil carries the blackboard framing: no tangent line of the curve is vertical. -/
theorem exists_isBlackboard_leftTrefoil :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.IsBlackboard ∧ K.toLink = leftTrefoil :=
  ⟨blackboard leftTrefoil Diagram.vertical
    Diagram.Example.trefoilPlane_isProjectionOf.vertical_ne_smul_deriv, fun _ _ => rfl, rfl⟩

/-- The right trefoil carries the blackboard framing. -/
theorem exists_isBlackboard_rightTrefoil :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.IsBlackboard ∧ K.toLink = rightTrefoil :=
  ⟨blackboard rightTrefoil Diagram.vertical
    Diagram.Example.trefoilPlane_isProjectionOf.mirror.vertical_ne_smul_deriv, fun _ _ => rfl,
    rfl⟩

end FramedLink

end Knot

end
