/-
The class of a framed tangle after a vertical cylinder near its bottom is turned.
-/
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.Ribbon.SpunCollar

/-!
# Turning a cylinder at the bottom of a framed tangle

Let a framed tangle consist, near its bottom, of vertical strands with the framing `(0, -1, 0)`.
The points of a vertical cylinder there are turned about its axis, by a number of full turns at the
bottom and less and less above.  The image is a framed tangle with the same end points, in which the
strands inside the cylinder are twisted.

## Main definitions

* `FurtherNotions.KirbySteps.turnBox`: the turn, as a map of space.
* `FurtherNotions.KirbySteps.turnFrame`: the rule by which it carries framing vectors.

## Main results

* `FurtherNotions.KirbySteps.isCarriedBy_turnBox`: the image is a framed tangle.
* `FurtherNotions.KirbySteps.eq_comp_of_turnBox`: its class is a power of the twist of the cable,
  followed by the class of the given tangle.
-/

open Set TangleB
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySteps

/-- The rotation of a vector by the angle `θ` about the vertical direction. -/
def rotate (θ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1 * Real.cos θ - v.2.1 * Real.sin θ, v.1 * Real.sin θ + v.2.1 * Real.cos θ, v.2.2)

/-- The angles of two rotations of a vector add up. -/
theorem rotate_rotate (θ θ' : ℝ) (v : ℝ × ℝ × ℝ) : rotate θ (rotate θ' v) = rotate (θ + θ') v := by
  simp only [rotate, Real.cos_add, Real.sin_add, Prod.mk.injEq, and_true]
  constructor <;> ring

/-- The rotation of a vector by a number of full turns is the identity. -/
theorem rotate_int_mul_two_pi (m : ℤ) (v : ℝ × ℝ × ℝ) : rotate (m * (2 * Real.pi)) v = v := by
  have h : Real.sin (m * (2 * Real.pi)) = 0 :=
    Real.sin_eq_zero_iff.2 ⟨2 * m, by push_cast; ring⟩
  simp [rotate, Real.cos_int_mul_two_pi, h]

/-- The rotation of a vector by the angle zero is the identity. -/
theorem rotate_zero (v : ℝ × ℝ × ℝ) : rotate 0 v = v := by
  simp [rotate]

/-- The squared distance of a point from the vertical axis over `(x₀, 0)`. -/
def axisDistBox (x₀ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - x₀) ^ 2 + p.2.1 ^ 2

/-- The angle by which a point is turned: the product of a function of the height and of a function
of the squared distance from the axis. -/
def turnAngle (x₀ : ℝ) (φ β : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  φ p.2.2 * β (axisDistBox x₀ p)

/-- The turn of space about the vertical axis over `(x₀, 0)` by the angles `turnAngle x₀ φ β`. -/
def turnBox (x₀ : ℝ) (φ β : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x₀, 0, 0) + rotate (turnAngle x₀ φ β p) (p - (x₀, 0, 0))

variable {x₀ : ℝ} {φ β : ℝ → ℝ}

/-- The turn keeps the distance from the axis. -/
theorem axisDistBox_turnBox (p : ℝ × ℝ × ℝ) :
    axisDistBox x₀ (turnBox x₀ φ β p) = axisDistBox x₀ p := by
  simp only [axisDistBox, turnBox, rotate, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  linear_combination ((p.1 - x₀) ^ 2 + p.2.1 ^ 2) *
    Real.sin_sq_add_cos_sq (turnAngle x₀ φ β p)

/-- The turn keeps the height. -/
@[simp] theorem turnBox_snd_snd (p : ℝ × ℝ × ℝ) : (turnBox x₀ φ β p).2.2 = p.2.2 := by
  simp [turnBox, rotate]

/-- A point whose angle is a number of full turns does not move. -/
theorem turnBox_eq_of_turnAngle_eq {p : ℝ × ℝ × ℝ} {m : ℤ}
    (h : turnAngle x₀ φ β p = m * (2 * Real.pi)) : turnBox x₀ φ β p = p := by
  rw [turnBox, h, rotate_int_mul_two_pi, add_sub_cancel]

/-- The turn by the opposite angles undoes the turn. -/
theorem turnBox_turnBox_neg (p : ℝ × ℝ × ℝ) :
    turnBox x₀ (fun z => -φ z) β (turnBox x₀ φ β p) = p := by
  have h : turnAngle x₀ (fun z => -φ z) β (turnBox x₀ φ β p) = -turnAngle x₀ φ β p := by
    simp only [turnAngle, turnBox_snd_snd, axisDistBox_turnBox, neg_mul]
  rw [turnBox, h, turnBox, add_sub_cancel_left, rotate_rotate, neg_add_cancel, rotate_zero,
    add_sub_cancel]

/-- The turn is injective. -/
theorem injective_turnBox : Function.Injective (turnBox x₀ φ β) :=
  Function.LeftInverse.injective turnBox_turnBox_neg

/-- The angle of the turn is a smooth function of the point. -/
theorem contDiff_turnAngle (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (turnAngle x₀ φ β) :=
  (hφ.comp (contDiff_snd.comp contDiff_snd)).mul (hβ.comp
    (((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)))

/-- The rotation of a vector is smooth in the angle and the vector. -/
theorem contDiff_rotate : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => rotate q.1 q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact ((h1.mul h0.cos).sub (h2.mul h0.sin)).prodMk
    (((h1.mul h0.sin).add (h2.mul h0.cos)).prodMk h3)

/-- The turn is a smooth map. -/
theorem contDiff_turnBox (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (turnBox x₀ φ β) :=
  contDiff_const.add (contDiff_rotate.comp
    ((contDiff_turnAngle hφ hβ).prodMk (contDiff_id.sub contDiff_const)))

/-- The turn has an injective derivative at every point. -/
theorem injective_fderiv_turnBox (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (turnBox x₀ φ β) p) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have e : (fderiv ℝ (turnBox x₀ (fun z => -φ z) β) (turnBox x₀ φ β p)).comp
      (fderiv ℝ (turnBox x₀ φ β) p) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp p ((contDiff_turnBox hφ.neg hβ).differentiable hn _)
        ((contDiff_turnBox hφ hβ).differentiable hn p),
      show turnBox x₀ (fun z => -φ z) β ∘ turnBox x₀ φ β = id from funext turnBox_turnBox_neg,
      fderiv_id]
  exact Function.LeftInverse.injective fun v => DFunLike.congr_fun e v

/-- Where the angle is locally a number of full turns the turn is locally the identity. -/
theorem turnBox_eventuallyEq {p : ℝ × ℝ × ℝ} {m : ℤ}
    (h : ∀ᶠ q in 𝓝 p, turnAngle x₀ φ β q = m * (2 * Real.pi)) : turnBox x₀ φ β =ᶠ[𝓝 p] id :=
  h.mono fun _ hq => turnBox_eq_of_turnAngle_eq hq

/-- The points of a vertical line inside the cylinder describe a strand of a turned cable. -/
theorem turnBox_vertical {x : ℝ} (hx : β ((x - x₀) ^ 2) = 1) (z : ℝ) :
    turnBox x₀ φ β (x, 0, z) =
      ((Curve.spunPath x₀ x φ z).1, (Curve.spunPath x₀ x φ z).2, z) := by
  have h : turnAngle x₀ φ β (x, 0, z) = φ z := by
    simp [turnAngle, axisDistBox, hx]
  rw [turnBox, h]
  simp [rotate, Curve.spunPath]

/-- The derivative of the turn carries the vertical vector on a strand inside the cylinder to the
velocity of the turned strand. -/
theorem fderiv_turnBox_vertical (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) {x : ℝ}
    (hx : β ((x - x₀) ^ 2) = 1) (z : ℝ) : fderiv ℝ (turnBox x₀ φ β) (x, 0, z) (0, 0, 1) =
      ((deriv (Curve.spunPath x₀ x φ) z).1, (deriv (Curve.spunPath x₀ x φ) z).2, 1) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : HasDerivAt (fun s : ℝ => (x, (0 : ℝ), s)) (0, 0, 1) z :=
    (hasDerivAt_const z x).prodMk ((hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z))
  have h2 := ((contDiff_turnBox (x₀ := x₀) hφ hβ).differentiable hn
    (x, 0, z)).hasFDerivAt.comp_hasDerivAt z h1
  have h3 := Curve.hasDerivAt_spunPath x₀ x (hφ.differentiable hn z)
  have h4 : HasDerivAt (fun s => ((Curve.spunPath x₀ x φ s).1, (Curve.spunPath x₀ x φ s).2, s))
      ((deriv (Curve.spunPath x₀ x φ) z).1, (deriv (Curve.spunPath x₀ x φ) z).2, 1) z := by
    rw [h3.deriv]
    exact h3.fst.prodMk (h3.snd.prodMk (hasDerivAt_id z))
  refine h2.unique ?_
  rw [show (turnBox x₀ φ β ∘ fun s : ℝ => (x, (0 : ℝ), s)) = _ from funext (turnBox_vertical hx)]
  exact h4

/-! ### Images of vertical strands -/

/-- The rule by which the turn carries framing vectors. -/
def turnFrame (x₀ : ℝ) (φ β : ℝ → ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  rotate (turnAngle x₀ φ β q.1) q.2

/-- The turn carries a segment on which the angle is constant to a segment. -/
theorem turnBox_add_smul {p ν : ℝ × ℝ × ℝ} {r : ℝ}
    (h : turnAngle x₀ φ β (p + r • ν) = turnAngle x₀ φ β p) :
    turnBox x₀ φ β (p + r • ν) = turnBox x₀ φ β p + r • turnFrame x₀ φ β (p, ν) := by
  rw [turnBox, h, turnBox, turnFrame]
  ext <;> simp [rotate] <;> ring

/-- The rule by which the turn carries framing vectors is smooth. -/
theorem contDiff_turnFrame (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (turnFrame x₀ φ β) :=
  contDiff_rotate.comp (((contDiff_turnAngle hφ hβ).comp contDiff_fst).prodMk contDiff_snd)

/-- The turn carries a vertical strand of the cable to a strand of the turned cable. -/
theorem image_graphRays_of_eq_one (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) {x : ℝ}
    (hx : β ((x - x₀) ^ 2) = 1) (H : ℝ) (s : Bool) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (turnBox x₀ φ β q.1, fderiv ℝ (turnBox x₀ φ β) q.1 q.2)) ''
        Curve.graphRays H (fun _ => (x, 0)) s = Curve.graphRays H (Curve.spunPath x₀ x φ) s := by
  have key : ∀ z k : ℝ, fderiv ℝ (turnBox x₀ φ β) (x, 0, z) (k • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
      k • ((deriv (Curve.spunPath x₀ x φ) z).1, (deriv (Curve.spunPath x₀ x φ) z).2, (1 : ℝ)) :=
    fun z k => by rw [map_smul, fderiv_turnBox_vertical hφ hβ hx]
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, k, hk, rfl⟩, rfl⟩
    refine ⟨z, hz, k, hk, ?_⟩
    simp only [deriv_const, Prod.fst_zero, Prod.snd_zero, key, turnBox_vertical hx]
  · rintro ⟨z, hz, k, hk, rfl⟩
    refine ⟨_, ⟨z, hz, k, hk, rfl⟩, ?_⟩
    simp only [deriv_const, Prod.fst_zero, Prod.snd_zero, key, turnBox_vertical hx]

/-- The framing vectors of a vertical strand of the cable turn with it. -/
theorem image_graphFrames_of_eq_one {x : ℝ} (hx : β ((x - x₀) ^ 2) = 1) (H : ℝ) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (turnBox x₀ φ β q.1, turnFrame x₀ φ β q)) ''
        Curve.graphFrames H (fun _ => (x, 0)) (fun _ => 0) =
      Curve.graphFrames H (Curve.spunPath x₀ x φ) φ := by
  have key : ∀ z : ℝ, turnFrame x₀ φ β ((x, 0, z), (Real.sin 0, -Real.cos 0, 0)) =
      (Real.sin (φ z), -Real.cos (φ z), 0) := fun z => by
    simp [turnFrame, turnAngle, axisDistBox, hx, rotate]
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    simp only [key, turnBox_vertical hx]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    simp only [key, turnBox_vertical hx]

/-- Where the angle is locally a number of full turns, points, directions and framing vectors stay
as they are. -/
theorem turn_eq_of_eventually {p : ℝ × ℝ × ℝ} {m : ℤ}
    (h : ∀ᶠ q in 𝓝 p, turnAngle x₀ φ β q = m * (2 * Real.pi)) (v : ℝ × ℝ × ℝ) :
    turnBox x₀ φ β p = p ∧ fderiv ℝ (turnBox x₀ φ β) p v = v ∧ turnFrame x₀ φ β (p, v) = v := by
  refine ⟨turnBox_eq_of_turnAngle_eq h.self_of_nhds, ?_, ?_⟩
  · rw [(turnBox_eventuallyEq h).fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  · rw [turnFrame, h.self_of_nhds, rotate_int_mul_two_pi]

/-! ### The image of a framed tangle -/

/-- A strand of a cable that is turned by the angle zero is vertical. -/
theorem spunPath_zero (x₀ x : ℝ) : Curve.spunPath x₀ x (fun _ => 0) = fun _ => (x, 0) := by
  ext z <;> simp [Curve.spunPath]

/-- The framing of a strand of a cable that is turned by the angle zero is the blackboard framing of
a vertical strand. -/
theorem bandFrames_zero (H x₀ x : ℝ) : Curve.bandFrames H x₀ x (fun _ => 0) =
    Curve.graphFrames H (fun _ => (x, 0)) fun _ => 0 := by
  simp [Curve.bandFrames, Curve.graphFrames, Curve.spunPath]

variable {a c : ℕ} {T : FramedTangleB a c} {Lc cable Rc : List (ℝ × Bool)} {R ζ₀ ζ₁ : ℝ}

/-- Off the cylinder the angle vanishes near every point of a vertical strand. -/
theorem eventually_turnAngle_eq_zero (hR : 0 ≤ R) (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0) {x : ℝ}
    (hx : R < |x - x₀|) (z : ℝ) :
    ∀ᶠ q in 𝓝 (x, (0 : ℝ), z), turnAngle x₀ φ β q = (0 : ℤ) * (2 * Real.pi) := by
  have hc : Continuous (axisDistBox x₀) :=
    ((continuous_fst.sub continuous_const).pow 2).add ((continuous_fst.comp continuous_snd).pow 2)
  have h : R ^ 2 < axisDistBox x₀ (x, 0, z) := by
    rw [axisDistBox, ← sq_abs (x - x₀)]
    nlinarith
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with q hq
  simp [turnAngle, hβ0 _ hq.le]

/-- Above the turns the angle vanishes near every point. -/
theorem eventually_turnAngle_eq_zero_of_lt (hφ1 : ∀ z, ζ₀ ≤ z → φ z = 0) {p : ℝ × ℝ × ℝ}
    (hp : ζ₀ < p.2.2) : ∀ᶠ q in 𝓝 p, turnAngle x₀ φ β q = (0 : ℤ) * (2 * Real.pi) := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  simp [turnAngle, hφ1 _ hq.le]

/-- The strands off the cable lie off the cylinder. -/
theorem lt_abs_of_mem (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁) {b : ℝ × Bool}
    (hb : b ∈ Lc ++ Rc) : R < |b.1 - x₀| := by
  obtain hb | hb := List.mem_append.1 hb
  · exact lt_of_lt_of_le (by linarith [(hT.left_mem b hb).2]) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith [(hT.right_mem b hb).1]) (le_abs_self _)

/-- The points of the tangle below the height `ζ₁`, with their directions. -/
theorem cases_of_mem_orientedCarrier (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.toTangleB.orientedCarrier) (hz : q.1.2.2 ≤ ζ₁) :
    ∃ b ∈ Lc ++ cable ++ Rc, ∃ k : ℝ, k ≠ 0 ∧ q = ((b.1, 0, q.1.2.2), (0, 0, k)) := by
  have key : ∀ b : ℝ × Bool, q ∈ Curve.graphRays ζ₁ (fun _ => (b.1, 0)) b.2 →
      ∃ k : ℝ, k ≠ 0 ∧ q = ((b.1, 0, q.1.2.2), (0, 0, k)) := by
    rintro b ⟨z, -, k, hk, rfl⟩
    refine ⟨if b.2 then -k else k, ?_, ?_⟩
    · split_ifs <;> simp [hk.ne']
    · split_ifs <;> simp
  obtain h | h := (hT.mem_iff q hz).1 hq
  · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
    refine ⟨b, ?_, key b h⟩
    simp only [List.mem_append] at hb ⊢
    tauto
  · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
    rw [spunPath_zero] at h
    refine ⟨b, ?_, key b h⟩
    simp only [List.mem_append]
    tauto

/-- The framing vectors below the height `ζ₁`. -/
theorem snd_eq_of_mem_framing (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) (hz : q.1.2.2 ≤ ζ₁) :
    q.2 = (0, -1, 0) := by
  obtain h | h := (hT.frame_iff q hz).1 hq
  · obtain ⟨b, -, z, -, rfl⟩ := mem_iUnion₂.1 h
    simp
  · obtain ⟨b, -, h⟩ := mem_iUnion₂.1 h
    rw [bandFrames_zero] at h
    obtain ⟨z, -, rfl⟩ := h
    simp

/-- The angle at a point of a vertical strand is the function of the height, or zero off the
cable. -/
theorem turnAngle_vertical (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁) (hR : 0 ≤ R)
    (hβ1 : ∀ b ∈ cable, β ((b.1 - x₀) ^ 2) = 1) (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0) {b : ℝ × Bool}
    (hb : b ∈ Lc ++ cable ++ Rc) (z : ℝ) :
    turnAngle x₀ φ β (b.1, 0, z) = φ z ∧ b ∈ cable ∨
      turnAngle x₀ φ β (b.1, 0, z) = 0 ∧ b ∈ Lc ++ Rc := by
  have h : b ∈ cable ∨ b ∈ Lc ++ Rc := by
    simp only [List.mem_append] at hb ⊢
    tauto
  refine h.imp (fun h => ⟨?_, h⟩) fun h => ⟨?_, h⟩
  · simp [turnAngle, axisDistBox, hβ1 b h]
  · simpa using (eventually_turnAngle_eq_zero (φ := φ) hR hβ0 (lt_abs_of_mem hT h) z).self_of_nhds

/-- The turn carries the tangle to a framed tangle with the same end points. -/
theorem isCarriedBy_turnBox (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁) (hR : 0 ≤ R)
    (hR1 : R ≤ 1) (hRx : R < x₀) (hxW : x₀ + R < T.width) (hζ : ζ₀ < ζ₁) (hζ₁ : 0 < ζ₁)
    (hζH : ζ₁ < T.height) (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) {m : ℤ}
    (hφ0 : φ 0 = m * (2 * Real.pi)) (hφ1 : ∀ z, ζ₀ ≤ z → φ z = 0)
    (hβ1 : ∀ b ∈ cable, β ((b.1 - x₀) ^ 2) = 1) (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0) :
    T.IsCarriedBy (turnBox x₀ φ β) (turnFrame x₀ φ β) := by
  have hend : ∀ p ∈ T.toTangleB.carrier, p.2.2 = 0 ∨ p.2.2 = T.height →
      ∃ m : ℤ, turnAngle x₀ φ β p = m * (2 * Real.pi) := by
    intro p hp hz
    rw [← T.toTangleB.image_fst_orientedCarrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain hz | hz := hz
    · obtain ⟨b, hb, k, -, e⟩ := cases_of_mem_orientedCarrier hT hq (hz.le.trans hζ₁.le)
      rw [e, hz]
      obtain ⟨h, -⟩ | ⟨h, -⟩ := turnAngle_vertical (φ := φ) hT hR hβ1 hβ0 hb 0
      · exact ⟨m, h.trans hφ0⟩
      · exact ⟨0, by simpa using h⟩
    · exact ⟨0, (eventually_turnAngle_eq_zero_of_lt hφ1 (by linarith)).self_of_nhds⟩
  have hface : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → ∃ m : ℤ,
      turnAngle x₀ φ β (T.arc i t) = m * (2 * Real.pi) := fun i t ht h => by
    refine hend _ (T.toTangleB.arc_mem_carrier i ht) ?_
    obtain rfl | rfl := h
    · exact (T.arc_zero_mem i).2.2.2
    · exact (T.arc_one_mem i).2.2.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨contDiff_turnBox hφ hβ, injective_turnBox.injOn, fun q hq h => ?_, fun p hp hpo => ?_,
    fun i => ?_, fun i => ?_⟩, contDiff_turnFrame hφ hβ, fun p ν v hν hv r h => ?_,
    fun i => ?_, fun i => ?_⟩
  · refine T.toTangleB.snd_ne_zero_of_mem_orientedCarrier hq
      (injective_fderiv_turnBox (x₀ := x₀) hφ hβ q.1 ?_)
    rw [h, map_zero]
  · rw [← T.toTangleB.image_fst_orientedCarrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain hz | hz := le_or_gt q.1.2.2 ζ₁
    · obtain ⟨b, hb, k, -, e⟩ := cases_of_mem_orientedCarrier hT hq hz
      have e1 : q.1 = (b.1, 0, q.1.2.2) := congrArg Prod.fst e
      obtain ⟨-, h⟩ | ⟨h, -⟩ := turnAngle_vertical (φ := φ) hT hR hβ1 hβ0 hb q.1.2.2
      · rw [e1, turnBox_vertical (hβ1 b h)]
        have hb := hT.cable_mem b h
        have hc : |(b.1 - x₀) * Real.cos (φ q.1.2.2)| < R := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt hb
        have hs : |(b.1 - x₀) * Real.sin (φ q.1.2.2)| < R := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_lt hb
        rw [abs_lt] at hc hs
        simp only [Curve.spunPath]
        exact ⟨by linarith, by linarith, by linarith, by linarith, hpo.2.2.2.2⟩
      · rw [e1] at hpo ⊢
        rwa [turnBox_eq_of_turnAngle_eq (m := 0) (by simpa using h)]
    · rwa [turnBox_eq_of_turnAngle_eq
        (eventually_turnAngle_eq_zero_of_lt hφ1 (hζ.trans hz)).self_of_nhds]
  · obtain ⟨m, hm⟩ := hface i 0 h0 (Or.inl rfl)
    exact turnBox_eq_of_turnAngle_eq hm
  · obtain ⟨m, hm⟩ := hface i 1 h1 (Or.inr rfl)
    exact turnBox_eq_of_turnAngle_eq hm
  · obtain hz | hz := le_or_gt p.2.2 ζ₁
    · obtain ⟨b, hb, k, hk, e⟩ := cases_of_mem_orientedCarrier hT hv hz
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨h1, hc⟩ | ⟨-, hb⟩ := turnAngle_vertical (φ := φ) hT hR hβ1 hβ0 hb p.2.2
      · have e3 := snd_eq_of_mem_framing hT hν hz
        have h3 : fderiv ℝ (turnBox x₀ φ β) p v =
            k • fderiv ℝ (turnBox x₀ φ β) (b.1, 0, p.2.2) (0, 0, 1) := by
          rw [← e1, ← map_smul, e2]
          simp
        rw [h3, fderiv_turnBox_vertical hφ hβ (hβ1 b hc), turnFrame, e3] at h
        simp only [Prod.smul_mk, Prod.ext_iff, rotate, smul_eq_mul] at h
        have hr : r = 0 := by
          have := h.2.2
          simpa [hk] using this
        have := Real.sin_sq_add_cos_sq (turnAngle x₀ φ β p)
        have h4 := h.1
        have h5 := h.2.1
        simp only [hr] at h4 h5
        nlinarith
      · have h2 := turn_eq_of_eventually (eventually_turnAngle_eq_zero (φ := φ) hR hβ0
          (lt_abs_of_mem hT hb) p.2.2)
        rw [← e1] at h2
        rw [(h2 v).2.1, (h2 ν).2.2] at h
        exact T.ne_smul_of_mem_framing hν hv r h
    · have h2 := turn_eq_of_eventually
        (eventually_turnAngle_eq_zero_of_lt (x₀ := x₀) (β := β) hφ1 (hζ.trans hz))
      rw [(h2 v).2.1, (h2 ν).2.2] at h
      exact T.ne_smul_of_mem_framing hν hv r h
  · obtain ⟨m, hm⟩ := hface i 0 h0 (Or.inl rfl)
    rw [turnFrame, hm, rotate_int_mul_two_pi]
  · obtain ⟨m, hm⟩ := hface i 1 h1 (Or.inr rfl)
    rw [turnFrame, hm, rotate_int_mul_two_pi]

/-- The oriented image of the turned tangle below the height `ζ₁`. -/
theorem mem_orientedCarrier_image_iff (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁)
    (hR : 0 ≤ R) (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β)
    (hβ1 : ∀ b ∈ cable, β ((b.1 - x₀) ^ 2) = 1) (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0)
    (h : T.toTangleB.IsCarriedBy (turnBox x₀ φ β)) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q.1.2.2 ≤ ζ₁) : q ∈ h.image.orientedCarrier ↔
      q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphRays ζ₁ (fun _ => (b.1, 0)) b.2) ∪
        ⋃ b ∈ cable, Curve.graphRays ζ₁ (Curve.spunPath x₀ b.1 φ) b.2 := by
  have hout : ∀ b ∈ Lc ++ Rc, ∀ z v, (turnBox x₀ φ β (b.1, 0, z),
      fderiv ℝ (turnBox x₀ φ β) (b.1, 0, z) v) = ((b.1, 0, z), v) := fun b hb z v => by
    have h := turn_eq_of_eventually (eventually_turnAngle_eq_zero (φ := φ) hR hβ0
      (lt_abs_of_mem hT hb) z) v
    rw [h.1, h.2.1]
  rw [h.orientedCarrier_image]
  constructor
  · rintro ⟨q, hq', rfl⟩
    rw [turnBox_snd_snd] at hq
    obtain h' | h' := (hT.mem_iff q hq).1 hq'
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      refine Or.inl (mem_iUnion₂.2 ⟨b, hb, ?_⟩)
      obtain ⟨z, hz, k, hk, rfl⟩ := h'
      exact ⟨z, hz, k, hk, hout b hb z _⟩
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      refine Or.inr (mem_iUnion₂.2 ⟨b, hb, ?_⟩)
      rw [spunPath_zero] at h'
      rw [← image_graphRays_of_eq_one hφ hβ (hβ1 b hb)]
      exact mem_image_of_mem _ h'
  · rintro (h' | h')
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      refine ⟨q, (hT.mem_iff q hq).2 (Or.inl (mem_iUnion₂.2 ⟨b, hb, h'⟩)), ?_⟩
      obtain ⟨z, hz, k, hk, rfl⟩ := h'
      exact hout b hb z _
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      rw [← image_graphRays_of_eq_one hφ hβ (hβ1 b hb)] at h'
      obtain ⟨q, h', rfl⟩ := h'
      rw [turnBox_snd_snd] at hq
      refine ⟨q, (hT.mem_iff q hq).2 (Or.inr (mem_iUnion₂.2 ⟨b, hb, ?_⟩)), rfl⟩
      rwa [spunPath_zero]

/-- The framing of the turned tangle below the height `ζ₁`. -/
theorem mem_framing_image_iff (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁)
    (hR : 0 ≤ R) (hβ1 : ∀ b ∈ cable, β ((b.1 - x₀) ^ 2) = 1) (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0)
    (h : T.IsCarriedBy (turnBox x₀ φ β) (turnFrame x₀ φ β)) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q.1.2.2 ≤ ζ₁) : q ∈ h.image.framing ↔
      q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphFrames ζ₁ (fun _ => (b.1, 0)) fun _ => 0) ∪
        ⋃ b ∈ cable, Curve.graphFrames ζ₁ (Curve.spunPath x₀ b.1 φ) φ := by
  have hout : ∀ b ∈ Lc ++ Rc, ∀ z v, (turnBox x₀ φ β (b.1, 0, z),
      turnFrame x₀ φ β ((b.1, 0, z), v)) = ((b.1, 0, z), v) := fun b hb z v => by
    have h := turn_eq_of_eventually (eventually_turnAngle_eq_zero (φ := φ) hR hβ0
      (lt_abs_of_mem hT hb) z) v
    rw [h.1, h.2.2]
  rw [h.framing_image]
  constructor
  · rintro ⟨q, hq', rfl⟩
    rw [turnBox_snd_snd] at hq
    obtain h' | h' := (hT.frame_iff q hq).1 hq'
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      refine Or.inl (mem_iUnion₂.2 ⟨b, hb, ?_⟩)
      obtain ⟨z, hz, rfl⟩ := h'
      exact ⟨z, hz, hout b hb z _⟩
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      refine Or.inr (mem_iUnion₂.2 ⟨b, hb, ?_⟩)
      rw [bandFrames_zero] at h'
      rw [← image_graphFrames_of_eq_one (hβ1 b hb)]
      exact mem_image_of_mem _ h'
  · rintro (h' | h')
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      refine ⟨q, (hT.frame_iff q hq).2 (Or.inl (mem_iUnion₂.2 ⟨b, hb, h'⟩)), ?_⟩
      obtain ⟨z, hz, rfl⟩ := h'
      exact hout b hb z _
    · obtain ⟨b, hb, h'⟩ := mem_iUnion₂.1 h'
      rw [← image_graphFrames_of_eq_one (hβ1 b hb)] at h'
      obtain ⟨q, h', rfl⟩ := h'
      rw [turnBox_snd_snd] at hq
      refine ⟨q, (hT.frame_iff q hq).2 (Or.inr (mem_iUnion₂.2 ⟨b, hb, ?_⟩)), rfl⟩
      rwa [bandFrames_zero]

/-- Above the turns the oriented image of the tangle is not changed. -/
theorem mem_orientedCarrier_image_iff_of_lt (hφ1 : ∀ z, ζ₀ ≤ z → φ z = 0)
    (h : T.toTangleB.IsCarriedBy (turnBox x₀ φ β)) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : ζ₀ < q.1.2.2) : q ∈ h.image.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier := by
  have key : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ < q.1.2.2 →
      (turnBox x₀ φ β q.1, fderiv ℝ (turnBox x₀ φ β) q.1 q.2) = q := fun q hq => by
    have h := turn_eq_of_eventually
      (eventually_turnAngle_eq_zero_of_lt (x₀ := x₀) (β := β) hφ1 hq) q.2
    rw [h.1, h.2.1]
  rw [h.orientedCarrier_image]
  refine ⟨?_, fun h => ⟨q, h, key q hq⟩⟩
  rintro ⟨q, h, rfl⟩
  rw [turnBox_snd_snd] at hq
  exact mem_of_eq_of_mem (key q hq) h

/-- Above the turns the framing of the tangle is not changed. -/
theorem mem_framing_image_iff_of_lt (hφ1 : ∀ z, ζ₀ ≤ z → φ z = 0)
    (h : T.IsCarriedBy (turnBox x₀ φ β) (turnFrame x₀ φ β)) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : ζ₀ < q.1.2.2) : q ∈ h.image.framing ↔ q ∈ T.framing := by
  have key : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ < q.1.2.2 →
      (turnBox x₀ φ β q.1, turnFrame x₀ φ β q) = q := fun q hq => by
    have h := turn_eq_of_eventually
      (eventually_turnAngle_eq_zero_of_lt (x₀ := x₀) (β := β) hφ1 hq) q.2
    rw [h.1, h.2.2]
  rw [h.framing_image]
  refine ⟨?_, fun h => ⟨q, h, key q hq⟩⟩
  rintro ⟨q, h, rfl⟩
  rw [turnBox_snd_snd] at hq
  exact mem_of_eq_of_mem (key q hq) h

/-- The turned tangle below the height `ζ₁`, with an angle that begins with zero. -/
theorem mem_image_iff_of_sub (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁)
    (hR : 0 ≤ R) (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β)
    (hβ1 : ∀ b ∈ cable, β ((b.1 - x₀) ^ 2) = 1) (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0)
    (h : T.IsCarriedBy (turnBox x₀ φ β) (turnFrame x₀ φ β)) {ψ : ℝ → ℝ} {m : ℤ}
    (hψ : ∀ z, ψ z = φ z - m * (2 * Real.pi)) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q.1.2.2 ≤ ζ₁) :
    (q ∈ h.image.toTangleB.orientedCarrier ↔
      q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphRays ζ₁ (fun _ => (b.1, 0)) b.2) ∪
        ⋃ b ∈ cable, Curve.graphRays ζ₁ (Curve.spunPath x₀ b.1 ψ) b.2) ∧
    (q ∈ h.image.framing ↔
      q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphFrames ζ₁ (fun _ => (b.1, 0)) fun _ => 0) ∪
        ⋃ b ∈ cable, Curve.graphFrames ζ₁ (Curve.spunPath x₀ b.1 ψ) ψ) := by
  have hcos : ∀ z, Real.cos (φ z) = Real.cos (ψ z) := fun z => by
    rw [hψ, Real.cos_sub_int_mul_two_pi]
  have hsin : ∀ z, Real.sin (φ z) = Real.sin (ψ z) := fun z => by
    rw [hψ, Real.sin_sub_int_mul_two_pi]
  have hpath : ∀ x, Curve.spunPath x₀ x φ = Curve.spunPath x₀ x ψ := fun x => by
    ext z <;> simp only [Curve.spunPath, hcos, hsin]
  have hframes : ∀ x, Curve.graphFrames ζ₁ (Curve.spunPath x₀ x φ) φ =
      Curve.graphFrames ζ₁ (Curve.spunPath x₀ x ψ) ψ := fun x => by
    simp only [Curve.graphFrames, hpath, hcos, hsin]
  have h1 := mem_orientedCarrier_image_iff hT hR hφ hβ hβ1 hβ0 h.toTangleB hq
  have h2 := mem_framing_image_iff hT hR hβ1 hβ0 h hq
  simp only [hpath] at h1
  simp only [hframes] at h2
  exact ⟨h1, h2⟩

/-- The turned tangle is vertical near the bottom of its box, with the framing `(0, -1, 0)`. -/
theorem isVerticalAt_image (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁) (hR : 0 ≤ R)
    (hζ₁ : 0 < ζ₁) {ε : ℝ} (hε : 0 < ε) (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) {m : ℤ}
    (hφ0 : ∀ z ≤ ε, φ z = m * (2 * Real.pi)) (hβ1 : ∀ b ∈ cable, β ((b.1 - x₀) ^ 2) = 1)
    (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0) (h : T.IsCarriedBy (turnBox x₀ φ β) (turnFrame x₀ φ β)) :
    h.image.toTangleB.IsVerticalAt 0 ∧ h.image.IsFlatAt 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ z, ψ z = φ z - m * (2 * Real.pi) := ⟨_, fun _ => rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := by
    rw [funext hψ]
    exact hφ.sub contDiff_const
  have hψ0 : ∀ z ≤ ε, ψ z = 0 := fun z hz => by rw [hψ, hφ0 z hz, sub_self]
  constructor
  · refine ⟨min ε ζ₁, lt_min hε hζ₁, fun j hj hz => ?_⟩
    rw [sub_zero, lt_min_iff, abs_lt, abs_lt] at hz
    rcases (mem_image_iff_of_sub hT hR hφ hβ hβ1 hβ0 h hψ hz.2.2.le).1.1
      (h.image.toTangleB.jets_subset_orientedCarrier hj) with h | h
    · obtain ⟨b, -, z, -, κ, -, rfl⟩ := mem_iUnion₂.1 h
      split_ifs <;> simp
    · obtain ⟨b, -, z, -, κ, -, rfl⟩ := mem_iUnion₂.1 h
      have hz1 : z < ε := hz.1.2
      rw [Curve.deriv_spunPath _ _ (hψs.differentiable (by simp) z),
        FramedHom.deriv_eq_zero_of_forall_le hψ0 hz1]
      split_ifs <;> simp [Curve.spunPath, hψ0 z hz1.le]
  · refine ⟨min ε ζ₁, lt_min hε hζ₁, fun q hq hz => ?_⟩
    rw [sub_zero, lt_min_iff, abs_lt, abs_lt] at hz
    rcases (mem_image_iff_of_sub hT hR hφ hβ hβ1 hβ0 h hψ hz.2.2.le).2.1 hq with h | h
    · obtain ⟨b, -, z, -, rfl⟩ := mem_iUnion₂.1 h
      simp
    · obtain ⟨b, -, z, -, rfl⟩ := mem_iUnion₂.1 h
      have hz1 : z < ε := hz.1.2
      simp [hψ0 z hz1.le]

/-- The turned tangle is vertical near the top of its box when the given one is. -/
theorem isVerticalAt_height_image (hζH : ζ₀ < T.height) (hφ1 : ∀ z, ζ₀ ≤ z → φ z = 0)
    (h : T.IsCarriedBy (turnBox x₀ φ β) (turnFrame x₀ φ β))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) :
    h.image.toTangleB.IsVerticalAt T.height ∧ h.image.IsFlatAt T.height :=
  ⟨FramedTangleB.isVerticalAt_of_orientedCarrier_iff (ζ₀ := (ζ₀ + T.height) / 2) (by linarith)
      (fun _ hq => (mem_orientedCarrier_image_iff_of_lt hφ1 h.toTangleB (by linarith)).symm) hvtop,
    FramedTangleB.isFlatAt_of_framing_iff (ζ₀ := (ζ₀ + T.height) / 2) (by linarith)
      (fun _ hq => (mem_framing_image_iff_of_lt hφ1 h (by linarith)).symm) hftop⟩

open FramedHom RibbonCat in
/-- **The class of the turned tangle**: the power `-m` of the twist of the word of the cable,
between vertical strands, followed by the class of the tangle. -/
theorem eq_comp_of_turnBox (hT : T.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ₁) (hR : 0 < R)
    (hR1 : R ≤ 1) (hRx : R < x₀) (hxW : x₀ + R < T.width) {ε : ℝ} (hε : 0 < ε) (hεζ : ε ≤ ζ₀)
    (hζ : ζ₀ < ζ₁) (hζH : ζ₁ < T.height) (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) {m : ℤ}
    (hφ0 : ∀ z ≤ ε, φ z = m * (2 * Real.pi)) (hφ1 : ∀ z, ζ₀ ≤ z → φ z = 0)
    (hβ1 : ∀ b ∈ cable, β ((b.1 - x₀) ^ 2) = 1) (hβ0 : ∀ r, R ^ 2 ≤ r → β r = 0)
    (h : T.IsCarriedBy (turnBox x₀ φ β) (turnFrame x₀ φ β))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) {w : List Bool}
    {f f' : FramedHom (Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd)) w}
    (hf : f.IsClassOf T) (hf' : f'.IsClassOf h.image) :
    f' = stacking.comp (stacking.tensor (strands (Lc.map Prod.snd))
      (stacking.tensor (stacking.real (twistWordAut (cable.map Prod.snd) ^ (-m)).hom)
        (strands (Rc.map Prod.snd)))) f := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ z, ψ z = φ z - m * (2 * Real.pi) := ⟨_, fun _ => rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := by
    rw [funext hψ]
    exact hφ.sub contDiff_const
  have h0 := isVerticalAt_image hT hR.le (by linarith) hε hφ hβ hφ0 hβ1 hβ0 h
  have h1 := isVerticalAt_height_image (by linarith) hφ1 h hvtop hftop
  refine (stacking.isComp_iff _ _ _).1 (isComp_of_lower_slab (T := h.image) (T' := T)
    (ζ₀ := (2 * ζ₀ + ζ₁) / 3) (ζ := (ζ₀ + 2 * ζ₁) / 3) (ζ₁ := ζ₁) rfl rfl (by linarith)
    (by linarith) (by linarith) (by show _ < T.height; linarith)
    (fun q hq => mem_orientedCarrier_image_iff_of_lt hφ1 h.toTangleB (by linarith))
    (fun q hq => mem_framing_image_iff_of_lt hφ1 h (by linarith)) (fun q hq hz => ?_)
    (fun q hq hz => snd_eq_of_mem_framing hT hq hz.le) h0.1 h0.2 h1.1 h1.2 (fun X hX _ _ => ?_)
    hf hf')
  · obtain ⟨b, -, k, -, e⟩ := cases_of_mem_orientedCarrier hT hq hz.le
    rw [e]
    exact ⟨rfl, rfl, rfl⟩
  · refine isClassOf_tensor_twistWordAut_zpow_of_isSlabOf (by linarith) (by linarith) hX
      hT.sorted hT.left_mem hT.cable_mem hT.right_mem hR hR1 hRx hxW hψs
      (by rw [hψ, hφ0 0 hε.le, sub_self]) ?_
      (fun q hq => (mem_image_iff_of_sub hT hR.le hφ hβ hβ1 hβ0 h hψ hq).1)
      fun q hq => (mem_image_iff_of_sub hT hR.le hφ hβ hβ1 hβ0 h hψ hq).2
    rw [hψ, hφ1 _ (by linarith)]
    push_cast
    ring

end FurtherNotions.KirbySteps

end
