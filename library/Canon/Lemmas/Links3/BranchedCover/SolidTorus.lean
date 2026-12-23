/-
The quotient of the solid torus by complex conjugation is a double branched covering.
-/
import Canon.Lemmas.BranchedCover.Involution
import Canon.Manifold3.BranchedCover
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The quotient of the solid torus by complex conjugation

The solid torus `D² × S¹` has the involution `(u, w) ↦ (ū, w̄)`.  A quotient map by this involution
is, over the image of the interior, a double covering branched along the image of the fixed points.

## Main results

* `BranchedCover.isDoubleBranchedCover_of_forall_tube`: a quotient map by an involution is a double
  branched covering if each fixed point has a tube on which the involution is a half turn.
* `BranchedCover.isDoubleBranchedCover_restrictPreimage_of_conj`: the case of the solid torus.
-/

open Metric Set Topology

noncomputable section

namespace BranchedCover

/-- **The quotient by an involution** of a Hausdorff space is a double covering branched along the
image of the fixed points, if each fixed point lies in a tube `Y × ℂ`, `Y` a 1-manifold, on which
the involution is the half turn `(y, z) ↦ (y, -z)`. -/
theorem isDoubleBranchedCover_of_forall_tube {E X Y : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space E] {p : E → X} {τ : E → E}
    (hY : ∀ y : Y, ∃ a : OpenPartialHomeomorph Y ℝ, y ∈ a.source) (hp : IsQuotientMap p)
    (hτ : Continuous τ) (hττ : ∀ x, τ (τ x) = x) (hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x)
    (htube : ∀ x, τ x = x → ∃ Φ : Y × ℂ → E, IsOpenEmbedding Φ ∧
      (∀ q : Y × ℂ, τ (Φ q) = Φ (q.1, -q.2)) ∧ x ∈ range Φ) :
    Manifold3.IsDoubleBranchedCover p (p '' {x | τ x = x}) := by
  refine ⟨fun x hx => isEvenlyCovered_of_involution hp hτ hττ hfib hx, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hΦ, hΦτ, q₀, rfl⟩ := htube x hx
  exact (exists_charts_sq_iff_polarDouble p _ _).1
    (exists_charts_sq_of_involution_at hY hp hτ hττ hfib hΦ hΦτ hx)

/-- The map `y ↦ e^{i arctan y}` of the line onto the right half of the circle is an open
embedding. -/
theorem isOpenEmbedding_circleExp_arctan :
    IsOpenEmbedding fun y : ℝ => Circle.exp (Real.arctan y) := by
  have harctan : IsOpenEmbedding Real.arctan :=
    Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop) (fun y y' h => ?_)
    (isLocalHomeomorph_circleExp.isOpenMap.comp harctan.isOpenMap)
  have harg (y : ℝ) : Complex.arg (Circle.exp (Real.arctan y)) = Real.arctan y :=
    Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan y, Real.pi_pos])
      (by linarith [Real.arctan_lt_pi_div_two y, Real.pi_pos])
  exact Real.arctan_injective (by rw [← harg y, ← harg y', h])

/-- The point of the open unit disc that corresponds to a complex number, as a point of the closed
disc. -/
def discPoint : ℂ → closedBall (0 : ℂ) 1 :=
  inclusion ball_subset_closedBall ∘ Homeomorph.unitBall

theorem discPoint_coe (z : ℂ) :
    (discPoint z : ℂ) = (√(1 + ‖z‖ ^ 2))⁻¹ • z := rfl

theorem norm_discPoint_lt (z : ℂ) : ‖(discPoint z : ℂ)‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall z).2

theorem isOpenEmbedding_discPoint : IsOpenEmbedding discPoint := by
  refine IsOpenEmbedding.comp ⟨IsEmbedding.inclusion ball_subset_closedBall, ?_⟩
    Homeomorph.unitBall.isOpenEmbedding
  rw [range_inclusion]
  exact isOpen_ball.preimage continuous_subtype_val

/-- A tube of the solid torus: the point `(t, x + iy)` of `ℝ × ℂ` goes to the point of the open disc
that corresponds to `t + ix` and to the point `ε e^{i arctan y}` of the circle. -/
def torusTube (ε : Circle) (q : ℝ × ℂ) : closedBall (0 : ℂ) 1 × Circle :=
  (discPoint (Complex.equivRealProdCLM.symm (q.1, q.2.re)), ε * Circle.exp (Real.arctan q.2.im))

theorem isOpenEmbedding_torusTube (ε : Circle) : IsOpenEmbedding (torusTube ε) := by
  let e : ℝ × ℂ ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (Complex.equivRealProdCLM.symm (q.1, q.2.re), q.2.im)
      invFun := fun q => (q.1.re, Complex.equivRealProdCLM.symm (q.1.im, q.2))
      left_inv := fun q => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h := (isOpenEmbedding_discPoint.prodMap ((Homeomorph.mulLeft ε).isOpenEmbedding.comp
    isOpenEmbedding_circleExp_arctan)).comp e.isOpenEmbedding
  have h' : torusTube ε = Prod.map discPoint (Homeomorph.mulLeft ε ∘
      fun y : ℝ => Circle.exp (Real.arctan y)) ∘ e := funext fun q => rfl
  rwa [h']

theorem conj_discPoint (t x : ℝ) :
    starRingEnd ℂ (discPoint (Complex.equivRealProdCLM.symm (t, x))) =
    discPoint (Complex.equivRealProdCLM.symm (t, -x)) := by
  have h (x : ℝ) : ‖Complex.equivRealProdCLM.symm (t, x)‖ ^ 2 = t * t + x * x := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  rw [discPoint_coe, discPoint_coe, h, h, neg_mul_neg]
  refine Complex.ext ?_ ?_ <;> simp

variable {τ : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle}

/-- On the tubes around the two fixed arcs, complex conjugation is a half turn. -/
theorem conj_torusTube (hτ : ∀ x, ((τ x).1 : ℂ) = starRingEnd ℂ x.1 ∧ (τ x).2 = x.2⁻¹) {ε : Circle}
    (hε : ε⁻¹ = ε) (q : ℝ × ℂ) : τ (torusTube ε q) = torusTube ε (q.1, -q.2) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [(hτ _).1]
    exact conj_discPoint _ _
  · rw [(hτ _).2]
    simp [torusTube, mul_comm, hε]

/-- Every fixed point of complex conjugation in the open solid torus lies on the axis of a tube. -/
theorem mem_range_torusTube (hτ : ∀ x, ((τ x).1 : ℂ) = starRingEnd ℂ x.1 ∧ (τ x).2 = x.2⁻¹)
    {x : closedBall (0 : ℂ) 1 × Circle} (hx : ‖(x.1 : ℂ)‖ < 1) (h : τ x = x) :
    x.2⁻¹ = x.2 ∧ x ∈ range (torusTube x.2) := by
  have h2 : x.2⁻¹ = x.2 := by rw [← (hτ x).2, h]
  refine ⟨h2, ?_⟩
  have him : (x.1 : ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← (hτ x).1, h]
  set z := Homeomorph.unitBall.symm ⟨(x.1 : ℂ), mem_ball_zero_iff.2 hx⟩ with hz
  have hzim : z.im = 0 := by
    have : z = (√(1 - ‖(x.1 : ℂ)‖ ^ 2))⁻¹ • (x.1 : ℂ) := rfl
    rw [this, Complex.smul_im, him, smul_zero]
  refine ⟨(z.re, 0), Prod.ext (Subtype.ext ?_) (by simp [torusTube])⟩
  have hz' : Complex.equivRealProdCLM.symm (z.re, (0 : ℂ).re) = z :=
    Complex.ext rfl hzim.symm
  have : (discPoint z : ℂ) = x.1 := by
    change ((Homeomorph.unitBall z : ball (0 : ℂ) 1) : ℂ) = x.1
    rw [hz, Homeomorph.apply_symm_apply]
  simp only [torusTube, hz', this]

/-- **A quotient map of the solid torus** by complex conjugation `(u, w) ↦ (ū, w̄)` is, over the
image of the interior, a double covering branched along the image of the fixed points. -/
theorem isDoubleBranchedCover_restrictPreimage_of_conj {X : Type*} [TopologicalSpace X]
    {P : closedBall (0 : ℂ) 1 × Circle → X}
    (hτ : ∀ x, ((τ x).1 : ℂ) = starRingEnd ℂ x.1 ∧ (τ x).2 = x.2⁻¹) (hP : IsQuotientMap P)
    (hfib : ∀ x y, P x = P y ↔ y = x ∨ y = τ x) {S : Set X} (hS : IsOpen S)
    (hPS : ∀ x, P x ∈ S ↔ ‖(x.1 : ℂ)‖ < 1) :
    Manifold3.IsDoubleBranchedCover (S.restrictPreimage P) {y | ∃ x, τ x = x ∧ P x = y} := by
  have hcont : Continuous τ := by
    have h : τ = fun x => (⟨starRingEnd ℂ x.1, by simpa using mem_closedBall_zero_iff.1 x.1.2⟩,
        x.2⁻¹) := funext fun x => Prod.ext (Subtype.ext (hτ x).1) (hτ x).2
    rw [h]
    fun_prop
  have hinv (x) : τ (τ x) = x := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [(hτ _).1, (hτ _).1, Complex.conj_conj]
    · rw [(hτ _).2, (hτ _).2, inv_inv]
  have hmem (x : P ⁻¹' S) : τ x ∈ P ⁻¹' S := by
    rw [mem_preimage, hPS, (hτ _).1, RCLike.norm_conj, ← hPS]
    exact x.2
  let σ : P ⁻¹' S → P ⁻¹' S := fun x => ⟨τ x, hmem x⟩
  have key := isDoubleBranchedCover_of_forall_tube (Y := ℝ) (p := S.restrictPreimage P) (τ := σ)
    (fun y => ⟨OpenPartialHomeomorph.refl ℝ, trivial⟩) (hP.restrictPreimage_isOpen hS)
    ((hcont.comp continuous_subtype_val).subtype_mk _) (fun x => Subtype.ext (hinv x))
    (fun x y => by
      rw [Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
      exact hfib x y)
    (fun x hx => by
      have hx' : τ x = x := congrArg Subtype.val hx
      obtain ⟨h1, q, hq⟩ := mem_range_torusTube hτ ((hPS x).1 x.2) hx'
      have hV (q : ℝ × ℂ) : torusTube x.1.2 q ∈ P ⁻¹' S := (hPS _).2 (norm_discPoint_lt _)
      refine ⟨fun q => ⟨torusTube x.1.2 q, hV q⟩, ?_, fun q => Subtype.ext (conj_torusTube hτ h1 q),
        q, Subtype.ext hq⟩
      exact IsOpenEmbedding.of_comp _ (hS.preimage hP.continuous).isOpenEmbedding_subtypeVal
        (isOpenEmbedding_torusTube _))
  convert key using 1
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, by rw [mem_preimage, hxy]; exact y.2⟩, Subtype.ext hx, Subtype.ext hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, congrArg Subtype.val hx, rfl⟩

end BranchedCover

end
