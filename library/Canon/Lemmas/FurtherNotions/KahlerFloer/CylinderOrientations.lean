/-
The systems of orientations for two circles in a cylinder.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Cylinder.Data
import Canon.Lemmas.FurtherNotions.KahlerFloer.Cylinder.Twist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Juxtaposition
import Canon.Lemmas.Sutured.OrientationChange

/-!
# Orientations for two circles in a cylinder

Two circles that go once round a cylinder and meet in two points have two systems of orientations up
to signs of the generators.  They differ by the parity of the number of turns of the discs.

## Main results

* `FurtherNotions.KahlerFloer.Cylinder.exists_signs`: the ratio of two systems.
* `FurtherNotions.KahlerFloer.Cylinder.exists_orientationSystems`: the two classes.
-/

open Set EmbeddedKahler HeegaardFloer SeidelSmith
open FloerAnalysis (juxtapose)
open FloerAnalysis.Orientation (HasSignRatio DiffersAtGenerators)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer.Cylinder

theorem isClosed_circle (σ : ℝ) : IsClosed (circle σ) :=
  isClosed_singleton.preimage ((Lens.continuous_power σ).comp coordinate.continuous)

/-- The circles meet. -/
theorem nonempty_inter : (circle (-1) ∩ circle 1).Nonempty :=
  ⟨⟨fun _ => Complex.I, Complex.I_ne_zero⟩, by constructor <;> norm_num [circle, Lens.power]⟩

variable (o p : CoherentOrientation (d := 1) {path} (circle (-1)) (circle 1))

variable {o p} in
/-- A class has a framed operator, and so one ratio. -/
theorem hasSignRatio_unique {x y : ↥(circle (-1) ∩ circle 1)}
    {φ : WhitneyClass (circle (-1)) (circle 1) (x : plane) y} {ε ε' : ℤˣ}
    (h : HasSignRatio o p φ ε) (h' : HasSignRatio o p φ ε') : ε = ε' := by
  obtain ⟨r, -, -, hr, -⟩ := isStraightPair_circles.exists_isOver_still (isClosed_circle _)
    (isClosed_circle _) isTamedPath_path x.2 y.2 φ
  obtain ⟨b, hb⟩ := isStraightPair_circles.exists_framing
    (isAlmostComplexPath_complexStructurePath isKahlerEmbedding_embedding) isTamedPath_path hr
  exact (h path r rfl hr).unique (h' path r rfl hr) rfl hr hb

/-- **Two systems differ by signs of the common points** and by a sign for each turn. -/
theorem exists_signs : ∃ (f : ↥(circle (-1) ∩ circle 1) → ℤˣ) (ε : ℤˣ),
    ∀ (x y : ↥(circle (-1) ∩ circle 1)) (φ : WhitneyClass (circle (-1)) (circle 1) (x : plane) y)
      (n : ℤ), HasTurns coordinate φ n → HasSignRatio o p φ (f x * f y * ε ^ n) := by
  have hI := isAlmostComplexPath_complexStructurePath isKahlerEmbedding_embedding
  choose c hc using fun (x y : ↥(circle (-1) ∩ circle 1)) (n : ℤ) => exists_class x.2 y.2 n
  choose e he using fun (x y : ↥(circle (-1) ∩ circle 1)) (n : ℤ) =>
    isStraightPair_circles.exists_sign_ratio (isClosed_circle _) (isClosed_circle _) hI
      isTamedPath_path o p (c x y n)
  have hmul : ∀ x y z m n, e x z (m + n) = e x y m * e y z n := fun x y z m n => by
    refine hasSignRatio_unique (he x z (m + n)) ?_
    rw [← eq_of_hasTurns ((hc x y m).juxtapose (hc y z n)) (hc x z (m + n))]
    exact isStraightPair_circles.hasSignRatio_juxtapose (isClosed_circle _) (isClosed_circle _) hI
      isTamedPath_path (he x y m) (he y z n)
  obtain ⟨a, ha⟩ := nonempty_inter
  let g : Multiplicative ℤ →* ℤˣ := MonoidHom.mk' (fun n => e ⟨a, ha⟩ ⟨a, ha⟩ n.toAdd)
    fun m n => hmul _ _ _ _ _
  refine ⟨fun x => e ⟨a, ha⟩ x 0, g (Multiplicative.ofAdd 1), fun x y φ n hφ => ?_⟩
  rw [eq_of_hasTurns hφ (hc x y n)]
  have h0 : e x x 0 = 1 := by
    have := hmul x x x 0 0
    rwa [add_zero, left_eq_mul] at this
  have h1 : e x ⟨a, ha⟩ 0 = e ⟨a, ha⟩ x 0 := by
    have := hmul x ⟨a, ha⟩ x 0 0
    rw [add_zero, h0] at this
    rw [eq_inv_of_mul_eq_one_left this.symm, Int.units_inv_eq_self]
  have h2 : e ⟨a, ha⟩ ⟨a, ha⟩ n = g (Multiplicative.ofAdd 1) ^ n :=
    MonoidHom.apply_mint _ g (Multiplicative.ofAdd n)
  have h3 : e x y n = e ⟨a, ha⟩ x 0 * e ⟨a, ha⟩ y 0 * g (Multiplicative.ofAdd 1) ^ n := by
    have := hmul ⟨a, ha⟩ ⟨a, ha⟩ y n 0
    rw [add_zero] at this
    rw [← h2, ← h1, mul_assoc, mul_comm (e _ y 0), ← this, ← hmul, zero_add]
  exact h3 ▸ he x y n

/-- The two classes of systems, for the circles as subsets of the plane. -/
theorem exists_coherentOrientations {Tα Tβ : Set plane} (hα : Tα = circle (-1))
    (hβ : Tβ = circle 1) : ∃ o o' : CoherentOrientation (d := 1) {path} Tα Tβ,
      (¬ ∃ f, DiffersAtGenerators o o' f) ∧
      ∀ p, (∃ f, DiffersAtGenerators o p f) ∨ ∃ f, DiffersAtGenerators o' p f := by
  subst hα hβ
  obtain ⟨o⟩ := nonempty_coherentOrientation
  obtain ⟨o', ho'⟩ := exists_hasSignRatio_turns o coordinate_ne_zero
  refine ⟨o, o', ?_, fun p => ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨a, ha⟩ := nonempty_inter
    obtain ⟨φ, hφ⟩ := exists_class ha ha 1
    have h := hasSignRatio_unique (x := ⟨a, ha⟩) (y := ⟨a, ha⟩) (ho' φ 1 hφ)
      fun J r hJ hr b hb => @hf ⟨a, ha⟩ ⟨a, ha⟩ φ J r b hJ hr hb
    rw [Int.units_mul_self, zpow_one] at h
    exact absurd h (by decide)
  · obtain ⟨f, ε, h⟩ := exists_signs o p
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine .inl ⟨f, fun x y φ J r b hJ hr hb => ?_⟩
      obtain ⟨n, hn⟩ := exists_hasTurns coordinate_ne_zero φ
      have h1 := h x y φ n hn J r hJ hr b hb
      rwa [one_zpow, mul_one] at h1
    · refine .inr ⟨f, fun x y φ J r b hJ hr hb => ?_⟩
      obtain ⟨n, hn⟩ := exists_hasTurns coordinate_ne_zero φ
      rw [h x y φ n hn J r hJ hr b hb, ho' φ n hn J r hJ hr b hb, Units.val_mul, mul_assoc]

/-- **There are two classes of systems of orientations** for the two circles: two systems that do
not differ by signs of the generators, while every system differs from one of them by such signs. -/
theorem exists_orientationSystems :
    ∃ o o' : CoherentOrientation {data.J} data.firstSet data.secondSet,
      (¬ ∃ f, DiffersAtGenerators o o' f) ∧
        ∀ p : CoherentOrientation {data.J} data.firstSet data.secondSet,
          (∃ f, DiffersAtGenerators o p f) ∨ ∃ f, DiffersAtGenerators o' p f :=
  exists_coherentOrientations firstSet_data secondSet_data

end FurtherNotions.KahlerFloer.Cylinder
