/-
Framed Heegaard codes as readings of combed diagrams.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurnChart

/-!
# Framed Heegaard codes and readings

The numbers of a framed Heegaard diagram are read from the rotations and the twists along its
circles. When the twists are normalised at the base points, the exponent of the tilt is the
difference of the twists. So a framed Heegaard code is a combed diagram with a pair of zeros off the
circles and a reading of its crossings, which are perpendicular in the coordinates of the frame.

## Main definitions

* `HasZeroPair o F h α β`: the zeros of the combing are the base points and a pair off the circles.
* `IsStrictReading o F H₁ H₂ α β ϑl ψl ϑu ψu lower upper n t`: the numbers of the crossings of a
  diagram whose circles cross perpendicularly in the coordinates of the frame.

## Main results

* `isFramedHeegaardCode_iff`: the code of a framed diagram.
* `HasZeroPair.of_screw`: the zeros of the combing when the framing is turned about the normal.
* `IsStrictReading.add_upper`, `IsReading.add_upper`: the numbers after a change of the rotation and
  the twist along the upper circles by integers.
-/

open Set Kuperberg
open scoped Manifold ContDiff Real

namespace FurtherProofs.KuperbergFramed

section Definitions

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M] {g : ℕ} {X : Type*}

/-- The combing has no other zeros on the surface `h = 0` than the base points of the circles and a
pair of zeros in a disc off the circles. -/
def HasZeroPair (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (α β : Fin g → Circle → M) : Prop :=
  ∃ χ : EuclideanSpace ℝ (Fin 3) → M, IsIndexTwoChart o F h χ ∧
    (∀ v ∈ unitDisc, ∀ (i : Fin g) (z : Circle), χ v ≠ α i z ∧ χ v ≠ β i z) ∧
    ∀ p, h p = 0 → IsCombingZero F h p →
      (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ '' unitDisc

/-- The lower and the upper circles cross perpendicularly, in the coordinates of the frame, at the
points with the names `X`, and the lists `lower i` and `upper j` name the crossings in the order of
travel. The integers `n x` and `t x` are read from the rotations `ϑ` and the twists `ψ`. -/
def IsStrictReading (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (ϑl ψl ϑu ψu : Fin g → ℝ → ℝ) (lower upper : Fin g → List X)
    (n t : X → ℤ) : Prop :=
  ∃ (ε : X → ℤˣ) (i j : X → Fin g) (s u : X → ℝ),
    (∀ x, s x ∈ Ioo 0 (2 * π) ∧ u x ∈ Ioo 0 (2 * π) ∧
      α (i x) (Circle.exp (s x)) = β (j x) (Circle.exp (u x)) ∧
      Manifold3.IsHeegaardCrossing o H₁ H₂ (α (i x)) (β (j x)) (Circle.exp (s x))
        (Circle.exp (u x)) (ε x) ∧
      inner ℝ (frameVelocity F (α (i x)) (s x)) (frameVelocity F (β (j x)) (u x)) = 0 ∧
      (n x : ℝ) = 2 * (ϑl (i x) (s x) - ϑu (j x) (u x)) - 1 / 2 ∧
      (∀ z : ℤ, ψl (i x) (s x) ≠ z) ∧ (t x : ℝ) = ψu (j x) (u x) - ψl (i x) (s x)) ∧
    (∀ x y, α (i x) (Circle.exp (s x)) = α (i y) (Circle.exp (s y)) → x = y) ∧
    (∀ i₀ j₀ z w, α i₀ z = β j₀ w → ∃ x, α (i x) (Circle.exp (s x)) = α i₀ z) ∧
    (∀ i₀, (lower i₀).Pairwise (fun x y => s x < s y) ∧ ∀ x, x ∈ lower i₀ ↔ i x = i₀) ∧
    (∀ j₀, (upper j₀).Pairwise (fun x y => u x < u y) ∧ ∀ x, x ∈ upper j₀ ↔ j x = j₀)

variable {o : Manifold.Orientation I M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M}

/-- **The code of a framed diagram.** -/
theorem isFramedHeegaardCode_iff [T2Space M] {lower upper : Fin g → ℝ × List X} {n t : X → ℤ} :
    IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t ↔
      ∃ (h : M → ℝ) (ϑl ψl ϑu ψu : Fin g → ℝ → ℝ),
        IsCombed o F H₁ H₂ α β h (fun i => (lower i).1) ϑl ψl (fun j => (upper j).1) ϑu ψu ∧
          HasZeroPair o F h α β ∧
          IsStrictReading o F H₁ H₂ α β ϑl ψl ϑu ψu (fun i => (lower i).2) (fun j => (upper j).2)
            n t := by
  constructor
  · rintro ⟨hF, hD, h, hh, h₁, h₂, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
      ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hupp⟩, hχ⟩
    have hnorm : ∀ {a : ℝ}, (∀ z : ℤ, a ≠ z) → a + ⌊-a⌋ ∈ Ioo (-1 : ℝ) 0 := fun {a} ha => by
      refine ⟨by linarith [Int.lt_floor_add_one (-a)], ?_⟩
      refine (by linarith [Int.floor_le (-a)] : a + ⌊-a⌋ ≤ 0).lt_of_ne fun h0 => ha (-⌊-a⌋) ?_
      push_cast
      linarith
    refine ⟨h, ϑl, fun i s => ψl i s + ⌊-ψl₀ i⌋, ϑu, fun j s => ψu j s + ⌊-ψu₀ j⌋,
      ⟨hF, hD, hh, h₁, h₂, hreg, fun i => ?_, fun j => ?_⟩, hχ, ε, i, j, s, u, fun x => ?_,
      hinj, hall, hlow, hupp⟩
    · obtain ⟨hr, hθ, hb⟩ := hl i
      exact ⟨_, hnorm hr.2.2.2.2.2.2.2.2.1, isCircleRotation_add_int hr _, hθ, hb⟩
    · obtain ⟨hr, hθ, hb⟩ := hu j
      exact ⟨_, hnorm hr.2.2.2.2.2.2.2.2.1, isCircleRotation_add_int hr _, hθ, hb⟩
    · obtain ⟨⟨p, ⟨hs, hp⟩, hu', hp'⟩, hε, hperp, hn, hψ, ht⟩ := hx x
      obtain ⟨m, hm⟩ := exists_int_eq_sub (hp' ▸ ((hu (j x)).1.2.2.2.1 _ hu').2)
        (hp ▸ ((hl (i x)).1.2.2.2.1 _ hs).2)
      refine ⟨hs, hu', hp.trans hp'.symm, hε, hperp, hn, fun z hz => hψ (z - ⌊-ψl₀ (i x)⌋) ?_, ?_⟩
      · push_cast
        linarith
      have hfl : ⌊-ψl (i x) (s x)⌋ = ⌊-ψu (j x) (u x)⌋ + m := by
        rw [← Int.floor_add_intCast]
        congr 1
        linarith
      rw [ht, hfl]
      push_cast
      linarith
  · rintro ⟨h, ϑl, ψl, ϑu, ψu, hC, hχ, ε, i, j, s, u, hx, hinj, hall, hlow, hupp⟩
    choose ψl₀ hψl hl using hC.lower
    choose ψu₀ hψu hu using hC.upper
    refine ⟨hC.isFraming, hC.isHeegaardDiagram, h, hC.contMDiff, hC.eq_lower, hC.eq_upper,
      hC.regular, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, ⟨ε, i, j, s, u, fun x => ?_, hinj, hall, hlow,
      hupp⟩, hχ⟩
    obtain ⟨hs, hu', hp, hε, hperp, hn, hψ, ht⟩ := hx x
    have h0 : ∀ {a : ℝ}, a ∈ Ioo (-1 : ℝ) 0 → ⌊-a⌋ = 0 := fun {a} ha => by
      rw [Int.floor_eq_zero_iff]
      exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    refine ⟨⟨_, ⟨hs, hp⟩, hu', rfl⟩, hε, hperp, hn, hψ, ?_⟩
    have hfl : ⌊-ψl (i x) (s x)⌋ = ⌊-ψu (j x) (u x)⌋ + t x := by
      rw [← Int.floor_add_intCast]
      congr 1
      linarith
    rw [h0 (hψl _), h0 (hψu _), hfl]
    ring

/-- **The numbers of the crossings** when the framing is changed off the crossings, and integers are
added to the rotation and the twist along the upper circles. -/
theorem IsStrictReading.add_upper {ϑl ψl ϑu ψu ϑu' ψu' : Fin g → ℝ → ℝ}
    {lower upper : Fin g → List X} {n t n' t' : X → ℤ} {c : Fin g → ℤ}
    (hR : IsStrictReading o F H₁ H₂ α β ϑl ψl ϑu ψu lower upper n t)
    (hG : ∀ i z, G (α i z) = F (α i z))
    (hu : ∀ i z j s, α i z = β j (Circle.exp s) → ϑu' j s = ϑu j s + c j ∧ ψu' j s = ψu j s + c j)
    (hn : ∀ j, ∀ x ∈ upper j, n' x = n x - 2 * c j ∧ t' x = t x + c j) :
    IsStrictReading o G H₁ H₂ α β ϑl ψl ϑu' ψu' lower upper n' t' := by
  obtain ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := hR
  refine ⟨ε, i, j, s, u, fun x => ?_, hinj, hall, hlow, hupp⟩
  obtain ⟨hs, hu', hp, hε, hperp, hn0, hψ, ht⟩ := hx x
  obtain ⟨h1, h2⟩ := hu _ _ _ _ hp
  obtain ⟨h3, h4⟩ := hn (j x) x (((hupp (j x)).2 x).2 rfl)
  refine ⟨hs, hu', hp, hε, ?_, ?_, hψ, ?_⟩
  · have h5 : frameVelocity G (α (i x)) (s x) = frameVelocity F (α (i x)) (s x) :=
      frameVelocity_congr Filter.EventuallyEq.rfl (hG _ _)
    have h6 : frameVelocity G (β (j x)) (u x) = frameVelocity F (β (j x)) (u x) :=
      frameVelocity_congr Filter.EventuallyEq.rfl (hp ▸ hG _ _)
    rw [h5, h6, hperp]
  · rw [h3, h1]
    push_cast
    linarith
  · rw [h4, h2]
    push_cast
    linarith

/-- **The labels of the crossings** when integers are added to the rotation and the twist along the
upper circles. -/
theorem IsReading.add_upper {S : Type*} {α β : Fin g → Circle → S}
    {ϑl ψl ϑu ψu ϑu' ψu' : Fin g → ℝ → ℝ} {lower upper : Fin g → List X} {n t n' t' : X → ℤ}
    {c : Fin g → ℤ}
    (hR : IsReading α β ϑl ψl ϑu ψu lower upper n t)
    (hu : ∀ i z j s, α i z = β j (Circle.exp s) → ϑu' j s = ϑu j s + c j ∧ ψu' j s = ψu j s + c j)
    (hn : ∀ j, ∀ x ∈ upper j, n' x = n x - 2 * c j ∧ t' x = t x + c j) :
    IsReading α β ϑl ψl ϑu' ψu' lower upper n' t' := by
  obtain ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := hR
  refine ⟨i, j, s, u, fun x => ?_, hinj, hall, hlow, hupp⟩
  obtain ⟨hs, hu', hp, hn1, hn2, ht⟩ := hx x
  obtain ⟨h1, h2⟩ := hu _ _ _ _ hp
  obtain ⟨h3, h4⟩ := hn (j x) x (((hupp (j x)).2 x).2 rfl)
  refine ⟨hs, hu', hp, ?_, ?_, ?_⟩
  · rw [h3, h1]
    push_cast
    linarith
  · rw [h3, h1]
    push_cast
    linarith
  · rw [h4, h2]
    push_cast
    linarith

end Definitions

/-- **The zeros of the combing** when the framing is turned about the normal of the surface. -/
theorem HasZeroPair.of_screw {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h a : M → ℝ} {g : ℕ}
    {α β : Fin g → Circle → M} (hF : Manifold.IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) (ha : Continuous a)
    (hG : ∀ p, h p = 0 → ∀ w, G p w = F p (rotor (screw (π * a p) (unitNormal F h p)) w))
    (hGF : Manifold.IsFraming o G) (hZ : HasZeroPair o F h α β) : HasZeroPair o G h α β := by
  obtain ⟨χ, hχ, hoff, hzeros⟩ := hZ
  exact ⟨χ, isIndexTwoChart_of_screw hF hh hreg ha hG hGF hχ, hoff, fun p hp hz =>
    hzeros p hp ((isCombingZero_iff_of_screw (hreg p hp) (hG p hp)).1 hz)⟩

end FurtherProofs.KuperbergFramed
