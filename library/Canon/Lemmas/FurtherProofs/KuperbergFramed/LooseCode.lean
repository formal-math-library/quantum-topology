/-
Framed Heegaard diagrams whose circles cross transversally, and their scalars.
-/
import Canon.Kuperberg.FramedObject
import Canon.Lemmas.Hennings.TypedIntegrals.Contraction
import Canon.Lemmas.Kuperberg.FramedCliffordReverse
import Canon.Lemmas.Kuperberg.SphereCircle.Angles

/-!
# Loose codes of framed Heegaard diagrams

In a framed Heegaard diagram a lower and an upper circle are perpendicular, in the coordinates of
the frame, where they cross. No move of diagrams keeps this. A *loose* code asks only that they
cross transversally: then `2 (θ_l - θ_u)` is no integer, and the exponent of the antipode is read
from the integer below it. The twists are normalised at the base points, where they lie between
`-1` and `0`, so that the exponent of the tilt is the difference of two twists.

The scalar is an endomorphism `w` of the unit object, which acts on the tensor powers of the type of
the integrals. The loose scalar of a framed diagram is its scalar. So the invariance of Kuperberg's
scalar under moves of diagrams can be shown for loose codes.

## Main definitions

* `IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu`: the diagram `(α, β)` is framed by `F`, with these
  rotations and twists along its circles; nothing is said about its crossings.
* `IsReading α β ϑl ψl ϑu ψu lower upper n t`: the lists and the labels of the crossings of two
  families of circles, read from functions along the circles.
* `IsReadingElement P α β θl ϑl ψl θu ϑu ψu w`: the scalar of these lists and labels.

## Main results

* `exists_isCombed_of_isDiagramValue`: the scalar of a framed diagram is its loose scalar.
-/

open CategoryTheory MonoidalCategory Set Kuperberg AdditionalLemmas.Hennings
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

section Reading

variable {g : ℕ} {S X : Type*}

/-- The lists `lower i` and `upper j` name the common points of the circles `α` and `β` in the order
in which the circles meet them after their base points. The integers `n x` and `t x` are the labels
of the point `x`, read from rotations `ϑ` and twists `ψ` along the circles: `n x` is the integer
below `2 (ϑ_l - ϑ_u)`, which is none itself, and `t x` is `ψ_u - ψ_l`. -/
def IsReading (α β : Fin g → Circle → S) (ϑl ψl ϑu ψu : Fin g → ℝ → ℝ)
    (lower upper : Fin g → List X) (n t : X → ℤ) : Prop :=
  ∃ (i j : X → Fin g) (s u : X → ℝ),
    (∀ x, s x ∈ Ioo 0 (2 * π) ∧ u x ∈ Ioo 0 (2 * π) ∧
      α (i x) (Circle.exp (s x)) = β (j x) (Circle.exp (u x)) ∧
      (n x : ℝ) < 2 * (ϑl (i x) (s x) - ϑu (j x) (u x)) ∧
      2 * (ϑl (i x) (s x) - ϑu (j x) (u x)) < n x + 1 ∧
      (t x : ℝ) = ψu (j x) (u x) - ψl (i x) (s x)) ∧
    (∀ x y, α (i x) (Circle.exp (s x)) = α (i y) (Circle.exp (s y)) → x = y) ∧
    (∀ i₀ j₀ z w, α i₀ z = β j₀ w → ∃ x, α (i x) (Circle.exp (s x)) = α i₀ z) ∧
    (∀ i₀, (lower i₀).Pairwise (fun x y => s x < s y) ∧ ∀ x, x ∈ lower i₀ ↔ i x = i₀) ∧
    (∀ j₀, (upper j₀).Pairwise (fun x y => u x < u y) ∧ ∀ x, x ∈ upper j₀ ↔ j x = j₀)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H]

/-- The endomorphism `w` of the unit object is what Kuperberg's rule gives for the circles `α` and
`β` with the total rotations `θl` and `θu` and for the lists and labels read from `ϑl`, `ψl`, `ϑu`,
`ψu`. -/
def IsReadingElement (P : TypedIntegrals H L) (α β : Fin g → Circle → S) (θl : Fin g → ℝ)
    (ϑl ψl : Fin g → ℝ → ℝ) (θu : Fin g → ℝ) (ϑu ψu : Fin g → ℝ → ℝ) (w : End (𝟙_ C)) : Prop :=
  ∃ (c : ℕ) (lower upper : Fin g → List (Fin c)) (n t : Fin c → ℤ),
    IsReading α β ϑl ψl ϑu ψu lower upper n t ∧ ∃ el mu : Fin g → ℤ,
      (∀ i, (el i : ℝ) - 1 / 2 = θl i) ∧ (∀ j, (mu j : ℝ) - 1 / 2 = -θu j) ∧
      w = contraction P (List.ofFn fun i => (el i, lower i)) (List.ofFn fun j => (mu j, upper j))
        (fun x => n x + 1) t

end Reading

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] {g : ℕ}

/-- The Heegaard diagram `(α, β)` on the splitting `(H₁, H₂)`, with the surface `h = 0`, is framed
by `F`: the functions `ϑ` and `ψ` are the rotation and the twist of `F` along the circles, with the
total rotations `θ`, and the twists start between `-1` and `0`. The crossings and the zeros of the
combing off the circles play no role. -/
structure IsCombed (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (h : M → ℝ) (θl : Fin g → ℝ) (ϑl ψl : Fin g → ℝ → ℝ)
    (θu : Fin g → ℝ) (ϑu ψu : Fin g → ℝ → ℝ) : Prop where
  isFraming : Manifold.IsFraming o F
  isHeegaardDiagram : Manifold3.IsHeegaardDiagram g H₁ H₂ α β
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ h
  eq_lower : H₁ = {p | h p ≤ 0}
  eq_upper : H₂ = {p | 0 ≤ h p}
  regular : ∀ p, h p = 0 → ∃ i, frameGradient F h p i ≠ 0
  lower : ∀ i, ∃ ψ₀ ∈ Ioo (-1 : ℝ) 0, IsLowerCircle o F h (α i) (θl i) (ϑl i) (ψl i) ψ₀
  upper : ∀ j, ∃ ψ₀ ∈ Ioo (-1 : ℝ) 0, IsUpperCircle o F h (β j) (θu j) (ϑu j) (ψu j) ψ₀

omit [T2Space M] [IsManifold I ∞ M] in
/-- Two angles of one vector differ by an integer. -/
theorem exists_int_eq_sub {x y a b : ℝ} (ha : IsAngle x y a) (hb : IsAngle x y b) :
    ∃ z : ℤ, (z : ℝ) = a - b := by
  refine ⟨⌊a - b⌋, ?_⟩
  have h := (hb.add_int ⌊a - b⌋).unique ha (by linarith [Int.floor_le (a - b)])
    (by linarith [Int.lt_floor_add_one (a - b)])
  linarith

omit [T2Space M] [IsManifold I ∞ M] in
/-- Rotation and twist along a circle, with an integer added to the twist. -/
theorem isCircleRotation_add_int
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {c : Circle → M}
    {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ} (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (z : ℤ) :
    IsCircleRotation F h c σ ϑ (fun s => ψ s + z) θ (ψ₀ + z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc
  refine ⟨h1, h2, h3.add continuousOn_const, fun τ hτ => ⟨(h4 τ hτ).1, (h4 τ hτ).2.add_int z⟩, h5,
    h6, h7.add_const _, ?_, fun y hy => h9 (y - z) ?_, h10⟩
  · rw [add_right_comm]
    exact h8.add_const _
  · push_cast
    linarith

/-- Rotations and twists along the circles of a framed diagram, the twists normalised at the base
points. -/
theorem isCombed_of_circles {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {h : M → ℝ} {θl θu ψl₀ ψu₀ : Fin g → ℝ}
    {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} (hF : Manifold.IsFraming o F)
    (hD : Manifold3.IsHeegaardDiagram g H₁ H₂ α β) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (h₁ : H₁ = {p | h p ≤ 0}) (h₂ : H₂ = {p | 0 ≤ h p})
    (hreg : ∀ p, h p = 0 → ∃ i, frameGradient F h p i ≠ 0)
    (hl : ∀ i, IsLowerCircle o F h (α i) (θl i) (ϑl i) (ψl i) (ψl₀ i))
    (hu : ∀ j, IsUpperCircle o F h (β j) (θu j) (ϑu j) (ψu j) (ψu₀ j)) :
    IsCombed o F H₁ H₂ α β h θl ϑl (fun i s => ψl i s + ⌊-ψl₀ i⌋) θu ϑu
      (fun j s => ψu j s + ⌊-ψu₀ j⌋) := by
  have hnorm {a : ℝ} (ha : ∀ z : ℤ, a ≠ z) : a + ⌊-a⌋ ∈ Ioo (-1 : ℝ) 0 := by
    refine ⟨by linarith [Int.lt_floor_add_one (-a)], ?_⟩
    refine (by linarith [Int.floor_le (-a)] : a + ⌊-a⌋ ≤ 0).lt_of_ne fun h0 => ha (-⌊-a⌋) ?_
    push_cast
    linarith
  refine ⟨hF, hD, hh, h₁, h₂, hreg, fun i => ?_, fun j => ?_⟩
  · obtain ⟨hr, hθ, hb⟩ := hl i
    exact ⟨_, hnorm hr.2.2.2.2.2.2.2.2.1, isCircleRotation_add_int hr _, hθ, hb⟩
  · obtain ⟨hr, hθ, hb⟩ := hu j
    exact ⟨_, hnorm hr.2.2.2.2.2.2.2.2.1, isCircleRotation_add_int hr _, hθ, hb⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H]

open scoped Classical in
/-- **A framed diagram and its scalar in loose form.** The combing has no other zeros on the surface
than the base points and a pair in a disc. -/
theorem exists_isCombed_of_isDiagramValue {P : TypedIntegrals H L} {k : Type*} [Field k]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {z : k} (hz : Integrals.IsDiagramValue P k o F H₁ H₂ α β z) :
    ∃ (h : M → ℝ) (θl : Fin g → ℝ) (ϑl ψl : Fin g → ℝ → ℝ) (θu : Fin g → ℝ)
      (ϑu ψu : Fin g → ℝ → ℝ), IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu ∧
        IsReadingElement P α β θl ϑl ψl θu ϑu ψu
          (signScalar L (if IsSignOrdered o H₁ H₂ α β then 1 else -1) * z • (1 : End (𝟙_ C))) ∧
        (∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
          IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t ∧
            IsReading α β ϑl ψl ϑu ψu (fun i => (lower i).2) (fun j => (upper j).2) n t) ∧
        ∃ χ : EuclideanSpace ℝ (Fin 3) → M, IsOppositePair o F h χ ∧
          ∀ p, h p = 0 → IsCombingZero F h p →
            (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ '' unitDisc := by
  obtain ⟨-, -, -, c, lower, upper, n, t, σ, hcode, hσ, hval⟩ := hz
  have hz : (if IsSignOrdered o H₁ H₂ α β then z else σ * z) • (1 : End (𝟙_ C)) =
      signScalar L (if IsSignOrdered o H₁ H₂ α β then 1 else -1) * z • (1 : End (𝟙_ C)) := by
    split_ifs with h
    · rw [signScalar_one, one_mul]
    · rw [signScalar_neg_one, ← smul_id_eq_exchangeUnit P hσ, smul_mul_smul_comm, one_mul]
  obtain ⟨hF, hD, h, hh, h₁, h₂, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hupp⟩, χ, hχ, -, hmem⟩ := id hcode
  obtain ⟨-, el, mu, hel, hmu, hw⟩ := (isCodeValue_iff_contraction P).1 hval
  have hread : IsReading α β ϑl (fun i s => ψl i s + ⌊-ψl₀ i⌋) ϑu (fun j s => ψu j s + ⌊-ψu₀ j⌋)
      (fun i => (lower i).2) (fun j => (upper j).2) n t := by
    refine ⟨i, j, s, u, fun x => ?_, hinj, hall, hlow, hupp⟩
    obtain ⟨⟨p, ⟨hs, hp⟩, hu', hp'⟩, -, -, hn, -, ht⟩ := hx x
    obtain ⟨m, hm⟩ := exists_int_eq_sub (hp' ▸ ((hu (j x)).1.2.2.2.1 _ hu').2)
      (hp ▸ ((hl (i x)).1.2.2.2.1 _ hs).2)
    refine ⟨hs, hu', hp.trans hp'.symm, by linarith, by linarith, ?_⟩
    have hfl : ⌊-ψl (i x) (s x)⌋ = ⌊-ψu (j x) (u x)⌋ + m := by
      rw [← Int.floor_add_intCast]
      congr 1
      linarith
    rw [ht, hfl]
    push_cast
    linarith
  refine ⟨h, fun i => (lower i).1, ϑl, _, fun j => (upper j).1, ϑu, _,
    isCombed_of_circles hF hD hh h₁ h₂ hreg hl hu,
    ⟨c, _, _, n, t, hread, el, mu, hel, hmu, hz.symm.trans hw⟩,
    ⟨c, lower, upper, n, t, hcode, hread⟩, χ, hχ.2.2.2, hmem⟩

end FurtherProofs.KuperbergFramed
