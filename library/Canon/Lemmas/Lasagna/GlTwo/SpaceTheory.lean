/-
Link homology in Euclidean 3-space: the properties from which a lasagna algebra is made.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.Knot.LinkUnion
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Link homology in space

The properties of a link homology of oriented links of `ℝ³` that make it a lasagna algebra:
functoriality in cobordisms, with quantum degree the Euler characteristic, blindness on isotopies to
the point at infinity and to full turns, and monoidality on links separated by a plane `x₀ = c`.

## Main definitions

* `Lasagna.GlTwo.SpaceTheory`: a functorial link homology in space.
* `Lasagna.GlTwo.SplitProduct`: its product on separated links.
-/

open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace Lasagna.GlTwo

/-- Euclidean 3-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- An oriented link of space, with its number of components. -/
abbrev SpaceLink : Type := Σ n : ℕ, Knot.Link 𝓘(ℝ, R3) R3 n

/-- The cobordism is a product over its first link: at every height its level has the points of
that link. -/
def IsProductOver {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) : Prop :=
  ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ L.2.carrier

/-- The cobordism `U` is the union of `S` and `S'`, orientations included. -/
def IsUnionOf {L L' K K' U U' : SpaceLink} (T : Knot.LinkCobordism U.2 U'.2)
    (S : Knot.LinkCobordism L.2 L'.2) (S' : Knot.LinkCobordism K.2 K'.2) : Prop :=
  T.carrier = S.carrier ∪ S'.carrier ∧
    (∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ →
      Knot.IsPositiveChart T.carrier T.coframe V φ) ∧
    ∀ V φ, Knot.IsPositiveChart S'.carrier S'.coframe V φ →
      Knot.IsPositiveChart T.carrier T.coframe V φ

/-- The plane `x₀ = c` has `L` on its negative and `K` on its positive side, for some `c`. -/
def IsSeparated (L K : SpaceLink) : Prop :=
  ∃ c : ℝ, (∀ x ∈ L.2.carrier, x 0 < c) ∧ ∀ x ∈ K.2.carrier, c < x 0

theorem IsSeparated.disjoint {L K : SpaceLink} (h : IsSeparated L K) :
    ∀ i j s t, L.2 i s ≠ K.2 j t := by
  obtain ⟨c, hL, hK⟩ := h
  intro i j s t e
  have h₁ := hL _ (Set.mem_iUnion.2 ⟨i, s, rfl⟩)
  have h₂ := hK _ (Set.mem_iUnion.2 ⟨j, t, rfl⟩)
  rw [e] at h₁
  exact lt_asymm h₁ h₂

/-- The union of two separated links. -/
def SpaceLink.join (L K : SpaceLink) (h : IsSeparated L K) : SpaceLink :=
  ⟨L.1 + K.1, L.2.append K.2 h.disjoint⟩

/-- The rotation of space about the third axis by the angle `θ`. -/
def turn (θ : ℝ) (x : R3) : R3 :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

/-- The cobordism is the track of a turn by the angle `a`: rotations by angles `θ t`, which grow
smoothly from `0` near height `0` to `a` near height `1`. -/
def IsTurnTrack {L M : SpaceLink} (a : ℝ) (θ : ℝ → ℝ) (S : Knot.LinkCobordism L.2 M.2) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∃ ε > 0, (∀ t < ε, θ t = 0) ∧ ∀ t > 1 - ε, θ t = a) ∧
    ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ turn (θ t) '' L.2.carrier

/-- A link homology of oriented links of space over `k`, functorial in cobordisms and, on
isotopies, blind to the point at infinity and to full turns of space. -/
structure SpaceTheory (k : Type) [Field k] where
  /-- The homology of a link in a homological degree, all quantum degrees together. -/
  space : SpaceLink → ℤ → ModuleCat.{0} k
  /-- The part of a quantum degree. -/
  part : ∀ L h, ℤ → Submodule k (space L h)
  /-- The parts give the whole. -/
  part_isInternal' : ∀ L h, DirectSum.IsInternal (part L h)
  /-- The map of a cobordism. -/
  map : ∀ {L M : SpaceLink}, Knot.LinkCobordism L.2 M.2 → ∀ h, space L h →ₗ[k] space M h
  /-- Isotopic cobordisms have one map. -/
  map_isotopic' : ∀ {L M : SpaceLink} (S S' : Knot.LinkCobordism L.2 M.2),
    S.IsotopicB S' → map S = map S'
  /-- A cylinder gives the identity. -/
  map_cylinder' : ∀ (L : SpaceLink) h,
    map (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) h = LinearMap.id
  /-- A stack gives the composite. -/
  map_stack' : ∀ {L M N : SpaceLink} (S : Knot.LinkCobordism L.2 M.2)
    (S' : Knot.LinkCobordism M.2 N.2) h, map (S.stack S') h = map S' h ∘ₗ map S h
  /-- A cobordism raises the quantum degree by its Euler characteristic. -/
  map_part' : ∀ {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) h j,
    (part L h j).map (map S h) ≤
      part M h (j + AlgebraicTopology.eulerCharacteristic S.surface)
  /-- Tracks of isotopies that are isotopic in the 3-sphere have one map. -/
  map_toSphere' : ∀ {n : ℕ} {A B : Knot.Link 𝓘(ℝ, R3) R3 n} (f g : Knot.Link.Isotopy A B)
    {L M : SpaceLink} (S T : Knot.LinkCobordism L.2 M.2),
    S.IsTrackOf f → T.IsTrackOf g → f.toSphere.IsIsotopic g.toSphere → map S = map T
  /-- A full turn about the axis of projection gives the identity. -/
  map_turn' : ∀ {L : SpaceLink} (θ : ℝ → ℝ) (S : Knot.LinkCobordism L.2 L.2),
    IsTurnTrack (2 * Real.pi) θ S → ∀ h, map (L := L) (M := L) S h = LinearMap.id

/-- The theory is blind, up to one sign, to the orientation of closed components: cobordisms with
the same points have maps that agree up to a sign. -/
def SpaceTheory.SignBlind {k : Type} [Field k] (A : SpaceTheory k) : Prop :=
  ∀ {L M : SpaceLink} (S S' : Knot.LinkCobordism L.2 M.2), S.carrier = S'.carrier →
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ h, A.map S h = s • A.map S' h

/-- A product on the homology of separated links. -/
structure SplitProduct {k : Type} [Field k] (A : SpaceTheory k) where
  /-- The product of two classes, in the degree that is the sum of theirs. -/
  mul : ∀ {L K : SpaceLink} (hLK : IsSeparated L K) {a b c : ℤ}, a + b = c →
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space (L.join K hLK) c
  /-- The class of the empty link. -/
  one : ∀ L : SpaceLink, L.1 = 0 → A.space L 0
  /-- It spans the homology of the empty link, which sits in bidegree `(0, 0)`. -/
  one_spans' : ∀ (L : SpaceLink) (hL : L.1 = 0),
    one L hL ∈ A.part L 0 0 ∧ one L hL ≠ 0 ∧ Submodule.span k {one L hL} = ⊤ ∧
      ∀ h ≠ 0, Subsingleton (A.space L h)
  /-- Quantum degrees add. -/
  mul_part' : ∀ {L K : SpaceLink} (hLK : IsSeparated L K) {a b c : ℤ} (hc : a + b = c) (i j : ℤ)
    (x : A.space L a) (y : A.space K b), x ∈ A.part L a i → y ∈ A.part K b j →
      mul hLK hc x y ∈ A.part (L.join K hLK) c (i + j)
  /-- Cobordisms on the two sides of a plane act on the two factors. -/
  mul_natural' : ∀ {L L' K K' : SpaceLink} (h : IsSeparated L K) (h' : IsSeparated L' K') (c₀ : ℝ)
    (S : Knot.LinkCobordism L.2 L'.2) (S' : Knot.LinkCobordism K.2 K'.2)
    (T : Knot.LinkCobordism (L.join K h).2 (L'.join K' h').2),
    (∀ p ∈ S.carrier, p.1 0 < c₀) → (∀ p ∈ S'.carrier, c₀ < p.1 0) → IsUnionOf T S S' →
    ∀ {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b),
      A.map T c (mul h hc x y) = mul h' hc (A.map S a x) (A.map S' b y)
  /-- Künneth: the products of all degrees of sum `c` give the homology in degree `c`. -/
  mul_bijective' : ∀ {L K : SpaceLink} (h : IsSeparated L K) (c : ℤ),
    Function.Bijective
      (DirectSum.toModule k ℤ (A.space (L.join K h) c) fun a =>
        TensorProduct.lift (mul h (add_sub_cancel a c)) :
        (⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a)) →ₗ[k] A.space (L.join K h) c)
  /-- An empty first factor is a unit. -/
  one_mul' : ∀ {L K : SpaceLink} (hL : L.1 = 0) (h : IsSeparated L K) {c : ℤ} (hc : 0 + c = c)
    (C : Knot.LinkCobordism K.2 (L.join K h).2), IsProductOver C →
    ∀ y : A.space K c, mul h hc (one L hL) y = A.map C c y
  /-- The product is associative. -/
  mul_assoc' : ∀ {L K M : SpaceLink} (hLK : IsSeparated L K) (hKM : IsSeparated K M)
    (h₁ : IsSeparated (L.join K hLK) M) (h₂ : IsSeparated L (K.join M hKM))
    (C : Knot.LinkCobordism ((L.join K hLK).join M h₁).2 (L.join (K.join M hKM) h₂).2),
    IsProductOver C → ∀ {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
      (h₃ : ab + c = d) (h₄ : a + bc = d) (x : A.space L a) (y : A.space K b) (z : A.space M c),
      A.map C d (mul h₁ h₃ (mul hLK hab x y) z) = mul h₂ h₄ x (mul hKM hbc y z)
  /-- A half turn exchanges the factors with the Koszul sign. -/
  mul_comm' : ∀ {L K L' K' : SpaceLink} (h : IsSeparated L K) (h' : IsSeparated K' L') (θ : ℝ → ℝ)
    (SL : Knot.LinkCobordism L.2 L'.2) (SK : Knot.LinkCobordism K.2 K'.2)
    (S : Knot.LinkCobordism (L.join K h).2 (K'.join L' h').2),
    IsTurnTrack Real.pi θ SL → IsTurnTrack Real.pi θ SK → IsTurnTrack Real.pi θ S →
    ∀ {a b c : ℤ} (hab : a + b = c) (hba : b + a = c) (x : A.space L a) (y : A.space K b),
      A.map S c (mul h hab x y) =
        ((-1 : k) ^ (a * b)) • mul h' hba (A.map SK b y) (A.map SL a x)

end Lasagna.GlTwo

end
