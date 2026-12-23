/-
Numbers for twisted spaces with insertions, and the laws which they obey.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# Laws for numbers with insertions

The numbers of solutions on different four-manifolds are compared by a few laws only: surfaces may
be moved and divided, the frame does not matter, and along a neck the number is a sum over the
critical points of the neck.

## Main definitions

* `FurtherProofs.PropertyP.Counting`: a number for every space and every list of places.
* `FurtherProofs.PropertyP.Place.IsImage`, `FurtherProofs.PropertyP.Place.IsMove`,
  `FurtherProofs.PropertyP.Place.IsPartition`: images, motions and divisions of surfaces.
* `FurtherProofs.PropertyP.IsInvariant n`: the laws for one space.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion`: the union of two halves.
* `FurtherProofs.PropertyP.Splits n f A c d`: the law for a neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

namespace Place

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}

/-- The surface. -/
def zeros (p : Place X) : Set X := {x | x ∈ p.region ∧ p.toFun x = 0}

/-- The place `p'` is the image of the place `p` under the map `f`. -/
structure IsImage (f : X → Y) (p : Place X) (p' : Place Y) : Prop where
  region_eq : p'.region = f '' p.region
  apply_eq : ∀ x ∈ p.region, p'.toFun (f x) = p.toFun x

/-- The surface of `p` can be moved to that of `p'`: there is a family `h` of functions near the two
surfaces which joins the function of `p` to the product of that of `p'` and a function `u` without
zeros. -/
def IsMove (p p' : Place X) : Prop :=
  ∃ (U : Set X) (h : ℝ × X → ℂ) (u : X → ℂ), IsOpen U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
    (U ⊆ p.region ∩ p'.region ∧ p.zeros ∪ p'.zeros ⊆ U) ∧
    ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ h (univ ×ˢ U) ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ u U ∧
    (∀ (g : G), ∀ x ∈ U, u (g • x) = u x ∧ ∀ t, h (t, g • x) = h (t, x)) ∧
    (∀ x ∈ U, h (0, x) = p.toFun x ∧ u x ≠ 0 ∧ h (1, x) = u x * p'.toFun x) ∧
    IsCompact {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ U ∧ h z = 0}

/-- The surface of `p` is the disjoint union of those of `p₁` and `p₂`. -/
structure IsPartition (p p₁ p₂ : Place X) : Prop where
  disjoint : Disjoint p₁.region p₂.region
  subset_left : p₁.region ⊆ p.region
  subset_right : p₂.region ⊆ p.region
  apply_left : ∀ x ∈ p₁.region, p₁.toFun x = p.toFun x
  apply_right : ∀ x ∈ p₂.region, p₂.toFun x = p.toFun x
  zeros_subset : p.zeros ⊆ p₁.region ∪ p₂.region

end Place

/-- The surfaces of the places in the list are disjoint. -/
def IsSeparated {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} (l : List (Place X)) : Prop :=
  l.Pairwise fun p p' => Disjoint p.zeros p'.zeros

/-- A number for every twisted space and every list of places for insertions: that of the solutions
which are flat with trivial holonomy on the covering far out on the torus ends. -/
abbrev Counting : Type 1 := (X : TwistedSpace) → List (Place X.toPiece) → ℤ

/-- The quotient of the space by the group is connected and has an end. -/
def TwistedSpace.IsConnected (X : TwistedSpace) : Prop :=
  0 < X.card ∧ ∀ U : Set X, IsClopen U → (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) → U.Nonempty →
    U = univ

/-- **The laws for one space**: the order of the insertions does not matter, surfaces may be moved
and divided, and the frame and the complex structure matter only for a sign, as long as the metric
is not changed far out. -/
structure IsInvariant (n : Counting) : Prop where
  perm {X : TwistedSpace} {l l' : List (Place X.toPiece)} : X.IsConnected → IsSeparated l →
    l.Perm l' → n X l = n X l'
  move {X : TwistedSpace} {l : List (Place X.toPiece)} {p p' : Place X.toPiece} : X.IsConnected →
    IsSeparated (p :: l) → IsSeparated (p' :: l) → p.IsMove p' → n X (p :: l) = n X (p' :: l)
  partition {X : TwistedSpace} {l : List (Place X.toPiece)} {p p₁ p₂ : Place X.toPiece} :
    X.IsConnected → IsSeparated (p :: l) → p.IsPartition p₁ p₂ →
    n X (p :: l) = n X (p₁ :: l) + n X (p₂ :: l)
  part {X Y : TwistedSpace} {f : X.toPiece → Y.toPiece} : X.IsConnected → Piece.IsPart f →
    Function.Surjective f → (∃ K, IsCompact K ∧ ∀ x ∉ K,
      ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
        mfderiv (𝓡 4) (𝓡 4) f x (X.toPiece.frame i x) = ∑ j, A i j • Y.toPiece.frame j (f x)) →
    ∃ ε : ℤˣ, ∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage f) l l' → n Y l' = ε * n X l

section Neck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The twisted space `X` is the union of the halves `L` and `R` along a neck of length `2 T`. -/
structure TwistedHalf.IsUnion (L : TwistedHalf f A c) (R : TwistedHalf f' A' c) (X : TwistedSpace)
    (i : OpenPartialHomeomorph L.toPiece X) (k : OpenPartialHomeomorph R.toPiece X) (T : ℝ) :
    Prop where
  one_le : 1 ≤ T
  exists_isLongNeck : ∃ σ : X → ℝ, IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame
    i k L.neckTime R.neckTime σ T
  apply_neck (t : ℝ) (y : N) : 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y))
  complexField_left : ∀ x ∈ i.source, X.complexField (i x) = L.complexField x
  complexField_right : ∀ x ∈ k.source, X.complexField (k x) = R.complexField x

variable (f A c) in
/-- **The law for a neck**: there are finitely many critical points, with degrees `d` modulo eight,
and the number of a union is the sum over them of the products of the numbers of the halves.  The
degree of a point which contributes to a half is given by the half and the number of insertions. -/
def Splits (n : Counting) {κ : Type} [Fintype κ] (d : κ → ZMod 8) : Prop :=
  ∃ (a : (L : TwistedHalf f A c) → List (Place L.toPiece) → κ → ℚ)
    (b : (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) → List (Place R.toPiece) → κ → ℚ)
    (s : TwistedHalf f A c → ZMod 8)
    (s' : TwistedHalf (fun i y => -f i y) (fun y => -A y) c → ZMod 8),
    (∀ L l x, a L l x ≠ 0 → d x = s L + 2 * l.length) ∧
    (∀ R m x, b R m x ≠ 0 → d x = s' R - 2 * m.length) ∧
    ∀ L R (X : TwistedSpace) i k T, X.IsConnected → TwistedHalf.IsUnion L R X i k T →
      ∀ l m (l' m' : List (Place X.toPiece)), (∀ p ∈ l, p.region ⊆ {x | L.neckTime x < 1}) →
      (∀ p ∈ m, p.region ⊆ {x | R.neckTime x < 1}) →
      List.Forall₂ (Place.IsImage i) l l' → List.Forall₂ (Place.IsImage k) m m' →
      IsSeparated (l' ++ m') → n X (l' ++ m') = ∑ x, a L l x * b R m x

end Neck

end FurtherProofs.PropertyP
