/-
Twisted spaces in which a part is replaced.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Refill

/-!
# Replaced parts

Let two pieces with projections to the same space be equal over the complement of a set `K`.  The
first one can be replaced by the second one if for every twisted space which contains the first one
there is one which contains the second one and is the same elsewhere, so that the numbers of
solutions are proportional.

## Main definitions

* `FurtherProofs.PropertyP.Piece.Replaces n b b' s s' K`: a piece can be replaced by another one.
* `FurtherProofs.PropertyP.Piece.Hides n b s K`: the piece makes all numbers zero.
* `FurtherProofs.PropertyP.Piece.IsRefilled`: the second piece is the first one with another half.
* `FurtherProofs.PropertyP.Piece.CarriesUpToSign`: maps which respect the frames up to quaternions
  which may change their sign.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Piece

section Replace

variable {P Q : Piece (Fin 2 → ℤˣ) pairTwist} {M : Type*}

/-- The twisted space `X'` is `X` with other points over `K`. -/
structure IsExchange (b : P → M) (b' : Q → M) (K : Set M) {X X' : TwistedSpace}
    (j : P → X.toPiece) (j' : Q → X'.toPiece) (Z : Set X.toPiece) (ι : X.toPiece → X'.toPiece) :
    Prop where
  isCompact : IsCompact Z
  subset_image : Z ⊆ j '' (b ⁻¹' K)
  isPartOn : IsPartOn ι Zᶜ
  apply_eq {x : P} {y : Q} : b x = b' y → b x ∉ K → ∃ g : Fin 2 → ℤˣ, ι (j x) = g • j' y
  notMem_range {x : X.toPiece} : x ∉ range j → ι x ∉ range j'

/-- **Every twisted space with the piece `P` can be replaced by one with the piece `Q`**, where
nothing is changed off `K`, and the numbers are proportional. -/
def Replaces (n : Counting) (b : P → M) (b' : Q → M) (s : P → ℍ[ℝ]) (s' : Q → ℍ[ℝ]) (K : Set M) :
    Prop :=
  ∀ {X : TwistedSpace} {j : P → X.toPiece}, IsPart j → CarriesField j s X.complexField →
    X.IsConnected → ∃ (X' : TwistedSpace) (j' : Q → X'.toPiece) (Z : Set X.toPiece)
      (ι : X.toPiece → X'.toPiece) (c : ℚ), IsPart j' ∧ CarriesField j' s' X'.complexField ∧
        X'.IsConnected ∧ IsExchange b b' K j j' Z ι ∧ c ≠ 0 ∧ ∀ l l', IsSeparated l →
          (∀ p ∈ l, Disjoint p.zeros (j '' (b ⁻¹' K)) ∧ Disjoint p.region Z) →
          List.Forall₂ (Place.IsImage ι) l l' → (n X' l' : ℚ) = c * n X l

/-- **The piece `P` makes all numbers zero**, if there is no insertion over `K`. -/
def Hides (n : Counting) (b : P → M) (s : P → ℍ[ℝ]) (K : Set M) : Prop :=
  ∀ {X : TwistedSpace} {j : P → X.toPiece}, IsPart j → CarriesField j s X.complexField →
    X.IsConnected → ∀ l, IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (j '' (b ⁻¹' K))) → n X l = 0

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The piece `Q` is a part of the piece `P` with the half `R'` in the place of the half `R`, where
nothing is changed off `K`. -/
def IsRefilled (b : P → M) (b' : Q → M) (s : P → ℍ[ℝ]) (s' : Q → ℍ[ℝ]) (K : Set M)
    {R : TwistedHalf f A c} (τ : R.toPiece → P) (R' : TwistedHalf f A c) : Prop :=
  ∃ (W : Piece (Fin 2 → ℤˣ) pairTwist) (w : W → ℍ[ℝ]) (τ' : R'.toPiece → W) (μ : W → P)
    (l : Q → W), TwistedHalf.IsRefill s w τ τ' μ ∧ IsField w ∧ IsPart l ∧ CarriesField l s' w ∧
      (∀ x, b' x ∉ K → l x ∉ τ' '' R'.core ∧ b (μ (l x)) = b' x) ∧
      ∀ x, b' x ∈ K → l x ∉ τ' '' R'.core → b (μ (l x)) ∈ K

end Replace

section Sign

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P Q : Piece G q}

/-- The map `f` respects the frames up to a homotopy and unit quaternions which change their sign by
the character `ε`, and with this change it carries `s` to `t`. -/
def CarriesUpToSign (ε : G →* ℤˣ) (f : P → Q) (s : P → ℍ[ℝ]) (t : Q → ℍ[ℝ]) : Prop :=
  ∃ (u v : P → ℍ[ℝ]) (γ : ℝ × P → Matrix (Fin 4) (Fin 4) ℝ),
    (ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
      ∀ (g : G) x, u (g • x) = ((ε g : ℤ) : ℝ) • u x) ∧
    (ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧ (∀ x, ‖v x‖ = 1) ∧
      ∀ (g : G) x, v (g • x) = ((ε g : ℤ) : ℝ) • v x) ∧
    ((∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ fun p => γ p i j) ∧ (∀ p, (γ p).det ≠ 0) ∧
      (∀ (g : G) r x, γ (r, g • x) = γ (r, x)) ∧ ∀ x, γ (0, x) = 1) ∧
    (∀ i x, mfderiv (𝓡 4) (𝓡 4) f x (P.frame i x) =
      ∑ j, (γ (1, x) * pairTurn (u x) (v x)) i j • Q.frame j (f x)) ∧
    ∀ x, t (f x) = star (u x) * s x * u x

end Sign

end FurtherProofs.PropertyP.Piece
