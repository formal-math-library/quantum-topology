/-
The laws for insertions at surfaces in necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict
import Mathlib.Algebra.Polynomial.Basis

/-!
# The spectrum of a surface

The numbers with `m` copies of a surface in its neck are, as a function of `m`, sums of finitely
many exponentials.  Two necks can be cut and joined crosswise if an exponential of the largest
possible rate contributes to both.

## Main definitions

* `FurtherProofs.PropertyP.sequenceForm u`: a sequence as a linear form on polynomials.
* `FurtherProofs.PropertyP.SurfaceNeck.outside`: a piece without the middle of a neck.
* `FurtherProofs.PropertyP.Piece.IsConnected W`: the quotient by the group is connected.
* `FurtherProofs.PropertyP.IsSpectrum n α σ`: the law for necks around surfaces.
-/

open scoped Manifold ContDiff Quaternion Polynomial
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A sequence as a linear form on polynomials. -/
def sequenceForm (u : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ := (Polynomial.basisMonomials ℂ).constr ℂ u

@[simp] theorem sequenceForm_X_pow (u : ℕ → ℂ) (m : ℕ) :
    sequenceForm u (Polynomial.X ^ m) = u m := by
  rw [← Polynomial.monomial_one_right_eq_X_pow]
  exact (Polynomial.basisMonomials ℂ).constr_basis ℂ u m

namespace SurfaceNeck

variable (K : SurfaceNeck) {W : Piece (Fin 2 → ℤˣ) pairTwist} {c : K.piece → W}

/-- The part of a piece off the middle of a neck. -/
def outside (hc : Piece.IsPart c) : Opens W where
  carrier := (c '' {x | ‖K.plane x‖ = 1})ᶜ
  is_open' := by
    have h1 : IsCompact (Metric.sphere (0 : ℂ) 1 ×ˢ (univ : Set K)) :=
      (isCompact_sphere 0 1).prod isCompact_univ
    have h2 : K.base ⁻¹' (Metric.sphere (0 : ℂ) 1 ×ˢ univ) = {x | ‖K.plane x‖ = 1} := by
      ext x
      simp [plane]
    refine (IsCompact.isClosed ?_).isOpen_compl
    rw [← h2]
    refine (isCompact_preimage_base h1 fun p hp => ?_).image hc.contMDiff.continuous
    have h3 : ‖p.1‖ = 1 := by simpa using hp.1
    constructor <;> rw [h3, ← Real.exp_zero] <;> exact Real.exp_lt_exp.2 (by norm_num)

theorem smul_mem_outside (hc : Piece.IsPart c) (g : Fin 2 → ℤˣ) (x : W) (hx : x ∈ K.outside hc) :
    g • x ∈ K.outside hc := by
  rintro ⟨y, hy, h⟩
  refine hx ⟨g⁻¹ • y, ?_, by rw [hc.map_smul, h, inv_smul_smul]⟩
  rwa [mem_ofPred, plane, base_smul]

/-- A piece without the middle of a neck. -/
def cut (hc : Piece.IsPart c) : Piece (Fin 2 → ℤˣ) pairTwist :=
  W.restrict (K.outside hc) (K.smul_mem_outside hc)

end SurfaceNeck

/-- The quotient of the piece by the group is connected. -/
def Piece.IsConnected {G : Type} [Group G] {q : G → ℍ[ℝ]} (W : Piece G q) : Prop :=
  ∀ U : Set W, IsClopen U → (∀ (g : G), ∀ x ∈ U, g • x ∈ U) → U.Nonempty → U = univ

/-- **The law for necks around surfaces.**  The numbers `σ c` are the possible rates for surfaces of
Euler characteristic `-c`, at most `α * c / 2`.  Here the complex structure may be any one given on
the surface.

If a rate of this absolute value contributes to two necks `k` and `k'`, these can be cut and joined
crosswise.  The piece `W` is to be contained in the result: it contains the new neck `c`, whose
middle does not separate it, and without the middle of `c` it is contained in `X` off the outer half
of `k` and the inner half of `k'`, where the halves of `c` are the other two.  The middle of one
further neck `c'` may be lost, since there an end is made. -/
structure IsSpectrum (n : Counting) (α : ℝ) (σ : ℤ → Finset ℂ) : Prop where
  norm_le (c : ℤ) : ∀ r ∈ σ c, ‖r‖ ≤ α * c / 2
  bound {K : SurfaceNeck} {X : TwistedSpace} {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
    {u : K → ℍ[ℝ]} {l : List (Place X.toPiece)} : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
    (∀ s, u s * u s = -1) → Piece.CarriesField k (fun x => u (K.base x).2) X.complexField →
    X.IsConnected → IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (range k)) → ∀ p : ℂ[X],
      sequenceForm (fun m => n X (K.places hk m ++ l))
        ((∏ r ∈ σ K.complexity, (Polynomial.X - Polynomial.C r)) * p) = 0
  cross {K K' : SurfaceNeck} {X : TwistedSpace} {k k' : K.piece → X.toPiece} (hk : K.IsIn X k)
    (hk' : K.IsIn X k') {l : List (Place X.toPiece)} {r : ℂ} {W : Piece (Fin 2 → ℤˣ) pairTwist}
    {w : W → ℍ[ℝ]} {c : K.piece → W} {c' : K'.piece → W} (hc : Piece.IsPart c)
    (hc' : Piece.IsPart c') {m : K.cut hc → X.toPiece} :
    X.IsConnected → (K.cut hc).IsConnected → IsSeparated l → 0 < K.complexity →
    r ∈ σ K.complexity → ‖r‖ = α * K.complexity / 2 →
    sequenceForm (fun i => sequenceForm (fun j =>
      n X (K.places hk.isPart i ++ (K.places hk'.isPart j ++ l)))
        (Lagrange.basis (σ K.complexity) id r)) (Lagrange.basis (σ K.complexity) id r) ≠ 0 →
    Disjoint (range k) (range k') → (∀ p ∈ l, Disjoint p.zeros (range k ∪ range k' ∪ range m)) →
    Disjoint (range c) (range c') → Piece.IsPart m →
    Piece.CarriesField m (fun x => w x.1) X.complexField →
    Piece.CarriesField c (fun x => normalField K.normal (K.base x).2) w →
    Piece.CarriesField c' (fun x => normalField K'.normal (K'.base x).2) w →
    (∀ x (h : c x ∈ K.outside hc), (‖K.plane x‖ < 1 → m ⟨c x, h⟩ = k x) ∧
      (1 < ‖K.plane x‖ → m ⟨c x, h⟩ = k' x)) →
    (∀ x, (1 ≤ ‖K.plane x‖ → k x ∉ range m) ∧ (‖K.plane x‖ ≤ 1 → k' x ∉ range m)) →
    ∃ (Y : TwistedSpace) (s : K'.cut hc' → Y.toPiece) (k₁ : K.piece → Y.toPiece)
      (hk₁ : K.IsIn Y k₁) (l₁ : List (Place Y.toPiece)), Y.IsConnected ∧ IsSeparated l₁ ∧
        (∀ p ∈ l₁, Disjoint p.zeros (range s)) ∧ Piece.IsPart s ∧
        Piece.CarriesField s (fun x => w x.1) Y.complexField ∧ (∀ x h, k₁ x = s ⟨c x, h⟩) ∧
        sequenceForm (fun i => n Y (K.places hk₁.isPart i ++ l₁))
          (Lagrange.basis (σ K.complexity) id r) ≠ 0

end FurtherProofs.PropertyP
