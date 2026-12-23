/-
The cyclic state sum, compared with the state sum of a D-triangulation.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.OneTriple

/-!
# The cyclic state sum and the quantum hyperbolic state sum

The cyclic state sum of a complex of tetrahedra contracts weights that see the charges modulo `N`
only. Such a weight is an entry of the symmetrised quantum dilogarithm of a charged tetrahedron,
times a power of its roots with the charges as exponents. On the complex of a D-triangulation the
contraction is therefore the quantum hyperbolic state sum up to such powers, and the cyclic state
sum, which divides by the powers of the roots on the edges, is the state sum up to a root of unity.

## Main statements

* `Published2.Links.QuantumHyperbolic.cyclicWeight_eq`: the weights.
* `Published2.Links.QuantumHyperbolic.cyclicContraction_eq`: the contraction.
* `Published2.Links.QuantumHyperbolic.stateSum_eq_cyclicSum`: the state sum.
-/

noncomputable section

open Finset SpineCalculus QuantumHyperbolic TuraevViro Dilogarithm
open scoped Classical Manifold

universe u

namespace Published2.Links.QuantumHyperbolic

/-- The weight of a listed tetrahedron is the entry of the symmetrised quantum dilogarithm of any
charged tetrahedron with its sign, its (turned) roots and its charges modulo `N`, times a power of
the roots. -/
theorem cyclicWeight_eq {K : TetComplex} {N : ℕ} [NeZero N] {ℓ : K.Tet → Equiv.Perm (Fin 4)}
    {q : K.Tet → Fin 3 → ℂ} {c : K.Tet → Fin 4 → Fin 4 → ZMod N} {t : K.Tet}
    (D : ChargedTetrahedron) (r : D.Roots N) {s} (hs : D.index = Equiv.Perm.sign (ℓ t))
    (hr : r.turn s = q t) (h₀ : c t (ℓ t 0) (ℓ t 1) = D.edgeCharge 0)
    (h₁ : c t (ℓ t 1) (ℓ t 2) = D.edgeCharge 1) (σ : K.Face → ZMod N) :
    K.cyclicWeight N ℓ q c σ t =
      ((-1) ^ (D.edgeCharge 2 + 1) * ∏ i, q t i ^ D.edgeCharge i) ^ (N / 2) *
        symDilog N D r (σ (K.listFace ℓ t 3)) (σ (K.listFace ℓ t 1)) (σ (K.listFace ℓ t 2))
          (σ (K.listFace ℓ t 0)) s := by
  have hsum : D.edgeCharge 0 + D.edgeCharge 1 + D.edgeCharge 2 = 1 := D.charge_sum
  have hne : ∀ i, r.turn s i ≠ 0 := fun i => by
    first
      | exact r.turn_ne_zero s i
      | exact r.turn_ne_zero i
      | exact?
      | simp [ChargedTetrahedron.Roots.turn, ChargedTetrahedron.Roots.root, r.numerator_ne_zero]
      | exact mul_ne_zero (Units.ne_zero _) fun h => r.numerator_ne_zero i (by
          rw [← r.root_pow i, h, zero_pow (NeZero.ne N)])
      | exact mul_ne_zero (fun h => r.numerator_ne_zero i (by
          rw [← r.root_pow i, h, zero_pow (NeZero.ne N)])) (Units.ne_zero _)
  rw [symDilog_eq, dilogEntry, TetComplex.cyclicWeight, reducedEntry, h₀, h₁, ← hr,
    pow_eq_chargeScalar_mul (N := N) hne hsum, hs]
  ring

variable {W : Type u} [TopologicalSpace W] [T2Space W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (hL : IsTameLink L)
  {M : Type} [TopologicalSpace M] (e : W ≃ₜ M)
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}
  {π : (modelHTriangulation T hL e).tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : (modelHTriangulation T hL e).tri.IsPositiveNumbering o π)

/-- The contraction of the weights, at the roots that the state sum takes, is the state sum without
its power of `N`, times powers of the roots. The numbering of the vertices orients the tetrahedra as
the orientation does. -/
theorem cyclicContraction_eq {N : ℕ} [NeZero N] {μ : TopManifold.ROrientation ℤ 3 W}
    (hμ : ∀ t, IsPositive T μ t ↔ Equiv.Perm.sign (branchListing T π t) = 1) :
    (toTetComplex _ hπ).cyclicContraction N (branchListing T π) (numeratorRoot T N)
        (chargeResidue hL e T π N) =
      (∏ t, ((-1) ^ ((T.chargedTetrahedron μ t).edgeCharge 2 + 1) *
          ∏ i, numeratorRoot T N t i ^ (T.chargedTetrahedron μ t).edgeCharge i) ^ (N / 2)) *
        ((N : ℂ) ^ Nat.card T.tri.Vertex * stateSum T N μ) := by
  have hN : (N : ℂ) ^ Nat.card T.tri.Vertex ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hc : ∀ t (j k : Fin 4) (h : j ≠ k),
      chargeResidue hL e T π N t (branchListing T π t j) (branchListing T π t k) =
        T.charge t (T.orderedEdge t j k h) := fun t j k h => by
    refine congrArg Int.cast ((chargeBetween_eq (H := modelHTriangulation T hL e) (π := π) T.charge
      t ((branchListing T π t).injective.ne h)).trans (congrArg (T.charge t) (Subtype.ext ?_)))
    simp [branchListing, DTriangulation.orderedEdge, DTriangulation.vertex, Equiv.Perm.mul_def]
  have hw : ∀ (σ : T.tri.Face → ZMod N) t, (toTetComplex _ hπ).cyclicWeight N (branchListing T π)
      (numeratorRoot T N) (chargeResidue hL e T π N) σ t =
        ((-1) ^ ((T.chargedTetrahedron μ t).edgeCharge 2 + 1) *
          ∏ i, numeratorRoot T N t i ^ (T.chargedTetrahedron μ t).edgeCharge i) ^ (N / 2) *
        symDilog N (T.chargedTetrahedron μ t) (T.roots N μ t) (σ (T.oppositeFace t 3))
          (σ (T.oppositeFace t 1)) (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0))
          (T.turn N μ t) :=
    fun σ t => by
    have hf := fun p => listFace_branchListing T hL e (hπ := hπ) t p
    rw [← hf 3, ← hf 1, ← hf 2, ← hf 0]
    refine cyclicWeight_eq (T.chargedTetrahedron μ t) (T.roots N μ t) ?_ (T.turn_roots ..)
      (hc t 0 1 (by decide)) (hc t 1 2 (by decide)) σ
    have h := (T.index_chargedTetrahedron_eq_one_iff μ t).trans (hμ t)
    rcases Int.units_eq_one_or (T.chargedTetrahedron μ t).index with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (branchListing T π t)) with h2 | h2 <;>
      simp_all
  refine (sum_congr rfl fun σ _ => prod_congr rfl fun t _ => hw σ t).trans ?_
  rw [stateSum, mul_inv_cancel_left₀ hN]
  simp only [prod_mul_distrib, mul_sum]
  rfl

/-- The state sum is the cyclic state sum up to a `2N`-th root of unity. The roots on the edges are
the principal `2N`-th roots of the squared determinants of the idealization. -/
theorem stateSum_eq_cyclicSum [PathConnectedSpace W] {N : ℕ} [NeZero N] (hN : Odd N)
    {μ : TopManifold.ROrientation ℤ 3 W}
    (hμ : ∀ t, IsPositive T μ t ↔ Equiv.Perm.sign (branchListing T π t) = 1)
    {r : T.tri.Edge → ℂ}
    (hr : ∀ t a b (h : a ≠ b), r (T.tri.edge t ⟨{a, b}, card_pair h⟩) =
      (det2 ![0, 1] (moveVec (T.z t a b) ![0, 1]) ^ 2) ^ ((1 : ℂ) / (2 * N))) :
    ∃ ξ : ℂ, ξ ^ (2 * N) = 1 ∧ stateSum T N μ = ξ *
      (toTetComplex _ hπ).cyclicSum N (branchListing T π) r
        ((toTetComplex _ hπ).tetRoots N (branchListing T π) r) (chargeResidue hL e T π N) := by
  obtain ⟨P, -, hP⟩ := exists_pathHolonomy T.tri T.not_ideal T.z T.represents
  let H := modelHTriangulation T hL e
  let D := holonomyDecoration H (P.comap e.symm) ((fun _ => ![0, 1]) ∘ e.symm) hπ
  have hD : ∀ t a b, a ≠ b → D.sqBracket (edgeOf H.tri t a b) =
      det2 ![0, 1] (moveVec (T.z t a b) ![0, 1]) ^ 2 := fun t a b hab => by
    refine (sqBracket_holonomyDecoration H _ _ hπ t hab).trans ?_
    rw [← hP t a b]
    exact P.bracket_congr (fun _ => ![0, 1]) _ _ fun s => e.symm_apply_apply _
  have hrD : r = D.edgeRoot N := funext fun E => by
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq E
    exact (congrArg r (edgeOf_eq hab)).trans ((hr t a b hab).trans
      (congrArg (· ^ ((1 : ℂ) / (2 * N))) (hD t a b hab).symm))
  have h := phaseEq_stateSum_decoratedSum T hL e hD hN hμ
  rw [hrD]
  exact h

end Published2.Links.QuantumHyperbolic
