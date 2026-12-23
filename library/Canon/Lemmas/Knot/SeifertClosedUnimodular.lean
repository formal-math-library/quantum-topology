/-
The antisymmetrised Seifert form of a closed surface of Euclidean 3-space is unimodular.
-/
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Surface.ChordsArcsClosed

/-!
# The Seifert form of a closed surface is unimodular

Let `F` be a closed connected smooth surface in `ℝ³` of genus `g`, and `ν` a smooth field of unit
vectors normal to `F`.  Let `S` be the matrix of the linking numbers `lk (a i, a j⁺)` of closed
curves `a i` of `F`, whose classes form a basis of the first homology of `F`, with their
push-offs along `ν`.  Then the basis has `2 g` elements and `det (S - Sᵀ) = 1`.  This is the
statement of `Knot.det_seifertMatrix_sub_transpose` for a surface without boundary, such as a
Seifert surface of the empty link.

The proofs are those for a surface with one boundary circle, with the empty set as the boundary
curve: the surface carries `g` pairwise disjoint smooth discs, and by the classification of
surfaces these carry crossing chords joined by arcs outside the discs whose loops generate the
first homology (`Surface.IsOfType.exists_chords_arcs_of_closed`).

## Main results

* `Knot.exists_symplectic_curves_of_closed`: a closed smooth surface of genus `g` in `ℝ³`
  carries `2 g` smooth closed curves crossing in pairs that generate its first homology.
* `Knot.det_seifertMatrix_sub_transpose_of_closed`: `r = 2 g` and `det (S - Sᵀ) = 1`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Closed curves on a closed surface crossing in pairs.**  Let `F` be a closed smooth surface
in `ℝ³` of genus `g`.  Then there are `2g` closed curves `α k`, `β k` on `F`, smooth as periodic
curves of `ℝ³`, such that `α k` and `β k` meet for exactly one pair of parameters modulo `2π`,
with linearly independent velocities, curves with different indices are disjoint, and the
classes of the curves generate the abelianised fundamental group of `F`. -/
theorem exists_symplectic_curves_of_closed (hint : ∀ p ∈ F, IsSurfaceAt F p) {g : ℕ}
    (hType : Surface.IsOfType F g 0 0) :
    ∃ α β : Fin g → C(Circle, F),
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ∃ s₀ t₀ : ℝ,
        (α k (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t₀) ∧
        (∀ s t : ℝ, (α k (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t) →
          (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
        LinearIndependent ℝ
          ![deriv (fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
            deriv (fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀]) ∧
      (∀ k l, k ≠ l → ∀ z w,
        (α k z : EuclideanSpace ℝ (Fin 3)) ≠ α l w ∧ (α k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w ∧
          (β k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w) ∧
      ∀ (x₀ : F) (γα γβ : Fin g → FundamentalGroup F x₀),
        (∀ k, FundamentalGroup.RepresentsLoop (γα k) (α k)) →
        (∀ k, FundamentalGroup.RepresentsLoop (γβ k) (β k)) →
          Subgroup.closure (Set.range (fun k => Abelianization.of (γα k)) ∪
            Set.range (fun k => Abelianization.of (γβ k))) = ⊤ := by
  -- the surface has no boundary curve
  have hint' : ∀ p ∈ F \ (∅ : Set (EuclideanSpace ℝ (Fin 3))), IsSurfaceAt F p :=
    fun p hp => hint p hp.1
  have hne : (F \ (∅ : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
    obtain ⟨x⟩ := hType.nonempty
    exact ⟨x, x.2, notMem_empty _⟩
  obtain ⟨ψ, hmem, hψsm, hψder, hψemb, hψdisj⟩ := exists_smooth_discs isClosed_empty hint' hne g
  have hdisj : Pairwise fun k l =>
      Disjoint ((fun x => (⟨ψ k x, (hmem k x).1⟩ : F)) '' closedBall 0 1)
        ((fun x => (⟨ψ l x, (hmem l x).1⟩ : F)) '' closedBall 0 1) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.1 (hψdisj hkl) ⟨a, ha, rfl⟩ ⟨b, hb, congrArg Subtype.val hab⟩
  obtain ⟨P, hPn, hPi, hcross, ca, cb, -, -, hcad, hcbd, hcacb, hcc, hgen⟩ :=
    hType.exists_chords_arcs_of_closed (fun k x => (⟨ψ k x, (hmem k x).1⟩ : F)) hψemb hdisj
  exact exists_symplectic_curves_of_chords
    (fun γ _ hη => exists_smooth_path isClosed_empty hint' γ hη)
    (fun k x => (⟨ψ k x, (hmem k x).1⟩ : F)) hψemb hψsm hψder hdisj P hPn hPi hcross ca cb
    (fun k t => notMem_empty _) (fun k t => notMem_empty _) hcad hcbd hcacb hcc hgen

/-- **The antisymmetrised Seifert form of a closed surface is unimodular.** Let `F` be a closed
smooth surface in `ℝ³` of genus `g`, and `ν` a smooth field of unit vectors normal to `F`. Let
`a i` be smooth closed curves of `F` whose classes form a basis of the abelianised fundamental
group of `F`, and `S i j` the linking number of `a i` with the push-off of `a j` by `ε` along
`ν`, for small `ε > 0`. Then the basis has `2 g` elements and `S - Sᵀ` has determinant `1`. -/
theorem det_seifertMatrix_sub_transpose_of_closed (hint : ∀ p ∈ F, IsSurfaceAt F p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} (hType : Surface.IsOfType F g 0 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    r = 2 * g ∧ (S - S.transpose).det = 1 := by
  have hint' : ∀ p ∈ F \ (∅ : Set (EuclideanSpace ℝ (Fin 3))), IsSurfaceAt F p :=
    fun p hp => hint p hp.1
  have hedge : ∀ p ∈ (∅ : Set (EuclideanSpace ℝ (Fin 3))), IsSurfaceWithEdgeAt F ∅ p :=
    fun p hp => absurd hp (notMem_empty p)
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hconn : ConnectedSpace F := hType.connectedSpace
  have hpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint' hedge
  obtain ⟨α, β, hαsm, hβsm, hcross, hdisj, hgen⟩ := exists_symplectic_curves_of_closed hint hType
  exact det_seifertMatrix_sub_transpose_of_curves hF hint' hedge hν hunit ho hαsm hβsm hcross
    hdisj (hgen x₀) a hsm b hb S hS

end Knot
