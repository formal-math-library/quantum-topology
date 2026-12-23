/-
The factor of the second order term in Hitchin's connection in the Verlinde bundles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Coprime
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.GenusTwo
import Canon.Lemmas.Supplements.QuantumRep.VaryingStructure
import Canon.Lemmas.FurtherProofs.HitchinFlatness.FibreFactor
import Canon.Lemmas.FurtherProofs.HitchinFlatness.InducedEquation
import Canon.Lemmas.FurtherProofs.HitchinFlatness.Proofs.VerlindeSections
import Canon.Lemmas.FurtherProofs.HitchinFlatness.TrivialHandle
import Canon.Lemmas.StatementNotions.CovariantConstant

/-!
# The factor in Hitchin's connection

The published formula for Hitchin's connection in the Verlinde bundle `V_k` is

`∇_v s = v[s] - (Δ_G s - 2 ∇_{G∂F} s + k v[F] s) / 2(k + n)`, where `v[I] = G·ω`.

We read the factor of its second order term as a likely misprint.  We read `1/2(k + n)` as `-1/4(k + λ)`, where
the anticanonical bundle is the `2λ`-th power of `L`.  With another factor our formalisation of the formula fails in Lean to give
connections in the bundles `V_k` of all levels `k`, when `n` and `d` are coprime or
`(g, n, d) = (2, 2, 0)`.  In our formalisation no choice of the functions `F`, of their factors and of the sign of `G`
makes up for this.

**The reason.**  If the connection preserves `V_k`, then the operators `u(v)` satisfy the derivative
of the equation of holomorphic sections.  At the levels `k` and `2k`, on the sections `s` and `s²`,
the terms of lower order cancel, and what remains is an equation for `G(∇s, ∇s)`.  At a point where
`∇s = 0` and `s ≠ 0` the curvature of `L` turns it into `v[I] = 0`, unless the factor is `-1/4`.
But the complex structure varies: a Dehn twist that fixes a class of representations can act on the
tangent space there by a unipotent map, so it is not an isometry.

With the right factor the claim is `StatementNotions.exists_hitchinConnection_projectivelyFlat`.

## Main result

* `FurtherProofs.not_preservesFibres_of_factor`: the factor `1/r(k + l)` gives connections in the
  Verlinde bundles only for `r = -4`.
-/

open FurtherTheory.Faithful Filter FlatConnection Supplements QuantumRep.SUn Disproofs
open FurtherProofs.HitchinFlatness
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs

variable {g n : ℕ} {d : ZMod n}

/-- The operators `u(v)` of level `k` are `(Δ_G s + a ∇_{G∂F} s + b k f(v) s) / r(k + l)` for every
tangent vector `v` of Teichmüller space, where `v[I] = G·ω` for the curvature form `ω`. -/
def IsFormulaWithFactors (Q : QuantumModuli g n d) (r a b : ℂ) (l : ℕ)
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ)
    (f : (ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ → irreducibleModuli g n d → ℂ) (k : ℕ+)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ),
    (∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) (complexCovector (curvatureBilin Q m)) (G m)) ∧
    IsBivectorOperator Q r a b l G (F (c t)) (f c t) k fun s => u (c t) (markingVelocity c t) s

/-- The curvature form is non-degenerate. -/
theorem eq_zero_of_curvatureBilin (Q : QuantumModuli g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) (w : EuclideanSpace ℝ (Fin (moduliDim g n)))
    (hw : ∀ v, curvatureBilin Q m v w = 0) : w = 0 := by
  by_contra hne
  have h1 : Q.form m (Q.complexStructure h hh m w) w = 0 :=
    (mul_eq_zero.1 (hw (Q.complexStructure h hh m w))).resolve_left (by positivity)
  have h2 : Q.complexStructure h hh m (Q.complexStructure h hh m w) = -w :=
    (Q.complexStructureData h hh m).2.1 w
  rw [← form_complexStructure Q h hh, h2] at h1
  have h3 : Q.form m (-w) (Q.complexStructure h hh m w) =
      -Q.form m w (Q.complexStructure h hh m w) := by
    let := Q.charted
    exact congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => A _)
      (map_neg (Q.symplecticForm m) w)
  exact (form_complexStructure_pos Q h hh m hne).ne' (neg_eq_zero.1 (h3.symm.trans h1))

/-- **The factor of the second order term** in a connection in the Verlinde bundles: if operators
`(Δ_G s + a ∇_{G∂F} s + b k f(v) s) / r(k + l)` give connections in the Verlinde bundles of all
levels `k` that are multiples of `j`, then `r = -4`. -/
theorem not_preservesFibres_of_factor (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) (Q : QuantumModuli g n d) {r : ℂ}
    (hr0 : r ≠ 0) (hr : r ≠ -4) (a b : ℂ) (l : ℕ) (j : ℕ+)
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ)
    (f : (ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ → irreducibleModuli g n d → ℂ) :
    ¬ ∀ k : ℕ+, ∃ u, IsFormulaWithFactors Q r a b l F f (j * k) u ∧
      PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
        (fun h hh => Q.verlindeFibre (j * k) h hh) markingVelocity u
        (Q.IsSmoothVerlindeSection (j * k)) := by
  intro h
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hQ, hA, ρ, i, X, h0, hX, hne⟩ : HasFlatVerlindeBundles Q ∧ Q.IsAmple ∧
      ∃ (ρ : IrreducibleRep g n d) (i : Fin g) (X : skewTraceFree n), tuple ρ (i, 0) = 1 ∧
        adjointAction ρ (FreeGroup.of (i, 1)) X = X ∧ X ≠ 0 := by
    rcases hd with hd | ⟨rfl, rfl, rfl⟩
    · exact ⟨hasFlatVerlindeBundles_of_coprime hd, isAmple_of_coprime hd,
        exists_fixed_velocity_of_univ hg hn (irreducibleModuli_eq_univ hd)⟩
    · exact ⟨hasFlatVerlindeBundles_genusTwo Q, isAmple_genusTwo Q, exists_fixed_velocity_genusTwo⟩
  obtain ⟨c, hc, t, m, Y, hY⟩ := exists_complexStructureVariation_ne_zero Q h0 hX hne
  have hj : Tendsto (fun k : ℕ+ => j * k) atTop atTop :=
    tendsto_atTop_mono (fun k => le_mul_of_one_le_left' one_le) tendsto_id
  obtain ⟨k, hnz, hsep⟩ := (hj.eventually (hA (c t) (hc.1 t))).exists
  obtain ⟨u, hu, hp⟩ := h k
  obtain ⟨u', hu', hp'⟩ := h (k + k)
  rw [mul_add] at hu' hp'
  obtain ⟨G, hG, hB⟩ := hu c hc t
  obtain ⟨G', hG', hB'⟩ := hu' c hc t
  obtain rfl : G = G' := funext fun m => LinearMap.ext₂ fun α β => by
    obtain ⟨Z₁, Z₂, rfl⟩ := exists_eq_complexCovector (eq_zero_of_curvatureBilin Q (hc.1 t) m) β
    rw [map_add, map_add, map_smul, map_smul, (hG m).contract, (hG m).contract, (hG' m).contract,
      (hG' m).contract]
  have hsol : ∀ {i : ℕ+} {v}, PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
      (fun h hh => Q.verlindeFibre i h hh) markingVelocity v (Q.IsSmoothVerlindeSection i) →
      SolvesDeformationEquation Q hc t i fun s => v (c t) (markingVelocity c t) s :=
    fun {i v} hv s hs => by
      obtain ⟨S, hS, rfl⟩ := exists_isSmoothVerlindeSection hQ i (hc.1 t) hs
      exact satisfiesDeformationEquation_of_preservesFibres hv hS hc t
  refine hY (variation_eq_zero_of_isBivectorOperator hc t (fun p => ?_) (fun p q hpq => ?_) hG hr0
    hr hB hB' (hsol hp) (hsol hp') m Y)
  · obtain ⟨S, hS, hS0⟩ := hnz p.1
    exact ⟨_, hS.2, hS0⟩
  · obtain ⟨S, hS, hS0, hS1⟩ := hsep p.1 q.1 fun e => hpq (Subtype.ext e)
    exact ⟨_, hS.2, hS0, hS1⟩

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
