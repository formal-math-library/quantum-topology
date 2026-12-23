/-
The vertices of the dual Thurston norm ball and of the Thurston norm ball.
-/
import Canon.Lemmas.FurtherTheorems.ThurstonNorm.Vertices
import Canon.Manifold3.IntegralFirstCohomology
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.SeminormAssembly

/-!
# The vertices of the Thurston norm ball and of its dual

For a compact connected oriented 3-manifold, with any boundary, reducible or not, the dual Thurston
norm ball is the polytope spanned by its finitely many vertices, which are integral classes and come
in pairs `±α`.  The norm ball is cut out by the inequalities `|⟨v, α⟩| ≤ 1`, and its vertices, if it
has any, are rational.

## Main results

* `FurtherTheorems.ThurstonNorm.exists_finset_extremePoints_dualUnitBall`: the vertices of the dual
  ball.
* `FurtherTheorems.ThurstonNorm.finite_extremePoints_closedBall`: the vertices of the norm ball are
  finitely many rational classes.
-/

open scoped Manifold ContDiff
open Manifold3

namespace FurtherTheorems.ThurstonNorm

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **The vertices of the dual Thurston norm ball.**  They form a finite symmetric set of integral
classes, the dual ball is their convex hull, and the norm ball is the set of classes that pair with
them to at most `1` in absolute value. -/
theorem exists_finset_extremePoints_dualUnitBall (o : Manifold.Orientation (𝓡∂ 3) N)
    {p : Seminorm ℝ (RealFirstCohomology N x₀)} (hp : IsThurstonSeminorm p) :
    ∃ S : Finset (RealFirstHomology N x₀), S.Nonempty ∧ (∀ β ∈ S, β ∈ integralLattice N x₀) ∧
      (∀ β ∈ S, -β ∈ S) ∧ Set.extremePoints ℝ (dualUnitBall p) = S ∧
      dualUnitBall p = convexHull ℝ (S : Set (RealFirstHomology N x₀)) ∧
      p.closedBall 0 1 = {v | ∀ β ∈ S, |kroneckerPairing v β| ≤ 1} := by
  have := fundamentalGroup_fg_of_compact x₀
  have : AddGroup.FG (Additive (Abelianization (FundamentalGroup N x₀))) :=
    have := Group.fg_of_surjective (f := Abelianization.of (G := FundamentalGroup N x₀))
      fun c => QuotientGroup.mk_surjective c
    inferInstance
  have : Module.Finite ℤ (Additive (Abelianization (FundamentalGroup N x₀))) :=
    Module.Finite.iff_addGroup_fg.2 inferInstance
  have : FiniteDimensional ℝ (RealFirstHomology N x₀) :=
    inferInstanceAs (Module.Finite ℝ (TensorProduct ℤ ℝ _))
  obtain ⟨B, hB, -, -, p', -, hp', huniq, hball, -, -, hdual, hext⟩ :=
    exists_rational_ball_of_subadditive o x₀ (thurstonNormOfHom_mul_le o)
  obtain rfl := huniq p hp
  set P : Set (RealFirstHomology N x₀) := (B : Set (RealFirstHomology N x₀)) ∪
    (fun β => -β) '' (B : Set (RealFirstHomology N x₀)) with hP
  have hPfin : P.Finite := B.finite_toSet.union (B.finite_toSet.image _)
  have hfin : (Set.extremePoints ℝ (dualUnitBall p)).Finite := by
    rw [hdual]
    exact hPfin.subset extremePoints_convexHull_subset
  have hhull : convexHull ℝ (Set.extremePoints ℝ (dualUnitBall p)) = dualUnitBall p := by
    rw [hdual]
    exact convexHull_extremePoints_of_finite hPfin
  have hneg : ∀ β ∈ dualUnitBall p, -β ∈ dualUnitBall p := fun β hβ v hv => by
    rw [map_neg, ← LinearMap.neg_apply, ← map_neg]
    exact hβ (-v) (by simpa using hv)
  obtain ⟨β₀, hβ₀⟩ := hB
  have hBD : ∀ β ∈ B, β ∈ dualUnitBall p := fun β hβ => by
    rw [hdual]
    exact subset_convexHull ℝ _ (Or.inl hβ)
  have hne : (Set.extremePoints ℝ (dualUnitBall p)).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), hhull]
    exact ⟨β₀, hBD β₀ hβ₀⟩
  have hle : ∀ v, (∀ β ∈ Set.extremePoints ℝ (dualUnitBall p), |kroneckerPairing v β| ≤ 1) →
      ∀ β ∈ dualUnitBall p, kroneckerPairing v β ≤ 1 := fun v hv β hβ => by
    rw [← hhull] at hβ
    exact convexHull_min (t := {β | kroneckerPairing v β ≤ 1})
      (fun β hβ => (le_abs_self _).trans (hv β hβ))
      (convex_halfSpace_le (kroneckerPairing v).isLinear 1) hβ
  refine ⟨hfin.toFinset, by simpa using hne, fun β hβ => hext (by simpa using hβ), fun β hβ => ?_,
    by simp, by simpa using hhull.symm, ?_⟩
  · rw [Set.Finite.mem_toFinset] at hβ ⊢
    refine ⟨hneg β hβ.1, fun x hx y hy hxy => ?_⟩
    have h := hβ.2 (hneg x hx) (hneg y hy) (by
      obtain ⟨a, c, ha, hc, hac, h⟩ := hxy
      exact ⟨a, c, ha, hc, hac, by rw [smul_neg, smul_neg, ← neg_add, h, neg_neg]⟩)
    rw [← h, neg_neg]
  · rw [hball]
    refine Set.ext fun v => ⟨fun hv β hβ => ?_, fun hv β hβ => abs_le.2 ⟨?_, ?_⟩⟩
    · have hv' : v ∈ p.closedBall 0 1 := by rwa [hball]
      have hβ' := (hfin.mem_toFinset.1 hβ).1
      have h := hneg β hβ' v hv'
      rw [map_neg] at h
      exact abs_le.2 ⟨by linarith, hβ' v hv'⟩
    · have h := hle v (fun β hβ => hv β (hfin.mem_toFinset.2 hβ)) (-β) (hneg β (hBD β hβ))
      rw [map_neg] at h
      linarith
    · exact hle v (fun β hβ => hv β (hfin.mem_toFinset.2 hβ)) β (hBD β hβ)

/-- **The vertices of the Thurston norm ball.**  There are finitely many, and each is a rational
class. -/
theorem finite_extremePoints_closedBall (o : Manifold.Orientation (𝓡∂ 3) N)
    {p : Seminorm ℝ (RealFirstCohomology N x₀)} (hp : IsThurstonSeminorm p) :
    (Set.extremePoints ℝ (p.closedBall 0 1)).Finite ∧
      Set.extremePoints ℝ (p.closedBall 0 1) ⊆
        Submodule.span ℚ (Set.range fun φ : IntegralFirstCohomology N x₀ => realClass φ) := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨B, hB, -, -, p', -, hp', huniq, hball, -, hint, -, -⟩ :=
    exists_rational_ball_of_subadditive o x₀ (thurstonNormOfHom_mul_le o)
  obtain rfl := huniq p hp
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have hset : p.closedBall 0 1 = {x | ∀ β : B, |kroneckerPairing.flip β.1 x| ≤ 1} := by
    rw [hball]
    exact Set.ext fun x => ⟨fun h β => h β.1 β.2, fun h β hβ => h ⟨β, hβ⟩⟩
  refine ⟨hset ▸ finite_extremePoints, fun v hv => ?_⟩
  obtain ⟨n, hn, hmem⟩ := exists_smul_mem_span_int_of_mem_extremePoints
    (ℓ := fun β : B => kroneckerPairing.flip β.1) b (fun β i => by
      obtain ⟨φ, hφ⟩ : b i ∈ Set.range (realClass (X := N) (x₀ := x₀)) :=
        hb ▸ Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hint β.1 β.2 φ
      exact ⟨c, by rw [← hφ]; exact hc⟩) (hset ▸ hv)
  obtain ⟨φ, hφ⟩ := hb.symm.subset hmem
  have hv' : v = (n : ℚ)⁻¹ • realClass φ := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, hφ, smul_smul, Rat.cast_inv, Rat.cast_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]
  rw [hv']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ, rfl⟩)

end FurtherTheorems.ThurstonNorm
