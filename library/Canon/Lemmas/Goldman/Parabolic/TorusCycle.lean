/-
The fundamental class of the torus and the loops of its two circles.
-/
import Canon.Goldman.ParabolicPairing
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# The fundamental class of the torus in the bar complex

On the torus `S¹ × S¹` with its standard orientation, the chain of the relation `⁅a, b⁆ = 1`
between the loops `a` and `b` of the first and of the second circle represents the fundamental
class. With the two circles exchanged it represents the class of the opposite orientation.

## Main results

* `Goldman.relatorChain_sub_mem_boundaries₂`: the chain of the relation of commuting elements.
* `Manifold.TorusOverHalfSpace.isFundamentalGroupCycle_circles`: the fundamental class.
-/

open AlgebraicTopology Goldman Real
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- For commuting elements `a` and `b` the chain of the relation `⁅a, b⁆ = 1` is `(a, b) - (b, a)`
up to a boundary. -/
theorem relatorChain_sub_mem_boundaries₂ {Γ : Type} [Group Γ] {a b : Γ} (h : a * b = b * a)
    (c : Fin 0 → Γ) :
    (relatorChain (fun _ : Fin 1 => a) (fun _ => b) c -
        (Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1) : Γ × Γ →₀ ℤ) ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ Γ ℤ) := by
  have hd : ∀ u v w : Γ, (Finsupp.single (v, w) 1 - Finsupp.single (u * v, w) 1 +
      Finsupp.single (u, v * w) 1 - Finsupp.single (u, v) 1 : Γ × Γ →₀ ℤ) ∈
        groupHomology.boundaries₂ (Rep.trivial ℤ Γ ℤ) := fun u v w =>
    ⟨Finsupp.single (u, v, w) 1,
      (groupHomology.d₃₂_single (A := Rep.trivial ℤ Γ ℤ) (u, v, w) 1).trans (by simp)⟩
  have hfan : fanChain [a, b, a⁻¹, b⁻¹] = Finsupp.single (1, a) 1 + Finsupp.single (a, b) 1 +
      Finsupp.single (b * a, a⁻¹) 1 + Finsupp.single (b, b⁻¹) 1 := by
    have e : a * (b * a⁻¹) = b := by rw [← mul_assoc, h, mul_inv_cancel_right]
    exact (Fin.sum_univ_four (M := Γ × Γ →₀ ℤ) _).trans (by simp [e, h])
  have h2 : Finsupp.single ((1 : Γ), (1 : Γ)) (2 : ℤ) =
      Finsupp.single (1, 1) 1 + Finsupp.single (1, 1) 1 := by
    rw [← Finsupp.single_add, one_add_one_eq_two]
  convert Submodule.sub_mem _ (Submodule.sub_mem _ (hd 1 1 a) (hd b 1 1)) (hd b a a⁻¹) using 1
  simp only [relatorChain, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, hfan, Finset.univ_unique, Finset.sum_singleton, h2, one_mul, mul_one,
    mul_inv_cancel]
  abel

end Goldman

namespace Manifold.TorusOverHalfSpace

/-- The map from the flat torus `ℝ² / ℤ²` to the torus charted over the half-plane: the class of
`v` goes to `(exp (2 π i v₀), exp (2 π i v₁))`. -/
def ofFlatTorus : C(FlatTorus 2, TorusOverHalfSpace) :=
  ⟨fun q => ofProd (FlatTorus.circleProd q),
    ofProd.continuous.comp FlatTorus.circleProd.continuous⟩

/-- The unit square, cut along its diagonal, is a fundamental cycle of the torus charted over the
half-plane with its standard orientation. -/
theorem isFundamentalCycle_push_ofFlatTorus :
    IsFundamentalCycle orientation
      (singularChainPush 2 ofFlatTorus FlatTorus.fundamentalCycle) := by
  obtain ⟨hn, -, hloc⟩ := isFundamentalCycle_iff.1 FlatTorus.isFundamentalCycle_fundamentalCycle
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun y _ => ?_⟩
  · rw [singularChainBoundary_singularChainPush,
      FlatTorus.singularChainBoundary_fundamentalCycle, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨q, hq⟩ := FlatTorus.circleProd.surjective (ofProd.symm y)
    obtain rfl : ofFlatTorus q = y :=
      (congrArg ofProd hq).trans (ofProd.apply_symm_apply y)
    have h1 := FlatTorus.circleProd.mdifferentiable (by simp) q
    have h2 := ofProd.mdifferentiable (by simp) (FlatTorus.circleProd q)
    exact (hloc q BoundarylessManifold.isInteriorPoint).push hn ofFlatTorus
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
      (h2.comp q h1) ((preserves_ofProd _).comp (FlatTorus.preserves_circleProd q) h2 h1)
      fun q' hq' => FlatTorus.circleProd.injective (ofProd.injective hq')

/-- **The fundamental class of the torus**: the loops `α` and `β` that run once round the first
and the second circle commute, and the chain of the relation `⁅α, β⁆ = 1` represents the
fundamental class of the standard orientation. -/
theorem isFundamentalGroupCycle_circles {x : TorusOverHalfSpace} {α β : Path x x}
    (h : ∀ t : unitInterval, α t = mk (Circle.exp (2 * π * t)) 1 ∧
      β t = mk 1 (Circle.exp (2 * π * t)))
    (c : Fin 0 → FundamentalGroup.Concat TorusOverHalfSpace x) :
    IsFundamentalGroupCycle orientation x
      (relatorChain (fun _ : Fin 1 => FundamentalGroup.Concat.mk α)
        (fun _ => FundamentalGroup.Concat.mk β) c) := by
  classical
  let q : ∀ y, Path x y := fun y =>
    if hy : y = x then (Path.refl x).cast rfl hy else PathConnectedSpace.somePath x y
  have hq : q x = Path.refl x := (dif_pos rfl).trans rfl
  -- the square in the torus, and the loops of its sides
  let g : C(EuclideanSpace ℝ (Fin 2), TorusOverHalfSpace) :=
    ofFlatTorus.comp (FlatTorus.projMap 2)
  have hg : ∀ v, g v = mk (Circle.exp (2 * π * v 0)) (Circle.exp (2 * π * v 1)) :=
    fun v => congrArg ofProd (FlatTorus.circleProd_proj v)
  have hseg : ∀ (r : Path x x) (u v : EuclideanSpace ℝ (Fin 2)),
      (∀ t : unitInterval, g ((1 - (t : ℝ)) • u + (t : ℝ) • v) = r t) →
      edgeLoop q (SingularSimplex.seg g u v) = FundamentalGroup.Concat.mk r := fun r u v hr => by
    show MulOpposite.op (closedUp q (Hurewicz.simplexPath _)) = _
    rw [closedUp_congr q _ r fun t => ?_, closedUp, hq]
    · exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath (by simp))
    · rw [← hr t]
      exact congrArg g (SingularSimplex.affine_pair u v _)
  have h₀ := hseg α (FlatTorus.pt 0 0) (FlatTorus.pt 1 0) fun t => by
    rw [hg, (h t).1]
    simp [FlatTorus.pt]
  have h₁ := hseg β (FlatTorus.pt 1 0) (FlatTorus.pt 1 1) fun t => by
    rw [hg, (h t).2]
    simp [FlatTorus.pt]
  have h₂ := hseg β (FlatTorus.pt 0 0) (FlatTorus.pt 0 1) fun t => by
    rw [hg, (h t).2]
    simp [FlatTorus.pt]
  have h₃ := hseg α (FlatTorus.pt 0 1) (FlatTorus.pt 1 1) fun t => by
    rw [hg, (h t).1]
    simp [FlatTorus.pt]
  -- the diagonal is the product of the two loops in both orders
  have ht := edgeLoop_triangle q
    (SingularSimplex.tri g (FlatTorus.pt 0 0) (FlatTorus.pt 1 0) (FlatTorus.pt 1 1))
  have ht' := edgeLoop_triangle q
    (SingularSimplex.tri g (FlatTorus.pt 0 0) (FlatTorus.pt 0 1) (FlatTorus.pt 1 1))
  simp only [SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri,
    h₀, h₁, h₂, h₃] at ht ht'
  have hpush : ∀ P Q R,
      singularChainPush 2 ofFlatTorus (affineChain (FlatTorus.projMap 2) ![P, Q, R]) =
        Finsupp.single (SingularSimplex.tri g P Q R) 1 :=
    fun _ _ _ => singularChainPush_single 2 ofFlatTorus _ 1
  refine ⟨_, q, isFundamentalCycle_push_ofFlatTorus, ?_⟩
  convert relatorChain_sub_mem_boundaries₂ (ht.symm.trans ht') c using 2
  simp only [FlatTorus.fundamentalCycle, map_sub, hpush, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, SingularSimplex.δ_zero_tri, SingularSimplex.δ_two_tri, h₀, h₁, h₂,
    h₃]

end Manifold.TorusOverHalfSpace
