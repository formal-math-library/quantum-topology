/-
Vector fields without zeros whose first Chern class is torsion.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.FurtherNotions.DirectionClass.ChernClass

/-!
# Torsion and maps to the circle

Let `u` be a vector field without zeros on a closed oriented three-manifold with a positive frame,
and let `μ` be the generator of the second cohomology of the sphere.  The first Chern class of the
spin-c structure of `u` is the difference class of `u` and `-u`.

## Main results

* `FurtherNotions.DirectionClass.isOfFinAddOrder_differenceClass_iff`: the difference class of `u` and
  `-u` is torsion if and only if the degree of the pair of `θ` and `u` is zero for every map `θ` to
  the circle.
-/

open AlgebraicTopology Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectionClass

/-- An injective homomorphism keeps and reflects finite order. -/
theorem isOfFinAddOrder_map_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : Function.Injective f) {x : A} : IsOfFinAddOrder (f x) ↔ IsOfFinAddOrder x := by
  simp only [isOfFinAddOrder_iff_nsmul_eq_zero, ← map_nsmul, map_eq_zero_iff f hf]

/-- An element that is twice another one, up to torsion, has finite order if and only if the other
one has. -/
theorem isOfFinAddOrder_iff_of_mk_eq {A : Type*} [AddCommGroup A] {x y : A}
    (h : (QuotientAddGroup.mk x : A ⧸ AddCommGroup.torsion A) = 2 • QuotientAddGroup.mk y) :
    IsOfFinAddOrder x ↔ IsOfFinAddOrder y := by
  rw [← AddCommGroup.mem_torsion, ← AddCommGroup.mem_torsion, ← QuotientAddGroup.eq_zero_iff,
    ← QuotientAddGroup.eq_zero_iff, h]
  exact ⟨fun h => eq_of_two_nsmul_eq (h.trans (nsmul_zero 2).symm), fun h => by rw [h, nsmul_zero]⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : M) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) (hu0 : ∀ x, u x ≠ 0)

/-- A class dual to a field is torsion if and only if all degrees are zero. -/
theorem isOfFinAddOrder_iff_degree_eq_zero
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hy : SeibergWitten.IsTuraevClass o he u y) : IsOfFinAddOrder y ↔
      ∀ θ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
        SeibergWitten.IsTuraevClass.degree o he θ u = 0 := by
  obtain ⟨-, -, -, -, -, hy⟩ := hy
  refine ⟨fun h θ hθ h1 => ?_, fun h => by_contra fun hn => ?_⟩
  · obtain ⟨α, hα⟩ := exists_isWindingHom hθ.continuous h1
    rw [hy θ α hθ hα, (isOfFinAddOrder_iff_eq_zero _).1 (α.isOfFinAddOrder h), Int.cast_zero]
  · obtain ⟨θ, α, hθ, hα, h0⟩ := exists_isWindingHom_apply_ne_zero (𝓡 3) hn
    exact h0 (by exact_mod_cast (hy θ α hθ hα).symm.trans (h θ hθ hα.2.1))

/-- A class of degree two is torsion if and only if its Poincaré dual is torsion. -/
theorem isOfFinAddOrder_iff_of_isCapProduct {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {γ : singularCohomologyB ℤ M ℤ 2} {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hy : IsCapProduct (p := 1) (q := 2) γ (cycleClass ℤ (singularChainComplexB ℤ M) 3
      ((singularChainLinearEquivFinsupp ℤ M 3).symm z)) y) :
    IsOfFinAddOrder γ ↔ IsOfFinAddOrder y := by
  let N : BordismB.ClosedOrientedManifold (0 + 1 + (1 + 1)) := ⟨M, o⟩
  have hPD : N.poincareDualMap (q := 0 + 1) (p := 1 + 1) γ = y := by
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
    rw [(isCapProduct_mk_iff (p := 1) (q := 2) α hz.boundary_eq_zero).1 hy]
    exact (BordismB.ClosedOrientedManifold.isPoincareDual_mk_iff (M := N) (q := 0 + 1) (p := 1 + 1)
      α hz).1 (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap _)
  rw [← hPD]
  exact (isOfFinAddOrder_map_iff
    (f := (N.poincareDualMap (q := 0 + 1) (p := 1 + 1)).toAddMonoidHom)
    N.bijective_poincareDualMap.1).symm

/-- **The difference class of a field and its opposite is torsion** if and only if all degrees are
zero. -/
theorem isOfFinAddOrder_differenceClass_iff
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {μ : singularCohomologyB ℤ S2 ℤ 2} (hμ : IsSphereGenerator μ) :
    IsOfFinAddOrder (differenceClass he hu.continuous hu0 hu.neg_section.continuous
        (fun x => neg_ne_zero.2 (hu0 x)) μ) ↔
      ∀ θ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
        SeibergWitten.IsTuraevClass.degree o he θ u = 0 := by
  have hv0 : ∀ x, (-u) x ≠ 0 := fun x => neg_ne_zero.2 (hu0 x)
  let N : BordismB.ClosedOrientedManifold (0 + 1 + (1 + 1)) := ⟨M, o⟩
  obtain ⟨z, hz⟩ : ∃ z : singularChain M 3, IsFundamentalCycle o z := N.exists_isFundamentalCycle
  have hz0 : singularChainBoundary M 3 z = 0 := hz.boundary_eq_zero
  obtain ⟨y₀, hy₀⟩ := exists_isCapProduct (p := 1) (q := 2)
    (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.continuous hu0) μ) hz0
  obtain ⟨y₁, hy₁⟩ := exists_isCapProduct (p := 1) (q := 2)
    (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.neg_section.continuous hv0) μ) hz0
  have h₀ := isTuraevClass_of_isCapProduct he hu hu0 ho (hasSmoothCycle hz) hz0 hμ hy₀
  have h₁ := isTuraevClass_of_isCapProduct he hu.neg_section hv0 ho (hasSmoothCycle hz) hz0 hμ hy₁
  exact (isOfFinAddOrder_iff_of_isCapProduct hz
    (isCapProduct_sub (p := 1) (q := 2) hz0 hy₀ hy₁)).trans
      ((isOfFinAddOrder_iff_of_mk_eq (mk_sub_eq_two_nsmul h₀ h₁)).trans
        (isOfFinAddOrder_iff_degree_eq_zero he h₀))

end FurtherNotions.DirectionClass

end
