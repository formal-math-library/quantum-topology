/-
The periods of closed one-cochains on a closed surface as functionals on the classes of curves.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SurfaceClass
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.FirstHomology

/-!
# Periods on a closed surface

The value of a closed singular one-cochain with coefficients in a field `K` on the loop around a
closed curve of a closed surface is a linear functional of the class of the curve, the functional of
its degrees on the maps to the circle.  Every functional on these classes is that of a closed
cochain.

## Main results

* `FloerTheory.CobordismDegree.map_circleLoop`: the value on a representative of the free loop.
* `FloerTheory.CobordismDegree.exists_functional`: the functional of a closed cochain.
* `FloerTheory.CobordismDegree.exists_oneCocycle`: the cochain of a functional.
-/

open Module Bruschlinsky SingularCochain SingularSimplex FundamentalGroup FloerTheory.AbsoluteGrading
open CategoryTheory Simplicial Opposite

noncomputable section

namespace FloerTheory.CobordismDegree

/-- The value of a closed cochain on the loop around a closed curve is that of the homomorphism of
the cochain on each element of the fundamental group that represents the curve. -/
theorem map_circleLoop {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]
    (φ : oneCocycles X A) {x : X} {p : FundamentalGroup X x} {γ : C(Circle, X)}
    (h : RepresentsLoop p γ) : φ.1 (ofPath (circleLoop γ)) = loopHom x φ (Additive.ofMul p) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
  have hp : p = fromPath (Path.Homotopic.Quotient.mk δ) := by rw [hδ]
  have h1 : (circleLoop γ).Homotopic (q.symm.trans (δ.trans q)) :=
    Quotient.exact (show Path.Homotopic.Quotient.mk (circleLoop γ) = _ from (hq.symm.trans
      (by rw [hp]; rfl)))
  rw [map_ofPath_eq_of_homotopic φ.2 h1, map_ofPath_trans φ.2, map_ofPath_trans φ.2,
    map_ofPath_symm φ.2, hp, loopHom_apply]
  abel

/-- The winding of a map to the circle along an element of the fundamental group that represents a
closed curve is the degree along the curve. -/
theorem loopPairing_eq_degree {X : Type*} [TopologicalSpace X] {x : X} {p : FundamentalGroup X x}
    {γ : C(Circle, X)} (h : RepresentsLoop p γ) (b : H1 X) :
    loopPairing x b (Additive.ofMul (Abelianization.of p)) = degree γ b := by
  obtain ⟨u, rfl⟩ := cls_surjective b
  rw [loopPairing_cls, degree_cls, (Circle.representsLoop_iff _ _).1 (h.map u)]
  rfl

/-- Coordinates of the first homology of a closed surface are windings of maps to the circle, which
form a basis of the classes of such maps. -/
theorem exists_coordinates {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (x : S) : ∃ (E : Additive (Abelianization (FundamentalGroup S x)) ≃+ (Fin (2 * g) → ℤ))
      (b : Fin (2 * g) → H1 S), (∀ j z, loopPairing x (b j) z = E z j) ∧
        ∀ u : H1 S, u = ∑ j, loopPairing x u (E.symm (Pi.single j 1)) • b j := by
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have := hS.finrank_H1.1
  obtain ⟨E⟩ := hS.nonempty_addEquiv_abelianization_of_closed x
  choose b hb using fun j => exists_loopPairing_eq_of_rank x E (hS.finrank_H1.2.2 rfl).ge
    ((Pi.evalAddMonoidHom (fun _ => ℤ) j).comp E.toAddMonoidHom)
  have hb' : ∀ j z, loopPairing x (b j) z = E z j := fun j z => by rw [hb]; rfl
  refine ⟨E, b, hb', fun u => sub_eq_zero.1 (eq_zero_of_loopPairing_eq_zero x _ fun z => ?_)⟩
  obtain ⟨n, rfl⟩ := E.symm.surjective z
  have h1 : loopPairing x u (E.symm n) = ∑ j, n j * loopPairing x u (E.symm (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' n]
    simp only [map_sum, map_zsmul, smul_eq_mul]
  rw [map_sub, AddMonoidHom.sub_apply, map_sum, AddMonoidHom.finsetSum_apply, h1, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, AddMonoidHom.zsmul_apply, hb', AddEquiv.apply_symm_apply, smul_eq_mul, mul_comm]

variable {S : Type} [TopologicalSpace S] {g : ℕ} {K : Type*} [Field K]

/-- **The functional of a closed cochain** on the classes of the closed curves. -/
theorem exists_functional (hS : Surface.IsOfType S g 0 0) (φ : oneCocycles S K) :
    ∃ Φ : Dual K (H1 S →ₗ[ℤ] K), ∀ γ : C(Circle, S),
      φ.1 (ofPath (circleLoop γ)) = Φ (circleClass K γ) := by
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨E, b, hb, -⟩ := exists_coordinates hS x
  let θ : Additive (Abelianization (FundamentalGroup S x)) →+ K := MonoidHom.toAdditiveLeft
    (Abelianization.lift (AddMonoidHom.toMultiplicativeRight (loopHom x φ)))
  refine ⟨∑ j, θ (E.symm (Pi.single j 1)) • LinearMap.applyₗ' K (b j), fun γ => ?_⟩
  obtain ⟨p, hp⟩ := exists_representsLoop x γ
  rw [map_circleLoop φ hp]
  have h1 : ∀ z, θ z = ∑ j, θ (E.symm (Pi.single j 1)) * (E z j : K) := fun z => by
    obtain ⟨n, rfl⟩ := E.symm.surjective z
    conv_lhs => rw [pi_eq_sum_univ' n]
    simp only [map_sum, map_zsmul]
    simp only [zsmul_eq_mul, AddEquiv.apply_symm_apply, mul_comm]
  refine (h1 (Additive.ofMul (Abelianization.of p))).trans ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, ← hb, loopPairing_eq_degree hp]
  rfl

/-- **The cochain of a functional** on the classes of the closed curves. -/
theorem exists_oneCocycle (hS : Surface.IsOfType S g 0 0) (Φ : Dual K (H1 S →ₗ[ℤ] K)) :
    ∃ φ : oneCocycles S K, ∀ γ : C(Circle, S),
      φ.1 (ofPath (circleLoop γ)) = Φ (circleClass K γ) := by
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨E, b, hb, hbs⟩ := exists_coordinates hS x
  let lam : Fin (2 * g) → (H1 S →ₗ[ℤ] K) := fun j => ((Int.castAddHom K).comp
    ((loopPairing x).flip (E.symm (Pi.single j 1)))).toIntLinearMap
  have hΦ : ∀ f : H1 S →ₗ[ℤ] K, Φ f = ∑ j, f (b j) * Φ (lam j) := fun f => by
    have : f = ∑ j, f (b j) • lam j := LinearMap.ext fun u => by
      conv_lhs => rw [hbs u]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, zsmul_eq_mul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
      rfl
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, smul_eq_mul]
  let χ : Additive (Abelianization (FundamentalGroup S x)) →+ K := ∑ j,
    (AddMonoidHom.mulRight (Φ (lam j))).comp ((Int.castAddHom K).comp (loopPairing x (b j)))
  obtain ⟨φ, hφ⟩ := loopHomAddHom_surjective (A := K) x
    (χ.comp (MonoidHom.toAdditive Abelianization.of))
  refine ⟨φ, fun γ => ?_⟩
  obtain ⟨p, hp⟩ := exists_representsLoop x γ
  rw [map_circleLoop φ hp, hΦ]
  refine (DFunLike.congr_fun hφ (Additive.ofMul p)).trans ?_
  show χ (Additive.ofMul (Abelianization.of p)) = _
  simp only [χ, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (loopPairing x (b j) _ : K) * _ = _
  rw [loopPairing_eq_degree hp]
  rfl

end FloerTheory.CobordismDegree
