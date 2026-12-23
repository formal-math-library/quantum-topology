/-
The first homology of a surgery in terms of the meridians and the linking matrix.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The relations between the meridians

Let `M` be obtained from the 3-sphere by surgery on a framed link with the linking matrix `B`.  A
combination `∑ a i • μ i` of the classes of the meridians vanishes in the first homology of `M`
exactly when `a` is a combination of the rows of `B`.

## Main results

* `FurtherTheory.ChargeChern.sum_linkingMatrix_smul_meridian_eq_zero`
* `FurtherTheory.ChargeChern.exists_hom_meridian`: homomorphisms with given values.
* `FurtherTheory.ChargeChern.sum_smul_meridian_eq_zero_iff`
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology FundamentalGroup

noncomputable section

namespace FurtherTheory.ChargeChern

section Loops

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {G : Type*} [AddCommGroup G]

/-- Every closed curve is represented by an element of the fundamental group. -/
theorem exists_representsLoop (x : X) (c : C(Circle, X)) :
    ∃ g : FundamentalGroup X x, RepresentsLoop g c :=
  ⟨_, (representsLoop_mulEquivOfPath_iff (PathConnectedSpace.somePath (c 1) x)).2
    (representsLoop_fromPath (circleLoop c) c fun _ => rfl)⟩

/-- A homomorphism of first homology is a first cohomology class. -/
theorem exists_class_of_hom (f : (singularChainComplexB ℤ X).homology 1 →+ G) :
    ∃ w : singularCohomologyB ℤ X G 1, ∀ c : C(Circle, X),
      singularCohomologyB.evalLoop ℤ G (circleLoop c) w =
        f (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 (c.comp Circle.loopSimplex))) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine ⟨(singularCohomologyOneEquivHom ℤ X G x).symm
    (f.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x)), fun c => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop x c
  rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ hg, ← symm_loopChain,
    cycleClass_loopChain hg]
  erw [LinearEquiv.apply_symm_apply]
  rfl

/-- A first cohomology class is a homomorphism of first homology. -/
theorem exists_hom_of_class (w : singularCohomologyB ℤ X G 1) :
    ∃ f : (singularChainComplexB ℤ X).homology 1 →+ G, ∀ c : C(Circle, X),
      f (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 (c.comp Circle.loopSimplex))) =
        singularCohomologyB.evalLoop ℤ G (circleLoop c) w := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let e := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x
  refine ⟨(MonoidHom.toAdditiveLeft (Abelianization.lift
    (AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ X G x w)))).comp
      e.symm.toAddMonoidHom, fun c => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop x c
  rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ hg, ← symm_loopChain,
    cycleClass_loopChain hg, ← Hurewicz.hurewiczAddEquiv_apply]
  show MonoidHom.toAdditiveLeft _ (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  rfl

end Loops

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {μ : Fin n → C(stdSimplex ℝ (Fin 2), M)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The simplex of a meridian is that of the meridian circle. -/
theorem comp_loopSimplex_eq_meridian
    (hμ : ∀ j x, μ j x = φ (T j (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) {i : Fin n}
    {c : C(Circle, M)} (hc : ∀ z : Circle, c z = φ (T i (0, (z : ℂ)))) :
    c.comp Circle.loopSimplex = μ i :=
  ContinuousMap.ext fun x => (hc _).trans (hμ i x).symm

/-- The manifold obtained by surgery on a link of the 3-sphere is path connected. -/
theorem pathConnectedSpace_of_isSurgeryMap {p q : Fin n → ℤ}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q o φ) :
    PathConnectedSpace M := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hφ.1
  exact hφ.isOrientedDehnSurgery.pathConnectedSpace

/-- **The relations.**  The parallels of the link bound discs in the new solid tori. -/
theorem sum_linkingMatrix_smul_meridian_eq_zero
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
    (hμ : ∀ j x, μ j x = φ (T j (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) (j : Fin n) :
    ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i •
      cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ i)) = 0 := by
  have := pathConnectedSpace_of_isSurgeryMap hφ
  obtain ⟨w, hw⟩ := exists_class_of_hom (X := M) (AddMonoidHom.id _)
  exact hφ.sum_linkingMatrix_zsmul_eq_zero w _ (fun i c hc => by
    rw [hw, comp_loopSimplex_eq_meridian hμ hc]
    rfl) j

/-- **Homomorphisms with given values on the meridians**, for values that satisfy the relations. -/
theorem exists_hom_meridian
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
    (hμ : ∀ j x, μ j x = φ (T j (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))))
    {G : Type*} [AddCommGroup G] {β : Fin n → G}
    (hβ : ∀ j, ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i •
      β i = 0) :
    ∃ f : (singularChainComplexB ℤ M).homology 1 →+ G, ∀ i,
      f (cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ i))) = β i := by
  have := pathConnectedSpace_of_isSurgeryMap hφ
  obtain ⟨w, hw⟩ := hφ.exists_class_of_sum_linkingMatrix_eq_zero β hβ
  obtain ⟨f, hf⟩ := exists_hom_of_class w
  refine ⟨f, fun i => ?_⟩
  obtain ⟨ℓ, hℓ, -⟩ := T.exists_meridianCurve i
  let c : C(Circle, M) := ⟨fun z => φ (ℓ z), hφ.continuousOn.comp_continuous
    (continuous_subtype_val.comp ℓ.continuous) fun z => (ℓ z).2⟩
  have hc : ∀ z : Circle, c z = φ (T i (0, (z : ℂ))) := fun z => congrArg φ (hℓ z)
  rw [← comp_loopSimplex_eq_meridian hμ hc, hf, hw i c hc]

/-- **The combinations of the meridians that vanish** are those of the rows of the linking
matrix. -/
theorem sum_smul_meridian_eq_zero_iff
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
    (hμ : ∀ j x, μ j x = φ (T j (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))))
    (a : Fin n → ℤ) :
    ∑ i, a i • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ i)) = 0 ↔
      ∃ v : Fin n → ℤ, a = Matrix.vecMul v
        (L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1) := by
  set B := L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1
  constructor
  · intro h
    let q := QuotientAddGroup.mk' (AddMonoidHom.range (B.vecMulLinear.toAddMonoidHom))
    have hq : ∀ a : Fin n → ℤ, ∑ i, a i • q (Pi.single i 1) = q a := fun a => by
      simp_rw [← map_zsmul, ← map_sum]
      congr 1
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    obtain ⟨f, hf⟩ := exists_hom_meridian hφ hμ (β := fun i => q (Pi.single i 1)) fun j =>
      (hq (B j)).trans ((QuotientAddGroup.eq_zero_iff _).2 ⟨Pi.single j 1, by simp; rfl⟩)
    have h1 : q a = 0 := by
      rw [← hq, ← map_zero f, ← h, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hf i]; exact (map_zsmul f (a i) _).symm
    obtain ⟨v, hv⟩ := (QuotientAddGroup.eq_zero_iff _).1 h1
    exact ⟨v, hv.symm⟩
  · rintro ⟨v, rfl⟩
    have key : ∀ {G : Type} [AddCommGroup G] (m : Fin n → G), (∀ j, ∑ i, B j i • m i = 0) →
        ∑ i, Matrix.vecMul v B i • m i = 0 := fun m hm => by
      simp_rw [Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum, hm, smul_zero, Finset.sum_const_zero]
    exact key _ fun j => sum_linkingMatrix_smul_meridian_eq_zero hφ hμ j

end FurtherTheory.ChargeChern
