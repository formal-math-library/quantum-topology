/-
The pairing of the lifts on a torus given by the folded cylinder.
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Gluing
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.HQFT.Cover.Theory

/-!
# The folded cylinder over the torus

The cylinder over the torus, folded so that both of its ends are incoming, is a cobordism from the
disjoint union of two tori to the empty surface: a reflection of the torus identifies the second
end, whose orientation is the opposite one, with the torus.  In the theory of lifts through a
covering map it pairs the lifts on the torus with themselves, and the basis of lifts is orthonormal.

## Main definitions and results

* `HQFT.Model.foldedTorus`, `HQFT.Model.foldedTorusUnion`: the cobordism and its incoming surface.
* `HQFT.Model.liftPairing`: the pairing, with `HQFT.Model.liftPairing_single`: lifts on the torus
  are orthonormal.
-/

open Set FieldTheoryResults.HQFTUnique DefectTQFT.SurfaceModel
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace HQFT.Model

universe v w

variable {X : Type v} [TopologicalSpace X] (x : X)

/-- The cylinder over the torus with a constant map, folded so that both ends are incoming. -/
def foldedTorus : XCobordism.{0} X x 2 := cap (torusX x).cylinderCobordism

/-- The reflection of the torus reverses its orientation. -/
theorem isPreserving_reflection :
    (torusX x).orientation.IsPreserving (torusX x).orientation.reverse
      Manifold.FlatTorus.reflection := fun q => by
  have hm : (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 2) (𝓡 2) Manifold.FlatTorus.reflection q) =
        Manifold.FlatTorus.latticeMap Manifold.FlatTorus.reflectionMatrix :=
    Manifold.FlatTorus.mfderiv_involutionDiffeo _ Manifold.FlatTorus.reflectionMatrix_mul_self q
  have h : LinearMap.det (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 2) (𝓡 2) Manifold.FlatTorus.reflection q).toLinearMap = -1 := by
    rw [hm, Manifold.FlatTorus.det_latticeMap]
    simp [Manifold.FlatTorus.reflectionMatrix, Matrix.det_fin_two]
  exact lt_of_lt_of_eq one_pos ((congrArg (fun r : ℝ => (((1 * -1 : ℤˣ) : ℤ) : ℝ) * r) h).trans
    (by simp)).symm

/-- The incoming surface of the folded cylinder is the disjoint union of two copies of the torus,
the second one included through the reflection. -/
def foldedTorusUnion : (torusX x).DisjointUnion (torusX x) (foldedTorus x).xBase₀ where
  i := Sum.inl
  j := Sum.inr ∘ Manifold.FlatTorus.reflection
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j :=
    isLocalDiffeomorph_comp isLocalDiffeomorph_inr Manifold.FlatTorus.reflection.isLocalDiffeomorph
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective.comp Manifold.FlatTorus.reflection.injective
  isPreserving_i := (torusX x).orientation.isPreserving_inl _
  isPreserving_j := ((torusX x).orientation.isPreserving_inr _).comp (isPreserving_reflection x)
    (fun m => (isLocalDiffeomorph_inr.contMDiff m).mdifferentiableAt (by simp))
    (Manifold.FlatTorus.reflection.mdifferentiable (by simp))
  isCompl_range := (Function.Surjective.range_comp Manifold.FlatTorus.reflection.surjective
    (Sum.inr : Manifold.FlatTorus 2 → Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) ▸
      isCompl_range_inl_range_inr
  basepoints := by
    have h : Manifold.FlatTorus.reflection 0 = 0 := by
      rw [← Manifold.FlatTorus.proj_zero]
      exact Manifold.FlatTorus.reflection_proj_zero
    have h' : Manifold.FlatTorus.reflection '' {0} = {0} := by rw [image_singleton, h]
    exact congrArg (fun s => Sum.inl '' {(0 : Manifold.FlatTorus 2)} ∪ s)
      ((congrArg (Sum.inr '' ·) h'.symm).trans (image_comp _ _ _).symm)
  charMap_i _ := rfl
  charMap_j _ := rfl

variable {x} {E : Type} [TopologicalSpace E] {p : C(E, X)}

/-- A lift of a constant map on a connected space is constant. -/
theorem Lifts.apply_eq_of_const (hp : IsCoveringMap p) {Z : Type} [TopologicalSpace Z]
    [PreconnectedSpace Z] {g : C(Z, X)} (hg : ∀ z, g z = x) (G : Lifts p g) (z z' : Z) :
    G.1 z = G.1 z' :=
  hp.const_of_comp G.1.continuous (fun s s' => by rw [G.2, G.2, hg, hg]) z z'

instance : PreconnectedSpace (torusX x).M :=
  inferInstanceAs (PreconnectedSpace (UnitAddTorus (Fin 2)))

instance : PreconnectedSpace (foldedTorus x).W :=
  (show Function.Surjective (torusX x).cylinderData.toDiffeomorph from
    (torusX x).cylinderData.toDiffeomorph.surjective).denseRange.preconnectedSpace
      (torusX x).cylinderData.toDiffeomorph.continuous

variable (p) (K : Type w) [CommRing K]

/-- The pairing of the free module on the lifts on the torus with itself given by the folded
cylinder. -/
def liftPairing :
    CoverSpace p K (torusX x) ⊗[K] CoverSpace p K (torusX x) →ₗ[K] K :=
  (coverUnitIso p K (foldedTorus x).xBase₁
      (inferInstanceAs (IsEmpty (emptyX X x 2).M))).toLinearMap ∘ₗ
    coverTau p K (foldedTorus x) ∘ₗ (coverTensorIso p K (foldedTorusUnion x)).symm.toLinearMap

variable {p K}

open Classical in
/-- **Lifts on the torus are orthonormal** for the pairing of the folded cylinder. -/
theorem liftPairing_single (hp : IsCoveringMap p) (a b : Lifts p (torusX x).charMap) (r : K) :
    liftPairing p K (Finsupp.single a 1 ⊗ₜ Finsupp.single b r) = if a = b then r else 0 := by
  let G₀ := (liftsProdEquiv p (foldedTorusUnion x)).symm (a, b)
  have h0 : liftsProdMap (foldedTorusUnion x) G₀ = (a, b) :=
    (liftsProdEquiv p (foldedTorusUnion x)).apply_symm_apply (a, b)
  have h1 : (coverTensorIso p K (foldedTorusUnion x)).symm
      (Finsupp.single a 1 ⊗ₜ Finsupp.single b r) = Finsupp.single G₀ r := by
    rw [LinearEquiv.symm_apply_eq, coverTensorIso_single, h0]
  have hc : ∀ (G : Lifts p (foldedTorus x).charMap) w w', G.1 w = G.1 w' :=
    Lifts.apply_eq_of_const hp (fun _ => rfl)
  have hG : ∀ G : Lifts p (foldedTorus x).charMap, G.res₀ = G₀ ↔
      ∀ w m, G.1 w = a.1 m ∧ G.1 w = b.1 m := by
    refine fun G => ⟨fun h w m => ?_, fun h => (liftsProdEquiv p (foldedTorusUnion x)).injective ?_⟩
    · have e := (congrArg (liftsProdMap (foldedTorusUnion x)) h).trans h0
      exact ⟨(hc G w _).trans (congrArg (fun c => c.1.1 m) e),
        (hc G w _).trans (congrArg (fun c => c.2.1 m) e)⟩
    · exact Eq.trans (Prod.ext (Lifts.ext fun m => (h _ m).1) (Lifts.ext fun m => (h _ m).2))
        h0.symm
  rw [liftPairing, LinearMap.comp_apply, LinearMap.comp_apply]
  refine (congrArg _ (congrArg _ h1)).trans ?_
  rw [coverTau_single, map_smul, coverTauVec]
  let o : (torusX x).M := (0 : Manifold.FlatTorus 2)
  split_ifs with hab
  · subst hab
    let G : Lifts p (foldedTorus x).charMap := ⟨ContinuousMap.const _ (a.1 o), fun _ => a.2 o⟩
    have hGa : G.res₀ = G₀ := (hG G).2 fun _ m =>
      ⟨Lifts.apply_eq_of_const hp (fun _ => rfl) a o m,
        Lifts.apply_eq_of_const hp (fun _ => rfl) a o m⟩
    rw [finsum_eq_single _ ⟨G, hGa⟩ fun G' hne => absurd (Subtype.ext (Lifts.ext fun w =>
      ((hG G'.1).1 G'.2 w o).1)) hne]
    refine (congrArg (r • ·) (coverUnitIso_single _ _ _ _)).trans ?_
    rw [smul_eq_mul, mul_one]
  · have : IsEmpty {G : Lifts p (foldedTorus x).charMap // G.res₀ = G₀} := ⟨fun G => hab <|
      Lifts.ext fun m => ((hG G.1).1 G.2 ((foldedTorus x).incl₀ (Sum.inl o)) m).1.symm.trans
        ((hG G.1).1 G.2 _ m).2⟩
    rw [finsum_of_isEmpty, map_zero, smul_zero]

/-- The pairing of the folded cylinder is the standard one. -/
theorem liftPairing_tmul (hp : IsCoveringMap p) (v w : CoverSpace p K (torusX x)) :
    liftPairing p K (v ⊗ₜ w) = v.sum fun a r => r * w a := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [TensorProduct.zero_tmul, map_zero, Finsupp.sum_zero_index]
  | add v v' h h' =>
    rw [TensorProduct.add_tmul, map_add, h, h', Finsupp.sum_add_index' (fun _ => zero_mul _)
      fun _ _ _ => add_mul _ _ _]
  | single a r =>
    rw [Finsupp.sum_single_index (zero_mul _), ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single,
      ← TensorProduct.smul_tmul', map_smul, smul_eq_mul, smul_eq_mul, mul_one]
    congr 1
    induction w using Finsupp.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, Finsupp.zero_apply]
    | add w w' h h' => rw [TensorProduct.tmul_add, map_add, h, h', Finsupp.add_apply]
    | single b s =>
      rw [liftPairing_single hp, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl

end HQFT.Model

end
