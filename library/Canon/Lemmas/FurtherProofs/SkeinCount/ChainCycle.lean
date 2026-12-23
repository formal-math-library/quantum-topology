/-
Linking numbers with a four-chain to which a closed chain is added.
-/
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedChain

/-!
# Linking numbers and closed chains

A closed chain that misses the Lagrangian may be added to a four-chain.  It adds its intersection
number with a surface to the linking number.

## Main definitions and results

* `Manifold.intersectionNumber_sumElim`: intersection numbers with a disjoint union.
* `SkeinCount.FourChain.addCycle`: the four-chain with a closed chain added.
* `SkeinCount.FourChain.linkingNumber_addCycle`: its linking numbers.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} [NeZero m]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) 1 W]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace m) Z] [IsManifold (𝓡∂ m) 1 Z]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  (oA : Orientation IA A) (oW : Orientation (𝓡∂ m) W) (oZ : Orientation (𝓡∂ m) Z)
  (oN : Orientation IN N) (u : A → N) (g : W → N) (f : Z → N)

open scoped Classical in
/-- The sign of a pair depends on the differentials and the orientations at its points only. -/
theorem intersectionSign_congr {V : Type*} [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace m) V] [IsManifold (𝓡∂ m) 1 V] {oV : Orientation (𝓡∂ m) V}
    {oW : Orientation (𝓡∂ m) W} {k : V → N} {g : W → N} {p : A} {q : V} {q' : W} (hq : k q = g q')
    (hd : ∀ v, (show EN from mfderiv (𝓡∂ m) IN k q v) = (show EN from mfderiv (𝓡∂ m) IN g q' v))
    (ho : (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m)) _ from oV.toFun q) = oW.toFun q') :
    intersectionSign oA oV oN u k p q = intersectionSign oA oW oN u g p q' := by
  have h1 : sumDeriv IA (𝓡∂ m) IN u k p q = sumDeriv IA (𝓡∂ m) IN u g p q' :=
    LinearMap.ext fun w => congrArg (_ + ·) (hd w.2)
  by_cases hc : u p = k q ∧ Function.Bijective (sumDeriv IA (𝓡∂ m) IN u k p q)
  · have hc' : u p = g q' ∧ Function.Bijective (sumDeriv IA (𝓡∂ m) IN u g p q') :=
      ⟨hc.1.trans hq, h1 ▸ hc.2⟩
    have he : LinearEquiv.ofBijective _ hc.2 = LinearEquiv.ofBijective _ hc'.2 :=
      LinearEquiv.ext fun w => LinearMap.congr_fun h1 w
    unfold intersectionSign
    rw [dif_pos hc, dif_pos hc']
    exact congrArg₂ (fun e z => if _root_.Orientation.congr e (_root_.Orientation.prod
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun p) z) =
      (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (u p)) then (1 : ℤ) else -1)
      he ho
  · unfold intersectionSign
    rw [dif_neg hc, dif_neg fun hc' => hc ⟨hc'.1.trans hq.symm, h1 ▸ hc'.2⟩]

/-- The signs of the intersections with the chain stay when a closed chain is added. -/
theorem intersectionSign_sumElim_inl (p : A) (q : W) :
    intersectionSign oA (oW.sum oZ) oN u (Sum.elim g f) p (Sum.inl q) =
      intersectionSign oA oW oN u g p q :=
  intersectionSign_congr oA oN u rfl (fun v => DFunLike.congr_fun
    (mfderiv_comp_inl (Sum.elim g f) q).symm v) rfl

/-- The signs of the intersections with the added chain. -/
theorem intersectionSign_sumElim_inr (p : A) (q : Z) :
    intersectionSign oA (oW.sum oZ) oN u (Sum.elim g f) p (Sum.inr q) =
      intersectionSign oA oZ oN u f p q :=
  intersectionSign_congr oA oN u rfl (fun v => DFunLike.congr_fun
    (mfderiv_comp_inr (Sum.elim g f) q).symm v) rfl

/-- The intersection number with a disjoint union is the sum of the intersection numbers. -/
theorem intersectionNumber_sumElim
    (hg : (Function.support fun p : A × W => intersectionSign oA oW oN u g p.1 p.2).Finite)
    (hf : (Function.support fun p : A × Z => intersectionSign oA oZ oN u f p.1 p.2).Finite) :
    intersectionNumber oA (oW.sum oZ) oN u (Sum.elim g f) =
      intersectionNumber oA oW oN u g + intersectionNumber oA oZ oN u f := by
  let F : (A × W) ⊕ (A × Z) → ℤ := Sum.elim (fun p => intersectionSign oA oW oN u g p.1 p.2)
    fun p => intersectionSign oA oZ oN u f p.1 p.2
  have hF : (Function.support F).Finite := by
    refine ((hg.image Sum.inl).union (hf.image Sum.inr)).subset ?_
    rintro (p | p) hp
    exacts [Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩]
  refine Eq.trans ?_ (finsum_sum_type F hF)
  refine finsum_eq_of_bijective (Equiv.prodSumDistrib A W Z) (Equiv.bijective _) ?_
  rintro ⟨p, q | q⟩
  exacts [intersectionSign_sumElim_inl oA oW oZ oN u g f p q,
    intersectionSign_sumElim_inr oA oW oZ oN u g f p q]

end Manifold

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m}
  (C : FourChain J i o v) {Z : Type} [TopologicalSpace Z] [T2Space Z]
  [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z]
  (hZ : (𝓡∂ 4).boundary Z = ∅) (oZ : Manifold.Orientation (𝓡∂ 4) Z) {f : Z → X}
  (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f) (hfp : IsProperMap f) (hfi : ∀ q, f q ∉ range i)

/-- The four-chain `C` with the closed chain `f` added, which misses the threefold. -/
def FourChain.addCycle : FourChain J i o v where
  __ := C.isFourChain.sumElim hZ oZ hf hfp hfi
  carrier := C.carrier ⊕ Z
  orientation := C.orientation.sum oZ
  toFun := Sum.elim C.toFun f
  edge := Sum.inl ∘ C.edge

variable {C oZ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}

/-- A surface is transverse to the chain with the closed chain if it is so to both of them. -/
theorem FourChain.IsTransverse.addCycle [IsManifold (𝓡∂ 2) ∞ S] (h : C.IsTransverse u)
    (hz : ∀ p ∈ (𝓡∂ 2).interior S, ∀ w, u p = f w →
      Function.Surjective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u f p w)) :
    (C.addCycle hZ oZ hf hfp hfi).IsTransverse u where
  contMDiff := h.contMDiff
  exists_linearIndependent := h.exists_linearIndependent
  notMem_range := h.notMem_range
  surjective_sumDeriv := by
    rintro p hp (w | w) hw
    · have h2 : Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u (Sum.elim C.toFun f) p (Sum.inl w) =
          Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u C.toFun p w := LinearMap.ext fun q =>
        congrArg (_ + ·) (DFunLike.congr_fun
          (Manifold.mfderiv_comp_inl (Sum.elim C.toFun f) w).symm q.2)
      exact h2 ▸ h.surjective_sumDeriv p hp w hw
    · have h2 : Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u (Sum.elim C.toFun f) p (Sum.inr w) =
          Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u f p w := LinearMap.ext fun q =>
        congrArg (_ + ·) (DFunLike.congr_fun
          (Manifold.mfderiv_comp_inr (Sum.elim C.toFun f) w).symm q.2)
      exact h2 ▸ hz p hp w hw

/-- A closed chain adds its intersection number with the surface to the linking number. -/
theorem FourChain.linkingNumber_addCycle [BorderedRiemannSurface S]
    (hJ : IsAlmostComplexStructure J)
    (h1 : (Function.support fun p : S × C.carrier => Manifold.intersectionSign
      (BorderedRiemannSurface.orientation S) C.orientation (almostComplexOrientation hJ) u C.toFun
        p.1 p.2).Finite)
    (h2 : (Function.support fun p : S × Z => Manifold.intersectionSign
      (BorderedRiemannSurface.orientation S) oZ (almostComplexOrientation hJ) u f p.1 p.2).Finite) :
    (C.addCycle hZ oZ hf hfp hfi).linkingNumber hJ u = C.linkingNumber hJ u +
      Manifold.intersectionNumber (BorderedRiemannSurface.orientation S) oZ
        (almostComplexOrientation hJ) u f :=
  Manifold.intersectionNumber_sumElim _ _ _ _ _ _ _ h1 h2

end SkeinCount
