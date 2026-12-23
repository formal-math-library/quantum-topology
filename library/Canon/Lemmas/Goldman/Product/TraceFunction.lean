/-
Trace functions on a smooth quotient of representations of a surface group.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Goldman.Product.CrossingCocycle
import Canon.Lemmas.Goldman.Product.Infinitesimal

/-!
# Trace functions

An invariant functional of the values at the elements of one conjugacy class of the fundamental
group is a function of the free homotopy class and of the class of the representation.  On a
smooth quotient it is smooth, and its differential at the class of a cocycle `u` is the functional
at `u γ * φ γ`.

## Main results

* `Goldman.exists_freeClassOf_loopClassOf_eq`: representatives of free classes.
* `Goldman.IsSmoothQuotient.exists_traceFunctions`: the smooth functions of the free classes.
* `Goldman.IsSmoothQuotient.mfderiv_traceFunction`: their differentials.
-/

open Set Filter Function LieGroup.ChartCalculus MulOpposite groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

section Classes

variable {S : Type} [TopologicalSpace S] {x : S}

/-- An element that represents a loop has its free class. -/
theorem freeClassOf_of_representsLoop {γ : (FundamentalGroup S x)ᵐᵒᵖ} {l : C(Circle, S)}
    (h : FundamentalGroup.RepresentsLoop γ.unop l) :
    freeClassOf (loopClassOf γ) = FreeLoopClass.mk l := by
  obtain ⟨L, ℓ, hL, hℓ, hh⟩ := FundamentalGroup.representsLoop_iff_exists_homotopic.1 h
  have hc : loopClassOf γ = Path.Homotopic.Quotient.mk L := by
    rw [loopClassOf, hL]
  rw [hc, ← mk_eq_freeClassOf L ℓ fun t => (hℓ t).symm]
  exact Quotient.sound hh

/-- In a path connected space every free class has a representative. -/
theorem exists_freeClassOf_loopClassOf_eq [PathConnectedSpace S] (x : S) (a : FreeLoopClass S) :
    ∃ γ : (FundamentalGroup S x)ᵐᵒᵖ, freeClassOf (loopClassOf γ) = a := by
  obtain ⟨p, a', rfl⟩ := exists_freeClassOf_eq a
  refine ⟨classElem (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x p)).trans a').trans
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x p)).symm), ?_⟩
  rw [loopClassOf_classElem, freeClassOf_conj]

/-- Elements with one free class are conjugate. -/
theorem exists_conj_of_freeClassOf_loopClassOf_eq {γ γ' : (FundamentalGroup S x)ᵐᵒᵖ}
    (h : freeClassOf (loopClassOf γ) = freeClassOf (loopClassOf γ')) :
    ∃ δ, γ' = δ * γ * δ⁻¹ := by
  obtain ⟨e, he⟩ := exists_conj_of_freeClassOf_eq h
  refine ⟨classElem e, ?_⟩
  rw [← classElem_loopClassOf γ', he, classElem_trans, classElem_trans, classElem_loopClassOf]
  rfl

end Classes

variable {𝕜 : Type} [RCLike 𝕜] {R : Type} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  [FiniteDimensional 𝕜 R] (τ : R →ₗ[𝕜] 𝕜) (hτ : ∀ a b, τ (a * b) = τ (b * a))
  {S : Type} [TopologicalSpace S] {x : S} {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M]
  [T2Space M]
  {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* Rˣ)} {p : U → M}
  {g : ℕ} (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) (B : R →L[𝕜] R →L[𝕜] 𝕜)
  (hB : ∀ (k : Rˣ) (a b : R), B (chartAd 𝓘(𝕜, R) k a) (chartAd 𝓘(𝕜, R) k b) = B a b)
  (hsym : ∀ a b : R, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, R) Rˣ (FundamentalGroup S x)ᵐᵒᵖ)
  (hp : IsSmoothQuotient 𝓘(𝕜, R) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p)

include e B hB hsym hnd hUW hp hτ in
/-- **The trace functions**: smooth functions of the free classes whose value at the class of a
representation is the functional of its value at any representative. -/
theorem IsSmoothQuotient.exists_traceFunctions [PathConnectedSpace S] :
    ∃ f : FreeLoopClass S → M → 𝕜,
      (∀ a, ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) ∞ (f a)) ∧
      ∀ (φ : U) γ, f (freeClassOf (loopClassOf γ)) (p φ) = τ (φ.1 γ : R) := by
  choose rep hrep using fun a => exists_freeClassOf_loopClassOf_eq x a
  have hinv : ∀ (k a : Rˣ), τ ((k * a * k⁻¹ : Rˣ) : R) = τ (a : R) := fun k a => by
    rw [Units.val_mul, hτ, ← Units.val_mul, show k⁻¹ * (k * a) = a by group]
  let sec := surjInv hp.surjective
  have hwd : ∀ (φ : U) (a : FreeLoopClass S),
      τ ((sec (p φ)).1 (rep a) : R) = τ (φ.1 (rep a) : R) := fun φ a => by
    obtain ⟨k, hk⟩ := (hp.eq_iff φ (sec (p φ))).1 (surjInv_eq hp.surjective (p φ)).symm
    rw [← DFunLike.congr_fun hk (rep a)]
    exact hinv k (φ.1 (rep a))
  refine ⟨fun a m => τ ((sec m).1 (rep a) : R), fun a m => ?_, fun φ γ => ?_⟩
  · obtain ⟨s, hs⟩ := hp.exists_localSection e B hB hsym hnd hUW m
    refine (contMDiffAt_iff_source.2 (ContMDiffAt.contMDiffWithinAt ?_))
    refine ((τ.toContinuousLinearMap.contMDiff.contMDiffAt).comp _
      ((Units.contMDiff_val (𝕜 := 𝕜) (n := ∞)).contMDiffAt.comp _
        (hs.self_of_nhds.1 (rep a)))).congr_of_eventuallyEq ?_
    filter_upwards [hs] with y hy
    show τ ((sec ((extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m).symm y)).1 (rep a) : R) = _
    rw [← hy.2]
    exact hwd (s y) a
  · show τ ((sec (p φ)).1 (rep (freeClassOf (loopClassOf γ))) : R) = _
    rw [hwd]
    obtain ⟨δ, hδ⟩ := exists_conj_of_freeClassOf_loopClassOf_eq
      (hrep (freeClassOf (loopClassOf γ)))
    conv_rhs => rw [hδ, map_mul, map_mul, map_inv]
    exact (hinv _ _).symm

include e B hB hsym hnd hUW hp in
/-- The projection of a smooth family is smooth. -/
theorem IsSmoothQuotient.contMDiffAt_proj {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {ρ : P → U} {y : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, R) ∞ (fun q => (ρ q).1 γ) y) :
    ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ (fun q => p (ρ q)) y := by
  obtain ⟨n, V, ψ, z, hψ, hz⟩ := hp.exists_parametrization e B hB hsym hnd hUW (ρ y)
  exact (hp.mfderiv_proj_eq e hψ hρ z hz.symm).1

include e B hB hsym hnd hUW hp in
/-- **The differential of a trace function** along a curve of representations. -/
theorem IsSmoothQuotient.mfderiv_traceFunction {f : M → 𝕜}
    (hf : ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) ∞ f)
    (γ : (FundamentalGroup S x)ᵐᵒᵖ) (hval : ∀ φ : U, f (p φ) = τ (φ.1 γ : R)) (c : 𝕜 → U)
    (hc : ∀ δ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, R) ∞ (fun t => (c t).1 δ) 0) :
    mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, 𝕜) f (p (c 0))
        (mfderiv 𝓘(𝕜, 𝕜) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun t => p (c t)) 0 (1 : 𝕜)) =
      τ (@id R (velocity 𝓘(𝕜, R) (fun t => (c t).1) γ) * ((c 0).1 γ : R)) := by
  have hd := (τ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : 𝕜)
    (hasDerivAt_units_curve (c := fun t => (c t).1) γ (hc γ))).deriv
  have hpc := hp.contMDiffAt_proj e B hB hsym hnd hUW hc
  have hcomp := mfderiv_comp_apply (I'' := 𝓘(𝕜, 𝕜)) (0 : 𝕜) (g := f) (f := fun t => p (c t))
    ((hf (p (c 0))).mdifferentiableAt (by simp)) (hpc.mdifferentiableAt (by simp)) (1 : 𝕜)
  refine hcomp.symm.trans (Eq.trans ?_ hd)
  rw [mfderiv_eq_fderiv, show f ∘ (fun t => p (c t)) = fun t => τ ((c t).1 γ : R) from
    funext fun t => hval (c t)]
  rfl

end Goldman
