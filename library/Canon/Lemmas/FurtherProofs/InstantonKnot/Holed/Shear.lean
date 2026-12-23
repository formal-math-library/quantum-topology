/-
Shears of the product of a manifold and a torus.
-/
import Canon.Lemmas.Gauge.HalfTwistTorus.Group
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus

/-!
# Shears

A map `f` of a manifold to a torus translates the tori in their product.

## Main definition

* `FurtherProofs.InstantonKnot.torusShear`: the map.

## Main result

* `FurtherProofs.InstantonKnot.isPositive_torusShear`: it keeps the orientation.
-/

open scoped Manifold ContDiff
open Set Manifold
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of a translation of the torus. -/
theorem mfderiv_add_torus {d : ℕ} (a q : FlatTorus d) (v : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) (𝓡 d) (· + a) q v = v := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective a
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  have h1 : (· + FlatTorus.proj y) ∘ FlatTorus.proj = FlatTorus.proj ∘ (· + y) :=
    funext fun z => (FlatTorus.proj_add z y).symm
  have hp (z) : MDifferentiableAt (𝓡 d) (𝓡 d) FlatTorus.proj z :=
    (FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  have ht : MDifferentiableAt (𝓡 d) (𝓡 d) (· + FlatTorus.proj y) (FlatTorus.proj x) :=
    ((Gauge.HalfTwistTorus.contMDiff_add_torus d).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h2 : HasFDerivAt (· + y) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).add_const y
  have h3 := mfderiv_comp x ht (hp x)
  have h4 := mfderiv_comp x (hp (x + y)) h2.hasMFDerivAt.mdifferentiableAt
  rw [h1, h4, h2.hasMFDerivAt.mfderiv, FlatTorus.mfderiv_proj, FlatTorus.mfderiv_proj] at h3
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => L v) h3).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {m : ℕ} {f : B → FlatTorus 2}

/-- The torus over the point `x` is translated by `f x`. -/
def torusShear (hf : Continuous f) : B × FlatTorus 2 ≃ₜ B × FlatTorus 2 where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 + -f p.1)
  left_inv p := Prod.ext rfl (add_neg_cancel_right _ _)
  right_inv p := Prod.ext rfl (neg_add_cancel_right _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ} {c : Fin k → ℝ}

private theorem zero_eq_sum_smul (v : Fin k → V) (hc : ∀ l, c l = 0) : 0 = ∑ l, c l • v l := by
  simp [hc]

private theorem eq_sum_smul (i : Fin k) (v : Fin k → V)
    (hc : ∀ l, c l = (1 : Matrix (Fin k) (Fin k) ℝ) i l) : v i = ∑ l, c l • v l := by
  simp [hc, Matrix.one_apply]

private theorem exists_sum_smul_eq {v : Fin k → V} {A : Matrix (Fin k) (Fin k) ℝ}
    (hv : ⊤ ≤ Submodule.span ℝ (Set.range fun i => ∑ j, A i j • v j)) (w : V) :
    ∃ a : Fin k → ℝ, ∑ l, a l • v l = w := by
  have h : Submodule.span ℝ (Set.range fun i => ∑ j, A i j • v j) ≤
      Submodule.span ℝ (Set.range v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact SetLike.mem_coe.2 (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h (hv Submodule.mem_top))

end

private theorem exists_sum_squareTorus (q : FlatTorus 2) (w : TangentSpace (𝓡 2) q) :
    ∃ a : Fin 2 → ℝ, ∑ l, a l • squareTorus.frame l q = w := by
  obtain ⟨k, hk⟩ := squareTorus.exists_mem_source q
  exact exists_sum_smul_eq (v := fun l => squareTorus.frame l q) (A := squareTorus.turn k q)
    ((squareTorus.isLocalFrameOn k).generating hk) w

/-- **The shear keeps the orientation.** -/
theorem isPositive_torusShear (hf : ContMDiff I (𝓡 2) ∞ f) (T : MetricFrame I B m)
    {T' : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) (m + 2)}
    (hT : T'.frame = (T.prod squareTorus).frame) :
    T'.IsPositive (T.prod squareTorus) (torusShear hf.continuous).toOpenPartialHomeomorph := by
  have h1 {f : B → FlatTorus 2} (hf : ContMDiff I (𝓡 2) ∞ f) : ContMDiff (I.prod (𝓡 2)) (𝓡 2) ∞
      fun p : B × FlatTorus 2 => p.2 + f p.1 :=
    (Gauge.HalfTwistTorus.contMDiff_add_torus 2).comp (contMDiff_snd.prodMk (hf.comp contMDiff_fst))
  refine ⟨(contMDiff_fst.prodMk (h1 hf)).contMDiffOn, (contMDiff_fst.prodMk
    (h1 ((Gauge.HalfTwistTorus.contMDiff_neg_torus 2).comp hf))).contMDiffOn, fun p _ => ?_⟩
  have h2 : MDifferentiableAt (I.prod (𝓡 2)) (𝓡 2) (fun p : B × FlatTorus 2 => p.2 + f p.1) p :=
    (h1 hf).mdifferentiableAt (by simp)
  let D : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv I (𝓡 2) (fun x => p.2 + f x) p.1
  have h3 (v : E) (w : EuclideanSpace ℝ (Fin 2)) : mfderiv (I.prod (𝓡 2)) (I.prod (𝓡 2))
      (fun p : B × FlatTorus 2 => (p.1, p.2 + f p.1)) p ((v, w) : E × EuclideanSpace ℝ (Fin 2)) =
        ((v, D v + w) : E × EuclideanSpace ℝ (Fin 2)) := by
    rw [mfderiv_prodMk mdifferentiableAt_fst h2]
    refine Prod.ext ?_ ?_
    · exact congrArg (fun L : E × EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L (v, w)) mfderiv_fst
    · refine (mfderiv_prod_eq_add_apply (v := ((v, w) : E × EuclideanSpace ℝ (Fin 2))) h2).trans ?_
      exact congrArg (D v + ·) (mfderiv_add_torus (f p.1) p.2 w)
  choose a ha using exists_sum_squareTorus (p.2 + f p.1)
  let C : Matrix (Fin m) (Fin 2) ℝ :=
    .of fun i j => a (D (T.frame i p.1)) j
  let R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) C 0 1).reindex finSumFinEquiv finSumFinEquiv
  have h4 (i l : Fin m) : R (Fin.castAdd 2 i) (Fin.castAdd 2 l) =
      (1 : Matrix (Fin m) (Fin m) ℝ) i l := by simp [R]
  have h5 (i : Fin m) (l : Fin 2) : R (Fin.castAdd 2 i) (Fin.natAdd m l) = C i l := by simp [R]
  have h6 (j : Fin 2) (l : Fin m) : R (Fin.natAdd m j) (Fin.castAdd 2 l) = 0 := by simp [R]
  have h7 (j l : Fin 2) : R (Fin.natAdd m j) (Fin.natAdd m l) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) j l := by simp [R]
  refine ⟨R, ?_, fun i => congrFun (congrFun hT i) p ▸ Eq.trans ?_ (sum_smul_productFrame
    (e := T.frame) (e' := squareTorus.frame) (R i) (p.1, p.2 + f p.1)).symm⟩
  · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    simp
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · refine (congrArg (mfderiv _ _ _ p) (productFrame_castAdd _ _ i p)).trans ((h3 _ _).trans ?_)
    refine Prod.ext (eq_sum_smul i (fun l => (T.frame l p.1 : E)) (h4 i)) ?_
    refine (add_zero (D _)).trans ((ha (D (T.frame i p.1))).symm.trans ?_)
    exact Finset.sum_congr rfl fun l _ => congrArg (· • squareTorus.frame l _) (h5 i l).symm
  · refine (congrArg (mfderiv _ _ _ p) (productFrame_natAdd _ _ j p)).trans ((h3 _ _).trans ?_)
    refine Prod.ext (zero_eq_sum_smul (fun l => (T.frame l p.1 : E)) (h6 j)) ?_
    refine (congrArg (· + (squareTorus.frame j p.2 : EuclideanSpace ℝ (Fin 2)))
      (map_zero D)).trans ((zero_add _).trans ?_)
    exact eq_sum_smul j (fun l => (squareTorus.frame l p.2 : EuclideanSpace ℝ (Fin 2))) (h7 j)

end FurtherProofs.InstantonKnot
