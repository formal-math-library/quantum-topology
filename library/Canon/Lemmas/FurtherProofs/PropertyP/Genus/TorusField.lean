/-
The fields along the torus in products of a torus and a surface are parallel.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.OddTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RelatedFrame
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Fields along the torus

On the product of a torus and a framed surface the coordinate fields of the torus are parallel.  If
the frame of the torus does not turn, they are fields of the frame, and their flows lead to elements
of the group with anticommuting quaternions.

## Main results

* `FurtherProofs.PropertyP.isParallelField_torusPiece`: the fields are parallel.
* `FurtherProofs.PropertyP.isOddTorus_torusPiece`: they form an odd torus.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open Manifold.FlatTorus (torusFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}

/-- Derivatives along the frame of a torus which does not turn. -/
theorem frameDeriv_torusTangent_zero (f : FlatTorus 2 → V) (i : Fin 3) (q : FlatTorus 2) :
    frameDeriv (torusTangent 0) i f q =
      (Fin.cons 0 fun k => (2 : ℝ) • frameDeriv torusFrame k f q : Fin 3 → V) i := by
  refine (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, V) f q) (torusTangent_zero i q)).trans ?_
  refine Fin.cases (map_zero _) (fun k => ?_) i
  have h : (.single k 2 : EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • .single k 1 :=
    PiLp.ext fun i => by by_cases h : i = k <;> simp [h]
  exact (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, V) f q) h).trans
    (map_smul (mfderiv (𝓡 2) 𝓘(ℝ, V) f q) _ _)

/-- The fields of the frame of a torus which does not turn commute. -/
theorem frameDeriv_frameDeriv_torusTangent_zero {ψ : FlatTorus 2 → V}
    (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ ψ) (i j : Fin 3) (q : FlatTorus 2) :
    frameDeriv (torusTangent 0) i (frameDeriv (torusTangent 0) j ψ) q =
      frameDeriv (torusTangent 0) j (frameDeriv (torusTangent 0) i ψ) q := by
  have h1 : ∀ j, frameDeriv (torusTangent 0) j ψ =
      fun q => (Fin.cons 0 fun k => (2 : ℝ) • frameDeriv torusFrame k ψ q : Fin 3 → V) j := fun j =>
    funext (frameDeriv_torusTangent_zero ψ j)
  have h2 : ∀ i k,
      frameDeriv (torusTangent 0) i (fun q => (2 : ℝ) • frameDeriv torusFrame k ψ q) q =
        (Fin.cons 0 fun l => (2 : ℝ) • (2 : ℝ) • frameDeriv torusFrame l
          (frameDeriv torusFrame k ψ) q : Fin 3 → V) i := fun i k => by
    rw [frameDeriv_torusTangent_zero]
    refine Fin.cases rfl (fun l => ?_) i
    rw [Fin.cons_succ, Fin.cons_succ, frameDeriv_fun_smul _ _ mdifferentiableAt_const
      (((contMDiff_frameDeriv (Manifold.FlatTorus.contMDiff_torusFrame k) hψ) q).mdifferentiableAt
        (by simp)), frameDeriv_fun_const, zero_smul, add_zero]
  have h3 : ∀ k l, frameDeriv torusFrame l (frameDeriv torusFrame k ψ) q =
      frameDeriv torusFrame k (frameDeriv torusFrame l ψ) q := fun k l =>
    sub_eq_zero.1 ((frameDeriv_frameDeriv_sub Manifold.FlatTorus.isLocalFrameOn_torusFrame l k hψ
      q).trans (Finset.sum_eq_zero fun i _ => by
        rw [Manifold.FlatTorus.structureFunction_torusFrame, zero_smul]))
  rw [h1, h1]
  refine Fin.cases ?_ (fun k => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) i
  · rfl
  · simp only [Fin.cons_zero, Fin.cons_succ, frameDeriv_fun_const, h2]
  · simp only [Fin.cons_zero, Fin.cons_succ, frameDeriv_fun_const, h2]
  · simp only [Fin.cons_succ, h2, h3]

omit [T2Space P] [SigmaCompactSpace P] in
/-- The brackets of the normal and the fields along the torus vanish. -/
theorem structureFunction_torusTangent_zero (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ φ)
    (hφ' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) φ p)) (w : P × FlatTorus 2)
    (i j : Fin 3) (k : Fin 4) : structureFunction
      (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent 0)) i.succ j.succ k w = 0 := by
  obtain ⟨m, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := FlatTorus 2)
  have hn := isStableFrame_torusTangent 0
  have h0 : ∀ i k q, frameDeriv (torusTangent 0) i (torusNormal k) q = 0 := fun i k q =>
    frameDeriv_fun_const _ i _ q
  have h1 := structureFunction_stableFrame_succ hv hn hφ hφ' w i j
  refine Fin.cases h1.1 (fun k => ?_) k
  refine congrFun (hn.eq_zero_of_sum_smul_frameDeriv hψ' (r := w.2)
    (c := fun k => structureFunction (isLocalFrameOn_stableFrame hv hn) i.succ j.succ k.succ w)
      (h1.2.trans (by rw [h0, h0, sub_zero])) ?_) k
  have h2 := frameDeriv_frameDeriv_sub (isLocalFrameOn_stableFrame hv hn) i.succ j.succ
    (f := fun w : P × FlatTorus 2 => ψ w.2) (hψ.comp contMDiff_snd) w
  have h3 : ∀ k, frameDeriv (stableFrame v torusNormal (torusTangent 0)) k
      (fun w : P × FlatTorus 2 => ψ w.2) = fun w =>
        (Fin.cons 0 fun i => frameDeriv (torusTangent 0) i ψ w.2 :
          Fin 4 → EuclideanSpace ℝ (Fin m)) k := fun k =>
    funext fun w => frameDeriv_stableFrame_comp_snd ((hψ _).mdifferentiableAt (by simp)) k
  have h4 := fun i => (contMDiff_frameDeriv (hn.contMDiff_tangent i) hψ w.2).mdifferentiableAt
    (by simp)
  simp only [h3, Fin.sum_univ_succ (n := 3), Fin.cons_succ, Fin.cons_zero, smul_zero,
    zero_add] at h2
  rw [← h2, frameDeriv_stableFrame_comp_snd (h4 j), frameDeriv_stableFrame_comp_snd (h4 i),
    Fin.cons_succ, Fin.cons_succ, frameDeriv_frameDeriv_torusTangent_zero hψ, sub_self]

/-- **The fields along the torus are parallel** if the frame does not turn. -/
theorem isParallelField_torusPiece (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ φ)
    (hφ' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) φ p)) (k : Fin 2) :
    IsParallelField (torusPiece 0 hv).isLocalFrameOn k.succ.succ := by
  obtain ⟨m, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := FlatTorus 2)
  have hn := isStableFrame_torusTangent 0
  set he := isLocalFrameOn_stableFrame hv hn
  have h1 := structureFunction_torusTangent_zero hv hφ hφ'
  have hk : torusNormal k.succ = 0 := by
    funext q
    fin_cases k <;> rfl
  have h2 : ∀ i w, structureFunction he 0 k.succ.succ i w = 0 := fun i w => by
    rw [structureFunction_stableFrame_zero hv hn hφ hφ' hψ hψ' w k.succ i, hk, Pi.zero_apply,
      zero_mul]
  have h3 : ∀ i w, structureFunction he 0 i k.succ.succ w = 0 := fun i w => by
    refine Fin.cases ?_ (fun i => ?_) i
    · linarith [structureFunction_neg he 0 0 k.succ.succ w]
    · rw [structureFunction_stableFrame_zero hv hn hφ hφ' hψ hψ' w i k.succ.succ, Fin.cons_succ, hk,
        Pi.zero_apply, zero_mul, mul_zero]
  have h4 := fun (x : torusPiece 0 hv) => structureFunction_eq_of_mfderiv he
    (torusPiece 0 hv).isLocalFrameOn ((isLocalDiffeomorph_torusBase 0 hv).contMDiff x)
      (.of_forall fun y i => mfderiv_torusBase_frame 0 hv i y)
  refine ⟨fun i j x => (h4 x _ _ _).trans ?_, fun i j x => (h4 x _ _ _).trans ?_⟩
  · refine Fin.cases ?_ (fun i => h1 _ _ _ _) i
    rw [structureFunction_neg, h2, neg_zero]
  · refine Fin.cases (h3 j _) (fun i => Fin.cases ?_ (fun j => h1 _ _ _ _) j) i
    rw [structureFunction_neg, h3, neg_zero]

/-- **The translations of the torus are an odd torus** if the frame does not turn. -/
theorem isOddTorus_torusPiece [MeasurableSpace (torusPiece 0 hv)] [BorelSpace (torusPiece 0 hv)]
    (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ φ)
    (hφ' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) φ p)) :
    IsOddTorus (torusPiece 0 hv).isLocalFrameOn pairTwist (fun k => k.succ.succ) (fun _ => 1 / 2)
      fun k => Pi.mulSingle k (-1) where
  isParallelField := isParallelField_torusPiece hv hφ hφ'
  exists_isTranslation k := ⟨_, isTranslation_torusShift hv k⟩
  anticommute := isUnitPair_pairTwist.anticommute

end FurtherProofs.PropertyP
