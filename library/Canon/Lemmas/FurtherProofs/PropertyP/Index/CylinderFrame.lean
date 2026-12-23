/-
The frame of a cylinder over a three-manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The frame of a cylinder

The cylinder `ℝ × N` over a three-manifold with a frame `f` has the frame of the derivative of the
time and the fields of `f`.

## Main results

* `FurtherProofs.PropertyP.frameDeriv_cylinderFrame_zero`,
  `FurtherProofs.PropertyP.frameDeriv_cylinderFrame_succ`: derivatives of functions.
* `FurtherProofs.PropertyP.mfderiv_prodMap_cylinderFrame`: maps between cylinders.
* `FurtherProofs.PropertyP.structureFunction_cylinderFrame_eq_zero`,
  `FurtherProofs.PropertyP.structureFunction_cylinderFrame_succ`: the structure functions.
* `FurtherProofs.PropertyP.frameDivergence_cylinderFrame`: the divergences.
-/

open scoped Manifold ContDiff
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {f : Fin 3 → (y : N) → TangentSpace I y} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : ℝ × N → V} {p : ℝ × N}

/-- The derivative of a function on a cylinder in the direction of time. -/
theorem frameDeriv_cylinderFrame_zero (hu : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) u p) :
    frameDeriv (cylinderFrame f) 0 u p = deriv (fun s => u (s, p.2)) p.1 := by
  rw [frameDeriv, mfderiv_prod_eq_add_apply hu]
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun z => u (z, p.2)) p.1 (1 : ℝ) +
    mfderiv I 𝓘(ℝ, V) (fun z => u (p.1, z)) p.2 0 = _
  rw [map_zero, add_zero, mfderiv_eq_fderiv]
  rfl

/-- The derivatives in the directions of the slices. -/
theorem frameDeriv_cylinderFrame_succ (hu : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) u p)
    (i : Fin 3) :
    frameDeriv (cylinderFrame f) i.succ u p = frameDeriv f i (fun y => u (p.1, y)) p.2 := by
  rw [frameDeriv, mfderiv_prod_eq_add_apply hu]
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun z => u (z, p.2)) p.1 (0 : ℝ) = 0 :=
    map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun z => u (z, p.2)) p.1)
  exact (congrArg (· + _) h).trans (zero_add _)

/-- A map of the times with derivative one and a map of the slices which preserves the frame
preserve the frame of the cylinder. -/
theorem mfderiv_prodMap_cylinderFrame {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N' : Type*}
    [TopologicalSpace N'] [ChartedSpace H' N'] {f' : Fin 3 → (y : N') → TangentSpace J y}
    {g : ℝ → ℝ} {φ : N → N'} (hg : HasDerivAt g 1 p.1) (hφ : MDifferentiableAt I J φ p.2)
    (h : ∀ i, mfderiv I J φ p.2 (f i p.2) = f' i (φ p.2)) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (Prod.map g φ) p (cylinderFrame f i p) =
      cylinderFrame f' i (Prod.map g φ p) := by
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (Prod.map g φ) p = _ :=
    mfderiv_prodMap (p := p) hg.differentiableAt.mdifferentiableAt hφ
  have h2 (v : ℝ) : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g p.1 : ℝ →L[ℝ] ℝ) v = v := by
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    exact mul_one v
  refine (DFunLike.congr_fun h1 _).trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (h2 1) (map_zero (mfderiv I J φ p.2))
  · exact Prod.ext (h2 0) (h i)

variable [IsManifold I ∞ N] [FiniteDimensional ℝ E] [BoundarylessManifold I N]

omit [IsManifold I ∞ N] [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- Functions of the slices do not depend on the time. -/
theorem frameDeriv_cylinderFrame_comp_snd {w : N → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (i : Fin 4) :
    frameDeriv (cylinderFrame f) i (fun p : ℝ × N => w p.2) =
      Fin.cases (motive := fun _ => ℝ × N → V) 0 (fun i p => frameDeriv f i w p.2) i := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ fun p : ℝ × N => w p.2 := hw.comp contMDiff_snd
  have h : ∀ p : ℝ × N, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) (fun p : ℝ × N => w p.2) p :=
    fun p => (h0 p).mdifferentiableAt (by simp)
  funext p
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [frameDeriv_cylinderFrame_zero (h p)]
    exact deriv_const p.1 (w p.2)
  · exact frameDeriv_cylinderFrame_succ (h p) i

omit [IsManifold I ∞ N] [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- The derivatives of the time. -/
theorem frameDeriv_cylinderFrame_fst (i : Fin 4) (p : ℝ × N) :
    frameDeriv (cylinderFrame f) i Prod.fst p = if i = 0 then 1 else 0 := by
  have h : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst p :=
    (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I) (n := ∞) p).mdifferentiableAt (by simp)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [frameDeriv_cylinderFrame_zero h, if_pos rfl]
    exact deriv_id _
  · rw [frameDeriv_cylinderFrame_succ h, if_neg (Fin.succ_ne_zero i), frameDeriv, mfderiv_const]
    rfl

variable [T2Space N] [CompactSpace N] (hf : IsLocalFrameOn I E ∞ f univ)

omit [BoundarylessManifold I N] in
include hf in
/-- Coefficients in a frame are determined by the derivatives of functions. -/
theorem eq_zero_of_sum_smul_frameDeriv {c : Fin 3 → ℝ} {y : N}
    (h : ∀ (n : ℕ) (w : N → EuclideanSpace ℝ (Fin n)), ContMDiff I (𝓡 n) ∞ w →
      ∑ k, c k • frameDeriv f k w y = 0) : c = 0 := by
  obtain ⟨n, w, hw, -, hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := N)
  have h1 : mfderiv I (𝓡 n) w y (∑ k, c k • f k y) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact h n w hw
  have h2 := hi y (h1.trans (map_zero _).symm)
  exact funext (Fintype.linearIndependent_iff.1 (hf.linearIndependent (mem_univ y)) _ h2)

omit [T2Space N] [CompactSpace N] in
/-- The commutators of the fields of the slices on functions of the slices. -/
theorem sum_structureFunction_cylinderFrame {w : N → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (i j : Fin 4) (p : ℝ × N) :
    ∑ k : Fin 3, structureFunction (isLocalFrameOn_cylinderFrame hf) i j k.succ p •
        frameDeriv f k w p.2 =
      Fin.cases (motive := fun _ => V) 0 (fun i => Fin.cases (motive := fun _ => V) 0 (fun j =>
        ∑ k, structureFunction hf i j k p.2 • frameDeriv f k w p.2) j) i := by
  have hd : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv f i w) := fun i =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (hf.contMDiffOn i)) hw
  have h0 : ∀ i (p : ℝ × N), frameDeriv (cylinderFrame f) i (0 : ℝ × N → V) p = 0 := fun i p =>
    frameDeriv_fun_const _ _ (0 : V) p
  have h := frameDeriv_frameDeriv_sub (isLocalFrameOn_cylinderFrame hf) i j
    (f := fun p : ℝ × N => w p.2) (hw.comp contMDiff_snd) p
  rw [Fin.sum_univ_succ] at h
  simp only [frameDeriv_cylinderFrame_comp_snd hw, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
    smul_zero, zero_add] at h
  rw [← h]
  clear h
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cases_zero, h0, sub_zero]
    · simp only [Fin.cases_zero, Fin.cases_succ, h0, sub_zero]
      rw [frameDeriv_cylinderFrame_comp_snd (hd j)]
      rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cases_zero, Fin.cases_succ, h0, zero_sub]
      rw [frameDeriv_cylinderFrame_comp_snd (hd i)]
      exact neg_zero
    · simp only [Fin.cases_succ]
      rw [frameDeriv_cylinderFrame_comp_snd (hd j), frameDeriv_cylinderFrame_comp_snd (hd i)]
      exact frameDeriv_frameDeriv_sub hf i j hw p.2

omit [T2Space N] [CompactSpace N] in
/-- The brackets have no component in the direction of time. -/
theorem structureFunction_cylinderFrame_time (i j : Fin 4) (p : ℝ × N) :
    structureFunction (isLocalFrameOn_cylinderFrame hf) i j 0 p = 0 := by
  have h := frameDeriv_frameDeriv_sub (isLocalFrameOn_cylinderFrame hf) i j
    (f := (Prod.fst : ℝ × N → ℝ)) contMDiff_fst p
  have h1 : ∀ i, frameDeriv (cylinderFrame f) i (Prod.fst : ℝ × N → ℝ) = fun _ =>
      if i = 0 then 1 else 0 := fun i => funext fun p => frameDeriv_cylinderFrame_fst i p
  simp only [h1, frameDeriv_fun_const, sub_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h.symm

/-- **The structure functions of a cylinder** vanish if one of the fields is that of the time. -/
theorem structureFunction_cylinderFrame_eq_zero {i j : Fin 4} (h : i = 0 ∨ j = 0) (k : Fin 4)
    (p : ℝ × N) : structureFunction (isLocalFrameOn_cylinderFrame hf) i j k p = 0 := by
  refine Fin.cases (structureFunction_cylinderFrame_time hf i j p) (fun k => ?_) k
  refine congrFun (eq_zero_of_sum_smul_frameDeriv hf (y := p.2) (c := fun k : Fin 3 =>
    structureFunction (isLocalFrameOn_cylinderFrame hf) i j k.succ p) fun n w hw => ?_) k
  rw [sum_structureFunction_cylinderFrame hf hw]
  rcases h with rfl | rfl
  · rfl
  · exact Fin.cases rfl (fun _ => rfl) i

/-- **The structure functions of a cylinder** are those of the slices. -/
theorem structureFunction_cylinderFrame_succ (i j k : Fin 3) (p : ℝ × N) :
    structureFunction (isLocalFrameOn_cylinderFrame hf) i.succ j.succ k.succ p =
      structureFunction hf i j k p.2 := by
  refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_smul_frameDeriv hf (y := p.2) (c := fun k =>
    structureFunction (isLocalFrameOn_cylinderFrame hf) i.succ j.succ k.succ p -
      structureFunction hf i j k p.2) fun n w hw => ?_) k)
  simp only [sub_smul, Finset.sum_sub_distrib]
  rw [sum_structureFunction_cylinderFrame hf hw]
  exact sub_self _

/-- The divergences of the fields of a cylinder. -/
theorem frameDivergence_cylinderFrame (i : Fin 4) (p : ℝ × N) :
    frameDivergence (isLocalFrameOn_cylinderFrame hf) i p =
      Fin.cases (motive := fun _ => ℝ) 0 (fun i => frameDivergence hf i p.2) i := by
  refine Fin.cases (Finset.sum_eq_zero fun j _ => ?_) (fun i => ?_) i
  · exact structureFunction_cylinderFrame_eq_zero hf (Or.inr rfl) j p
  · rw [frameDivergence, Fin.sum_univ_succ, structureFunction_cylinderFrame_eq_zero hf (Or.inl rfl),
      zero_add]
    exact Finset.sum_congr rfl fun j _ => structureFunction_cylinderFrame_succ hf j i j p

end FurtherProofs.PropertyP
