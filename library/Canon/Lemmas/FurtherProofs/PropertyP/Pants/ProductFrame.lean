/-
The product of a framed surface and a closed surface, with its parallel complex structure.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.ParallelField
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# The product of a framed surface and a surface with a stable frame

A closed oriented surface `R` need not have a frame, but the sum of its tangent bundle and a trivial
line bundle has one: three functions `n i` and three vector fields `u i`.  With a frame `p` of
another surface `P` they give a frame of the four-manifold `P × R`, whose metric is the product of
the metrics in which the two frames are orthonormal.

The functions `n i` are the components of the vector `p 1` in this frame.  As an imaginary
quaternion they are a self-dual form, the sum of the two area forms, up to the choice of frame, so
that it is parallel: this is the complex structure of the product.

## Main definitions

* `FurtherProofs.PropertyP.IsStableFrame n u`: the functions and fields on the second surface.
* `FurtherProofs.PropertyP.stableFrame p n u`: the frame of the product.
* `FurtherProofs.PropertyP.normalField n`: the complex structure.

## Main results

* `FurtherProofs.PropertyP.frameLeviCivitaCoeff_stableFrame`: the Levi-Civita connection.
* `FurtherProofs.PropertyP.leftCommutator_normalField`: the complex structure commutes with the
  part of order zero of the deformation operator.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Stable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  [IsManifold J ∞ R]

/-- The functions `n i` and the vector fields `u i` on a surface are an orthonormal frame of the sum
of a trivial line bundle and the tangent bundle, for some metric of the surface. -/
structure IsStableFrame (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace J r) : Prop where
  contMDiff_normal (i : Fin 3) : ContMDiff J 𝓘(ℝ) ∞ (n i)
  contMDiff_tangent (i : Fin 3) :
    ContMDiff J J.tangent ∞ fun r => (⟨r, u i r⟩ : TangentBundle J R)
  sum_mul_self (r : R) : ∑ i, n i r * n i r = 1
  sum_smul (r : R) : ∑ i, n i r • u i r = 0
  eq_zero (r : R) (c : Fin 3 → ℝ) : ∑ i, c i * n i r = 0 → ∑ i, c i • u i r = 0 → c = 0
  exists_eq (r : R) (v : TangentSpace J r) : ∃ c : Fin 3 → ℝ, ∑ i, c i • u i r = v

end Stable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r}

/-- The frame of the product of a framed surface and a surface with a stable frame. -/
def stableFrame (p : Fin 2 → (z : P) → TangentSpace I z) (n : Fin 3 → R → ℝ)
    (u : Fin 3 → (r : R) → TangentSpace J r) : Fin 4 → (w : P × R) → TangentSpace (I.prod J) w :=
  Fin.cons (fun w => ((p 0 w.1, 0) : E × E')) fun i w => ((n i w.2 • p 1 w.1, u i w.2) : E × E')

omit [IsManifold I ∞ P] [IsManifold J ∞ R] in
/-- Combinations of the fields of the frame. -/
theorem sum_smul_stableFrame (c : Fin 4 → ℝ) (w : P × R) : ∑ k, c k • stableFrame p n u k w =
    ((c 0 • p 0 w.1 + (∑ i : Fin 3, c i.succ * n i w.2) • p 1 w.1,
      ∑ i : Fin 3, c i.succ • u i w.2) : E × E') := by
  have h : ∀ (x y : E) (v : Fin 3 → E') (a : Fin 3 → ℝ),
      ∑ k, c k • (Fin.cons (x, 0) fun i => (a i • y, v i) : Fin 4 → E × E') k =
        (c 0 • x + (∑ i : Fin 3, c i.succ * a i) • y, ∑ i : Fin 3, c i.succ • v i) :=
    fun x y v a => by
      rw [Fin.sum_univ_succ]
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, Finset.sum_smul, mul_smul]
      · simp [Prod.snd_sum]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (h (p 0 w.1) (p 1 w.1) (fun i => u i w.2) fun i => n i w.2)
  exact Fin.cases rfl (fun i => rfl) k

variable (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)
include hp hn

/-- The frame of the product is smooth. -/
theorem contMDiff_stableFrame (k : Fin 4) : ContMDiff (I.prod J) (I.prod J).tangent ∞
    fun w => (⟨w, stableFrame p n u k w⟩ : TangentBundle (I.prod J) (P × R)) := by
  have h1 : ∀ i, ContMDiff (I.prod J) (I.prod J).tangent ∞ fun w : P × R =>
      (⟨w, ((p i w.1, 0) : E × E')⟩ : TangentBundle (I.prod J) (P × R)) := fun i => by
    have h2 : ContMDiff I I.tangent ∞ fun z => (⟨z, p i z⟩ : TangentBundle I P) :=
      contMDiffOn_univ.1 (hp.contMDiffOn i)
    exact contMDiff_equivTangentBundleProd_symm.comp ((h2.comp contMDiff_fst).prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace J (M := R))).comp contMDiff_snd))
  refine Fin.cases (h1 0) (fun i => ?_) k
  have h2 : ContMDiff (I.prod J) (I.prod J).tangent ∞ fun w : P × R =>
      (⟨w, ((0, u i w.2) : E × E')⟩ : TangentBundle (I.prod J) (P × R)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := P))).comp contMDiff_fst).prodMk
        ((hn.contMDiff_tangent i).comp contMDiff_snd))
  refine (((hn.contMDiff_normal i).comp contMDiff_snd).smul_section (h1 1)).add_section h2 |>.congr
    fun w => ?_
  refine congrArg (Bundle.TotalSpace.mk w) ?_
  exact Prod.ext (add_zero _).symm ((congrArg (· + u i w.2) (smul_zero _)).trans (zero_add _)).symm

/-- **The frame of the product.** -/
theorem isLocalFrameOn_stableFrame :
    IsLocalFrameOn (I.prod J) (E × E') ∞ (stableFrame p n u) univ where
  linearIndependent {w} _ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := (sum_smul_stableFrame (p := p) (n := n) (u := u) c w).symm.trans hc
    have h2 := Fintype.linearIndependent_iff.1 (hp.linearIndependent (mem_univ w.1))
      ![c 0, ∑ i : Fin 3, c i.succ * n i w.2]
      ((Fin.sum_univ_two _).trans (congrArg Prod.fst h1))
    have h3 := hn.eq_zero w.2 (fun i => c i.succ) (h2 1) (congrArg Prod.snd h1)
    exact Fin.cases (h2 0) fun i => congrFun h3 i
  generating {w} _ := by
    rintro ⟨v, v'⟩ -
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hp.generating (mem_univ w.1) (Submodule.mem_top (x := (v : TangentSpace I w.1))))
    obtain ⟨c, hc⟩ := hn.exists_eq w.2 v'
    set t := a 1 - ∑ i, c i * n i w.2
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨Fin.cons (a 0) fun i => c i + t * n i w.2, (sum_smul_stableFrame _ w).trans ?_⟩
    refine Prod.ext ?_ ?_
    · rw [Fin.sum_univ_two] at ha
      simp only [Fin.cons_zero, Fin.cons_succ, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum, hn.sum_mul_self, mul_one, t, add_sub_cancel]
      exact ha
    · have h : ∀ v : Fin 3 → E', ∑ i, n i w.2 • v i = 0 →
          ∑ i, (c i + t * n i w.2) • v i = ∑ i, c i • v i := fun v hv => by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hv, smul_zero,
          add_zero]
      exact (h _ (hn.sum_smul w.2)).trans hc
  contMDiffOn k := (contMDiff_stableFrame hp hn k).contMDiffOn

omit hp hn [IsManifold I ∞ P] [IsManifold J ∞ R] in
/-- The derivatives of functions of the first factor. -/
theorem frameDeriv_stableFrame_comp_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : P → V} {w : P × R} (hf : MDifferentiableAt I 𝓘(ℝ, V) f w.1) (k : Fin 4) :
    frameDeriv (stableFrame p n u) k (fun w => f w.1) w =
      (Fin.cons (frameDeriv p 0 f w.1) fun i => n i w.2 • frameDeriv p 1 f w.1 :
        Fin 4 → V) k := by
  have h1 : HasMFDerivAt (I.prod J) 𝓘(ℝ, V) (f ∘ Prod.fst) w _ :=
    hf.hasMFDerivAt.comp w (hasMFDerivAt_fst (I := I) (I' := J) w)
  have h2 : ∀ v : E × E', mfderiv (I.prod J) 𝓘(ℝ, V) (f ∘ Prod.fst) w v =
      mfderiv I 𝓘(ℝ, V) f w.1 v.1 := fun v =>
    congrArg (fun L : E × E' →L[ℝ] V => L v) h1.mfderiv
  refine Fin.cases (h2 _) (fun i => ?_) k
  exact (h2 _).trans (map_smul (mfderiv I 𝓘(ℝ, V) f w.1) _ _)

omit hp hn [IsManifold I ∞ P] [IsManifold J ∞ R] in
/-- The derivatives of functions of the second factor. -/
theorem frameDeriv_stableFrame_comp_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : R → V} {w : P × R} (hf : MDifferentiableAt J 𝓘(ℝ, V) f w.2) (k : Fin 4) :
    frameDeriv (stableFrame p n u) k (fun w => f w.2) w =
      (Fin.cons 0 fun i => frameDeriv u i f w.2 : Fin 4 → V) k := by
  have h1 : HasMFDerivAt (I.prod J) 𝓘(ℝ, V) (f ∘ Prod.snd) w _ :=
    hf.hasMFDerivAt.comp w (hasMFDerivAt_snd (I := I) (I' := J) w)
  have h2 : ∀ v : E × E', mfderiv (I.prod J) 𝓘(ℝ, V) (f ∘ Prod.snd) w v =
      mfderiv J 𝓘(ℝ, V) f w.2 v.2 := fun v =>
    congrArg (fun L : E × E' →L[ℝ] V => L v) h1.mfderiv
  exact Fin.cases ((h2 _).trans (map_zero _)) (fun i => h2 _) k

section Structure

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [BoundarylessManifold I P]
  [BoundarylessManifold J R] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ψ : R → V'}
  (hψ : ContMDiff J 𝓘(ℝ, V') ∞ ψ) (hψ' : ∀ r, Function.Injective (mfderiv J 𝓘(ℝ, V') ψ r))

omit [IsManifold I ∞ P] [BoundarylessManifold I P] [FiniteDimensional ℝ E] hp
  [BoundarylessManifold J R] [FiniteDimensional ℝ E'] in
/-- The normal has constant length. -/
theorem IsStableFrame.sum_mul_frameDeriv (i : Fin 3) (r : R) :
    ∑ k, n k r * frameDeriv u i (n k) r = 0 := by
  have hd : ∀ k, MDifferentiableAt J 𝓘(ℝ) (n k) r := fun k =>
    (hn.contMDiff_normal k).mdifferentiableAt (by simp)
  have h1 : frameDeriv u i (fun r => ∑ k, n k r • n k r) r = 0 := by
    simp only [smul_eq_mul, hn.sum_mul_self, frameDeriv_fun_const]
  rw [frameDeriv_finsetSum (f := fun k r => n k r • n k r) u i Finset.univ
    fun k _ => (hd k).smul (hd k)] at h1
  have h3 : ∀ k, frameDeriv u i (fun r => n k r • n k r) r =
      n k r * frameDeriv u i (n k) r + frameDeriv u i (n k) r * n k r := fun k =>
    frameDeriv_fun_smul u i (hd k) (hd k)
  simp only [h3, Finset.sum_add_distrib] at h1
  have h2 : ∑ k, frameDeriv u i (n k) r * n k r = ∑ k, n k r * frameDeriv u i (n k) r :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  linarith

omit [IsManifold I ∞ P] [BoundarylessManifold I P] [FiniteDimensional ℝ E] hp
  [BoundarylessManifold J R] [FiniteDimensional ℝ E'] in
/-- The fields are tangent. -/
theorem IsStableFrame.sum_smul_frameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : R → V) (r : R) : ∑ k, n k r • frameDeriv u k f r = 0 := by
  have h1 := congrArg (mfderiv J 𝓘(ℝ, V) f r) (hn.sum_smul r)
  rw [map_sum, map_zero] at h1
  exact (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm).trans h1

omit [IsManifold I ∞ P] [BoundarylessManifold I P] [FiniteDimensional ℝ E] hp hn
  [BoundarylessManifold J R] [FiniteDimensional ℝ E'] [IsManifold J ∞ R] in
/-- The derivatives of products of functions of the two factors. -/
theorem frameDeriv_stableFrame_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : P → V} {g : R → ℝ} {w : P × R} (hf : MDifferentiableAt I 𝓘(ℝ, V) f w.1)
    (hg : MDifferentiableAt J 𝓘(ℝ) g w.2) (k : Fin 4) :
    frameDeriv (stableFrame p n u) k (fun w => g w.2 • f w.1) w =
      (Fin.cons (g w.2 • frameDeriv p 0 f w.1) fun i => g w.2 • n i w.2 • frameDeriv p 1 f w.1 +
        frameDeriv u i g w.2 • f w.1 : Fin 4 → V) k := by
  have h1 : MDifferentiableAt (I.prod J) 𝓘(ℝ, V) (fun w : P × R => f w.1) w :=
    MDifferentiableAt.comp w hf mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I.prod J) 𝓘(ℝ) (fun w : P × R => g w.2) w :=
    MDifferentiableAt.comp w hg mdifferentiableAt_snd
  rw [frameDeriv_fun_smul _ k h2 h1, frameDeriv_stableFrame_comp_fst hf,
    frameDeriv_stableFrame_comp_snd hg]
  refine Fin.cases ?_ (fun i => rfl) k
  exact (congrArg _ (zero_smul ℝ _)).trans (add_zero _)

omit [BoundarylessManifold I P] [FiniteDimensional ℝ E] [IsManifold J ∞ R] hn
  [BoundarylessManifold J R] [FiniteDimensional ℝ E'] in
include hφ' in
/-- Coefficients in the frame of the first factor from the derivatives of a function. -/
theorem eq_zero_of_smul_frameDeriv {a b : ℝ} {z : P}
    (h : a • frameDeriv p 0 φ z + b • frameDeriv p 1 φ z = 0) : a = 0 ∧ b = 0 := by
  have h1 : mfderiv I 𝓘(ℝ, V) φ z (a • p 0 z + b • p 1 z) = 0 := by
    rw [map_add, map_smul, map_smul]
    exact h
  have h2 := hφ' z (h1.trans (map_zero _).symm)
  have h3 := Fintype.linearIndependent_iff.1 (hp.linearIndependent (mem_univ z)) ![a, b]
    ((Fin.sum_univ_two _).trans h2)
  exact ⟨h3 0, h3 1⟩

omit [BoundarylessManifold I P] [FiniteDimensional ℝ E] [IsManifold I ∞ P] hp
  [BoundarylessManifold J R] [FiniteDimensional ℝ E'] in
include hψ' in
/-- Coefficients in the stable frame from the derivatives of a function. -/
theorem IsStableFrame.eq_zero_of_sum_smul_frameDeriv {c : Fin 3 → ℝ} {r : R}
    (h : ∑ i, c i * n i r = 0) (h' : ∑ i, c i • frameDeriv u i ψ r = 0) : c = 0 := by
  have h1 : mfderiv J 𝓘(ℝ, V') ψ r (∑ i, c i • u i r) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact h'
  exact hn.eq_zero r c h (hψ' r (h1.trans (map_zero _).symm))

include hφ hφ' hψ hψ' in
/-- The brackets of the first field with the others. -/
theorem structureFunction_stableFrame_zero (w : P × R) (i : Fin 3)
    (k : Fin 4) : structureFunction (isLocalFrameOn_stableFrame hp hn) 0 i.succ k w =
      n i w.2 * (Fin.cons (structureFunction hp 0 1 0 w.1) fun j =>
        n j w.2 * structureFunction hp 0 1 1 w.1 : Fin 4 → ℝ) k := by
  set he := isLocalFrameOn_stableFrame hp hn
  set c := fun k => structureFunction he 0 i.succ k w
  have hφs : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv p a φ) := fun a =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (hp.contMDiffOn a)) hφ
  have hφd : ∀ z, MDifferentiableAt I 𝓘(ℝ, V) φ z := fun z => (hφ z).mdifferentiableAt (by simp)
  have h1 := frameDeriv_frameDeriv_sub he 0 i.succ (f := fun w : P × R => φ w.1)
    (hφ.comp contMDiff_fst) w
  have h2 : ∀ k, frameDeriv (stableFrame p n u) k (fun w : P × R => φ w.1) = fun w =>
      (Fin.cons (frameDeriv p 0 φ w.1) fun i => n i w.2 • frameDeriv p 1 φ w.1 :
        Fin 4 → V) k := fun k => funext fun w => frameDeriv_stableFrame_comp_fst (hφd _) k
  rw [h2, h2, Fin.sum_univ_succ] at h1
  simp only [Fin.cons_succ, Fin.cons_zero] at h1
  rw [frameDeriv_stableFrame_smul ((hφs 1 _).mdifferentiableAt (by simp))
    ((hn.contMDiff_normal i _).mdifferentiableAt (by simp)),
    frameDeriv_stableFrame_comp_fst ((hφs 0 _).mdifferentiableAt (by simp))] at h1
  simp only [Fin.cons_succ, Fin.cons_zero, frameDeriv_stableFrame_comp_fst (hφd _)] at h1
  have h3 := frameDeriv_frameDeriv_sub hp 0 1 hφ w.1
  rw [← smul_sub, h3, Fin.sum_univ_two] at h1
  have h4 := eq_zero_of_smul_frameDeriv hp hφ' (z := w.1)
    (a := n i w.2 * structureFunction hp 0 1 0 w.1 - c 0)
    (b := n i w.2 * structureFunction hp 0 1 1 w.1 - ∑ j : Fin 3, c j.succ * n j w.2) (by
      rw [sub_smul, sub_smul, mul_smul, mul_smul, Finset.sum_smul]
      simp only [mul_smul]
      rw [sub_add_sub_comm, ← smul_add, h1]
      exact sub_self _)
  have h5 : ∑ j : Fin 3, c j.succ • frameDeriv u j ψ w.2 = 0 := by
    have h6 := frameDeriv_frameDeriv_sub he 0 i.succ (f := fun w : P × R => ψ w.2)
      (hψ.comp contMDiff_snd) w
    have h7 : ∀ k, frameDeriv (stableFrame p n u) k (fun w : P × R => ψ w.2) = fun w =>
        (Fin.cons 0 fun i => frameDeriv u i ψ w.2 : Fin 4 → V') k := fun k =>
      funext fun w => frameDeriv_stableFrame_comp_snd ((hψ _).mdifferentiableAt (by simp)) k
    rw [h7, h7, Fin.sum_univ_succ] at h6
    simp only [Fin.cons_succ, Fin.cons_zero, h7, smul_zero, zero_add] at h6
    rw [← h6, frameDeriv_stableFrame_comp_snd
      ((contMDiff_frameDeriv (hn.contMDiff_tangent i) hψ _).mdifferentiableAt (by simp)),
      frameDeriv_fun_const, sub_zero]
    rfl
  have h6 := hn.eq_zero_of_sum_smul_frameDeriv hψ' (r := w.2)
    (c := fun j => c j.succ - n i w.2 * structureFunction hp 0 1 1 w.1 * n j w.2) (by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hn.sum_mul_self,
        mul_one]
      linarith [h4.2]) (by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, h5,
        hn.sum_smul_frameDeriv, smul_zero, sub_zero])
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [Fin.cons_zero]
    linarith [h4.1]
  · have h7 := congrFun h6 j
    simp only [Pi.zero_apply] at h7
    rw [Fin.cons_succ]
    linarith

include hφ hφ' in
/-- The brackets of the other fields have no component in the direction of the first field, and
their components in the direction of the normal. -/
theorem structureFunction_stableFrame_succ (w : P × R) (i j : Fin 3) :
    structureFunction (isLocalFrameOn_stableFrame hp hn) i.succ j.succ 0 w = 0 ∧
      ∑ k : Fin 3, structureFunction (isLocalFrameOn_stableFrame hp hn) i.succ j.succ k.succ w *
        n k w.2 = frameDeriv u i (n j) w.2 - frameDeriv u j (n i) w.2 := by
  set he := isLocalFrameOn_stableFrame hp hn
  have hφs : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv p 1 φ) :=
    contMDiff_frameDeriv (contMDiffOn_univ.1 (hp.contMDiffOn 1)) hφ
  have hφd : ∀ z, MDifferentiableAt I 𝓘(ℝ, V) φ z := fun z => (hφ z).mdifferentiableAt (by simp)
  have h1 := frameDeriv_frameDeriv_sub he i.succ j.succ (f := fun w : P × R => φ w.1)
    (hφ.comp contMDiff_fst) w
  have h2 : ∀ k, frameDeriv (stableFrame p n u) k (fun w : P × R => φ w.1) = fun w =>
      (Fin.cons (frameDeriv p 0 φ w.1) fun i => n i w.2 • frameDeriv p 1 φ w.1 :
        Fin 4 → V) k := fun k => funext fun w => frameDeriv_stableFrame_comp_fst (hφd _) k
  rw [h2, h2, Fin.sum_univ_succ] at h1
  simp only [Fin.cons_succ] at h1
  rw [frameDeriv_stableFrame_smul ((hφs _).mdifferentiableAt (by simp))
    ((hn.contMDiff_normal j _).mdifferentiableAt (by simp)),
    frameDeriv_stableFrame_smul ((hφs _).mdifferentiableAt (by simp))
    ((hn.contMDiff_normal i _).mdifferentiableAt (by simp))] at h1
  simp only [Fin.cons_succ, Fin.cons_zero, frameDeriv_stableFrame_comp_fst (hφd _)] at h1
  have h3 := eq_zero_of_smul_frameDeriv hp hφ' (z := w.1)
    (a := structureFunction he i.succ j.succ 0 w)
    (b := ∑ k : Fin 3, structureFunction he i.succ j.succ k.succ w * n k w.2 -
      (frameDeriv u i (n j) w.2 - frameDeriv u j (n i) w.2)) (by
      rw [sub_smul, sub_smul, Finset.sum_smul]
      simp only [mul_smul]
      rw [← add_sub_assoc, ← h1, smul_comm (n j w.2)]
      abel)
  exact ⟨h3.1, sub_eq_zero.1 h3.2⟩

include hφ hφ' hψ hψ' in
/-- The brackets with the normal. -/
theorem sum_mul_structureFunction_stableFrame (w : P × R) (i j : Fin 3) :
    ∑ k : Fin 3, n k w.2 *
        structureFunction (isLocalFrameOn_stableFrame hp hn) k.succ i.succ j.succ w =
      frameDeriv u i (n j) w.2 := by
  set he := isLocalFrameOn_stableFrame hp hn
  have hψs : ∀ i, ContMDiff J 𝓘(ℝ, V') ∞ (frameDeriv u i ψ) := fun i =>
    contMDiff_frameDeriv (hn.contMDiff_tangent i) hψ
  have hnd : ∀ i r, MDifferentiableAt J 𝓘(ℝ) (n i) r := fun i r =>
    (hn.contMDiff_normal i r).mdifferentiableAt (by simp)
  have h1 : ∀ k i : Fin 3, ∑ j : Fin 3, structureFunction he k.succ i.succ j.succ w •
      frameDeriv u j ψ w.2 = frameDeriv u k (frameDeriv u i ψ) w.2 -
        frameDeriv u i (frameDeriv u k ψ) w.2 := fun k i => by
    have h6 := frameDeriv_frameDeriv_sub he k.succ i.succ (f := fun w : P × R => ψ w.2)
      (hψ.comp contMDiff_snd) w
    have h7 : ∀ k, frameDeriv (stableFrame p n u) k (fun w : P × R => ψ w.2) = fun w =>
        (Fin.cons 0 fun i => frameDeriv u i ψ w.2 : Fin 4 → V') k := fun k =>
      funext fun w => frameDeriv_stableFrame_comp_snd ((hψ _).mdifferentiableAt (by simp)) k
    rw [h7, h7, Fin.sum_univ_succ] at h6
    simp only [Fin.cons_succ, Fin.cons_zero, h7, smul_zero, zero_add] at h6
    rw [← h6, frameDeriv_stableFrame_comp_snd ((hψs i _).mdifferentiableAt (by simp)),
      frameDeriv_stableFrame_comp_snd ((hψs k _).mdifferentiableAt (by simp))]
    rfl
  have h2 : ∑ k, (n k w.2 • frameDeriv u i (frameDeriv u k ψ) w.2 +
      frameDeriv u i (n k) w.2 • frameDeriv u k ψ w.2) = 0 := by
    have h3 : frameDeriv u i (fun r => ∑ k, n k r • frameDeriv u k ψ r) w.2 = 0 := by
      simp only [hn.sum_smul_frameDeriv, frameDeriv_fun_const]
    rw [frameDeriv_finsetSum (f := fun k r => n k r • frameDeriv u k ψ r) u i Finset.univ
      fun k _ => (hnd k _).smul ((hψs k _).mdifferentiableAt (by simp))] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun k _ =>
      (frameDeriv_fun_smul u i (hnd k _) ((hψs k _).mdifferentiableAt (by simp))).symm
  have h3 := hn.sum_mul_frameDeriv i w.2
  have h4 : ∑ j : Fin 3, (∑ k : Fin 3, n k w.2 * structureFunction he k.succ i.succ j.succ w) *
      n j w.2 = 0 := by
    have h5 : ∀ k : Fin 3, ∑ j : Fin 3, n k w.2 * structureFunction he k.succ i.succ j.succ w *
        n j w.2 = n k w.2 * frameDeriv u k (n i) w.2 - n k w.2 * frameDeriv u i (n k) w.2 :=
      fun k => by
        rw [← mul_sub, ← (structureFunction_stableFrame_succ hp hn hφ hφ' w k i).2,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [h5, Finset.sum_sub_distrib, h3, sub_zero]
    exact hn.sum_smul_frameDeriv (n i) w.2
  have h5 : ∑ j : Fin 3, (∑ k : Fin 3, n k w.2 * structureFunction he k.succ i.succ j.succ w) •
      frameDeriv u j ψ w.2 = -∑ k, n k w.2 • frameDeriv u i (frameDeriv u k ψ) w.2 := by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h1, smul_sub, Finset.sum_sub_distrib, hn.sum_smul_frameDeriv,
      zero_sub]
  have h6 := hn.eq_zero_of_sum_smul_frameDeriv hψ' (r := w.2)
    (c := fun j => ∑ k : Fin 3, n k w.2 * structureFunction he k.succ i.succ j.succ w -
      frameDeriv u i (n j) w.2) (by
      simp only [sub_mul, Finset.sum_sub_distrib, h4, zero_sub, neg_eq_zero]
      exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h3) (by
      rw [Finset.sum_add_distrib] at h2
      simp only [sub_smul, Finset.sum_sub_distrib, h5]
      rw [← neg_eq_zero, ← h2]
      abel)
  exact sub_eq_zero.1 (congrFun h6 j)

include hφ hφ' hψ hψ' in
/-- The brackets of the other fields do not depend on the point of the first factor. -/
theorem structureFunction_stableFrame_succ_eq (z z' : P) (r : R) (i j : Fin 3) (k : Fin 4) :
    structureFunction (isLocalFrameOn_stableFrame hp hn) i.succ j.succ k (z, r) =
      structureFunction (isLocalFrameOn_stableFrame hp hn) i.succ j.succ k (z', r) := by
  set he := isLocalFrameOn_stableFrame hp hn
  have h1 := fun z => structureFunction_stableFrame_succ hp hn hφ hφ' (z, r) i j
  refine Fin.cases ((h1 z).1.trans (h1 z').1.symm) (fun k => ?_) k
  have h2 : ∀ z, ∑ k : Fin 3, structureFunction he i.succ j.succ k.succ (z, r) •
      frameDeriv u k ψ r = frameDeriv u i (frameDeriv u j ψ) r -
        frameDeriv u j (frameDeriv u i ψ) r := fun z => by
    have h3 := frameDeriv_frameDeriv_sub he i.succ j.succ (f := fun w : P × R => ψ w.2)
      (hψ.comp contMDiff_snd) (z, r)
    have h4 : ∀ k, frameDeriv (stableFrame p n u) k (fun w : P × R => ψ w.2) = fun w =>
        (Fin.cons 0 fun i => frameDeriv u i ψ w.2 : Fin 4 → V') k := fun k =>
      funext fun w => frameDeriv_stableFrame_comp_snd ((hψ _).mdifferentiableAt (by simp)) k
    have h5 : ∀ i, MDifferentiableAt J 𝓘(ℝ, V') (frameDeriv u i ψ) r := fun i =>
      (contMDiff_frameDeriv (hn.contMDiff_tangent i) hψ r).mdifferentiableAt (by simp)
    rw [h4, h4, Fin.sum_univ_succ] at h3
    simp only [Fin.cons_succ, Fin.cons_zero, h4, smul_zero, zero_add] at h3
    rw [← h3, frameDeriv_stableFrame_comp_snd (w := (z, r)) (h5 j),
      frameDeriv_stableFrame_comp_snd (w := (z, r)) (h5 i)]
    rfl
  have h3 := hn.eq_zero_of_sum_smul_frameDeriv hψ' (r := r)
    (c := fun k => structureFunction he i.succ j.succ k.succ (z, r) -
      structureFunction he i.succ j.succ k.succ (z', r))
    (by simp only [sub_mul, Finset.sum_sub_distrib, (h1 z).2, (h1 z').2, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self])
  exact sub_eq_zero.1 (congrFun h3 k)

/-! ### The complex structure -/

/-- The normal of a stable frame as an imaginary quaternion. -/
def normalField (n : Fin 3 → R → ℝ) (r : R) : ℍ[ℝ] := ⟨0, n 0 r, n 1 r, n 2 r⟩

omit [IsManifold I ∞ P] [BoundarylessManifold I P] [FiniteDimensional ℝ E] hp
  [BoundarylessManifold J R] [FiniteDimensional ℝ E'] in
/-- The derivatives of the normal. -/
theorem IsStableFrame.frameDeriv_normalField (i : Fin 3) (r : R) :
    frameDeriv u i (normalField n) r =
      ⟨0, frameDeriv u i (n 0) r, frameDeriv u i (n 1) r, frameDeriv u i (n 2) r⟩ := by
  let q : Fin 3 → ℍ[ℝ] := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have h1 : ∀ c : Fin 3 → ℝ, ∑ k, c k • q k = ⟨0, c 0, c 1, c 2⟩ := fun c => by
    have h2 : ∑ k, c k • q k = ⟨c 0 * 0 + c 1 * 0 + c 2 * 0, c 0 * 1 + c 1 * 0 + c 2 * 0,
        c 0 * 0 + c 1 * 1 + c 2 * 0, c 0 * 0 + c 1 * 0 + c 2 * 1⟩ := Fin.sum_univ_three _
    refine h2.trans ?_
    simp only [mul_zero, mul_one, add_zero, zero_add]
    rfl
  have hd : ∀ k, MDifferentiableAt J 𝓘(ℝ) (n k) r := fun k =>
    (hn.contMDiff_normal k).mdifferentiableAt (by simp)
  have h2 : normalField n = fun r => ∑ k, n k r • q k := funext fun r => (h1 fun k => n k r).symm
  rw [h2, frameDeriv_finsetSum (f := fun k r => n k r • q k) u i Finset.univ
    fun k _ => (hd k).smul mdifferentiableAt_const, ← h1 fun k => frameDeriv u i (n k) r]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frameDeriv_fun_smul u i (hd k) mdifferentiableAt_const, frameDeriv_fun_const, smul_zero,
    zero_add]

include hφ hφ' hψ hψ' in
/-- The Levi-Civita connection of the product. -/
theorem frameLeviCivitaCoeff_stableFrame (w : P × R) (i j : Fin 3) :
    frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) 0 0 j.succ w =
        -(structureFunction hp 0 1 0 w.1 * n j w.2) ∧
      frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) 0 i.succ j.succ w = 0 ∧
      frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) i.succ 0 j.succ w =
        -(structureFunction hp 0 1 1 w.1 * n i w.2 * n j w.2) ∧
      frameDeriv u i (n j) w.2 + ∑ k : Fin 3, n k w.2 *
        frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) i.succ k.succ j.succ w = 0 := by
  set he := isLocalFrameOn_stableFrame hp hn
  have hc : ∀ i j k, structureFunction he i j k w = -structureFunction he j i k w := fun i j k => by
    rw [structureFunction, structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
  have h0 := hc 0 0 j.succ
  have h1 : ∀ i, structureFunction he 0 i.succ 0 w = n i w.2 * structureFunction hp 0 1 0 w.1 :=
    fun i => structureFunction_stableFrame_zero hp hn hφ hφ' hψ hψ' w i 0
  have h2 : ∀ i j : Fin 3, structureFunction he 0 i.succ j.succ w =
      n i w.2 * (n j w.2 * structureFunction hp 0 1 1 w.1) := fun i j =>
    structureFunction_stableFrame_zero hp hn hφ hφ' hψ hψ' w i j.succ
  have h3 := fun i j => (structureFunction_stableFrame_succ hp hn hφ hφ' w i j).1
  have h4 := (structureFunction_stableFrame_succ hp hn hφ hφ' w j i).2
  have h5 := sum_mul_structureFunction_stableFrame hp hn hφ hφ' hψ hψ' w
  simp only [frameLeviCivitaCoeff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc j.succ 0, h1]
    linarith
  · rw [hc j.succ 0, h2, h2, h3]
    ring
  · rw [hc i.succ 0, h2, h2, h3]
    ring
  · have h6 : ∑ k : Fin 3, n k w.2 * ((structureFunction he i.succ k.succ j.succ w -
        structureFunction he k.succ j.succ i.succ w +
          structureFunction he j.succ i.succ k.succ w) / 2) =
        (-(∑ k : Fin 3, n k w.2 * structureFunction he k.succ i.succ j.succ w) -
          ∑ k : Fin 3, n k w.2 * structureFunction he k.succ j.succ i.succ w +
            ∑ k : Fin 3, structureFunction he j.succ i.succ k.succ w * n k w.2) / 2 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc i.succ k.succ]
      ring
    rw [h6, h4, h5, h5]
    ring

omit [IsManifold I ∞ P] [BoundarylessManifold I P] [FiniteDimensional ℝ E] hp
  [BoundarylessManifold J R] [FiniteDimensional ℝ E'] in
/-- The normal is smooth. -/
theorem IsStableFrame.contMDiff_normalField : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (normalField n) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun c => ⟨0, c 0, c 1, c 2⟩
      map_add' := fun a b => Quaternion.ext _ _ (add_zero 0).symm rfl rfl rfl
      map_smul' := fun a b => Quaternion.ext _ _ (mul_zero a).symm rfl rfl rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff.contMDiff.comp
    (contMDiff_pi_space.2 hn.contMDiff_normal)

include hφ hφ' hψ hψ' in
/-- **The normal is parallel** for the metric of the product. -/
theorem frameDeriv_add_selfDualConnection (w : P × R) (k : Fin 4) :
    frameDeriv (stableFrame p n u) k (fun w => normalField n w.2) w +
      ⁅selfDualConnection (isLocalFrameOn_stableFrame hp hn) k w, normalField n w.2⁆ = 0 := by
  set he := isLocalFrameOn_stableFrame hp hn
  have h1 := frameLeviCivitaCoeff_stableFrame hp hn hφ hφ' hψ hψ' w
  have h2 : ∀ i j k, frameLeviCivitaCoeff he i j k w = -frameLeviCivitaCoeff he i k j w :=
    fun i j k => by
      have hc : ∀ i j k, structureFunction he i j k w = -structureFunction he j i k w :=
        fun i j k => by
          rw [structureFunction, structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
      rw [frameLeviCivitaCoeff, frameLeviCivitaCoeff, hc j k, hc k i, hc i j]
      ring
  have h3 : ∀ a b : ℍ[ℝ], ⁅a, b⁆ = ⟨0, 2 * (a.imJ * b.imK - a.imK * b.imJ),
      2 * (a.imK * b.imI - a.imI * b.imK), 2 * (a.imI * b.imJ - a.imJ * b.imI)⟩ := fun a b => by
    rw [Ring.lie_def]
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp <;> ring
  have h4 : ∀ a b : ℍ[ℝ], a.re = 0 → b.re = 0 → a.imI + b.imI = 0 → a.imJ + b.imJ = 0 →
      a.imK + b.imK = 0 → a + b = 0 := fun a b ha hb h0 h1 h2 =>
    Quaternion.ext _ _ ((congrArg₂ (· + ·) ha hb).trans (add_zero 0)) h0 h1 h2
  have h5 : ∀ (k : Fin 4) (d : Fin 3 → ℝ) (q : ℍ[ℝ]), q = ⟨0, d 0, d 1, d 2⟩ →
      d 0 + ((frameLeviCivitaCoeff he k 0 2 w + frameLeviCivitaCoeff he k 3 1 w) * n 2 w.2 -
        (frameLeviCivitaCoeff he k 0 3 w + frameLeviCivitaCoeff he k 1 2 w) * n 1 w.2) = 0 →
      d 1 + ((frameLeviCivitaCoeff he k 0 3 w + frameLeviCivitaCoeff he k 1 2 w) * n 0 w.2 -
        (frameLeviCivitaCoeff he k 0 1 w + frameLeviCivitaCoeff he k 2 3 w) * n 2 w.2) = 0 →
      d 2 + ((frameLeviCivitaCoeff he k 0 1 w + frameLeviCivitaCoeff he k 2 3 w) * n 1 w.2 -
        (frameLeviCivitaCoeff he k 0 2 w + frameLeviCivitaCoeff he k 3 1 w) * n 0 w.2) = 0 →
      q + ⁅selfDualConnection he k w, normalField n w.2⁆ = 0 := fun k d q hq e0 e1 e2 => by
      rw [h3, hq]
      refine h4 _ _ rfl rfl (Eq.trans ?_ e0) (Eq.trans ?_ e1) (Eq.trans ?_ e2)
      · refine congrArg₂ (· + ·) rfl (Eq.trans (b := 2 * ((frameLeviCivitaCoeff he k 0 2 w / 2 +
          frameLeviCivitaCoeff he k 3 1 w / 2) * n 2 w.2 - (frameLeviCivitaCoeff he k 0 3 w / 2 +
          frameLeviCivitaCoeff he k 1 2 w / 2) * n 1 w.2)) rfl ?_)
        ring
      · refine congrArg₂ (· + ·) rfl (Eq.trans (b := 2 * ((frameLeviCivitaCoeff he k 0 3 w / 2 +
          frameLeviCivitaCoeff he k 1 2 w / 2) * n 0 w.2 - (frameLeviCivitaCoeff he k 0 1 w / 2 +
          frameLeviCivitaCoeff he k 2 3 w / 2) * n 2 w.2)) rfl ?_)
        ring
      · refine congrArg₂ (· + ·) rfl (Eq.trans (b := 2 * ((frameLeviCivitaCoeff he k 0 1 w / 2 +
          frameLeviCivitaCoeff he k 2 3 w / 2) * n 1 w.2 - (frameLeviCivitaCoeff he k 0 2 w / 2 +
          frameLeviCivitaCoeff he k 3 1 w / 2) * n 0 w.2)) rfl ?_)
        ring
  rw [frameDeriv_stableFrame_comp_snd ((hn.contMDiff_normalField _).mdifferentiableAt (by simp))]
  refine Fin.cases ?_ (fun i => ?_) k
  · have a1 : frameLeviCivitaCoeff he 0 0 1 w = _ := (h1 0 0).1
    have a2 : frameLeviCivitaCoeff he 0 0 2 w = _ := (h1 0 1).1
    have a3 : frameLeviCivitaCoeff he 0 0 3 w = _ := (h1 0 2).1
    have b1 : frameLeviCivitaCoeff he 0 2 3 w = _ := (h1 1 2).2.1
    have b2 : frameLeviCivitaCoeff he 0 3 1 w = _ := (h1 2 0).2.1
    have b3 : frameLeviCivitaCoeff he 0 1 2 w = _ := (h1 0 1).2.1
    refine h5 0 0 0 rfl ?_ ?_ ?_ <;> rw [Pi.zero_apply] <;> simp only [a1, a2, a3, b1, b2, b3] <;>
      ring
  · rw [Fin.cons_succ, hn.frameDeriv_normalField]
    have a1 : frameLeviCivitaCoeff he i.succ 0 1 w = _ := (h1 i 0).2.2.1
    have a2 : frameLeviCivitaCoeff he i.succ 0 2 w = _ := (h1 i 1).2.2.1
    have a3 : frameLeviCivitaCoeff he i.succ 0 3 w = _ := (h1 i 2).2.2.1
    have b := fun j => (h1 i j).2.2.2
    have c0 : frameDeriv u i (n 0) w.2 + (n 0 w.2 * frameLeviCivitaCoeff he i.succ 1 1 w +
        n 1 w.2 * frameLeviCivitaCoeff he i.succ 2 1 w +
        n 2 w.2 * frameLeviCivitaCoeff he i.succ 3 1 w) = 0 :=
      (congrArg _ (Fin.sum_univ_three _).symm).trans (b 0)
    have c1 : frameDeriv u i (n 1) w.2 + (n 0 w.2 * frameLeviCivitaCoeff he i.succ 1 2 w +
        n 1 w.2 * frameLeviCivitaCoeff he i.succ 2 2 w +
        n 2 w.2 * frameLeviCivitaCoeff he i.succ 3 2 w) = 0 :=
      (congrArg _ (Fin.sum_univ_three _).symm).trans (b 1)
    have c2 : frameDeriv u i (n 2) w.2 + (n 0 w.2 * frameLeviCivitaCoeff he i.succ 1 3 w +
        n 1 w.2 * frameLeviCivitaCoeff he i.succ 2 3 w +
        n 2 w.2 * frameLeviCivitaCoeff he i.succ 3 3 w) = 0 :=
      (congrArg _ (Fin.sum_univ_three _).symm).trans (b 2)
    have z1 := h2 i.succ 1 1
    have z2 := h2 i.succ 2 2
    have z3 := h2 i.succ 3 3
    have d1 := h2 i.succ 2 1
    have d2 := h2 i.succ 3 2
    have d3 := h2 i.succ 1 3
    have y1 : frameLeviCivitaCoeff he i.succ 1 1 w = 0 := by linarith
    have y2 : frameLeviCivitaCoeff he i.succ 2 2 w = 0 := by linarith
    have y3 : frameLeviCivitaCoeff he i.succ 3 3 w = 0 := by linarith
    rw [y1, d1] at c0
    rw [y2, d2] at c1
    rw [y3, d3] at c2
    refine h5 i.succ (fun j => frameDeriv u i (n j) w.2) _ rfl ?_ ?_ ?_
    · rw [← c0, a2, a3]
      ring
    · rw [← c1, a1, a3]
      ring
    · rw [← c2, a1, a2]
      ring

include hφ hφ' hψ hψ' in
/-- **The normal gives a complex structure** without torsion term. -/
theorem leftCommutator_normalField :
    leftCommutator (isLocalFrameOn_stableFrame hp hn) (fun w => normalField n w.2) = 0 :=
  funext fun w => by
    rw [leftCommutator_eq]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [frameDeriv_add_selfDualConnection hp hn hφ hφ' hψ hψ' w k]
    refine ContinuousLinearMap.ext fun a => ?_
    rw [ContinuousLinearMap.comp_apply, isBoundedLinearMap_formLeft.map_zero]
    simp

end Structure

end FurtherProofs.PropertyP
