/-
Closed and coclosed forms on manifolds over a product of two surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RelatedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Harmonic
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap

/-!
# Closed and coclosed forms over a product of surfaces

Let `M` be a manifold with a map to the product of two surfaces which carries its frame to the frame
of the product.  A closed and coclosed one-form of class `L²_1` on `M` has components along the
first factor which are constant along the second one, and conversely.

## Main results

* `FurtherProofs.PropertyP.mfderiv_eq_zero_of_closed_of_coclosed`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory VectorField

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ψ : R → V'}
  (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  (hψ : ContMDiff J 𝓘(ℝ, V') ∞ ψ) (hψ' : ∀ r, Function.Injective (mfderiv J 𝓘(ℝ, V') ψ r))

/-! ### The fields of the factors -/

/-- The coefficients of the fields of the first factor in the frame of the product. -/
def firstCoeff (n : Fin 3 → R → ℝ) (a : Fin 2) (k : Fin 4) (r : R) : ℝ :=
  (![Fin.cons 1 0, Fin.cons 0 fun i => n i r] : Fin 2 → Fin 4 → ℝ) a k

/-- The coefficients of the fields of the second factor in the frame of the product. -/
def secondCoeff (n : Fin 3 → R → ℝ) (i : Fin 3) (k : Fin 4) (r : R) : ℝ :=
  (Fin.cons 0 fun j => (if i = j then 1 else 0) - n i r * n j r : Fin 4 → ℝ) k

omit [FiniteDimensional ℝ E'] [BoundarylessManifold J R] in
include hn in
theorem contMDiff_firstCoeff (a : Fin 2) (k : Fin 4) : ContMDiff J 𝓘(ℝ) ∞ (firstCoeff n a k) := by
  fin_cases a
  · exact contMDiff_const
  · exact Fin.cases contMDiff_const (fun i => hn.contMDiff_normal i) k

omit [FiniteDimensional ℝ E'] [BoundarylessManifold J R] in
include hn in
theorem contMDiff_secondCoeff (i : Fin 3) (k : Fin 4) :
    ContMDiff J 𝓘(ℝ) ∞ (secondCoeff n i k) :=
  Fin.cases contMDiff_const (fun j => contMDiff_const.sub
    ((hn.contMDiff_normal i).mul (hn.contMDiff_normal j))) k

omit [FiniteDimensional ℝ E'] [BoundarylessManifold J R] in
include hn in
/-- The fields of the two factors are orthonormal. -/
theorem sum_firstCoeff_mul_add (k l : Fin 4) (r : R) :
    ∑ a, firstCoeff n a k r * firstCoeff n a l r + ∑ i, secondCoeff n i k r * secondCoeff n i l r =
      if k = l then 1 else 0 := by
  rw [Fin.sum_univ_two]
  refine Fin.cases ?_ (fun i => ?_) k <;> refine Fin.cases ?_ (fun j => ?_) l
  · simp [firstCoeff, secondCoeff]
  · simp [firstCoeff, secondCoeff, (Fin.succ_ne_zero j).symm]
  · simp [firstCoeff, secondCoeff]
  · have h1 := hn.sum_mul_self r
    have h2 : ∀ m : Fin 3 → ℝ, ∑ i, m i * m i = 1 → m i * m j + ∑ k : Fin 3,
        ((if k = i then 1 else 0) - m k * m i) * ((if k = j then 1 else 0) - m k * m j) =
          if i = j then 1 else 0 := fun m hm => by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have h3 : ∑ k, m k * m i * (m k * m j) = m i * m j := by
        rw [← one_mul (m i * m j), ← hm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h3]
      simp only [eq_comm (a := j)]
      ring
    refine Eq.trans ?_ ((h2 (fun i => n i r) h1).trans ?_)
    · simp [firstCoeff, secondCoeff]
    · simp

omit [TopologicalSpace R] in
theorem sum_secondCoeff_smul {W : Type*} [AddCommGroup W] [Module ℝ W] (i : Fin 3) (r : R)
    (v : Fin 4 → W) : ∑ k, secondCoeff n i k r • v k =
      v i.succ - n i r • ∑ j, n j r • v j.succ := by
  simp [secondCoeff, Fin.sum_univ_succ (n := 3), sub_smul, Finset.sum_sub_distrib,
    Finset.smul_sum, mul_smul]

/-! ### Manifolds over the product -/

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {K : ModelWithCorners ℝ E₁ H₁}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold K ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace K x} {π : M → P × R}
  (he : IsLocalFrameOn K E₁ ∞ e univ) (hπ : ContMDiff K (I.prod J) ∞ π)
  (hπe : ∀ i x, mfderiv K (I.prod J) π x (e i x) = stableFrame p n u i (π x))

include hπ hπe in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [BoundarylessManifold I P]
  [FiniteDimensional ℝ E'] [IsManifold J ∞ R] [BoundarylessManifold J R] [FiniteDimensional ℝ E₁]
  [IsManifold K ∞ M] in
/-- The derivatives of functions of the second factor. -/
theorem frameDeriv_comp_snd_of_mfderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : R → W} (hg : ContMDiff J 𝓘(ℝ, W) ∞ g) (k : Fin 4) (x : M) :
    frameDeriv e k (fun x => g (π x).2) x =
      (Fin.cons 0 fun i => frameDeriv u i g (π x).2 : Fin 4 → W) k :=
  (frameDeriv_eq_of_mfderiv (f := fun w : P × R => g w.2) ((hπ x).mdifferentiableAt (by simp))
    (hπe k x) (((hg.comp contMDiff_snd) (π x)).mdifferentiableAt (by simp))).trans
      (frameDeriv_stableFrame_comp_snd ((hg _).mdifferentiableAt (by simp)) k)

include hn hπ hπe in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [BoundarylessManifold I P]
  [FiniteDimensional ℝ E'] [BoundarylessManifold J R] [FiniteDimensional ℝ E₁] [IsManifold K ∞ M] in
/-- Functions of the second factor are constant along the first one. -/
theorem sum_firstCoeff_smul_frameDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : R → W} (hg : ContMDiff J 𝓘(ℝ, W) ∞ g) (a : Fin 2) (x : M) :
    ∑ k, firstCoeff n a k (π x).2 • frameDeriv e k (fun x => g (π x).2) x = 0 := by
  simp only [frameDeriv_comp_snd_of_mfderiv hπ hπe hg]
  fin_cases a
  · simp [firstCoeff, Fin.sum_univ_succ (n := 3)]
  · simp [firstCoeff, Fin.sum_univ_succ (n := 3), ← hn.sum_smul_frameDeriv g (π x).2]

include hn hπ hπe in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [BoundarylessManifold I P]
  [FiniteDimensional ℝ E'] [BoundarylessManifold J R] [FiniteDimensional ℝ E₁] [IsManifold K ∞ M] in
/-- The derivatives of functions of the second factor along this factor. -/
theorem sum_secondCoeff_smul_frameDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : R → W} (hg : ContMDiff J 𝓘(ℝ, W) ∞ g) (i : Fin 3) (x : M) :
    ∑ k, secondCoeff n i k (π x).2 • frameDeriv e k (fun x => g (π x).2) x =
      frameDeriv u i g (π x).2 := by
  simp only [frameDeriv_comp_snd_of_mfderiv hπ hπe hg, sum_secondCoeff_smul, Fin.cons_succ,
    hn.sum_smul_frameDeriv, smul_zero, sub_zero]

include hφ hφ' hψ hψ' hπ hπe hp hn he in
/-- The fields of the two factors commute. -/
theorem mlieBracket_sum_smul_eq_zero (a : Fin 2) (i : Fin 3) (x : M) :
    mlieBracket K (fun x => ∑ k, firstCoeff n a k (π x).2 • e k x)
      (fun x => ∑ k, secondCoeff n i k (π x).2 • e k x) x = 0 := by
  have := FiniteDimensional.complete ℝ E₁
  set X : Fin 2 → (x : M) → TangentSpace K x := fun a x => ∑ k, firstCoeff n a k (π x).2 • e k x
  set Y : Fin 3 → (x : M) → TangentSpace K x := fun i x => ∑ k, secondCoeff n i k (π x).2 • e k x
  have h1 : ∀ a k, ContMDiff K 𝓘(ℝ) ∞ fun x => firstCoeff n a k (π x).2 := fun a k =>
    (contMDiff_firstCoeff hn a k).comp (contMDiff_snd.comp hπ)
  have h2 : ∀ i k, ContMDiff K 𝓘(ℝ) ∞ fun x => secondCoeff n i k (π x).2 := fun i k =>
    (contMDiff_secondCoeff hn i k).comp (contMDiff_snd.comp hπ)
  have h3 : ∀ i j k, structureFunction he i j k x =
      structureFunction (isLocalFrameOn_stableFrame hp hn) i j k (π x) :=
    structureFunction_eq_of_mfderiv (isLocalFrameOn_stableFrame hp hn) he (hπ x)
      (.of_forall fun x i => hπe i x)
  refine (he.coeff_sum_eq (fun x => mlieBracket K (X a) (Y i) x) (mem_univ x)).trans
    (Finset.sum_eq_zero fun m _ => ?_)
  refine smul_eq_zero_of_left ?_ _
  rw [coeff_mlieBracket he (X := X) (Y := Y) (ξ := fun a k x => firstCoeff n a k (π x).2)
    (η := fun i k x => secondCoeff n i k (π x).2) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k => (h1 a k x).mdifferentiableAt (by simp))
    (fun k => (h2 i k x).mdifferentiableAt (by simp)),
    frameDeriv_eq_sum_smul (X := X) (ξ := fun a k x => firstCoeff n a k (π x).2) (fun _ _ => rfl),
    frameDeriv_eq_sum_smul (X := Y) (ξ := fun i k x => secondCoeff n i k (π x).2) (fun _ _ => rfl),
    sum_firstCoeff_smul_frameDeriv hn hπ hπe (contMDiff_secondCoeff hn i m),
    sum_secondCoeff_smul_frameDeriv hn hπ hπe (contMDiff_firstCoeff hn a m)]
  -- the coefficients of the brackets
  have h4 : ∀ k, ∑ l, firstCoeff n a k (π x).2 * secondCoeff n i l (π x).2 *
      structureFunction he k l m x = firstCoeff n a k (π x).2 *
        (structureFunction he k i.succ m x -
          n i (π x).2 * ∑ j : Fin 3, n j (π x).2 * structureFunction he k j.succ m x) := fun k => by
    refine Eq.trans ?_ (congrArg (firstCoeff n a k (π x).2 * ·)
      (sum_secondCoeff_smul i (π x).2 fun l => structureFunction he k l m x))
    simp only [Finset.mul_sum, smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun k _ => h4 k]
  simp only [h3]
  fin_cases a
  · have h5 := fun j => structureFunction_stableFrame_zero hp hn hφ hφ' hψ hψ' (π x) j m
    have h6 : frameDeriv u i (firstCoeff n 0 m) (π x).2 = 0 := frameDeriv_fun_const u i _ _
    set t := (Fin.cons (structureFunction hp 0 1 0 (π x).1) fun j =>
      n j (π x).2 * structureFunction hp 0 1 1 (π x).1 : Fin 4 → ℝ) m
    have h7 : ∑ j, n j (π x).2 * (n j (π x).2 * t) = t := by
      simp only [← mul_assoc, ← Finset.sum_mul, hn.sum_mul_self, one_mul]
    refine (congrArg₂ (· + ·) (congrArg (0 - ·) h6) (Fin.sum_univ_succ _)).trans ?_
    simp [firstCoeff, h5, h7]
  · have h5 := sum_mul_structureFunction_stableFrame hp hn hφ hφ' hψ hψ' (π x)
    have h6 := fun i j => (structureFunction_stableFrame_succ hp hn hφ hφ' (π x) i j).1
    refine Fin.cases ?_ (fun m => ?_) m
    · have h7 : frameDeriv u i (firstCoeff n 1 0) (π x).2 = 0 := frameDeriv_fun_const u i _ _
      refine (congrArg₂ (· + ·) (congrArg (0 - ·) h7) (Fin.sum_univ_succ _)).trans ?_
      simp [firstCoeff, h6]
    · have h7 : frameDeriv u i (firstCoeff n 1 m.succ) (π x).2 = frameDeriv u i (n m) (π x).2 := rfl
      have h8 : ∑ k : Fin 3, n k (π x).2 * ∑ l : Fin 3, n l (π x).2 *
          structureFunction (isLocalFrameOn_stableFrame hp hn) k.succ l.succ m.succ (π x) = 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun l _ => ?_).trans (hn.sum_smul_frameDeriv (n m) (π x).2)
        rw [← h5 l m, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
      refine (congrArg₂ (· + ·) (congrArg (0 - ·) h7) (Fin.sum_univ_succ _)).trans ?_
      simp [firstCoeff, mul_sub, mul_left_comm _ (n i _), ← Finset.mul_sum, h5, h8]

include hφ hφ' hψ hψ' hπ hπe hp hn he in
/-- The divergences of the fields of the second factor are functions of this factor. -/
theorem exists_divergence_eq_comp_snd [Nonempty P] (i : Fin 3) :
    ∃ g : R → ℝ, ContMDiff J 𝓘(ℝ) ∞ g ∧ ∀ x,
      ∑ k, (frameDeriv e k (fun x => secondCoeff n i k (π x).2) x +
        secondCoeff n i k (π x).2 * frameDivergence he k x) = g (π x).2 := by
  let z₀ : P := Classical.arbitrary P
  have h3 : ∀ i j k x, structureFunction he i j k x =
      structureFunction (isLocalFrameOn_stableFrame hp hn) i j k (π x) := fun i j k x =>
    structureFunction_eq_of_mfderiv (isLocalFrameOn_stableFrame hp hn) he (hπ x)
      (.of_forall fun x i => hπe i x) i j k
  refine ⟨fun r => ∑ k, (Fin.cons 0 fun l => frameDeriv u l (secondCoeff n i k) r : Fin 4 → ℝ) k +
    ∑ k, secondCoeff n i k r * ∑ m : Fin 3,
      structureFunction (isLocalFrameOn_stableFrame hp hn) m.succ k m.succ (z₀, r), ?_, fun x => ?_⟩
  · refine (ContMDiff.sum fun k _ => ?_).add (ContMDiff.sum fun k _ =>
      (contMDiff_secondCoeff hn i k).mul (ContMDiff.sum fun m _ =>
        (contMDiff_structureFunction _ _ _ _).comp (contMDiff_const.prodMk contMDiff_id)))
    exact Fin.cases contMDiff_const (fun l => contMDiff_frameDeriv (hn.contMDiff_tangent l)
      (contMDiff_secondCoeff hn i l.succ)) k
  · rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ =>
      frameDeriv_comp_snd_of_mfderiv hπ hπe (contMDiff_secondCoeff hn i k) k x) ?_
    have h4 := fun j => structureFunction_stableFrame_zero hp hn hφ hφ' hψ hψ' (π x) j 0
    have h5 : ∑ k, secondCoeff n i k (π x).2 * structureFunction he 0 k 0 x = 0 := by
      refine (sum_secondCoeff_smul i (π x).2 fun k => structureFunction he 0 k 0 x).trans ?_
      simp only [h3, h4, Fin.cons_zero, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
        hn.sum_mul_self, mul_one, sub_self]
    simp only [frameDivergence, Fin.sum_univ_succ (n := 3) fun j => structureFunction he j _ j x,
      mul_add, Finset.sum_add_distrib, h5, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Fin.cases (by simp [secondCoeff]) (fun l => ?_) k
    simp only [h3, structureFunction_stableFrame_succ_eq hp hn hφ hφ' hψ hψ' (π x).1 z₀]

include hπ hπe hn in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [BoundarylessManifold I P]
  [FiniteDimensional ℝ E'] [BoundarylessManifold J R] [FiniteDimensional ℝ E₁] [IsManifold K ∞ M] in
/-- The coefficients of the fields of a compact factor have bounded derivatives. -/
theorem exists_abs_frameDeriv_secondCoeff_le [CompactSpace R] :
    ∃ B, ∀ i k l x, |frameDeriv e l (fun x => secondCoeff n i k (π x).2) x| ≤ B := by
  have h1 : ∀ (i : Fin 3) (k l : Fin 4), ∃ B, ∀ r,
      |(Fin.cons 0 fun l => frameDeriv u l (secondCoeff n i k) r : Fin 4 → ℝ) l| ≤ B :=
    fun i k l => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun r =>
      (Fin.cons 0 fun l => frameDeriv u l (secondCoeff n i k) r : Fin 4 → ℝ) l) (by
        refine Continuous.continuousOn ?_
        exact Fin.cases continuous_const (fun l => (contMDiff_frameDeriv (hn.contMDiff_tangent l)
          (contMDiff_secondCoeff hn i k)).continuous) l)
    exact ⟨B, fun r => hB r (mem_univ r)⟩
  choose B hB using h1
  obtain ⟨C, hC⟩ := (finite_range fun t : Fin 3 × Fin 4 × Fin 4 => B t.1 t.2.1 t.2.2).bddAbove
  refine ⟨C, fun i k l x => ?_⟩
  rw [frameDeriv_comp_snd_of_mfderiv hπ hπe (contMDiff_secondCoeff hn i k)]
  exact (hB i k l _).trans (hC ⟨(i, k, l), rfl⟩)

include hπe hp he in
omit [FiniteDimensional ℝ E] [BoundarylessManifold I P] [FiniteDimensional ℝ E']
  [IsManifold J ∞ R] [BoundarylessManifold J R] [FiniteDimensional ℝ E₁] in
/-- Functions without derivatives along the second factor. -/
theorem mfderiv_eq_zero_of_fst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    {x : M} (hf : ∀ i, ∑ k, secondCoeff n i k (π x).2 • frameDeriv e k f x = 0)
    {v : TangentSpace K x} (hv : (mfderiv K (I.prod J) π x v : E × E').1 = 0) :
    mfderiv K 𝓘(ℝ, W) f x v = 0 := by
  have h1 : v = ∑ k, he.coeff k x v • e k x :=
    he.coeff_sum_eq (fun y => (show TangentSpace K y from v)) (mem_univ x)
  set c := fun k => he.coeff k x v
  have h2 : mfderiv K (I.prod J) π x v = ∑ k, c k • stableFrame p n u k (π x) := by
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg (c k • ·) (hπe k x))
  rw [sum_smul_stableFrame] at h2
  have h3 := (congrArg Prod.fst h2).symm.trans hv
  have h4 := Fintype.linearIndependent_iff.1 (hp.linearIndependent (mem_univ (π x).1))
    ![c 0, ∑ i : Fin 3, c i.succ * n i (π x).2] ((Fin.sum_univ_two _).trans h3)
  have h5 : c 0 = 0 := h4 0
  have h6 : ∑ i : Fin 3, c i.succ * n i (π x).2 = 0 := h4 1
  have h7 : ∀ i, frameDeriv e i.succ f x =
      n i (π x).2 • ∑ j, n j (π x).2 • frameDeriv e j.succ f x := fun i =>
    sub_eq_zero.1 ((sum_secondCoeff_smul i (π x).2 fun k => frameDeriv e k f x).symm.trans (hf i))
  have h8 : mfderiv K 𝓘(ℝ, W) f x v = ∑ k, c k • frameDeriv e k f x := by
    conv_lhs => rw [h1, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  refine h8.trans ?_
  rw [Fin.sum_univ_succ, h5, zero_smul, zero_add, Finset.sum_congr rfl fun i _ =>
    (congrArg (c i.succ • ·) (h7 i)).trans (smul_smul _ _ _), ← Finset.sum_smul, h6, zero_smul]
  rfl

include hπe hn he in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [BoundarylessManifold I P]
  [FiniteDimensional ℝ E'] [BoundarylessManifold J R] [FiniteDimensional ℝ E₁] in
/-- Functions without derivatives along the first factor. -/
theorem mfderiv_eq_zero_of_snd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    {x : M} (hf : ∀ a, ∑ k, firstCoeff n a k (π x).2 • frameDeriv e k f x = 0)
    {v : TangentSpace K x} (hv : (mfderiv K (I.prod J) π x v : E × E').2 = 0) :
    mfderiv K 𝓘(ℝ, W) f x v = 0 := by
  have h1 : v = ∑ k, he.coeff k x v • e k x :=
    he.coeff_sum_eq (fun y => (show TangentSpace K y from v)) (mem_univ x)
  set c := fun k => he.coeff k x v
  have h2 : mfderiv K (I.prod J) π x v = ∑ k, c k • stableFrame p n u k (π x) := by
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg (c k • ·) (hπe k x))
  rw [sum_smul_stableFrame] at h2
  have h3 : ∑ i : Fin 3, c i.succ • u i (π x).2 = 0 := (congrArg Prod.snd h2).symm.trans hv
  set t := ∑ i : Fin 3, c i.succ * n i (π x).2
  have h4 := hn.eq_zero (π x).2 (fun i => c i.succ - t * n i (π x).2)
    (by simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hn.sum_mul_self,
      mul_one, t, sub_self])
    (by
      have h5 : ∀ m : Fin 3 → E', ∑ i, c i.succ • m i = 0 → ∑ i, n i (π x).2 • m i = 0 →
          ∑ i, (c i.succ - t * n i (π x).2) • m i = 0 := fun m h6 h7 => by
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, h6, h7, smul_zero,
          sub_zero]
      exact h5 _ h3 (hn.sum_smul _))
  have h5 : ∀ i : Fin 3, c i.succ = t * n i (π x).2 := fun i => sub_eq_zero.1 (congrFun h4 i)
  have h6 : frameDeriv e 0 f x = 0 := by
    simpa [firstCoeff, Fin.sum_univ_succ (n := 3)] using hf 0
  have h7 : ∑ i, n i (π x).2 • frameDeriv e i.succ f x = 0 := by
    simpa [firstCoeff, Fin.sum_univ_succ (n := 3)] using hf 1
  have h8 : mfderiv K 𝓘(ℝ, W) f x v = ∑ k, c k • frameDeriv e k f x := by
    conv_lhs => rw [h1, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  refine h8.trans ?_
  rw [Fin.sum_univ_succ, h6, smul_zero, zero_add]
  simp only [h5, mul_smul, ← Finset.smul_sum, h7, smul_zero]
  rfl

variable [BoundarylessManifold K M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace E₁] [BorelSpace E₁] [CompactSpace R] {τ : M → ℝ}

include hφ hφ' hψ hψ' hπ hπe hp hn in
/-- **Closed and coclosed forms over a product of surfaces** have components along each factor
which are constant along the other one. -/
theorem mfderiv_eq_zero_of_closed_of_coclosed (hτ : IsExhaustion e τ) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) {F : Fin 4 → M → ℍ[ℝ]}
    (hF : ∀ k, ContMDiff K 𝓘(ℝ, ℍ[ℝ]) ∞ (F k)) (hF2 : ∀ k, MemLp (F k) 2 (frameVolume e))
    (hF2' : ∀ k l, MemLp (frameDeriv e l (F k)) 2 (frameVolume e))
    (hd : ∀ k l x, extDeriv he F k l x = 0) (hδ : ∀ x, covDivergence he 0 F x = 0) (x : M)
    (v : TangentSpace K x) :
    ((mfderiv K (I.prod J) π x v : E × E').1 = 0 → ∀ a,
      mfderiv K 𝓘(ℝ, ℍ[ℝ]) (fun x => ∑ k, firstCoeff n a k (π x).2 • F k x) x v = 0) ∧
    ((mfderiv K (I.prod J) π x v : E × E').2 = 0 → ∀ i,
      mfderiv K 𝓘(ℝ, ℍ[ℝ]) (fun x => ∑ k, secondCoeff n i k (π x).2 • F k x) x v = 0) := by
  have : Nonempty P := ⟨(π x).1⟩
  obtain ⟨B, hB⟩ := exists_abs_frameDeriv_secondCoeff_le hn hπ hπe
  have h1 : ∀ k x, |frameDivergence he k x| ≤ 4 * C := fun k x =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => hC x j k j).trans_eq (by simp))
  set X : Fin 2 → (x : M) → TangentSpace K x := fun a x => ∑ k, firstCoeff n a k (π x).2 • e k x
  set Y : Fin 3 → (x : M) → TangentSpace K x := fun i x => ∑ k, secondCoeff n i k (π x).2 • e k x
  have key := fun a i => frameDeriv_eq_zero_of_closed_of_coclosed (X := X) (Y := Y)
    (ξ := fun a k x => firstCoeff n a k (π x).2) (η := fun i k x => secondCoeff n i k (π x).2)
    he hτ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun a k => (contMDiff_firstCoeff hn a k).comp (contMDiff_snd.comp hπ))
    (fun i k => (contMDiff_secondCoeff hn i k).comp (contMDiff_snd.comp hπ))
    (B := max B (4 * C)) (fun i k l x => (hB i k l x).trans (le_max_left _ _))
    (fun k x => (h1 k x).trans (le_max_right _ _))
    (fun k l x => sum_firstCoeff_mul_add hn k l _)
    (fun a i x => mlieBracket_sum_smul_eq_zero hp hn hφ hφ' hψ hψ' he hπ hπe a i x)
    (fun a i x => by
      obtain ⟨g, hg, h2⟩ := exists_divergence_eq_comp_snd hp hn hφ hφ' hψ hψ' he hπ hπe i
      rw [funext h2, frameDeriv_eq_sum_smul (X := X) (ξ := fun a k x => firstCoeff n a k (π x).2)
        fun _ _ => rfl]
      exact sum_firstCoeff_smul_frameDeriv hn hπ hπe hg a x) hF hF2 hF2' hd hδ a i x
  refine ⟨fun hv a => mfderiv_eq_zero_of_fst hp he hπe (fun i => ?_) hv,
    fun hv i => mfderiv_eq_zero_of_snd hn he hπe (fun a => ?_) hv⟩
  · exact (frameDeriv_eq_sum_smul (X := Y) (ξ := fun i k x => secondCoeff n i k (π x).2)
      (fun _ _ => rfl) i _ x).symm.trans (key a i).2
  · exact (frameDeriv_eq_sum_smul (X := X) (ξ := fun a k x => firstCoeff n a k (π x).2)
      (fun _ _ => rfl) a _ x).symm.trans (key a i).1

end FurtherProofs.PropertyP
