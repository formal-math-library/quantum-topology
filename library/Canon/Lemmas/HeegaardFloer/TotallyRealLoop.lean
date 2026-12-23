/-
Loops of totally real subspaces of a complex vector space and their Maslov index.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.HeegaardFloer.ClassMaslov

/-!
# The Maslov index of a loop of totally real subspaces

The totally real subspaces of `ℂ^d` of dimension `d` are the images of `ℝ^d` under the invertible
complex matrices.  The point `det(A)² / |det(A)|²` of the unit circle depends only on the subspace
`A ℝ^d`, and the Maslov index of a loop of such subspaces is the degree of the loop of these points.
Two transverse subspaces that make angles are joined by a short path.

## Main definitions

* `HeegaardFloer.TotallyRealLoop.IsPath Λ s`: the subspaces `Λ t` form a continuous path.
* `HeegaardFloer.TotallyRealLoop.IsLoopIndex Λ t₀ t₁ μ`: the Maslov index of a loop.
* `HeegaardFloer.TotallyRealLoop.IsShortPath L`: the path turns `d` lines clockwise, by angles less
  than `π`.

## Main results

* `HeegaardFloer.TotallyRealLoop.exists_isLoopIndex`: every loop has a Maslov index.
* `HeegaardFloer.TotallyRealLoop.sum_eq_of_range_eq`: the sum of the angles of a short path depends
  only on its ends.
-/

open Complex Set HeegaardFloer.ClassMaslov
open scoped Topology Real

noncomputable section

namespace HeegaardFloer.TotallyRealLoop

variable {d : ℕ}

/-- The subspaces `Λ t` of `ℂ^d`, for `t` in `s`, form a *continuous path of totally real
subspaces*: they are the images of `ℝ^d` under invertible complex linear maps that depend
continuously on `t`. -/
def IsPath (Λ : ℝ → Set (Fin d → ℂ)) (s : Set ℝ) : Prop :=
  ∃ A : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), ContinuousOn A s ∧
    ∀ t ∈ s, (A t).det ≠ 0 ∧ A t '' realVectors d = Λ t

/-- The integer `μ` is the *Maslov index of the loop* `Λ t`, `t₀ ≤ t ≤ t₁`, of totally real
subspaces of `ℂ^d`: the path is closed, and for a continuous family of invertible complex linear
maps `A t` that send `ℝ^d` onto `Λ t`, the loop `det(A t)² / |det(A t)|²` on the unit circle has
degree `μ`: it is `e^{iθ(t)}` for a continuous function `θ` that grows by `2π μ`. -/
def IsLoopIndex (Λ : ℝ → Set (Fin d → ℂ)) (t₀ t₁ : ℝ) (μ : ℤ) : Prop :=
  Λ t₀ = Λ t₁ ∧ ∃ (A : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (θ : ℝ → ℝ),
    ContinuousOn A (Icc t₀ t₁) ∧ ContinuousOn θ (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, (A t).det ≠ 0 ∧ A t '' realVectors d = Λ t ∧
      ((A t).det / ‖(A t).det‖) ^ 2 = Complex.exp (θ t * I)) ∧
    θ t₁ - θ t₀ = 2 * π * μ

/-- The path `L s`, `0 ≤ s ≤ 1`, of totally real subspaces of `ℂ^d` is *short*: in some complex
coordinates of `ℂ^d` it begins at `ℝ^d` and turns the real line of the `k`-th coordinate clockwise,
by an angle `φ k` between `0` and `π`.  Its ends are transverse; for two transverse lines in the
plane it is the clockwise turn of the one into the other. -/
def IsShortPath (L : ℝ → Set (Fin d → ℂ)) : Prop :=
  ∃ (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (φ : Fin d → ℝ), A.det ≠ 0 ∧ (∀ k, φ k ∈ Ioo 0 π) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      L s = range fun r : Fin d → ℝ => A fun k => Complex.exp (-(s * φ k) * I) * r k

/-! ### The determinant of a frame -/

/-- A real number has no turn. -/
theorem turn_ofReal {x : ℝ} (hx : x ≠ 0) : turn (x : ℂ) = 1 := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have : ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  rw [turn, Complex.norm_real, Real.norm_eq_abs, div_pow, this, div_self (pow_ne_zero 2 hx')]

/-- The turn of a point of the unit circle is its square. -/
theorem turn_exp (x : ℝ) : turn (Complex.exp (x * I)) = Complex.exp ((2 * x : ℝ) * I) := by
  rw [turn, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A linear map that preserves the real vectors has a real determinant. -/
theorem exists_det_eq_ofReal {R : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)}
    (hR : ∀ v ∈ realVectors d, R v ∈ realVectors d) : ∃ r : ℝ, LinearMap.det R = r := by
  refine ⟨(Matrix.of fun i k : Fin d => (R (Pi.single k 1) i).re).det, ?_⟩
  rw [← LinearMap.det_toMatrix', ← Complex.ofRealHom_eq_coe, RingHom.map_det]
  congr 1
  ext i k
  have h := hR (Pi.single k 1) (fun j => by
    by_cases h : j = k
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]) i
  rw [LinearMap.toMatrix'_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  have : (fun j' => if j' = k then (1 : ℂ) else 0) = Pi.single k 1 := by
    funext j
    simp [Pi.single_apply]
  refine Complex.ext ?_ ?_ <;> simp [h]

/-- The turn of the determinant of a frame depends only on the subspace that it spans. -/
theorem turn_det_eq {A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : A '' realVectors d = B '' realVectors d) : turn A.det = turn B.det := by
  let e := LinearMap.equivOfDetNeZero A.toLinearMap hA
  set R : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := e.symm.toLinearMap ∘ₗ B.toLinearMap with hR
  have hAR : ∀ v, A (R v) = B v := fun v => e.apply_symm_apply _
  have hreal : ∀ v ∈ realVectors d, R v ∈ realVectors d := fun v hv => by
    obtain ⟨w, hw, hwv⟩ : B v ∈ A '' realVectors d := h ▸ mem_image_of_mem B hv
    have : R v = w := e.injective ((hAR v).trans hwv.symm)
    rwa [this]
  obtain ⟨r, hr⟩ := exists_det_eq_ofReal hreal
  have hdet : B.det = A.det * r := by
    rw [← hr]
    exact (congrArg LinearMap.det (LinearMap.ext fun v => (hAR v).symm)).trans
      (LinearMap.det_comp _ _)
  have hr0 : r ≠ 0 := fun h0 => hB (by rw [hdet, h0, ofReal_zero, mul_zero])
  rw [hdet, turn_mul, turn_ofReal hr0, mul_one]

/-- The linear map with the diagonal matrix of the numbers `w k`. -/
def diagonal (w : Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal w))

/-- The diagonal map multiplies the coordinates. -/
theorem diagonal_apply (w v : Fin d → ℂ) : diagonal w v = fun k => w k * v k := by
  funext k
  rw [diagonal, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- The determinant of a map after a diagonal one. -/
theorem det_comp_diagonal (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (w : Fin d → ℂ) :
    (A.comp (diagonal w)).det = A.det * ∏ k, w k := by
  refine (LinearMap.det_comp _ _).trans (congrArg _ ?_)
  rw [diagonal, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_diagonal]

/-- The subspace spanned by a frame. -/
theorem image_realVectors (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :
    A '' realVectors d = range fun r : Fin d → ℝ => A fun k => (r k : ℂ) := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => (z k).re, congrArg A (funext fun k => Complex.ext (by simp) (by simp [hz k]))⟩
  · rintro ⟨r, rfl⟩
    exact ⟨fun k => r k, fun k => by simp, rfl⟩

/-- The subspace spanned by a frame after a diagonal map. -/
theorem image_comp_diagonal (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (w : Fin d → ℂ) :
    A.comp (diagonal w) '' realVectors d = range fun r : Fin d → ℝ => A fun k => w k * r k := by
  simp only [image_realVectors, ContinuousLinearMap.comp_apply, diagonal_apply]

/-- The diagonal map depends continuously on the numbers. -/
theorem continuous_diagonal : Continuous (diagonal : (Fin d → ℂ) → _) := by
  rw [continuous_clm_apply]
  intro v
  simp only [diagonal_apply]
  fun_prop

/-! ### Paths and loops -/

/-- A path over the image of a continuous function is a path. -/
theorem IsPath.comp {Λ : ℝ → Set (Fin d → ℂ)} {s s' : Set ℝ} (h : IsPath Λ s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s') (hs : MapsTo f s' s) : IsPath (fun t => Λ (f t)) s' := by
  obtain ⟨A, hAc, hA⟩ := h
  exact ⟨fun t => A (f t), hAc.comp hf hs, fun t ht => hA _ (hs ht)⟩

/-- Being a path depends only on the subspaces over the parameters in question. -/
theorem IsPath.congr {Λ Λ' : ℝ → Set (Fin d → ℂ)} {s : Set ℝ} (h : IsPath Λ s)
    (hs : ∀ t ∈ s, Λ' t = Λ t) : IsPath Λ' s := by
  obtain ⟨A, hAc, hA⟩ := h
  exact ⟨A, hAc, fun t ht => ⟨(hA t ht).1, (hA t ht).2.trans (hs t ht).symm⟩⟩

/-- Two paths that follow each other are one path. -/
theorem IsPath.union {Λ : ℝ → Set (Fin d → ℂ)} {t₀ t₁ t₂ : ℝ} (h₀ : t₀ ≤ t₁) (h₂ : t₁ ≤ t₂)
    (h : IsPath Λ (Icc t₀ t₁)) (h' : IsPath Λ (Icc t₁ t₂)) : IsPath Λ (Icc t₀ t₂) := by
  obtain ⟨A, hAc, hA⟩ := h
  obtain ⟨B, hBc, hB⟩ := h'
  have hA₁ := hA t₁ (right_mem_Icc.2 h₀)
  have hB₁ := hB t₁ (left_mem_Icc.2 h₂)
  let e := LinearMap.equivOfDetNeZero (B t₁).toLinearMap hB₁.1
  -- the real change of frames at the common point
  set R : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ (A t₁).toLinearMap) with hR
  have hBR : ∀ v, B t₁ (R v) = A t₁ v := fun v => e.apply_symm_apply _
  have hBR' : (B t₁).comp R = A t₁ := ContinuousLinearMap.ext hBR
  have hdet : R.det ≠ 0 := fun h0 => hA₁.1 (by
    rw [← hBR']
    exact (LinearMap.det_comp _ _).trans (mul_eq_zero_of_right _ h0))
  have himg : R '' realVectors d = realVectors d := by
    have hinj : Function.Injective (B t₁) := e.injective
    rw [← hinj.image_injective.eq_iff, ← image_comp, hB₁.2, ← hA₁.2]
    exact image_congr fun v _ => hBR v
  refine ⟨fun t => if t ≤ t₁ then A t else (B t).comp R, ?_, fun t ht => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h₀ h₂]
    refine ContinuousOn.union_of_isClosed (hAc.congr fun t ht => if_pos ht.2)
      ((((ContinuousLinearMap.compL ℂ _ _ _).flip R).continuous.comp_continuousOn hBc).congr
        fun t ht => ?_) isClosed_Icc isClosed_Icc
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact (if_pos le_rfl).trans hBR'.symm
    · exact if_neg hlt.not_ge
  · dsimp only
    split_ifs with hle
    · exact hA t ⟨ht.1, hle⟩
    · have hBt := hB t ⟨(not_le.1 hle).le, ht.2⟩
      refine ⟨fun h0 => mul_ne_zero hBt.1 hdet ((LinearMap.det_comp _ _).symm.trans h0), ?_⟩
      rw [← hBt.2]
      conv_rhs => rw [← himg]
      exact (image_image (B t) R _).symm

/-- Two continuous angles of the same points that agree at the beginning agree. -/
theorem eq_of_exp_eq {f g : ℝ → ℝ} {t₀ t₁ : ℝ} (hf : ContinuousOn f (Icc t₀ t₁))
    (hg : ContinuousOn g (Icc t₀ t₁))
    (he : ∀ t ∈ Icc t₀ t₁, Complex.exp (f t * I) = Complex.exp (g t * I)) (h0 : f t₀ = g t₀)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) : f t = g t :=
  Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hf hg
    (fun s hs => Circle.ext (he s hs)) (left_mem_Icc.2 (ht.1.trans ht.2)) h0 ht

/-- Every loop of totally real subspaces has a Maslov index. -/
theorem exists_isLoopIndex {Λ : ℝ → Set (Fin d → ℂ)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (h : IsPath Λ (Icc t₀ t₁)) (h₀ : Λ t₀ = Λ t₁) : ∃ μ, IsLoopIndex Λ t₀ t₁ μ := by
  obtain ⟨A, hAc, hA⟩ := h
  have hm : ∀ t ∈ Icc t₀ t₁, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 0 ×ˢ Icc t₀ t₁ := fun t ht =>
    ⟨⟨le_rfl, le_rfl⟩, ht⟩
  obtain ⟨θ, hθc, hθ⟩ := exists_turn_lift (s₀ := 0) (s₁ := 0) (D := fun b => (A b.2).det)
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hAc.comp continuous_snd.continuousOn fun b hb => hb.2)) fun b hb => (hA _ hb.2).1
  have h₀' := hA t₀ (left_mem_Icc.2 ht)
  have h₁' := hA t₁ (right_mem_Icc.2 ht)
  have he : Complex.exp (θ (0, t₁) * I) = Complex.exp (θ (0, t₀) * I) := by
    rw [hθ _ (hm _ (left_mem_Icc.2 ht)), hθ _ (hm _ (right_mem_Icc.2 ht))]
    exact turn_det_eq h₁'.1 h₀'.1 (by rw [h₀'.2, h₁'.2, h₀])
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨n, h₀, A, fun t => θ (0, t), hAc, hθc.comp (by fun_prop) hm,
    fun t ht => ⟨(hA t ht).1, (hA t ht).2, (hθ _ (hm t ht)).symm⟩, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-! ### Short paths -/

/-- The determinant of the frames that turn the coordinate lines with constant speed. -/
theorem det_comp_diagonal_exp (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (φ : Fin d → ℝ) (s : ℝ) :
    (A.comp (diagonal fun k => Complex.exp (-(s * φ k) * I))).det =
      A.det * Complex.exp ((-(s * ∑ k, φ k) : ℝ) * I) := by
  rw [det_comp_diagonal, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]

/-- A short path is a path. -/
theorem IsShortPath.isPath {L : ℝ → Set (Fin d → ℂ)} (h : IsShortPath L) :
    IsPath L (Icc 0 1) := by
  obtain ⟨A, φ, hA, -, hL⟩ := h
  refine ⟨fun s => A.comp (diagonal fun k => Complex.exp (-(s * φ k) * I)),
    ((ContinuousLinearMap.compL ℂ _ _ _ A).continuous.comp (continuous_diagonal.comp
      (by fun_prop))).continuousOn, fun s hs => ⟨?_, ?_⟩⟩
  · rw [det_comp_diagonal_exp]
    exact mul_ne_zero hA (Complex.exp_ne_zero _)
  · rw [image_comp_diagonal, hL s hs]

/-- Being short depends only on the subspaces over the unit interval. -/
theorem IsShortPath.congr {L L' : ℝ → Set (Fin d → ℂ)} (h : IsShortPath L)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, L' s = L s) : IsShortPath L' := by
  obtain ⟨A, φ, hA, hφ, hLs⟩ := h
  exact ⟨A, φ, hA, hφ, fun s hs => (hL s hs).trans (hLs s hs)⟩

/-- Along a short path the double argument of the determinant falls by twice the sum of the angles
by which the lines are turned. -/
theorem angle_one_eq {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hA : A.det ≠ 0) {φ : Fin d → ℝ}
    {B : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 1))
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, (B s).det ≠ 0 ∧ B s '' realVectors d =
        (range fun r : Fin d → ℝ => A fun k => Complex.exp (-(s * φ k) * I) * r k) ∧
      turn (B s).det = Complex.exp (θ s * I)) : θ 1 = θ 0 - 2 * ∑ k, φ k := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      Complex.exp (θ s * I) = turn A.det * Complex.exp ((-(s * (2 * ∑ k, φ k)) : ℝ) * I) :=
    fun s hs => by
      obtain ⟨h0, himg, ht⟩ := hB s hs
      have hdet := det_comp_diagonal_exp A φ s
      rw [← ht, turn_det_eq h0 (hdet ▸ mul_ne_zero hA (Complex.exp_ne_zero _))
        (himg.trans (image_comp_diagonal _ _).symm), hdet, turn_mul, turn_exp]
      congr 3
      push_cast
      ring
  have h := eq_of_exp_eq (g := fun s => θ 0 - s * (2 * ∑ k, φ k)) hθ (by fun_prop)
    (fun s hs => ?_) (by simp) (right_mem_Icc.2 zero_le_one)
  · simpa using h
  · have h0 := key 0 (left_mem_Icc.2 zero_le_one)
    rw [zero_mul, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    rw [key s hs, ← h0, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The sum of the angles by which `d` lines are turned depends only on the subspaces before and
after the turn. -/
theorem sum_eq_of_range_eq {A A' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hA : A.det ≠ 0)
    (hA' : A'.det ≠ 0) {φ φ' : Fin d → ℝ} (hφ : ∀ k, φ k ∈ Ioo 0 π) (hφ' : ∀ k, φ' k ∈ Ioo 0 π)
    (h₀ : A '' realVectors d = A' '' realVectors d)
    (h₁ : (range fun r : Fin d → ℝ => A fun k => Complex.exp (-(φ k) * I) * r k) =
      range fun r : Fin d → ℝ => A' fun k => Complex.exp (-(φ' k) * I) * r k) :
    ∑ k, φ k = ∑ k, φ' k := by
  have hinj : Function.Injective A := (LinearMap.equivOfDetNeZero A.toLinearMap hA).injective
  have hsingle : ∀ j, (Pi.single j 1 : Fin d → ℂ) ∈ realVectors d := fun j k => by
    by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hM : ∀ j, ∃ m ∈ realVectors d, A m = A' (Pi.single j 1) := fun j =>
    (h₀ ▸ mem_image_of_mem A' (hsingle j) : A' (Pi.single j 1) ∈ A '' realVectors d)
  choose m hm hmA using hM
  set M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j k => (m j k).re with hMdef
  have hmM : ∀ j k, m j k = (M j k : ℂ) := fun j k => Complex.ext (by simp [hMdef])
    (by simp [hm j k])
  -- a coefficient that does not vanish belongs to equal angles
  have key : ∀ j k, M j k * φ k = φ' j * M j k := fun j k => by
    obtain ⟨r, hr⟩ : A' (fun k => Complex.exp (-(φ' k) * I) * ((Pi.single j 1 : Fin d → ℝ) k : ℂ)) ∈
        range fun r : Fin d → ℝ => A fun k => Complex.exp (-(φ k) * I) * r k :=
      h₁ ▸ mem_range_self _
    have hs : (fun k => Complex.exp (-(φ' k) * I) * ((Pi.single j 1 : Fin d → ℝ) k : ℂ)) =
        Complex.exp (-(φ' j) * I) • (Pi.single j 1 : Fin d → ℂ) := by
      funext i
      by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [hs, map_smul, ← hmA, ← map_smul] at hr
    have hk := congrFun (hinj hr) k
    rw [Pi.smul_apply, smul_eq_mul, hmM] at hk
    have hk' : (r k : ℂ) = Complex.exp ((φ k - φ' j : ℝ) * I) * M j k := by
      have h0 := Complex.exp_ne_zero (-(φ k) * I)
      rw [← mul_right_inj' h0, hk, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have him := congrArg Complex.im hk'
    rw [Complex.ofReal_im, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im] at him
    rcases mul_eq_zero.1 him.symm with h | h
    · have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(hφ k).1, (hφ' j).2])
        (by linarith [(hφ k).2, (hφ' j).1])).1 h
      rw [sub_eq_zero.1 this, mul_comm]
    · rw [h, zero_mul, mul_zero]
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hsum : ∑ j, (v j : ℂ) • m j = 0 := by
      funext k
      rw [Finset.sum_apply]
      have := congrFun hv k
      simp only [Pi.smul_apply, smul_eq_mul, hmM, Pi.zero_apply]
      exact_mod_cast this
    have hA'0 : A' (fun k => (v k : ℂ)) = 0 := by
      have hv' : (fun k => (v k : ℂ)) = ∑ j, (v j : ℂ) • (Pi.single j 1 : Fin d → ℂ) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv', map_sum, ← map_zero A, ← hsum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hmA]
    have h := (LinearMap.equivOfDetNeZero A'.toLinearMap hA').injective
      (hA'0.trans (map_zero A').symm)
    exact hv0 (funext fun k => Complex.ofReal_eq_zero.1 (congrFun h k))
  have hmul : M * Matrix.diagonal φ = Matrix.diagonal φ' * M := by
    ext j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, key]
  have htr : (Matrix.diagonal φ').trace = (Matrix.diagonal φ).trace := by
    rw [← Matrix.mul_nonsing_inv_cancel_right M (Matrix.diagonal φ') hdet, ← hmul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]
  rw [Matrix.trace_diagonal, Matrix.trace_diagonal] at htr
  exact htr.symm

end HeegaardFloer.TotallyRealLoop
