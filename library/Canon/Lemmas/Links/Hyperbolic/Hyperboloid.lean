import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Published.Hyperbolic.Hyperboloid

/-!
# The isometry from the upper half-space to the hyperboloid

The map `Published.Hyperbolic.hyperboloidPoint` is an isometry from the upper half-space model of
hyperbolic space onto the upper sheet of the hyperboloid, and every bijection of the sheet that
preserves the Minkowski form is the restriction of a Lorentz transformation.

## Main results

* `Published.Hyperbolic.minkowskiForm_hyperboloidPoint`: the Minkowski form of the images of `x`
  and `y` is `-cosh d(x, y)`.
* `Published.Hyperbolic.bijective_hyperboloidPoint`: the map is a bijection from the upper
  half-space to the upper sheet of the hyperboloid.
* `Published.Hyperbolic.exists_mem_lorentzGroup`: a bijection of the upper sheet that preserves the
  Minkowski form is linear.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)
open Hyperboloid Matrix

namespace Published.Hyperbolic

variable {m n : ℕ}

/-! ### The isometry between the two models -/

/-- The Minkowski form of two vectors that are given by the first coordinate, the middle
coordinates and the last coordinate. -/
theorem minkowskiForm_cons_snoc (a b c d : ℝ) (v w : Fin n → ℝ) :
    minkowskiForm (n := n + 1) (Fin.cons a (Fin.snoc (α := fun _ => ℝ) v b))
      (Fin.cons c (Fin.snoc (α := fun _ => ℝ) w d)) = -(a * c) + (∑ i, v i * w i + b * d) := by
  simp [minkowskiForm, Fin.sum_univ_castSucc]

/-- The squared norm of a point of the upper half-space is the sum of the squares of its
horizontal coordinates and of its height. -/
theorem norm_sq_eq_sum_add_height_sq (x : HalfSpaceModel n) :
    ‖x.1‖ ^ 2 = ∑ i : Fin n, x.1 i.castSucc ^ 2 + x.height ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl

/-- The Minkowski form of the images of two points `x` and `y` of the upper half-space is
`-cosh d(x, y)`. -/
theorem minkowskiForm_hyperboloidPoint (x y : HalfSpaceModel n) :
    minkowskiForm (hyperboloidPoint x) (hyperboloidPoint y) = -Real.cosh (dist x y) := by
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have h : ‖x.1 - y.1‖ ^ 2 = ‖x.1‖ ^ 2 + ‖y.1‖ ^ 2 -
      2 * (∑ i : Fin n, x.1 i.castSucc * y.1 i.castSucc + x.height * y.height) := by
    rw [norm_sub_sq_real, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, HalfSpaceModel.height]
    simp_rw [mul_comm (y.1 _)]
    ring
  refine (minkowskiForm_cons_snoc _ _ _ _ _ _).trans ?_
  simp only [div_mul_div_comm, ← Finset.sum_div]
  rw [HalfSpaceModel.cosh_dist, h]
  field_simp
  ring

/-- The image of a point of the upper half-space lies on the upper sheet of the hyperboloid. -/
theorem hyperboloidPoint_mem_upperSheet (x : HalfSpaceModel n) :
    hyperboloidPoint x ∈ upperSheet (n + 1) := by
  have hx : 0 < x.height := x.2
  refine ⟨?_, ?_⟩
  · rw [minkowskiForm_hyperboloidPoint, dist_self, Real.cosh_zero]
  · rw [hyperboloidPoint, Fin.cons_zero]
    positivity

/-- Different points of the upper half-space have different images on the hyperboloid. -/
theorem injective_hyperboloidPoint : Function.Injective (hyperboloidPoint (n := n)) := by
  intro x y h
  have h1 := minkowskiForm_hyperboloidPoint x y
  rw [h, minkowskiForm_hyperboloidPoint, neg_inj, dist_self, Real.cosh_zero] at h1
  exact dist_eq_zero.1 (not_not.1 fun h2 => (Real.one_lt_cosh.2 h2).ne h1)

/-- On the upper sheet of the hyperboloid the first coordinate is larger than the last one. -/
theorem last_lt_zero {X : Fin (n + 2) → ℝ} (hX : X ∈ upperSheet (n + 1)) :
    X (Fin.last (n + 1)) < X 0 := by
  obtain ⟨h, h0⟩ := hX
  rw [minkowskiForm, Fin.sum_univ_castSucc] at h
  have h1 : 0 ≤ ∑ i : Fin n, X i.castSucc.succ * X i.castSucc.succ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : X (Fin.last (n + 1)) * X (Fin.last (n + 1)) < X 0 * X 0 := by
    rw [← Fin.succ_last]
    linarith
  exact lt_of_mul_self_lt_mul_self₀ h0.le h2

/-- Every point `X` of the upper sheet of the hyperboloid is the image of the point of the upper
half-space with height `1 / (X₀ - Xₙ₊₁)` and horizontal coordinates `Xᵢ / (X₀ - Xₙ₊₁)`. -/
theorem exists_hyperboloidPoint_eq {X : Fin (n + 2) → ℝ} (hX : X ∈ upperSheet (n + 1)) :
    ∃ x : HalfSpaceModel n, hyperboloidPoint x = X := by
  have h0 : 0 < X 0 - X (Fin.last (n + 1)) := sub_pos.2 (last_lt_zero hX)
  have h1 : ∑ i : Fin n, X i.castSucc.succ ^ 2 + 1 =
      (X 0 - X (Fin.last (n + 1))) * (X 0 + X (Fin.last (n + 1))) := by
    have h := hX.1
    rw [minkowskiForm, Fin.sum_univ_castSucc, Fin.succ_last] at h
    simp only [← sq] at h
    linarith
  have h2 : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (fun i => X i.castSucc.succ / (X 0 - X (Fin.last (n + 1))))
      (1 / (X 0 - X (Fin.last (n + 1)))))‖ ^ 2 =
      (X 0 + X (Fin.last (n + 1))) / (X 0 - X (Fin.last (n + 1))) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, div_pow, ← Finset.sum_div]
    rw [one_pow, ← add_div, h1, sq, mul_div_mul_left _ _ h0.ne']
  refine ⟨⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => X i.castSucc.succ / (X 0 - X (Fin.last (n + 1))))
    (1 / (X 0 - X (Fin.last (n + 1))))), by simpa using last_lt_zero hX⟩, funext fun i => ?_⟩
  simp only [hyperboloidPoint, HalfSpaceModel.height, h2, Fin.snoc_last, Fin.snoc_castSucc]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero]
    field_simp
    ring
  · rw [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, Fin.succ_last]
      field_simp
      ring
    · rw [Fin.snoc_castSucc]
      field_simp

/-- The standard isometry is a bijection from the upper half-space to the upper sheet of the
hyperboloid. -/
theorem bijective_hyperboloidPoint (n : ℕ) :
    Function.Bijective fun x : HalfSpaceModel n =>
      (⟨hyperboloidPoint x, hyperboloidPoint_mem_upperSheet x⟩ : upperSheet (n + 1)) := by
  refine ⟨fun x y h => injective_hyperboloidPoint (congrArg Subtype.val h), fun X => ?_⟩
  obtain ⟨x, hx⟩ := exists_hyperboloidPoint_eq X.2
  exact ⟨x, Subtype.ext hx⟩

/-! ### Lorentz transformations -/

/-- The Minkowski form is bilinear. -/
theorem exists_bilinForm_eq_minkowskiForm (m : ℕ) :
    ∃ B : LinearMap.BilinForm ℝ (Fin (m + 1) → ℝ), ∀ v w, B v w = minkowskiForm v w :=
  ⟨LinearMap.mk₂ ℝ minkowskiForm
    (fun u v w => by
      simp only [minkowskiForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun a v w => by
      simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring)
    (fun u v w => by
      simp only [minkowskiForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun a v w => by
      simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]
      ring), fun _ _ => rfl⟩

/-- A vector whose Minkowski form with every vector vanishes is zero. -/
theorem eq_zero_of_forall_minkowskiForm_eq_zero {v : Fin (m + 1) → ℝ}
    (h : ∀ w, minkowskiForm v w = 0) : v = 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [minkowskiForm] using h (Pi.single 0 1)
  · simpa [minkowskiForm, Pi.single_apply, Fin.succ_ne_zero, ne_comm] using h (Pi.single i.succ 1)

/-- The upper sheet of the hyperboloid spans Minkowski space. -/
theorem span_upperSheet (m : ℕ) : Submodule.span ℝ (upperSheet m) = ⊤ := by
  have h0 : Pi.single 0 1 ∈ upperSheet m := by
    refine ⟨?_, ?_⟩ <;> simp [minkowskiForm]
  refine top_unique ((Pi.basisFun ℝ (Fin (m + 1))).span_eq.symm.trans_le (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  refine Fin.cases (Submodule.subset_span h0) (fun i => ?_) i
  have h1 : √2 • Pi.single 0 1 + Pi.single i.succ 1 ∈ upperSheet m := by
    refine ⟨?_, ?_⟩
    · simp [minkowskiForm, Pi.single_apply, (Fin.succ_ne_zero _).symm]
      norm_num
    · simp [(Fin.succ_ne_zero _).symm]
  rw [← add_sub_cancel_left (√2 • Pi.single 0 1) (Pi.single i.succ 1 : Fin (m + 1) → ℝ)]
  exact Submodule.sub_mem _ (Submodule.subset_span h1)
    (Submodule.smul_mem _ _ (Submodule.subset_span h0))

/-- Two matrices that agree on the upper sheet of the hyperboloid are equal. -/
theorem eq_of_forall_mulVec_eq {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : ∀ X ∈ upperSheet m, A *ᵥ X = B *ᵥ X) : A = B :=
  toLin'.injective (LinearMap.ext_on (span_upperSheet m) h)

/-- Every bijection of the upper sheet of the hyperboloid that preserves the Minkowski form is
the restriction of a Lorentz transformation. -/
theorem exists_mem_lorentzGroup (G : upperSheet m ≃ upperSheet m)
    (hG : ∀ X Y, minkowskiForm (G X).1 (G Y).1 = minkowskiForm X.1 Y.1) :
    ∃ A ∈ lorentzGroup m,
      ∀ X, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ X.1 = (G X).1 := by
  obtain ⟨B, hB⟩ := exists_bilinForm_eq_minkowskiForm m
  set b := Module.Basis.ofSpan (span_upperSheet m).ge
  have hb (i) : b i ∈ upperSheet m :=
    Module.Basis.ofSpan_subset (span_upperSheet m).ge (Set.mem_range_self i)
  set T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) := b.constr ℝ fun i => (G ⟨b i, hb i⟩).1
  have hTb (i) : T (b i) = (G ⟨b i, hb i⟩).1 := b.constr_basis ℝ _ i
  have hTT (v w) : minkowskiForm (T v) (T w) = minkowskiForm v w := by
    have h : B.compl₁₂ T T = B := b.ext fun i => b.ext fun j => by
      rw [LinearMap.compl₁₂_apply, hB, hB, hTb, hTb, hG]
    rw [← hB, ← hB, ← LinearMap.compl₁₂_apply, h]
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv =>
      eq_zero_of_forall_minkowskiForm_eq_zero fun w => ?_
    rw [← hTT, hv, ← hB, map_zero, LinearMap.zero_apply]
  have hsurj : Function.Surjective T := LinearMap.surjective_of_injective hinj
  have hTG (X : upperSheet m) : T X.1 = (G X).1 := by
    refine sub_eq_zero.1 (eq_zero_of_forall_minkowskiForm_eq_zero fun w => ?_)
    obtain ⟨w, rfl⟩ := hsurj w
    have h : B.compl₁₂ (LinearMap.id (M := Fin (m + 1) → ℝ)) T (G X).1 = B X.1 :=
      b.ext fun i => by
        rw [LinearMap.compl₁₂_apply, hB, hB, hTb]
        exact hG _ _
    rw [← hB, map_sub, LinearMap.sub_apply, hB, hTT, ← hB, ← h, LinearMap.compl₁₂_apply,
      LinearMap.id_apply, sub_self]
  set u := LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩)
  have hu (v) : (GeneralLinearGroup.toLin.symm u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v =
      T v := by
    rw [← mulVecLin_apply, ← GeneralLinearGroup.coe_toLin, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨GeneralLinearGroup.toLin.symm u, ⟨fun v w => by rw [hu, hu, hTT], fun x => ?_⟩,
    fun X => by rw [hu, hTG]⟩
  rw [hu]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h := hTG (G.symm ⟨T x, hx⟩)
    rw [G.apply_symm_apply] at h
    exact hinj h ▸ (G.symm ⟨T x, hx⟩).2
  · rw [hTG ⟨x, hx⟩]
    exact (G ⟨x, hx⟩).2

end Published.Hyperbolic

end
