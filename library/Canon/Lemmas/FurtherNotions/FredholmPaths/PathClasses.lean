/-
Real K-theory of a point in degree -1.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.FurtherNotions.FredholmPaths.Parity
import Canon.Lemmas.FurtherNotions.FredholmPaths.PointClasses

/-!
# Real K-theory of a point in degree `-1`

Along a path of Fredholm operators that begins with the identity one finds invertible operators
`C s` for which `f s * C s` differs from the identity by an operator with values in a fixed subspace
of finite dimension.  So the path is homotopic, with invertible ends, to a segment from the identity
to an invertible operator of this kind, and the sign of the determinant decides whether that is
the constant path or the path of a reflection.  Hence `KO⁻¹` of a point has exactly two classes.

## Main results

* `FurtherNotions.exists_parametrix`: the operators `C s`.
* `FurtherNotions.card_koClasses_neg_one`: `KO⁻¹` of a point has exactly two classes.
-/

open Topology Set Module KTheory unitInterval ContinuousLinearMap
open scoped InnerProductSpace LinearMap.FiniteRangeSetoid

noncomputable section

universe u

namespace FurtherNotions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Operators that differ by values in a subspace of finite dimension. -/
theorem equiv_of_forall_sub_mem {V : Submodule ℝ H} [FiniteDimensional ℝ V] {S T : H →L[ℝ] H}
    (h : ∀ x, S x - T x ∈ V) : S.toLinearMap ≈ T.toLinearMap := by
  refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2
    (((Submodule.fg_iff_finiteDimensional V).2 inferInstance).of_le ?_)
  rintro _ ⟨x, rfl⟩
  exact h x

/-- An injective Fredholm operator of index zero is invertible. -/
theorem isUnit_of_injective {T : H →L[ℝ] H} (hT : IsFredholm T) (h : T.toLinearMap.index = 0)
    (hi : Function.Injective T) : IsUnit T := by
  rw [LinearMap.index_of_injective hi, neg_eq_zero, Nat.cast_eq_zero] at h
  have := hT.finite_coker
  have : Subsingleton (H ⧸ T.range) := finrank_zero_iff.1 h
  exact isUnit_iff_bijective.2
    ⟨hi, LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 this)⟩

/-- Along a path of Fredholm operators that begins with the identity there are right inverses modulo
a subspace of finite dimension that are invertible. -/
theorem exists_parametrix {f : I → H →L[ℝ] H} (hf : Continuous f) (h : ∀ s, IsFredholm (f s))
    (h₀ : f 0 = 1) (V₀ : Submodule ℝ H) [FiniteDimensional ℝ V₀] :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ V₀ ≤ V ∧ ∃ C : I → H →L[ℝ] H, Continuous C ∧
      C 0 = 1 ∧ (∀ s, IsUnit (C s)) ∧ ∀ s x, f s (C s x) - x ∈ V := by
  obtain ⟨V, hV, hV₀, hVf⟩ := exists_forall_le_norm_adjoint hf h V₀
  have hu (s : I) : IsUnit (complementGram V (f s)) :=
    let ⟨_, hc, h⟩ := hVf s
    isUnit_complementGram hc h
  obtain ⟨G, hG, hGx⟩ := exists_transport (V := V) (f := fun z ↦ f (z.1 * z.2)) (by fun_prop)
    fun z ↦ hu _
  simp only [mul_zero, mul_one, h₀] at hGx
  let C (s : I) : H →L[ℝ] H := G s * V.starProjection + complementSection V (f s)
  have hsub (s : I) (x : H) : f s (C s x) - x ∈ V := by
    have h1 := ((hGx s (V.starProjection x)).1 (V.starProjection_apply_mem x)).1
    have h2 := map_complementSection_sub_mem (hu s) x
    convert V.add_mem h1 h2 using 1
    simp [C]
    abel
  refine ⟨V, hV, hV₀, C, (hG.mul continuous_const).add (continuous_complementSection hf hu), ?_,
    fun s ↦ ?_, hsub⟩
  · ext x : 1
    have h1 : G 0 (V.starProjection x) = V.starProjection x :=
      (hGx 0 _).2 fun t ↦ by rw [zero_mul, h₀]; exact V.starProjection_apply_mem x
    have hQ : Vᗮ.starProjection * Vᗮ.starProjection = Vᗮ.starProjection :=
      Vᗮ.isIdempotentElem_starProjection
    have h2 : complementGram V (1 : H →L[ℝ] H) = 1 := by
      rw [complementGram, ← star_eq_adjoint, star_one, mul_one, mul_one, hQ,
        Submodule.starProjection_orthogonal', add_sub_cancel]
    change G 0 (V.starProjection x) + complementSection V (f 0) x = x
    rw [h₀, complementSection, h2, Ring.inverse_one, ← star_eq_adjoint, star_one, one_mul, mul_one,
      hQ, h1, Submodule.starProjection_add_starProjection_orthogonal]
  · obtain ⟨v, hv⟩ := (h s).exists_isQuasiInverse
    have hCv : (C s).toLinearMap ≈ v.toLinearMap := by
      have h1 : (f s).toLinearMap ∘ₗ (C s).toLinearMap ≈ .id :=
        equiv_of_forall_sub_mem (S := f s * C s) (T := 1) (hsub s)
      calc
        (C s).toLinearMap = .id ∘ₗ (C s).toLinearMap := rfl
        _ ≈ (v.toLinearMap ∘ₗ (f s).toLinearMap) ∘ₗ (C s).toLinearMap := by grw [hv.1.equiv]
        _ = v.toLinearMap ∘ₗ ((f s).toLinearMap ∘ₗ (C s).toLinearMap) := rfl
        _ ≈ v.toLinearMap ∘ₗ .id := by grw [h1]
        _ = v.toLinearMap := rfl
    have hvF : IsFredholm v := .of_isQuasiInverse hv.symm
    refine isUnit_of_injective (isFredholm_of_equiv hvF hCv) ?_ ?_
    · rw [index_eq_of_joinedIn (joinedIn_isFredholm_of_equiv hvF hCv), index_quasiInverse hv,
        (FloerAnalysis.isFredholm_index_eq_of_preconnected hf
          (fun t ↦ ⟨(h t).finite_ker, (h t).isClosed_range⟩) (h 0) s).2, h₀, neg_eq_zero]
      exact LinearMap.index_id
    · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      have hxV : x ∈ V := by
        have := hsub s x
        rw [hx, map_zero, zero_sub] at this
        simpa using V.neg_mem this
      have h1 : V.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hxV
      have h2 : Vᗮ.starProjection x = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).2 (by rwa [Submodule.orthogonal_orthogonal])
      refine ((hGx s x).1 hxV).2 ?_
      simpa [C, complementSection, h1, h2] using hx

/-- The part of an operator from a subspace to itself. -/
def compress (V : Submodule ℝ H) [V.HasOrthogonalProjection] (u : H →L[ℝ] H) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto ∘L u ∘L V.subtypeL

omit [CompleteSpace H] in
/-- It is the operator itself if that moves vectors within the subspace. -/
theorem coe_compress {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H}
    (h : ∀ x, u x - x ∈ V) (v : V) : (compress V u v : H) = u v :=
  Submodule.starProjection_eq_self_iff.2 (by simpa using V.add_mem (h v) v.2)

/-- The invertible operators that differ from the identity by values in `V`. -/
def nearOne (V : Submodule ℝ H) : Set (H →L[ℝ] H) :=
  {u | IsUnit u ∧ ∀ x, u x - x ∈ V}

/-- An operator that moves vectors within `V` is invertible if its determinant on `V` is not
zero. -/
theorem mem_nearOne_iff {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H} :
    u ∈ nearOne V ↔ (compress V u).det ≠ 0 ∧ ∀ x, u x - x ∈ V := by
  refine and_congr_left fun h ↦ ⟨fun hu h0 ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
    refine hv0 (Subtype.ext ((isUnit_iff_bijective.1 hu).1 ?_))
    rw [← coe_compress h, show compress V u v = 0 from hv]
    simp
  · have h1 : u.toLinearMap ≈ (1 : H →L[ℝ] H).toLinearMap := equiv_of_forall_sub_mem h
    have h1F : IsFredholm (1 : H →L[ℝ] H) := isFredholm_of_isUnit isUnit_one
    refine isUnit_of_injective (isFredholm_of_equiv h1F h1)
      ((index_eq_of_joinedIn (joinedIn_isFredholm_of_equiv h1F h1)).trans LinearMap.index_id)
      ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
    have hxV : x ∈ V := by simpa [hx] using h x
    have hx' : compress V u ⟨x, hxV⟩ = 0 := Subtype.ext ((coe_compress h _).trans hx)
    by_contra hx0
    exact h0 (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hk ↦
      hx0 congr(($((Submodule.eq_bot_iff _).1 hk _ hx')).1))

/-- Such an operator of positive determinant is joined to the identity. -/
theorem joinedIn_nearOne_one {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H}
    (hu : u ∈ nearOne V) (h : 0 < (compress V u).det) : JoinedIn (nearOne V) u 1 := by
  let T (N : V →L[ℝ] V) : H →L[ℝ] H := extendByOne V.subtypeL V.orthogonalProjectionOnto N
  have hTV (N x) : T N x - x ∈ V := by
    simpa [T, extendByOne] using V.sub_mem (N _).2 (V.starProjection_apply_mem x)
  have hT (N) : compress V (T N) = N := by
    ext v
    rw [coe_compress (hTV N)]
    simp [T, extendByOne]
  refine (JoinedIn.of_segment_subset (y := T (compress V u)) ?_).trans ?_
  · rintro _ ⟨a, b, -, -, hab, rfl⟩
    refine mem_nearOne_iff.2 ⟨?_, fun x ↦ ?_⟩
    · have : compress V (a • u + b • T (compress V u)) = compress V u := by
        calc
          _ = a • compress V u + b • compress V (T (compress V u)) := by
            simp [compress, add_comp, comp_add]
          _ = (a + b) • compress V u := by rw [hT]; exact (add_smul a b _).symm
          _ = compress V u := by rw [hab, one_smul]
      rw [this]
      exact h.ne'
    · convert V.add_mem (V.smul_mem a (hu.2 x)) (V.smul_mem b (hTV (compress V u) x)) using 1
      obtain rfl : b = 1 - a := by linarith
      simp
      module
  · let b := Module.finBasis ℝ V
    let φ : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ →ₗ[ℝ] V →L[ℝ] V :=
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (Matrix.toLin b b).toLinearMap
    have hφ : Continuous fun M ↦ T (φ M) := by
      have := φ.continuous_of_finiteDimensional
      simp only [T, extendByOne]
      fun_prop
    have h1 : φ (LinearMap.toMatrix b b (compress V u)) = compress V u := by
      ext1
      simp [φ]
    have h2 : LinearMap.toMatrix b b (compress V u) ∈ Matrix.DetPos (Fin (finrank ℝ V)) := by
      change 0 < (LinearMap.toMatrix b b (compress V u).toLinearMap).det
      rwa [LinearMap.det_toMatrix]
    have h3 : φ 1 = 1 := by
      ext1
      simp [φ]
    have := ((Matrix.joinedIn_detPos_one h2).map hφ).mono (V := nearOne V) ?_
    · rwa [h1, h3, show T 1 = 1 from extendByOne_one _ _] at this
    · rintro _ ⟨M, hM, rfl⟩
      refine mem_nearOne_iff.2 ⟨?_, hTV _⟩
      rw [hT]
      exact ((LinearMap.det_toLin b M).trans_ne (ne_of_gt hM))

/-- The paths of Fredholm operators with invertible ends. -/
def IsFredholmPath (f : C(I, H →L[ℝ] H)) : Prop :=
  (∀ s, IsFredholm (f s)) ∧ IsUnit (f 0) ∧ IsUnit (f 1)

/-- The segment from the identity to an operator. -/
def fromOne (u : H →L[ℝ] H) : C(I, H →L[ℝ] H) :=
  ⟨fun s ↦ 1 + (s : ℝ) • (u - 1), by fun_prop⟩

omit [CompleteSpace H] in
/-- Products of Fredholm operators are Fredholm. -/
theorem isFredholm_mul {S T : H →L[ℝ] H} (hS : IsFredholm S) (hT : IsFredholm T) :
    IsFredholm (S * T) := by
  obtain ⟨v, hv⟩ := hS.exists_isQuasiInverse
  obtain ⟨w, hw⟩ := hT.exists_isQuasiInverse
  exact .of_isQuasiInverse (v := w ∘L v) (hw.comp hv)

omit [CompleteSpace H] in
/-- Multiplication with a path of invertible operators keeps the class of a path. -/
theorem homotopicWith_mul_left {f : C(I, H →L[ℝ] H)} (hf : IsFredholmPath f) {a b : H →L[ℝ] H}
    (h : JoinedIn {u : H →L[ℝ] H | IsUnit u} a b) :
    (ContinuousMap.const I a * f).HomotopicWith (ContinuousMap.const I b * f) IsFredholmPath := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨{  toFun := fun z ↦ γ z.1 * f z.2
            map_zero_left := fun s ↦ by simp
            map_one_left := fun s ↦ by simp
            prop' := fun t ↦ ⟨fun s ↦ isFredholm_mul (isFredholm_of_isUnit (hγ t)) (hf.1 s),
              (hγ t).mul hf.2.1, (hγ t).mul hf.2.2⟩ }⟩

/-- A path of Fredholm operators with invertible ends is homotopic, through such paths, to the
segment from the identity to an invertible operator that differs from it by values in a subspace
of finite dimension. -/
theorem exists_homotopicWith_fromOne (hH : ∀ u : H →L[ℝ] H, IsUnit u →
      JoinedIn {u : H →L[ℝ] H | IsUnit u} u 1) {f : C(I, H →L[ℝ] H)} (hf : IsFredholmPath f)
    (V₀ : Submodule ℝ H) [FiniteDimensional ℝ V₀] :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ V₀ ≤ V ∧
      ∃ u ∈ nearOne V, f.HomotopicWith (fromOne u) IsFredholmPath := by
  have hinv : IsUnit (Ring.inverse (f 0)) := hf.2.1.ringInverse
  let f₁ := ContinuousMap.const I (Ring.inverse (f 0)) * f
  have h₁ : f.HomotopicWith f₁ IsFredholmPath := by
    have := (homotopicWith_mul_left hf (hH _ hinv)).symm
    rwa [show ContinuousMap.const I (1 : H →L[ℝ] H) * f = f from
      ContinuousMap.ext fun s ↦ one_mul (f s)] at this
  have hf₁ : IsFredholmPath f₁ := ⟨fun s ↦ isFredholm_mul (isFredholm_of_isUnit hinv) (hf.1 s),
    hinv.mul hf.2.1, hinv.mul hf.2.2⟩
  have h0 : f₁ 0 = 1 := Ring.inverse_mul_cancel _ hf.2.1
  obtain ⟨V, hV, hV₀, C, hC, hC0, hCu, hCV⟩ := exists_parametrix f₁.continuous hf₁.1 h0 V₀
  let f₂ : C(I, H →L[ℝ] H) := ⟨fun s ↦ f₁ s * C s, by fun_prop⟩
  have h₂ : f₁.HomotopicWith f₂ IsFredholmPath :=
    ⟨{  toFun := fun z ↦ f₁ z.2 * C (z.1 * z.2)
        map_zero_left := fun s ↦ by simp [hC0]
        map_one_left := fun s ↦ by simp [f₂]
        prop' := fun t ↦ ⟨fun s ↦ isFredholm_mul (hf₁.1 s) (isFredholm_of_isUnit (hCu _)),
          hf₁.2.1.mul (hCu _), hf₁.2.2.mul (hCu _)⟩ }⟩
  have hu : IsUnit (f₂ 1) := hf₁.2.2.mul (hCu 1)
  have h20 : f₂ 0 = 1 := by simp [f₂, h0, hC0]
  have h₃ : f₂.HomotopicWith (fromOne (f₂ 1)) IsFredholmPath := by
    refine ⟨{
      toFun := fun z ↦ f₂ z.2 + (z.1 : ℝ) • (fromOne (f₂ 1) z.2 - f₂ z.2)
      map_zero_left := fun s ↦ by simp
      map_one_left := fun s ↦ by simp
      prop' := fun t ↦ ⟨fun s ↦ ?_, ?_, ?_⟩ }⟩
    · refine isFredholm_of_equiv (isFredholm_of_isUnit isUnit_one)
        (equiv_of_forall_sub_mem (V := V) fun x ↦ ?_)
      have h1 : f₂ s x - x ∈ V := hCV s x
      have h2 : f₂ 1 x - x ∈ V := hCV 1 x
      convert V.add_mem (V.smul_mem (1 - (t : ℝ)) h1) (V.smul_mem ((t : ℝ) * s) h2) using 1
      simp [fromOne]
      module
    · change IsUnit (f₂ 0 + (t : ℝ) • (fromOne (f₂ 1) 0 - f₂ 0))
      simp [fromOne, h20]
    · change IsUnit (f₂ 1 + (t : ℝ) • (fromOne (f₂ 1) 1 - f₂ 1))
      simpa [fromOne] using hu
  exact ⟨V, hV, hV₀, f₂ 1, ⟨hu, hCV 1⟩, (h₁.trans h₂).trans h₃⟩

omit [CompleteSpace H] in
/-- Segments to operators of this kind consist of Fredholm operators. -/
theorem isFredholmPath_fromOne {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H}
    (hu : u ∈ nearOne V) : IsFredholmPath (fromOne u) := by
  refine ⟨fun s ↦ isFredholm_of_equiv (isFredholm_of_isUnit isUnit_one)
    (equiv_of_forall_sub_mem (V := V) fun x ↦ ?_), by simp [fromOne], by simpa [fromOne] using hu.1⟩
  simpa [fromOne] using V.smul_mem (s : ℝ) (hu.2 x)

omit [CompleteSpace H] in
/-- Segments to operators that are joined within `nearOne V` are homotopic. -/
theorem homotopicWith_fromOne {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u v : H →L[ℝ] H}
    (h : JoinedIn (nearOne V) u v) :
    (fromOne u).HomotopicWith (fromOne v) IsFredholmPath := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨{
    toFun := fun z ↦ fromOne (γ z.1) z.2
    continuous_toFun := by simp only [fromOne, ContinuousMap.coe_mk]; fun_prop
    map_zero_left := fun s ↦ by simp
    map_one_left := fun s ↦ by simp
    prop' := fun t ↦ ?_ }⟩
  have := isFredholmPath_fromOne (hγ t)
  exact ⟨this.1, this.2.1, this.2.2⟩

omit [CompleteSpace H] in
/-- The invertible operators that differ from the identity by values in `V` are closed under
products. -/
theorem mul_mem_nearOne {V : Submodule ℝ H} {u v : H →L[ℝ] H} (hu : u ∈ nearOne V)
    (hv : v ∈ nearOne V) : u * v ∈ nearOne V :=
  ⟨hu.1.mul hv.1, fun x ↦ by simpa using V.add_mem (hu.2 (v x)) (hv.2 x)⟩

/-- A path of Fredholm operators with invertible ends is homotopic, through such paths, to the
constant path or to the path of a reflection. -/
theorem homotopicWith_one_or_reflection (hH : ∀ u : H →L[ℝ] H, IsUnit u →
      JoinedIn {u : H →L[ℝ] H | IsUnit u} u 1) {e : H} (he : ‖e‖ = 1) {r : C(ℝ, H →L[ℝ] H)}
    (hr : ∀ t x, r t x = x + ((t - 1) * ⟪e, x⟫_ℝ) • e) (hru : ∀ t, |t| = 1 → IsUnit (r t))
    {f : C(I, H →L[ℝ] H)} (hf : IsFredholmPath f) :
    f.HomotopicWith (.const I 1) IsFredholmPath ∨
      f.HomotopicWith ⟨fun s ↦ r (2 * s - 1), by fun_prop⟩ IsFredholmPath := by
  obtain ⟨V, hV, heV, u, hu, hfu⟩ := exists_homotopicWith_fromOne hH hf (ℝ ∙ e)
  have he' : e ∈ V := heV (Submodule.mem_span_singleton_self e)
  have hR : r (-1) ∈ nearOne V := ⟨hru _ (by simp), fun x ↦ by
    simpa [hr] using V.smul_mem _ he'⟩
  have hmul (a b : ℝ) : r a * r b = r (a * b) := ContinuousLinearMap.ext fun x ↦ by
    change r a (r b x) = r (a * b) x
    rw [hr, hr, hr, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
    module
  have hr1 : r 1 = 1 := ContinuousLinearMap.ext fun x ↦ by simp [hr]
  have hdet : (compress V (r (-1))).det = -1 := by
    have : (compress V (r (-1))).toLinearMap =
        LinearMap.transvection ((-2 : ℝ) • (innerₛₗ ℝ e).domRestrict V) ⟨e, he'⟩ := by
      refine LinearMap.ext fun v ↦ Subtype.ext ((coe_compress hR.2 v).trans ?_)
      rw [hr]
      change _ = (v : H) + (-2 * ⟪e, (v : H)⟫_ℝ) • e
      norm_num
    rw [ContinuousLinearMap.det, this, LinearMap.transvection.det]
    change 1 + -2 * ⟪e, e⟫_ℝ = -1
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  rcases lt_trichotomy 0 (compress V u).det with h | h | h
  · left
    have := hfu.trans (homotopicWith_fromOne (joinedIn_nearOne_one hu h))
    rwa [show fromOne (1 : H →L[ℝ] H) = .const I 1 from
      ContinuousMap.ext fun s ↦ by simp [fromOne]] at this
  · exact absurd h.symm (mem_nearOne_iff.1 hu).1
  · right
    have h1 : 0 < (compress V (u * r (-1))).det := by
      have : compress V (u * r (-1)) = compress V u * compress V (r (-1)) := by
        ext v
        rw [coe_compress (mul_mem_nearOne hu hR).2]
        change u (r (-1) v) = (compress V u (compress V (r (-1)) v) : H)
        rw [coe_compress hu.2, coe_compress hR.2]
      rw [this]
      change 0 < LinearMap.det ((compress V u).toLinearMap ∘ₗ (compress V (r (-1))).toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos_of_neg_of_neg h (hdet.trans_lt (by norm_num))
    have h2 := (joinedIn_nearOne_one (mul_mem_nearOne hu hR) h1).map
      (continuous_mul_const (r (-1)))
    have h3 : JoinedIn (nearOne V) u (r (-1)) := by
      have := h2.mono (V := nearOne V) (by rintro _ ⟨v, hv, rfl⟩; exact mul_mem_nearOne hv hR)
      rwa [mul_assoc, hmul, neg_one_mul, neg_neg, hr1, mul_one, one_mul] at this
    have h4 := hfu.trans (homotopicWith_fromOne h3)
    have h5 : ContinuousMap.const I (r (-1)) * fromOne (r (-1)) =
        ⟨fun s ↦ r (2 * s - 1), by fun_prop⟩ := ContinuousMap.ext fun s ↦ by
      have : fromOne (r (-1)) s = r (1 - 2 * s) := ContinuousLinearMap.ext fun x ↦ by
        simp [fromOne, hr]
        module
      change r (-1) * fromOne (r (-1)) s = r (2 * s - 1)
      rw [this, hmul]
      ring_nf
    exact h5 ▸ h4.trans (homotopicWith_mul_left (isFredholmPath_fromOne hR) (hH _ hR.1)).symm

/-- **`KO⁻¹` of a point has exactly two classes.** -/
theorem card_koClasses_neg_one : Nat.card (KOClasses (-1) PUnit.{u + 1}) = 2 := by
  have he : ‖(lp.single 2 0 1 : RealHilbert)‖ = 1 := by simp
  obtain ⟨r, hr, hrf, hru⟩ := exists_stretch he
  have hn (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  -- paths are families over the segment
  let q (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : I :=
    projIcc 0 1 zero_le_one (((v : EuclideanSpace ℝ (Fin 1)) 0 + 1) / 2)
  have hq : Continuous q := by unfold q; fun_prop
  have hq1 {v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1}
      (hv : ‖(v : EuclideanSpace ℝ (Fin 1))‖ = 1) {g : C(I, RealHilbert →L[ℝ] RealHilbert)}
      (hg : IsFredholmPath g) : IsUnit (g (q v)) := by
    rcases (abs_eq zero_le_one).1 ((hn _).symm.trans hv) with h | h
    · rw [show q v = 1 by simp [q, h]]
      exact hg.2.2
    · rw [show q v = 0 by simp [q, h]]
      exact hg.2.1
  let F (g : C(I, RealHilbert →L[ℝ] RealHilbert)) (hg : IsFredholmPath g) :
      FredholmFamily 1 PUnit.{u + 1} :=
    ⟨⟨fun z ↦ g (q z.2), by fun_prop⟩, fun _ ↦ hg.1 _, fun _ hz ↦ hq1 hz hg⟩
  let k (G : FredholmFamily 1 PUnit.{u + 1}) : KOClasses (-1) PUnit.{u + 1} := Quot.mk _ G
  have hF {f g} (hf hg) (h : f.HomotopicWith g IsFredholmPath) : k (F f hf) = k (F g hg) := by
    obtain ⟨K⟩ := h
    exact Quot.sound ⟨⟨⟨fun z ↦ K (z.1.2, q z.2), by fun_prop⟩, fun _ ↦ (K.prop _).1 _,
      fun _ hz ↦ hq1 hz (K.prop _)⟩, FredholmFamily.ext (ContinuousMap.ext fun _ ↦ K.apply_zero _),
      FredholmFamily.ext (ContinuousMap.ext fun _ ↦ K.apply_one _)⟩
  have h1 : IsFredholmPath (.const I (1 : RealHilbert →L[ℝ] RealHilbert)) :=
    ⟨fun _ ↦ isFredholm_of_isUnit isUnit_one, isUnit_one, isUnit_one⟩
  have h2 : IsFredholmPath ⟨fun s : I ↦ r (2 * s - 1), by fun_prop⟩ :=
    ⟨fun _ ↦ hrf _, hru _ (by simp), hru _ (by norm_num)⟩
  have key (c : KOClasses (-1) PUnit.{u + 1}) : c = k (F _ h1) ∨ c = k (F _ h2) := by
    obtain ⟨G⟩ := c
    let p (t : I) : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨WithLp.toLp 2 fun _ ↦ 2 * t - 1, by
        rw [mem_closedBall_zero_iff, hn]
        exact abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
    have hp : Continuous p := by unfold p; fun_prop
    have hG : IsFredholmPath ⟨fun t ↦ G.toMap (PUnit.unit, p t), by fun_prop⟩ :=
      ⟨fun _ ↦ G.isFredholm _, G.isUnit_of_norm_eq_one _ ((hn _).trans (by simp [p])),
        G.isUnit_of_norm_eq_one _ ((hn _).trans (by norm_num [p]))⟩
    have hpq (v) : v = p (q v) := by
      have hv := abs_le.1 ((hn _).symm.trans_le (mem_closedBall_zero_iff.1 v.2))
      ext i
      rw [Subsingleton.elim i 0]
      change _ = 2 * (q v : ℝ) - 1
      rw [show q v = ⟨_, _⟩ from projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      ring
    have hGF : G = F _ hG :=
      FredholmFamily.ext (ContinuousMap.ext fun z ↦ congrArg G.toMap (Prod.ext rfl (hpq _)))
    rw [hGF]
    exact (homotopicWith_one_or_reflection (fun u hu ↦ joinedIn_isUnit_one .id
      not_finiteDimensional_realHilbert hu) he hr hru hG).imp (hF hG h1) (hF hG h2)
  obtain ⟨a, b, hab⟩ := exists_ne_koClasses_neg_one.{u}
  refine Nat.card_eq_two_iff.2 ⟨_, _, fun h ↦ hab ?_, Set.eq_univ_of_forall fun c ↦ key c⟩
  rcases key a with ha | ha <;> rcases key b with hb | hb
  exacts [ha.trans hb.symm, ha.trans (h.trans hb.symm), ha.trans (h.symm.trans hb.symm),
    ha.trans hb.symm]

end FurtherNotions
