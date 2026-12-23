/-
Contact fields of functions on three-manifolds.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Canon.Lemmas.Manifold3.GrayStability

/-!
# Contact fields

On a three-manifold with a contact form `α` every function `h` has one vector field `e` with
`α e = h` whose Lie derivative multiplies `α` by a function, its *contact field*.

## Main definitions

* `ContactClass.IsContactField`: the contact field of a function and its multiplier.

## Main results

* `ContactClass.exists_isContactField`: every smooth function has a contact field.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3 Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Three vectors on which `a ∧ B` does not vanish span a space of dimension three. -/
theorem span_eq_top_of_wedge_ne_zero (hE : finrank ℝ E = 3) {a : E →ₗ[ℝ] ℝ}
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : ∀ u, B u u = 0) {s : Fin 3 → E}
    (hW : a (s 0) * B (s 1) (s 2) - a (s 1) * B (s 0) (s 2) + a (s 2) * B (s 0) (s 1) ≠ 0) :
    Submodule.span ℝ (range s) = ⊤ := by
  have hanti : ∀ u v, B u v = -B v u := fun u v => by
    have h := hB (u + v)
    simp only [map_add, LinearMap.add_apply, hB] at h
    linarith
  refine LinearIndependent.span_eq_top_of_card_eq_finrank' ?_ (by simp [hE])
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  simp only [Fin.sum_univ_three] at hc
  have ha := congrArg a hc
  have h0 := congrArg (B (s 0)) hc
  have h1 := congrArg (B (s 1)) hc
  have h2 := congrArg (B (s 2)) hc
  simp only [map_add, map_smul, smul_eq_mul, map_zero, hB, hanti (s 1) (s 0), hanti (s 2) (s 0),
    hanti (s 2) (s 1)] at ha h0 h1 h2
  intro i
  refine (mul_eq_zero.1 (?_ : c i * _ = 0)).resolve_right hW
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · linear_combination B (s 1) (s 2) * ha + a (s 1) * h2 - a (s 2) * h1
  · linear_combination -B (s 0) (s 2) * ha - a (s 0) * h2 + a (s 2) * h0
  · linear_combination B (s 0) (s 1) * ha + a (s 0) * h1 - a (s 1) * h0

/-- The contact vector of a number `c` and a covector `l`, in terms of three vectors. -/
theorem contact_solve (hE : finrank ℝ E = 3) {a l : E →ₗ[ℝ] ℝ} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {c W : ℝ}
    (hB : ∀ u, B u u = 0) {s : Fin 3 → E}
    (hW : a (s 0) * B (s 1) (s 2) - a (s 1) * B (s 0) (s 2) + a (s 2) * B (s 0) (s 1) = W)
    (hW0 : W ≠ 0) {e : E}
    (he : e = (W⁻¹ * (c * B (s 1) (s 2) + a (s 1) * l (s 2) - a (s 2) * l (s 1))) • s 0 -
      (W⁻¹ * (c * B (s 0) (s 2) + a (s 0) * l (s 2) - a (s 2) * l (s 0))) • s 1 +
      (W⁻¹ * (c * B (s 0) (s 1) + a (s 0) * l (s 1) - a (s 1) * l (s 0))) • s 2) :
    a e = c ∧ ∃ m, ∀ v, B e v + l v = m * a v := by
  have hanti : ∀ u v, B u v = -B v u := fun u v => by
    have h := hB (u + v)
    simp only [map_add, LinearMap.add_apply, hB] at h
    linarith
  refine ⟨?_, W⁻¹ * (l (s 0) * B (s 1) (s 2) - l (s 1) * B (s 0) (s 2) + l (s 2) * B (s 0) (s 1)),
    fun v => ?_⟩
  · rw [he]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    field_simp
    rw [← hW]
    ring
  · have hs := span_eq_top_of_wedge_ne_zero hE hB (hW.symm ▸ hW0)
    have hv : v ∈ Submodule.span ℝ (range s) := hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [he]
      simp only [map_add, map_sub, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply]
      have h10 := hanti (s 1) (s 0)
      have h20 := hanti (s 2) (s 0)
      have h21 := hanti (s 2) (s 1)
      fin_cases k <;> simp only [hB, h10, h20, h21, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] <;> field_simp <;> rw [← hW] <;> ring
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, map_add, mul_add, ← hx, ← hy]
      ring
    | smul r x _ hx =>
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, ← hx]
      ring

end Linear

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The contact vectors of a number and a covector are a convex set. -/
theorem convex_contact (a : E [⋀^Fin 1]→L[ℝ] ℝ) (D : E [⋀^Fin 2]→L[ℝ] ℝ) (l : E →L[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {e | a ![e] = c ∧ ∃ m : ℝ, ∀ v, D ![e, v] + l v = m * a ![v]} := by
  rintro u ⟨hu, m, hm⟩ w ⟨hw, k, hk⟩ r t - - hrt
  obtain rfl : t = 1 - r := by linarith
  have hD : ∀ u v, D ![u, v] = D.curryLeft u ![v] := fun _ _ => rfl
  refine ⟨?_, r * m + (1 - r) * k, fun v => ?_⟩
  · simp only [← GrayTrick.toLinear_apply, map_add, map_smul, smul_eq_mul] at hu hw ⊢
    rw [hu, hw]
    ring
  · have h2 : D ![r • u + (1 - r) • w, v] = r * D ![u, v] + (1 - r) * D ![w, v] := by
      rw [hD, map_add, map_smul, map_smul]
      rfl
    linear_combination h2 + r * hm v + (1 - r) * hk v

/-- The contact vector of a number and a covector for a one-form `a` and a two-form `D`. -/
theorem contact_solve_form (hE : finrank ℝ E = 3) {a : E [⋀^Fin 1]→L[ℝ] ℝ}
    {D : E [⋀^Fin 2]→L[ℝ] ℝ} {l : E →L[ℝ] ℝ} {c W : ℝ} {s : Fin 3 → E}
    (hW : a ![s 0] * D ![s 1, s 2] - a ![s 1] * D ![s 0, s 2] + a ![s 2] * D ![s 0, s 1] = W)
    (hW0 : W ≠ 0) {e : E}
    (he : e = (W⁻¹ * (c * D ![s 1, s 2] + a ![s 1] * l (s 2) - a ![s 2] * l (s 1))) • s 0 -
      (W⁻¹ * (c * D ![s 0, s 2] + a ![s 0] * l (s 2) - a ![s 2] * l (s 0))) • s 1 +
      (W⁻¹ * (c * D ![s 0, s 1] + a ![s 0] * l (s 1) - a ![s 1] * l (s 0))) • s 2) :
    a ![e] = c ∧ ∃ m, ∀ v, D ![e, v] + l v = m * a ![v] := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (ContinuousLinearMap.coeLM ℝ).comp
    ((GrayTrick.toLinear (E := E)).toLinearEquiv.toLinearMap.comp D.curryLeft.toLinearMap)
  have hB : ∀ u v, D ![u, v] = B u v := fun u v => (GrayTrick.toLinear_apply (D.curryLeft u) v).symm
  have ha : ∀ u, a ![u] = (GrayTrick.toLinear a).toLinearMap u := fun u =>
    (GrayTrick.toLinear_apply a u).symm
  simp only [hB, ha] at hW he ⊢
  exact contact_solve hE (l := l.toLinearMap)
    (fun u => (hB u u).symm.trans (D.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp))) hW hW0 he

end Form

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {h : M → ℝ}

/-- **Contact fields exist locally**. -/
theorem exists_local_contactField [T2Space M] (hα : IsContactForm o α)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (x₀ : M) : ∃ U ∈ 𝓝 x₀, ∃ e : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, e x⟩ : TangentBundle (𝓡 3) M)) U ∧
      ∀ x ∈ U, α x ![e x] = h x ∧ ∃ m : ℝ, ∀ v : TangentSpace (𝓡 3) x,
        Manifold.extDeriv (𝓡 3) α x ![e x, v] + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) =
          m * α x ![v] := by
  obtain ⟨b, hb⟩ := exists_positive_basis o x₀
  choose σ hσ hσ₀ using fun i : Fin 3 => exists_contMDiff_vectorField_eq (𝓡 3) (x := x₀) (frame b i)
  have ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => α x ![σ i x] := fun i =>
    hα.1.contMDiff_apply_vectorField (hσ i)
  have hD : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x =>
      Manifold.extDeriv (𝓡 3) α x ![σ i x, σ j x] := fun i j =>
    hα.1.extDeriv.contMDiff_apply_vectorFields (hσ i) (hσ j)
  let l : Fin 3 → M → ℝ := fun i x => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (σ i x)
  have hl : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (l i) :=
    fun i x => Manifold.contMDiffAt_mfderiv_apply (hh x) (hσ i x)
  set W : M → ℝ := fun x => α x ![σ 0 x] * Manifold.extDeriv (𝓡 3) α x ![σ 1 x, σ 2 x] -
    α x ![σ 1 x] * Manifold.extDeriv (𝓡 3) α x ![σ 0 x, σ 2 x] +
    α x ![σ 2 x] * Manifold.extDeriv (𝓡 3) α x ![σ 0 x, σ 1 x] with hWdef
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W :=
    (((ha 0).mul (hD 1 2)).sub ((ha 1).mul (hD 0 2))).add ((ha 2).mul (hD 0 1))
  have hW₀ : W x₀ ≠ 0 := by
    refine (lt_of_lt_of_eq ((isContactForm_iff.1 hα).2 x₀ b hb) ?_).ne'
    have : frame b = ![frame b 0, frame b 1, frame b 2] := by
      funext i
      fin_cases i <;> rfl
    rw [this, contactVolume, Manifold.wedgeOne_apply_two]
    simp only [hWdef, hσ₀, ContinuousLinearMap.mul_apply']
  let c : Fin 3 → Fin 3 → M → ℝ := fun i j x => (W x)⁻¹ *
    (h x * Manifold.extDeriv (𝓡 3) α x ![σ i x, σ j x] + α x ![σ i x] * l j x -
      α x ![σ j x] * l i x)
  have hc : ∀ i j, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c i j) {x | W x ≠ 0} := fun i j =>
    (hW.contMDiffOn.inv₀ fun x hx => hx).mul
      (((hh.mul (hD i j)).add ((ha i).mul (hl j))).sub ((ha j).mul (hl i))).contMDiffOn
  refine ⟨{x | W x ≠ 0}, (isOpen_ne_fun hW.continuous continuous_const).mem_nhds hW₀,
    fun x => c 1 2 x • σ 0 x - c 0 2 x • σ 1 x + c 0 1 x • σ 2 x, ?_, fun x hx => ?_⟩
  · exact (((hc 1 2).smul_section (hσ 0).contMDiffOn).sub_section
      ((hc 0 2).smul_section (hσ 1).contMDiffOn)).add_section
      ((hc 0 1).smul_section (hσ 2).contMDiffOn)
  · exact contact_solve_form (E := Space3) (l := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x) (c := h x)
      (s := fun i => σ i x) finrank_euclideanSpace_fin (W := W x) rfl hx rfl

/-- The field `e` is the *contact field* of the function `h` for the one-form `α`, and `m` is its
multiplier: `α e = h` and the Lie derivative `dα (e, ·) + dh` of `α` is `m α`. -/
structure IsContactField (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (h m : M → ℝ)
    (e : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, e x⟩ : TangentBundle (𝓡 3) M))
  /-- The multiplier is smooth. -/
  contMDiff_multiplier : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ m
  /-- The function is the value of the form. -/
  apply_eq : ∀ x, α x ![e x] = h x
  /-- The Lie derivative of the form is a multiple of it. -/
  extDeriv_add : ∀ x, ∀ v : TangentSpace (𝓡 3) x,
    Manifold.extDeriv (𝓡 3) α x ![e x, v] + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) =
      m x * α x ![v]

/-- **Contact fields exist**: every smooth function on a contact manifold has a contact field. -/
theorem exists_isContactField [T2Space M] [SigmaCompactSpace M] (hα : IsContactForm o α)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) : ∃ m e, IsContactField α h m e := by
  have key : ∀ h : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h → ∃ e : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, e x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x, α x ![e x] = h x ∧ ∃ m : ℝ, ∀ v : TangentSpace (𝓡 3) x,
        Manifold.extDeriv (𝓡 3) α x ![e x, v] + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) =
          m * α x ![v] := fun h hh => by
    obtain ⟨e, he⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3)
      (TangentSpace (𝓡 3) (M := M))
      (fun x => {e | α x ![e] = h x ∧ ∃ m : ℝ, ∀ v : TangentSpace (𝓡 3) x,
        Manifold.extDeriv (𝓡 3) α x ![e, v] + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) =
          m * α x ![v]}) (fun x => convex_contact (E := Space3) (α x)
          (Manifold.extDeriv (𝓡 3) α x) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x) (h x))
      fun x₀ => exists_local_contactField hα hh x₀
    exact ⟨e, e.contMDiff, he⟩
  obtain ⟨R, hR, hR'⟩ := key (fun _ => 1) contMDiff_const
  obtain ⟨e, he, he'⟩ := key h hh
  refine ⟨fun x => Manifold.extDeriv (𝓡 3) α x ![e x, R x] +
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (R x)), e, he,
    (hα.1.extDeriv.contMDiff_apply_vectorFields he hR).add
      fun x => Manifold.contMDiffAt_mfderiv_apply (hh x) (hR x), fun x => (he' x).1, fun x v => ?_⟩
  obtain ⟨m, hm⟩ := (he' x).2
  rw [hm v, hm (R x), (hR' x).1, mul_one]

end ContactClass
