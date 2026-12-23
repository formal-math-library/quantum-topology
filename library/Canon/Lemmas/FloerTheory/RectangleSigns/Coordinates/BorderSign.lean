/-
Borders by the height column: when they frame, and how their signs compare.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Borders by the height column

For an operator `D` on heights and sections the border by the height column alone frames the part
in the sections exactly when `D` is a bijection.  With one equation `α t + g w` it frames exactly
when `D` and this form together are one, and two such borders differ by the sign of the quotient
of their values on a kernel vector of `D`.  The height as the equation gives the orientation of
the empty border.

## Main results

* `FloerTheory.RectangleSigns.isFraming_heightBorder_iff`,
  `FloerTheory.RectangleSigns.isFraming_coordinateBorder_iff`: framings.
* `FloerTheory.RectangleSigns.relSign_coordinateBorder`: the comparison on a kernel vector.
* `FloerTheory.RectangleSigns.relSign_empty_coordinateBorder`: the height as the equation.
-/

open Set SingularInstanton FloerAnalysis

noncomputable section

namespace FloerTheory.RectangleSigns

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The border with no unknown and no equation. -/
def emptyColumns : Border W E :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

variable (D : ℝ × W →L[ℝ] E) {α α' : ℝ} {g g' : W →L[ℝ] ℝ}

/-- The operator is the height column and its part in `W`. -/
theorem apply_height_add (t : ℝ) (w : W) :
    D (t, w) = D.comp (ContinuousLinearMap.inr ℝ ℝ W) w + t • D (1, 0) := by
  rw [← map_smul, ContinuousLinearMap.comp_apply, ← map_add]
  simp

/-- The border by the height alone frames exactly when the operator is a bijection. -/
theorem isFraming_heightBorder_iff :
    (heightBorder D).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
        ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) ↔
      Function.Bijective D := by
  have hx : ∀ x : W × (Fin 1 → ℝ), Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      (fun _ : Fin 1 => D (1, 0)) (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 1) ℝ) x =
        (D (x.2 0, x.1), 0) := fun x => by
    simp [Border.extend, apply_height_add D (x.2 0)]
  constructor
  · rintro ⟨-, -, -, -, h'⟩
    have h : ∀ f ∈ ((⊤ : Submodule ℝ E) : Set E), ∀ y : Fin 0 → ℝ, ∃! x : W × (Fin 1 → ℝ), x.1 ∈ ((⊤ : Submodule ℝ W) : Set W) ∧
      Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (fun _ : Fin 1 => D (1, 0))
        (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 1) ℝ) x = (f, y) := h'
    refine ⟨fun z z' he => ?_, fun f => ?_⟩
    · have := (h (D z) trivial 0).unique
        (y₁ := (z.2, fun _ => z.1)) (y₂ := (z'.2, fun _ => z'.1))
        ⟨trivial, (hx _).trans rfl⟩ ⟨trivial, (hx _).trans (Prod.ext he.symm rfl)⟩
      exact Prod.ext (congrFun (congrArg Prod.snd this) 0) (congrArg Prod.fst this :)
    · obtain ⟨x, ⟨-, e⟩, -⟩ := h f trivial 0
      exact ⟨(x.2 0, x.1), congrArg Prod.fst ((hx x).symm.trans e)⟩
  · refine fun hD => ⟨fun _ => trivial, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, ?_⟩
    show ∀ f ∈ ((⊤ : Submodule ℝ E) : Set E), ∀ y : Fin 0 → ℝ, ∃! x : W × (Fin 1 → ℝ), x.1 ∈ ((⊤ : Submodule ℝ W) : Set W) ∧
      Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (fun _ : Fin 1 => D (1, 0))
        (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 1) ℝ) x = (f, y)
    intro f _ y
    obtain ⟨⟨t, w⟩, rfl⟩ := hD.2 f
    refine ⟨(w, fun _ => t), ⟨trivial, (hx _).trans (Prod.ext rfl (funext fun i => i.elim0))⟩,
      fun x hxe => ?_⟩
    have e := hD.1 (congrArg Prod.fst ((hx x).symm.trans hxe.2) :)
    exact Prod.ext (congrArg Prod.snd e :) (funext fun i => by
      rw [Subsingleton.elim i 0]; exact (congrArg Prod.fst e :))

/-- The value of the extension by one equation. -/
theorem extend_coordinateBorder (x : W × (Fin 1 → ℝ)) :
    Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (fun _ : Fin 1 => D (1, 0))
      (fun w (_ : Fin 1) => g w) (fun (_ _ : Fin 1) => α) x =
        (D (x.2 0, x.1), fun _ => α * x.2 0 + g x.1) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [Border.extend, apply_height_add D (x.2 0)]
  · simp [Border.extend, Matrix.mulVec, dotProduct, add_comm]

/-- The border by one equation frames exactly when the operator and the form are a bijection. -/
theorem isFraming_coordinateBorder_iff :
    (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
        ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) ↔
      Function.Bijective fun z : ℝ × W => (D z, α * z.1 + g z.2) := by
  constructor
  · rintro ⟨-, -, -, -, h'⟩
    have h : ∀ f ∈ ((⊤ : Submodule ℝ E) : Set E), ∀ y : Fin 1 → ℝ, ∃! x : W × (Fin 1 → ℝ), x.1 ∈ ((⊤ : Submodule ℝ W) : Set W) ∧
      Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (fun _ : Fin 1 => D (1, 0))
        (fun w (_ : Fin 1) => g w) (fun (_ _ : Fin 1) => α) x = (f, y) := h'
    refine ⟨fun z z' he => ?_, fun f => ?_⟩
    · have := (h (D z) trivial fun _ => α * z.1 + g z.2).unique
        (y₁ := (z.2, fun _ => z.1)) (y₂ := (z'.2, fun _ => z'.1))
        ⟨trivial, (extend_coordinateBorder D _).trans rfl⟩
        ⟨trivial, (extend_coordinateBorder D _).trans
          (Prod.ext (congrArg Prod.fst he.symm :)
            (funext fun _ => (congrArg Prod.snd he.symm :)))⟩
      exact Prod.ext (congrFun (congrArg Prod.snd this) 0) (congrArg Prod.fst this :)
    · obtain ⟨x, ⟨-, e⟩, -⟩ := h f.1 trivial fun _ => f.2
      have e' := (extend_coordinateBorder D x).symm.trans e
      exact ⟨(x.2 0, x.1), Prod.ext (congrArg Prod.fst e' :)
        (congrFun (congrArg Prod.snd e') 0)⟩
  · refine fun hD => ⟨fun _ => trivial, fun _ => ⟨g, rfl⟩,
      fun u _ v _ => funext fun _ => g.map_add u v, fun c u _ => funext fun _ => g.map_smul c u,
      ?_⟩
    show ∀ f ∈ ((⊤ : Submodule ℝ E) : Set E), ∀ y : Fin 1 → ℝ, ∃! x : W × (Fin 1 → ℝ), x.1 ∈ ((⊤ : Submodule ℝ W) : Set W) ∧
      Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (fun _ : Fin 1 => D (1, 0))
        (fun w (_ : Fin 1) => g w) (fun (_ _ : Fin 1) => α) x = (f, y)
    intro f _ y
    obtain ⟨⟨t, w⟩, he⟩ := hD.2 (f, y 0)
    refine ⟨(w, fun _ => t), ⟨trivial, (extend_coordinateBorder D _).trans
      (Prod.ext (congrArg Prod.fst he :) (funext fun i => ?_))⟩, fun x hx => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact (congrArg Prod.snd he :)
    · have e' := (extend_coordinateBorder D x).symm.trans hx.2
      have e := hD.1 (a₁ := (x.2 0, x.1)) (a₂ := (t, w))
        (Eq.trans (b := (f, y 0)) (Prod.ext (congrArg Prod.fst e' :)
          (congrFun (congrArg Prod.snd e') 0 :)) he.symm)
      exact Prod.ext (congrArg Prod.snd e :) (funext fun i => by
        rw [Subsingleton.elim i 0]; exact (congrArg Prod.fst e :))

/-- A kernel vector on which the equation is one. -/
theorem exists_kernel_of_isFraming
    (h : (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)) :
    ∃ z : ℝ × W, D z = 0 ∧ α * z.1 + g z.2 = 1 := by
  obtain ⟨z, hz⟩ := ((isFraming_coordinateBorder_iff D).1 h).2 (0, 1)
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- An operator that is onto with a kernel spanned by `z` is framed by each equation that does
not vanish at `z`. -/
theorem isFraming_coordinateBorder_of_kernel (hD : Function.Surjective D) {z : ℝ × W}
    (hz : D z = 0) (hker : ∀ v, D v = 0 → ∃ c : ℝ, c • z = v) (hne : α * z.1 + g z.2 ≠ 0) :
    (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) := by
  set q : ℝ × W →L[ℝ] ℝ := α • ContinuousLinearMap.fst ℝ ℝ W +
    g.comp (ContinuousLinearMap.snd ℝ ℝ W) with hq
  have hqe : ∀ v : ℝ × W, q v = α * v.1 + g v.2 := fun v => by simp [hq]
  refine (isFraming_coordinateBorder_iff D).2 ⟨fun v v' he => ?_, fun f => ?_⟩
  · simp only [Prod.mk.injEq, ← hqe] at he
    obtain ⟨c, hc⟩ := hker (v - v') (by rw [map_sub, he.1, sub_self])
    have h0 : c * q z = 0 := by rw [← smul_eq_mul, ← map_smul, hc, map_sub, he.2, sub_self]
    rw [(mul_eq_zero.1 h0).resolve_right (by rwa [hqe]), zero_smul] at hc
    exact sub_eq_zero.1 hc.symm
  · obtain ⟨v, hv⟩ := hD f.1
    refine ⟨v + ((f.2 - q v) / q z) • z, Prod.ext (by simp [hz, hv]) ?_⟩
    show α * _ + g _ = _
    rw [← hqe, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (by rwa [hqe])]
    ring

/-- **Two borders by one equation** differ by the sign of the quotient of their values on a kernel
vector. -/
theorem relSign_coordinateBorder
    (hf : (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W))
    (hg : (coordinateBorder D α' g').IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W))
    {z : ℝ × W} (hz : D z = 0) (hne : α' * z.1 + g' z.2 ≠ 0) :
    relSign (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) ((⊤ : Submodule ℝ W) : Set W)
        (⊤ : Submodule ℝ E) (boundedForms W) (coordinateBorder D α g) (coordinateBorder D α' g') =
      (SignType.sign ((α' * z.1 + g' z.2)⁻¹ * (α * z.1 + g z.2)) : ℤ) := by
  have hlin := (banachRealisation_realises (D.comp (ContinuousLinearMap.inr ℝ ℝ W))).isLinearMap
  refine (Orientation.relSign_eq_sign_compMatrix hlin hf hg).trans ?_
  set v := (α' * z.1 + g' z.2)⁻¹
  have hu : ∀ (f : E) (y : Fin 1 → ℝ), ∃! x : W × (Fin 1 → ℝ), x.1 ∈ (univ : Set W) ∧
      Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (fun _ : Fin 1 => D (1, 0))
        (fun w (_ : Fin 1) => g' w) (fun (_ _ : Fin 1) => α') x = (f, y) :=
    fun f => hg.2.2.2.2 f trivial
  have h0 : Border.solve (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      (univ : Set W) (fun _ : Fin 1 => D (1, 0)) (fun w (_ : Fin 1) => g' w)
      (fun (_ _ : Fin 1) => α') (0, 0) = 0 := by
    refine Border.solve_eq (hu 0 0) ⟨trivial, (extend_coordinateBorder D _).trans ?_⟩
    exact Prod.ext (by simp [← Prod.zero_eq_mk]) (funext fun _ => by simp)
  have h1 : Border.solve (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      (univ : Set W) (fun _ : Fin 1 => D (1, 0)) (fun w (_ : Fin 1) => g' w)
      (fun (_ _ : Fin 1) => α') (0, Pi.single 0 1) = (v • z.2, fun _ => v * z.1) := by
    refine Border.solve_eq (hu 0 _) ⟨trivial, (extend_coordinateBorder D _).trans ?_⟩
    refine Prod.ext ?_ (funext fun i => ?_)
    · show D (v * z.1, v • z.2) = 0
      rw [← smul_eq_mul, ← Prod.smul_mk, map_smul, hz, smul_zero]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      show α' * (v * z.1) + g' (v • z.2) = (Pi.single 0 1 : Fin 1 → ℝ) 0
      rw [map_smul, smul_eq_mul, Pi.single_eq_same, mul_left_comm, ← mul_add]
      exact inv_mul_cancel₀ hne
  have hM : Border.compMatrix (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (fun _ : Fin 1 => D (1, 0)) (fun _ : Fin 1 => D (1, 0))
      (fun w (_ : Fin 1) => g w) (fun w (_ : Fin 1) => g' w) (fun (_ _ : Fin 1) => α)
      (fun (_ _ : Fin 1) => α') =
      Matrix.fromBlocks 1 (Matrix.of fun _ _ => v * z.1) 0
        (Matrix.of fun _ _ => v * (α * z.1 + g z.2)) := by
    have hv : v * (α' * z.1 + g' z.2) = 1 := inv_mul_cancel₀ hne
    ext l k
    rcases k with j | i
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rcases l with j' | i' <;>
        simp [Border.compMatrix, h0, eq_iff_true_of_subsingleton, Matrix.one_apply]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases l with j' | i'
      · simp [Border.compMatrix, h1]
      · obtain rfl : i' = 0 := Subsingleton.elim i' 0
        simp [Border.compMatrix, h1, Matrix.mulVec, dotProduct]
        erw [Pi.sub_apply, Pi.sub_apply]
        linear_combination -hv
  rw [show (SignType.sign (Border.compMatrix (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (fun _ : Fin 1 => D (1, 0)) (fun _ : Fin 1 => D (1, 0))
      (fun w (_ : Fin 1) => g w) (fun w (_ : Fin 1) => g' w) (fun (_ _ : Fin 1) => α)
      (fun (_ _ : Fin 1) => α')).det : ℤ) = _ from by rw [hM, Matrix.det_fromBlocks_zero₂₁]]
  simp

/-- **The height as the equation** gives the orientation of the empty border. -/
theorem relSign_empty_coordinateBorder
    (hf : (emptyColumns : Border W E).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W))
    (hg : (coordinateBorder D 1 0).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)) :
    relSign (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) ((⊤ : Submodule ℝ W) : Set W)
        (⊤ : Submodule ℝ E) (boundedForms W) emptyColumns (coordinateBorder D 1 0) = 1 := by
  have hlin := (banachRealisation_realises (D.comp (ContinuousLinearMap.inr ℝ ℝ W))).isLinearMap
  rw [relSign_eq hlin hf hg (μ := 1) (ν := 1) (a := 1) (b := 0) rfl rfl rfl rfl]
  have hψ : (emptyColumns : Border W E).padψ 1 = 0 := rfl
  have hQ : (emptyColumns : Border W E).padQ 1 = 0 := rfl
  have hMp : (emptyColumns : Border W E).padM 1 1 = fun _ _ => 1 :=
    Matrix.ext fun i j => by simp [Border.padM, emptyColumns]
  have hψ' : (coordinateBorder D 1 0).padψ 1 = fun _ => D (1, 0) :=
    funext fun j => dif_pos j.isLt
  have hQ' : (coordinateBorder D 1 0).padQ 1 = fun _ _ => (0 : ℝ) :=
    funext fun w => funext fun i => dif_pos i.isLt
  have hM' : (coordinateBorder D 1 0).padM 1 1 = fun _ _ => 1 :=
    Matrix.ext fun i j => (dif_pos i.isLt).trans (dif_pos j.isLt)
  rw [hψ, hQ, hMp, hψ', hQ', hM']
  have hp : ∀ (f : E) (y : Fin 1 → ℝ), (Border.solve (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      (univ : Set W) (fun _ : Fin 1 => D (1, 0))
      (fun (_ : W) (_ : Fin 1) => (0 : ℝ)) (fun (_ _ : Fin 1) => (1 : ℝ)) (f, y)).2 = y := by
    intro f y
    have hu : ∃! x : W × (Fin 1 → ℝ), x.1 ∈ (univ : Set W) ∧
        Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (fun _ : Fin 1 => D (1, 0))
          (fun (_ : W) (_ : Fin 1) => (0 : ℝ)) (fun (_ _ : Fin 1) => (1 : ℝ)) x = (f, y) :=
      hg.2.2.2.2 f trivial y
    obtain ⟨-, e⟩ := Border.solve_spec hu.exists
    funext i
    have := congrFun (congrArg Prod.snd e) i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa [Border.extend, Matrix.mulVec, dotProduct] using this
  have hM : Border.compMatrix (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (0 : Fin 1 → E) (fun _ => D (1, 0)) 0
      (fun (_ : W) (_ : Fin 1) => (0 : ℝ)) (fun _ _ => 1) (fun (_ _ : Fin 1) => (1 : ℝ)) =
      Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext l k
    rcases k with j | i <;> rcases l with j' | i' <;>
      simp [Border.compMatrix, hp, Subsingleton.elim _ (0 : Fin 1)]
    exact sub_self (1 : ℝ)
  rw [hM, Matrix.det_fromBlocks_zero₂₁]
  simp

end FloerTheory.RectangleSigns

end
