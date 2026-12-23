/-
One equation and two columns joined by columns that all frame.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign

/-!
# Columns on a segment

Two borders of one column and one equation with the same form give one orientation when every
column on the segment between them completes the operator and the form to a bijection: the
quotient of their determinants is the coefficient of the first column in the solution of the
second system, and it does not vanish on the segment (Ozsváth and Szabó, proof of Theorem 8.16,
with signs).

## Main results

* `FloerTheory.RectangleSigns.relSign_coordinateBorder_of_segment`: the comparison.
-/

open Set SingularInstanton FloerAnalysis

noncomputable section

namespace FloerTheory.RectangleSigns

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The extension by one column and one form. -/
theorem extend_column_form (L : W →L[ℝ] E) (ψ : E) (g : W →L[ℝ] ℝ) (x : W × (Fin 1 → ℝ)) :
    Border.extend L (fun _ : Fin 1 => ψ) (fun w (_ : Fin 1) => g w) (fun (_ _ : Fin 1) => (0 : ℝ))
      x = (L x.1 + x.2 0 • ψ, fun _ => g x.1) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [Border.extend]
  · simp [Border.extend, Matrix.mulVec, dotProduct]

/-- A column and a form frame where together with the operator they are bijective. -/
theorem isFraming_column_form (L : W →L[ℝ] E) (ψ : E) (g : W →L[ℝ] ℝ)
    (hb : Function.Bijective fun z : W × ℝ => (L z.1 + z.2 • ψ, g z.1)) :
    Border.IsFraming (⟨1, 1, fun _ => ψ, fun w _ => g w, fun _ _ => 0⟩ : Border W E) L
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) := by
  refine ⟨fun _ => trivial, fun _ => ⟨g, rfl⟩, fun u _ v _ => funext fun _ => g.map_add u v,
    fun c u _ => funext fun _ => g.map_smul c u, ?_⟩
  show ∀ f ∈ ((⊤ : Submodule ℝ E) : Set E), ∀ y : Fin 1 → ℝ, ∃! x : W × (Fin 1 → ℝ),
    x.1 ∈ ((⊤ : Submodule ℝ W) : Set W) ∧
    Border.extend L (fun _ : Fin 1 => ψ) (fun w (_ : Fin 1) => g w)
      (fun (_ _ : Fin 1) => (0 : ℝ)) x = (f, y)
  intro f _ y
  obtain ⟨⟨w, t⟩, he⟩ := hb.2 (f, y 0)
  refine ⟨(w, fun _ => t), ⟨trivial, (extend_column_form L ψ g _).trans
    (Prod.ext (congrArg Prod.fst he :) (funext fun i => ?_))⟩, fun x hx => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact (congrArg Prod.snd he :)
  · have e' := (extend_column_form L ψ g x).symm.trans hx.2
    have e := hb.1 (a₁ := (x.1, x.2 0)) (a₂ := (w, t))
      (Eq.trans (b := (f, y 0)) (Prod.ext (congrArg Prod.fst e' :)
        (congrFun (congrArg Prod.snd e') 0 :)) he.symm)
    exact Prod.ext (congrArg Prod.fst e :) (funext fun i => by
      rw [Subsingleton.elim i 0]; exact (congrArg Prod.snd e :))

/-- **Columns on a segment.**  Where all columns on the segment frame, the ends give one
orientation. -/
theorem relSign_coordinateBorder_of_segment (L : W →L[ℝ] E) (ψ ψ' : E) (g : W →L[ℝ] ℝ)
    (hb : ∀ a ∈ Icc (0 : ℝ) 1, Function.Bijective fun z : W × ℝ =>
      (L z.1 + z.2 • ((1 - a) • ψ' + a • ψ), g z.1)) :
    relSign L ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)
      (⟨1, 1, fun _ => ψ, fun w _ => g w, fun _ _ => 0⟩ : Border W E)
      ⟨1, 1, fun _ => ψ', fun w _ => g w, fun _ _ => 0⟩ = 1 := by
  have hb₀ := hb 0 (left_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hb₀
  have hb₁ := hb 1 (right_mem_Icc.2 zero_le_one)
  simp only [sub_self, zero_smul, one_smul, zero_add] at hb₁
  obtain ⟨⟨w, s⟩, hws⟩ := hb₀.2 (ψ, 0)
  obtain ⟨hw, hgw⟩ := Prod.mk.inj hws
  -- the coefficient stays off zero on the segment
  have hne : ∀ a ∈ Icc (0 : ℝ) 1, 1 - a + a * s ≠ 0 := fun a ha h0 => by
    have he : (L (a • w) + (-1 : ℝ) • ((1 - a) • ψ' + a • ψ), g (a • w)) =
        (L 0 + (0 : ℝ) • ((1 - a) • ψ' + a • ψ), g 0) := by
      refine Prod.ext ?_ (by simp [hgw])
      show L (a • w) + (-1 : ℝ) • ((1 - a) • ψ' + a • ψ) = L 0 + (0 : ℝ) • _
      rw [map_smul, map_zero, zero_smul, add_zero]
      have h1 : a * s = -(1 - a) := by linarith
      have e : L w = ψ - s • ψ' := eq_sub_of_add_eq hw
      rw [e, smul_sub, smul_smul, h1]
      module
    have := congrArg Prod.snd ((hb a ha).1 (a₁ := (a • w, -1)) (a₂ := (0, 0)) he)
    norm_num at this
  have hpos : 0 < s := by
    by_contra! hs
    rcases eq_or_lt_of_le hs with h | h
    · exact hne 1 (right_mem_Icc.2 zero_le_one) (by rw [h]; ring)
    · have hd : 0 < 1 - s := by linarith
      refine hne (1 / (1 - s)) ⟨by positivity, (div_le_one hd).2 (by linarith)⟩ ?_
      field_simp
      ring
  have hlin := (banachRealisation_realises L).isLinearMap
  refine (Orientation.relSign_eq_sign_compMatrix hlin (isFraming_column_form L ψ g hb₁)
    (isFraming_column_form L ψ' g hb₀)).trans ?_
  have hu : ∀ (f : E) (y : Fin 1 → ℝ), ∃! x : W × (Fin 1 → ℝ), x.1 ∈ (univ : Set W) ∧
      Border.extend L (fun _ : Fin 1 => ψ') (fun w (_ : Fin 1) => g w)
        (fun (_ _ : Fin 1) => (0 : ℝ)) x = (f, y) :=
    fun f => (isFraming_column_form L ψ' g hb₀).2.2.2.2 f trivial
  have h0 : Border.solve L (univ : Set W) (fun _ : Fin 1 => ψ') (fun w (_ : Fin 1) => g w)
      (fun (_ _ : Fin 1) => (0 : ℝ)) (ψ - ψ', 0) = (w, fun _ => s - 1) := by
    refine Border.solve_eq (hu _ 0) ⟨trivial, (extend_column_form L ψ' g _).trans ?_⟩
    refine Prod.ext ?_ (funext fun _ => by simpa using hgw)
    show L w + (s - 1) • ψ' = ψ - ψ'
    rw [sub_smul, one_smul, ← hw]
    abel
  have hM : Border.compMatrix L ((⊤ : Submodule ℝ W) : Set W) (fun _ : Fin 1 => ψ)
      (fun _ : Fin 1 => ψ') (fun w (_ : Fin 1) => g w) (fun w (_ : Fin 1) => g w)
      (fun (_ _ : Fin 1) => (0 : ℝ)) (fun (_ _ : Fin 1) => (0 : ℝ)) =
      Matrix.fromBlocks (Matrix.of fun _ _ => s)
        (Matrix.of fun i k => (Border.solve L (univ : Set W) (fun _ : Fin 1 => ψ')
          (fun w (_ : Fin 1) => g w) (fun (_ _ : Fin 1) => (0 : ℝ)) (0, Pi.single k 1)).2 i)
        0 1 := by
    ext l k
    rcases k with j | i
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rcases l with j' | i' <;>
        simp [Border.compMatrix, h0, Matrix.mulVec, dotProduct, Subsingleton.elim _ (0 : Fin 1)]
      all_goals exact Or.inl (sub_self (0 : ℝ))
    · rcases l with j' | i' <;>
        simp [Border.compMatrix, Matrix.one_apply, Matrix.mulVec, dotProduct]
      all_goals exact Or.inl (sub_self (0 : ℝ))
  rw [hM]
  simp [hpos]

end FloerTheory.RectangleSigns

end
