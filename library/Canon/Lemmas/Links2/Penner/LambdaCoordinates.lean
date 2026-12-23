/-
Lambda-length coordinates of a punctured surface.
-/
import Canon.Lemmas.Teichmuller.Penner.IsotopyArcs
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Published2.Penner.LambdaCoordinates

/-!
# Lambda-length coordinates of a punctured surface

On a punctured surface the lambda length of a class of arcs is that of every member.  The lambda
lengths of the arcs of an ideal triangulation are a real-analytic homeomorphism from the decorated
Teichmüller space onto the families of positive numbers, and a flip changes them by a Ptolemy move.

## Main results

* `Published2.Penner.coe_lambdaCoordinates_mk`
* `Published2.Penner.isHomeomorph_lambdaCoordinates`
* `Published2.Penner.isRealAnalytic_lambdaCoordinates`
* `Published2.Penner.isPtolemyMove_lambdaCoordinates`
-/

namespace Published2.Penner

open Teichmuller Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The coordinate of a class is the lambda length of every member of the class. -/
theorem coe_lambdaCoordinates_mk (hS : Surface.IsPuncturedSurface ι g n) (x : DecoratedSpace ι)
    {τ : Set (IsotopyClass S)} (A : Set S) (hA : IsotopyClass.mk A ∈ τ) :
    (lambdaCoordinates x τ (⟨IsotopyClass.mk A, hA⟩ : τ) : ℝ) = lambdaLength x A :=
  congrArg (fun δ : ℝ => √2 * Real.exp (δ / 2)) (signedLength_eq_of_mk_eq hS x (Quot.out_eq _))

/-- **Penner's theorem**: the lambda lengths of an ideal triangulation of a punctured surface are a
homeomorphism from the decorated Teichmüller space onto the families of positive numbers. -/
theorem isHomeomorph_lambdaCoordinates (hS : Surface.IsPuncturedSurface ι g n)
    {τ : Set (IsotopyClass S)} (hτ : IsotopyClass.IsIdealTriangulation τ) :
    IsHomeomorph fun x : DecoratedSpace ι => lambdaCoordinates x τ := by
  obtain ⟨F, E, T, rfl⟩ := hτ
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  have hinj : Function.Injective fun e => IsotopyClass.mk (T.edgeSet e) := fun e e' h =>
    T.eq_of_isotopic_edgeSet hS (IsotopyClass.isotopicArcs_of_mk_eq h)
  have h2 : (0 : ℝ) < √2 := by positivity
  let scale : {r : ℝ // 0 < r} ≃ₜ {r : ℝ // 0 < r} :=
    { toFun r := ⟨√2 * r, mul_pos h2 r.2⟩
      invFun r := ⟨r / √2, div_pos r.2 h2⟩
      left_inv r := Subtype.ext (mul_div_cancel_left₀ _ h2.ne')
      right_inv r := Subtype.ext (mul_div_cancel₀ _ h2.ne')
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine isHomeomorph_iff_exists_homeomorph.2 ⟨Ψ.trans ((Homeomorph.piCongrRight fun _ =>
    scale).trans (Homeomorph.piCongrLeft (Y := fun _ => {r : ℝ // 0 < r})
      (Equiv.ofInjective _ hinj))), funext fun x => funext fun ⟨c, e, hc⟩ => ?_⟩
  subst hc
  refine Subtype.ext (Eq.trans ?_
    (coe_lambdaCoordinates_mk hS x (T.edgeSet e) (Set.mem_range_self e)).symm)
  rw [lambdaLength, ← hΨ]
  exact congrArg Subtype.val (Equiv.piCongrLeft_apply_apply (fun _ => {r : ℝ // 0 < r})
    (Equiv.ofInjective _ hinj) (fun e => scale (Ψ x e)) e)

/-- **Penner's theorem**, second part: the homeomorphism is real-analytic. -/
theorem isRealAnalytic_lambdaCoordinates (hS : Surface.IsPuncturedSurface ι g n)
    {τ : Set (IsotopyClass S)} (hτ : IsotopyClass.IsIdealTriangulation τ) (c : τ) :
    IsRealAnalytic fun x : DecoratedSpace ι => (lambdaCoordinates x τ c : ℝ) := by
  obtain ⟨F, E, T, rfl⟩ := hτ
  obtain ⟨c, e, rfl⟩ := c
  intro x
  obtain ⟨k, m, c, q, G, hG, h⟩ := (exists_homeomorph_lambdaLength hS T).2.2.1 e x
  exact ⟨k, m, c, q, fun v => √2 * G v, analyticAt_const.mul hG, h.mono fun y hy =>
    (coe_lambdaCoordinates_mk hS y (T.edgeSet e) (Set.mem_range_self e)).trans
      (congrArg (√2 * ·) hy)⟩

/-- **Ptolemy's relation**: a flip at an edge between two different triangles changes the
lambda-length coordinates of every point by a Ptolemy move. -/
theorem isPtolemyMove_lambdaCoordinates (hS : Surface.IsPuncturedSurface ι g n) {F E : Type}
    [DecidableEq F] {T T' : Surface.IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hne : f₁ ≠ f₂) (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (x : DecoratedSpace ι) :
    IsotopyClass.IsPtolemyMove
      ⟨Set.range fun e => IsotopyClass.mk (T.edgeSet e), lambdaCoordinates x _⟩
      ⟨Set.range fun e => IsotopyClass.mk (T'.edgeSet e), lambdaCoordinates x _⟩ := by
  obtain ⟨hp, hsame⟩ := ptolemy_of_isDiagonalExchange hS T T' hne h x
  have hval (U : Surface.IdealTriangulation S F E) (e : E) : IsotopyClass.weightValue
      ⟨Set.range fun e => IsotopyClass.mk (U.edgeSet e), lambdaCoordinates x _⟩
      (IsotopyClass.mk (U.edgeSet e)) = lambdaLength x (U.edgeSet e) :=
    (dif_pos (Set.mem_range_self e)).trans
      (coe_lambdaCoordinates_mk hS x (U.edgeSet e) (Set.mem_range_self e))
  exact ⟨F, E, T, T', f₁, f₂, k₁, k₂, fun e => lambdaLength x (T.edgeSet e),
    fun e => lambdaLength x (T'.edgeSet e), hne, by convert h, rfl, rfl, hval T, hval T', hsame,
    eq_div_of_mul_eq (mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)).ne'
      ((mul_comm _ _).trans hp)⟩

end Published2.Penner
