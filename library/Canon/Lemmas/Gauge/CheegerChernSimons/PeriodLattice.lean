/-
The periods of the cubic trace form of maps to the special linear group.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.SlitFrame
import Canon.Lemmas.Gauge.CheegerChernSimons.UnitColumn
import Canon.Lemmas.Geometry.Manifold.OpenRestrict

/-!
# Periods of `trace (g⁻¹ dg)³`

For a smooth map `g` to `SL(n, ℂ)` the integral of `trace (g⁻¹ dg)³` over a smooth cycle is a
multiple of `24π²`. For `n ≥ 3` a constant factor moves the first column off the slit, where
triangular factors reduce `n` by one; for `n = 2` the periods are those of the three-sphere.

## Main results

* `Gauge.exists_cubicPeriod_eq_submatrix`: a constant first column can be left out.
* `Gauge.exists_cubicPeriod_eq`: the periods lie in `24π² ℤ`.
-/

open TopologicalSpace
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A map whose first column is constant** has the periods of its lower right block. -/
theorem exists_cubicPeriod_eq_submatrix (X : GaugeTransformation I M (specialLinearMker (m + 2)))
    (hcol : ∀ x i, X x i 0 = if i = 0 then 1 else 0) {z : Manifold.SmoothSimplex I M 3 →₀ ℤ}
    (hz : Manifold.chainBoundary 2 z = 0) :
    ∃ g : GaugeTransformation I M (specialLinearMker (m + 1)),
      (∀ x, g x = (X x).submatrix Fin.succ Fin.succ) ∧ cubicPeriod X z = cubicPeriod g z := by
  have hdetX : ∀ x, ((X x).submatrix Fin.succ Fin.succ).det = 1 := fun x => by
    have h1 := X.det_eq_one x
    rw [← firstRowBlock_eq_self (Y := X x) (fun i => by simp [hcol x, Fin.succ_ne_zero]),
      det_firstRowBlock, hcol x, if_pos rfl, one_mul] at h1
    exact h1
  let g := X.compMap (fun Y => Y.submatrix Fin.succ Fin.succ)
    (fun x => contDiffAt_of_entries fun i j => contDiffAt_entry _ _ _) hdetX
  let G := g.compMap (fun Y => firstRowBlock (Pi.single 0 1) Y)
    (fun x => contDiffAt_firstRowBlock (fun j => contDiffAt_const)
      fun i j => contDiffAt_entry _ i j)
    fun x => by rw [det_firstRowBlock, Pi.single_eq_same, one_mul, g.det_eq_one]
  let T := X.compMap (fun Y => firstRowBlock (Y 0) 1)
    (fun x => contDiffAt_firstRowBlock (fun j => contDiffAt_entry _ 0 j)
      fun i j => contDiffAt_const)
    fun x => by rw [det_firstRowBlock, hcol x, if_pos rfl, det_one, one_mul]
  refine ⟨g, fun x => rfl, ?_⟩
  rw [← cubicPeriod_congr_fun (g := G.mulSL T) (g' := X) (fun x => by
      show firstRowBlock (Pi.single 0 1) ((X x).submatrix Fin.succ Fin.succ) *
        firstRowBlock (X x 0) 1 = X x
      rw [firstRowBlock_single_mul, mul_one]
      exact firstRowBlock_eq_self fun i => by simp [hcol x, Fin.succ_ne_zero]) z,
    cubicPeriod_mulSL _ _ hz,
    cubicPeriod_of_blockTriangular Function.injective_id T (fun x => by
      simpa [T, diagonal_one] using firstRowBlock_diagonal_blockTriangular (X x 0) fun _ => 1),
    add_zero]
  have he := GaugeTransformation.cubicFormOf_maurerCartan_firstRowBlock g G fun x => rfl
  have key : ∀ L, realCubicForm L G = realCubicForm L g := fun L => by
    funext x
    rw [realCubicForm, realCubicForm, he]
  exact Complex.ext
    (congrArg (Manifold.chainIntegral I · z) (key Complex.reCLM))
    (congrArg (Manifold.chainIntegral I · z) (key Complex.imCLM))

/-- **The reduction off the slit.** -/
theorem exists_cubicPeriod_eq_of_offSlit (g : GaugeTransformation I M (specialLinearMker (m + 2)))
    (h : ∀ x, OffSlit (g x)) {z : Manifold.SmoothSimplex I M 3 →₀ ℤ}
    (hz : Manifold.chainBoundary 2 z = 0) :
    ∃ g' : GaugeTransformation I M (specialLinearMker (m + 1)),
      cubicPeriod g z = cubicPeriod g' z := by
  let U := g.compMap slitUnshear (fun x => (contDiffAt_slitFrame_factors (h x)).1)
    fun x => det_slitUnshear _
  let L := g.compMap
    (fun Z => firstColumnShear fun i => (slitShear Z * Z) i.succ 0 / shearedEntry Z)
    (fun x => (contDiffAt_slitFrame_factors (h x)).2.1) fun x => det_firstColumnShear _
  let D := g.compMap
    (fun Z => diagonal (Fin.cons (shearedEntry Z) (Fin.cons (shearedEntry Z)⁻¹ fun _ => 1)))
    (fun x => (contDiffAt_slitFrame_factors (h x)).2.2)
    fun x => det_diagonal_shearedEntry (w := shearedEntry (g x)) (slitShear_spec (h x)).2
  let S := U.mulSL (L.mulSL D)
  let X := S.invSL.mulSL g
  have hS : cubicPeriod S z = 0 := by
    rw [cubicPeriod_mulSL _ _ hz, cubicPeriod_mulSL _ _ hz,
      cubicPeriod_of_blockTriangular Function.injective_id U (fun x => by
        simpa [U, slitUnshear, diagonal_one] using firstRowBlock_diagonal_blockTriangular
          (Fin.cons 1 fun j => -slitShear (g x) 0 j.succ) fun _ => 1),
      cubicPeriod_of_blockTriangular OrderDual.toDual.injective L
        (fun x => firstColumnShear_blockTriangular _),
      cubicPeriod_of_blockTriangular Function.injective_id D
        (fun x => blockTriangular_diagonal _), add_zero, add_zero]
  obtain ⟨g', -, hg'⟩ := exists_cubicPeriod_eq_submatrix X
    (fun x i => adjugate_slitFrame_mul_apply_zero (h x) i) hz
  refine ⟨g', ?_⟩
  rw [← cubicPeriod_congr_fun (g := S.mulSL X) (g' := g) (fun x => by
      show S x * ((S x).adjugate * g x) = g x
      rw [← mul_assoc, S.mul_adjugate_self, one_mul]) z,
    cubicPeriod_mulSL _ _ hz, hS, zero_add, hg']

omit [IsManifold I ∞ M] in
/-- A smooth simplex has a smooth extension to an open set of `ℝ⁴`. -/
theorem exists_extension (σ : Manifold.SmoothSimplex I M 3) :
    ∃ (U : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → M), IsOpen U ∧
      ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) I ∞ f U ∧ ∀ t, ∃ x ∈ U, f x = σ.1 t := by
  obtain ⟨U, f, hU, hsub, hf, hσ⟩ := σ.2
  exact ⟨U, f, hU, hf, fun t => ⟨t, hsub t.2, hσ t⟩⟩

/-- **Periods.** The integral of `trace (g⁻¹ dg)³` over a smooth cycle is a multiple of `24π²`. -/
theorem exists_cubicPeriod_eq {n : ℕ} (g : GaugeTransformation I M (specialLinearMker n))
    {z : Manifold.SmoothSimplex I M 3 →₀ ℤ} (hz : Manifold.chainBoundary 2 z = 0) :
    ∃ k : ℤ, cubicPeriod g z = k * (24 * π ^ 2 : ℂ) := by
  induction n generalizing M with
  | zero =>
    exact ⟨0, by simp [cubicPeriod_of_blockTriangular Function.injective_id g
      (fun x i => i.elim0) z]⟩
  | succ n ih =>
    rcases n with _ | _ | k
    · exact ⟨0, by simp [cubicPeriod_of_blockTriangular Function.injective_id g
        (fun x i j hij => absurd hij (by simp only [id, Fin.lt_def]; omega)) z]⟩
    · exact exists_cubicPeriod_eq_of_two g hz
    · choose U f hU hf hσ using exists_extension (I := I) (M := M)
      obtain ⟨Y₀, hY₀, hY⟩ := exists_offSlit_adjugate_mul (m := k + 1) (F := Fin 4 → ℝ)
        (by rw [Module.finrank_fin_fun]; omega) (fun σ : z.support => U σ)
        (fun σ x => g (f σ x)) (fun σ => hU σ)
        (fun σ => (contMDiffOn_iff_contDiffOn.1 (g.smooth'.comp_contMDiffOn (hf σ))).of_le
          (by simp))
        fun σ x _ => by rw [g.det_eq_one]; exact one_ne_zero
      let A : GaugeTransformation I M (specialLinearMker (k + 3)) :=
        .ofDet (fun _ => (slitFrame Y₀).adjugate) contMDiff_const fun _ => by
          rw [det_adjugate, det_slitFrame hY₀, one_pow]
      let W : Opens M :=
        ⟨{x | OffSlit ((A.mulSL g) x)}, isOpen_offSlit.preimage (A.mulSL g).smooth'.continuous⟩
      obtain ⟨d, hd, hdz⟩ := Manifold.exists_pushChain_subtypeVal_eq (W := W) (c := z)
        fun σ hσz t => by
          obtain ⟨x, hx, hfx⟩ := hσ σ t
          show OffSlit _
          rw [← hfx]
          exact hY ⟨σ, hσz⟩ x hx
      let g₁ := (A.mulSL g).comap (contMDiff_subtype_val (I := I) (n := ∞) (U := W))
      obtain ⟨g', hg'⟩ := exists_cubicPeriod_eq_of_offSlit g₁ (fun x => x.2) (hdz hz)
      obtain ⟨j, hj⟩ := ih g' (hdz hz)
      refine ⟨j, ?_⟩
      rw [← hj, ← hg', cubicPeriod_comap, hd]
      exact cubicPeriod_congr fun L => by
        rw [realCubicForm_congr L (maurerCartan_const_mulSL (a := A) (g := g) (b := A.mulSL g)
          (fun _ => rfl) fun _ => rfl)]

end Gauge

end
