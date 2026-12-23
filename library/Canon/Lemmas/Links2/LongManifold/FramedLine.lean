import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Lines with a framing that depends on time

The line `{p} × ℝ` in `ℝ^r × ℝ` with the framing `u(t) dt`, for a continuous function `u` without
zeros, is a family of long manifolds.

## Main results

* `Published2.LongManifold.isStructuredFamily_framedLine`
-/

namespace Published2.LongManifold

open Bundle CobordismProgram HigherBord

variable {r l : ℕ}

/-- The line `{p} × ℝ` with the framing `u(t) dt`, for all parameters. -/
def framedLine (l : ℕ) (p : Fin r → ℝ) (u : ℝ → ℝ) : Set (GraphInf ℝ (Trivial Unit ℝ) 1 l) :=
  {z | z.1.1.1 = extendZero r p ∧ z.1.2.1 = 0 ∧ z.2 = ⟨(), u (graphTime z) * z.1.2.2 0⟩}

/-- The coordinates in `ℝ^r` and the sum of the barycentric coordinates. -/
private def equation (r l : ℕ) : Ambient r 1 l →L[ℝ] (Fin (r + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp (Ambient.simplexSum r 1 l))
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))

private theorem equation_eq_snoc (e : Ambient r 1 l) (v : Fin r → ℝ) (c : ℝ) :
    equation r l e = Fin.snoc v c ↔ e.1 = v ∧ ∑ i, e.2.2 i = c := by
  simp [funext_iff, Fin.forall_fin_succ', equation, Ambient.simplexSum_apply]

private theorem equation_eq_zero (e : Ambient r 1 l) :
    equation r l e = 0 ↔ e.1 = 0 ∧ ∑ i, e.2.2 i = 0 := by
  rw [← equation_eq_snoc]
  refine Eq.congr_right (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem equation_surjective : Function.Surjective (equation r l) := fun w =>
  ⟨(Fin.init w, 0, Pi.single 0 (w (Fin.last r))), by
    rw [← Fin.snoc_init_self w, equation_eq_snoc]
    simp⟩

private theorem image_line (p : Fin r → ℝ) :
    Total.toAmbient '' {x : Total r 1 l | x.1 = p} ∩ Set.univ =
      {e | equation r l e = Fin.snoc p 1} ∩ Set.univ := by
  ext e
  simp only [Set.inter_univ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (equation_eq_snoc _ _ _).2 ⟨hx, x.2.2.2⟩
  · intro he
    obtain ⟨h1, h2⟩ := (equation_eq_snoc _ _ _).1 he
    exact ⟨(e.1, e.2.1, ⟨e.2.2, h2⟩), h1, rfl⟩

private theorem mem_verticalSpace_line {p : Fin r → ℝ} {x : Total r 1 l} (hx : x.1 = p)
    (v : (Fin r → ℝ) × (Fin 1 → ℝ)) :
    v ∈ verticalSpace {x : Total r 1 l | x.1 = p} x ↔ v.1 = 0 := by
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_affine _ _ equation_surjective isOpen_univ
    (Set.mem_univ _) (image_line p)) ⟨x, hx, rfl⟩, fderiv_clm_sub_const, LinearMap.mem_ker]
  change equation r l ((v.1, v.2, 0) : Ambient r 1 l) = 0 ↔ _
  simp [equation_eq_zero]

private theorem isFamily_line (p : Fin r → ℝ) :
    IsFamily 1 Set.univ {x : Total r 1 l | x.1 = p} := by
  refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x hx => ?_⟩
  · have : ({x : Total r 1 l | x.1 = p} ∩ Prod.snd ⁻¹' K) = {p} ×ˢ K := rfl
    rw [this]
    exact isCompact_singleton.prod hK
  · refine isSubmersiveOnAt_affine _ _ equation_surjective ?_ isOpen_univ (Set.mem_univ _)
      (image_line p) _ _ ((equation_eq_snoc _ _ _).2 ⟨hx, x.2.2.2⟩) (fun e he => ?_) fun w hw => ?_
    · rw [finrank_ambient]; omega
    · exact (mem_simplexDirection _).2 ((equation_eq_zero e).1 he).2
    · exact ⟨(0, 0, w), (equation_eq_zero _).2 ⟨rfl, (mem_simplexDirection _).1 hw⟩, rfl⟩

/-- The framed line is a structured family of curves over all times. -/
theorem isStructuredFamily_framedLine (p : Fin r → ℝ) {u : ℝ → ℝ} (hu : Continuous u)
    (h0 : ∀ t, u t ≠ 0) :
    IsStructuredFamily ℝ (Trivial Unit ℝ) 1 Set.univ (framedLine l p u) := by
  have hz : extendZero r 0 = 0 := funext fun i => by simp [extendZero]
  refine .of_isFamily (f := fun q => ⟨(), u (q.1.1.2.1 0) * q.1.2.2 0⟩) (isFamily_line p)
    ⟨?_, fun x => ?_⟩ ?_
  · have hc : Continuous fun q : verticalBundle {x : Total r 1 l | x.1 = p} =>
        (((), u (q.1.1.2.1 0) * q.1.2.2 0) : Unit × ℝ) := by fun_prop
    exact (Bundle.Trivial.homeomorphProd Unit ℝ).symm.continuous.comp hc
  · let U : verticalSpace {x : Total r 1 l | x.1 = p} x.1 ≃ₗ[ℝ] ℝ :=
      { toFun := fun v => u (x.1.2.1 0) * v.1.2 0
        map_add' := fun a b => by simp [mul_add]
        map_smul' := fun c a => by simp; ring
        invFun := fun w => ⟨(0, fun _ => (u (x.1.2.1 0))⁻¹ * w),
          (mem_verticalSpace_line x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext ((mem_verticalSpace_line x.2 _).1 v.2).symm
          (funext fun i => by
            rw [Subsingleton.elim i 0]
            exact inv_mul_cancel_left₀ (h0 _) _))
        right_inv := fun w => mul_inv_cancel_left₀ (h0 _) w }
    exact ⟨(), U, fun v => rfl⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨congrArg (extendZero r) q.2.1, ?_, rfl⟩
      change extendZero r q.1.2.1 = 0
      rw [(mem_verticalSpace_line q.2.1 _).1 q.2.2, hz]
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨((p, z.1.1.2), (0, z.1.2.2)), rfl, (mem_verticalSpace_line rfl _).2 rfl⟩,
        Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext (hz.trans h2.symm) rfl)) h3.symm⟩

end Published2.LongManifold
