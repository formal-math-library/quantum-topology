/-
Two segments of which one moves through the other.
-/
import Canon.Lemmas.Links2.FiniteType.FigureEightPath

/-!
# Two segments in space, one of which moves

For a function `u` of the time `t` the two segments `(2s - 1, 0, u(t))` and `(0, 2s - 1, 0)` meet exactly
at the zeros of `u`, in their midpoints. They pass through each other transversally exactly if the zero
is simple.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published2.FiniteType.CrossingSegments

/-- The segments `(2s - 1, 0, u(t))` and `(0, 2s - 1, 0)` at the time `t`. -/
def segments (u : ℝ → ℝ) (t : ℝ) : CurveParam 2 0 → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun p => ![!₂[2 * (p.2 : ℝ) - 1, 0, u t], !₂[0, 2 * (p.2 : ℝ) - 1, 0]] p.1)
    fun p => p.1.elim0

/-- The midpoint of the segment `i`. -/
def centre (i : Fin 2) : CurveParam 2 0 :=
  Sum.inl (i, ⟨1 / 2, by norm_num, by norm_num⟩)

variable {u : ℝ → ℝ} {t : ℝ} {x y : CurveParam 2 0}

/-- Without circles two parameters of the same point are equal. -/
theorem sameParam_iff : SameParam x y ↔ x = y := by
  rcases x with x | x
  · rcases y with y | y
    · simp [SameParam]
    · exact y.1.elim0
  · exact x.1.elim0

/-- The segments depend smoothly on the time and their parameters exactly if `u` is smooth. -/
theorem contMDiff_segments_iff : (∀ i : Fin 2, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓡 3) ∞
    fun p : ℝ × Icc (0 : ℝ) 1 => segments u p.1 (Sum.inl (i, p.2))) ↔ ContDiff ℝ ∞ u := by
  refine ⟨fun h => ?_, fun hu => ?_⟩
  · have h₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => segments u t (centre 0) :=
      (h 0).comp (contMDiff_id.prodMk contMDiff_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp h₁.contDiff
  · have h₁ : ∀ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ g →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓡 3) ∞ fun p : ℝ × Icc (0 : ℝ) 1 => g (p.1, p.2) := by
      intro g hg
      have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g := by
        have h := hg.contMDiff
        rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
    intro i
    fin_cases i
    · refine h₁ (fun p => !₂[2 * p.2 - 1, 0, u p.1]) (contDiff_euclidean.2 fun j => ?_)
      fin_cases j
      · exact (contDiff_const.mul contDiff_snd).sub contDiff_const
      · exact contDiff_const
      · exact hu.comp contDiff_fst
    · refine h₁ (fun p => !₂[0, 2 * p.2 - 1, 0]) (contDiff_euclidean.2 fun j => ?_)
      fin_cases j
      · exact contDiff_const
      · exact (contDiff_const.mul contDiff_snd).sub contDiff_const
      · exact contDiff_const

/-- Different points of the segments have the same place only at the zeros of `u`, and then they are the
two midpoints. -/
theorem segments_eq_iff (h : x ≠ y) : segments u t x = segments u t y ↔ u t = 0 ∧
    ((x = centre 0 ∧ y = centre 1) ∨ (x = centre 1 ∧ y = centre 0)) := by
  have h₀ : ∀ (p q : Fin 2 × Icc (0 : ℝ) 1),
      (Sum.inl p : CurveParam 2 0) = Sum.inl q ↔ p.1 = q.1 ∧ (p.2 : ℝ) = q.2 := fun p q => by
    rw [Sum.inl.injEq, Prod.ext_iff, Subtype.ext_iff]
  rcases x with ⟨i, s⟩ | x
  · rcases y with ⟨j, s'⟩ | y
    · rw [Ne, h₀] at h
      simp only [centre, h₀]
      have h₁ : segments u t (Sum.inl (i, s)) = segments u t (Sum.inl (j, s')) ↔ ∀ l : Fin 3,
          segments u t (Sum.inl (i, s)) l = segments u t (Sum.inl (j, s')) l :=
        ⟨fun h l => by rw [h], fun h => by ext l; exact h l⟩
      rw [h₁, Fin.forall_fin_succ, Fin.forall_fin_two]
      fin_cases i <;> fin_cases j <;> simp [segments] at h ⊢
      · exact h
      · exact ⟨fun ⟨a, b, c⟩ => ⟨c, by linarith, by linarith⟩,
          fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, a⟩⟩
      · exact ⟨fun ⟨a, b, c⟩ => ⟨c.symm, by linarith, by linarith⟩,
          fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, a.symm⟩⟩
      · exact h
    · exact y.1.elim0
  · exact x.1.elim0

/-- The velocities of the segments. -/
theorem velocity_segments (p : Fin 2 × Icc (0 : ℝ) 1) :
    velocity (𝓡 3) (segments u t) (Sum.inl p) =
      (![!₂[2, 0, 0], !₂[0, 2, 0]] p.1 : EuclideanSpace ℝ (Fin 3)) := by
  have h₁ : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)},
      HasDerivAt g v p.2 → mfderiv (𝓡∂ 1) (𝓡 3) (fun t : Icc (0 : ℝ) 1 => g t) p.2 1 = v := by
    intro g v hg
    have h := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 3) p.2
      (f := fun t : Icc (0 : ℝ) 1 => (t : ℝ)) (g := g)
      hg.differentiableAt.mdifferentiableAt
      (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero _)
    refine (congrArg (fun l => l (1 : TangentSpace (𝓡∂ 1) p.2)) h).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g p.2) (mfderiv_subtypeVal_Icc_one p.2)).trans ?_
    have h₃ : fderiv ℝ g p.2 1 = v := fderiv_apply_one_eq_deriv.trans hg.deriv
    exact (congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => l 1) mfderiv_eq_fderiv).trans h₃
  have h₂ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  obtain ⟨i, s⟩ := p
  rw [velocity_inl]
  fin_cases i
  · refine h₁ (g := fun s => !₂[2 * s - 1, 0, u t]) (Knot.hasDerivAt_euclidean_iff.2 fun j => ?_)
    fin_cases j
    · exact h₂ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  · refine h₁ (g := fun s => !₂[0, 2 * s - 1, 0]) (Knot.hasDerivAt_euclidean_iff.2 fun j => ?_)
    fin_cases j
    · exact hasDerivAt_const _ _
    · exact h₂ _
    · exact hasDerivAt_const _ _

/-- The segments are immersed. -/
theorem velocity_segments_ne_zero (x : CurveParam 2 0) : velocity (𝓡 3) (segments u t) x ≠ 0 := by
  rcases x with ⟨i, s⟩ | x
  · rw [velocity_segments]
    fin_cases i
    · exact fun h => two_ne_zero (α := ℝ) (congrArg (fun v => v 0) h)
    · exact fun h => two_ne_zero (α := ℝ) (congrArg (fun v => v 1) h)
  · exact x.1.elim0

/-- The velocities with which the midpoints move in the course of time. -/
theorem velocity_centre (hu : DifferentiableAt ℝ u t) (i : Fin 2) :
    Knot.velocity (𝓡 3) (fun t => segments u t (centre i)) t =
      (![!₂[0, 0, deriv u t], 0] i : EuclideanSpace ℝ (Fin 3)) := by
  have h₁ : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => segments u t (centre i)) t =
      fderiv ℝ (fun t => segments u t (centre i)) t := mfderiv_eq_fderiv
  rw [Knot.velocity, h₁]
  refine fderiv_apply_one_eq_deriv.trans (HasDerivAt.deriv (Knot.hasDerivAt_euclidean_iff.2 ?_))
  intro j
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hu.hasDerivAt
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- When the midpoints meet, the velocities of the segments and the velocity with which they move relative
to each other are linearly independent exactly if the function `u` has a simple zero. -/
theorem linearIndependent_iff (hu : DifferentiableAt ℝ u t) (h : x ≠ y)
    (h' : segments u t x = segments u t y) :
    LinearIndependent ℝ ![velocity (𝓡 3) (segments u t) x, velocity (𝓡 3) (segments u t) y,
      Knot.velocity (𝓡 3) (fun s => segments u s x) t -
        Knot.velocity (𝓡 3) (fun s => segments u s y) t] ↔ deriv u t ≠ 0 := by
  have hv : ∀ i, velocity (𝓡 3) (segments u t) (centre i) =
      (![!₂[2, 0, 0], !₂[0, 2, 0]] i : EuclideanSpace ℝ (Fin 3)) := fun i => velocity_segments _
  have hneg : (0 : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, deriv u t] = !₂[0, 0, -deriv u t] := by
    ext i
    fin_cases i <;> simp
  rcases ((segments_eq_iff h).1 h').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hv, velocity_centre hu, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    exact FigureEightPath.linearIndependent_vertical (by norm_num)
  · simp only [hv, velocity_centre hu, Matrix.cons_val_zero, Matrix.cons_val_one, hneg]
    exact (FigureEightPath.linearIndependent_vertical (by norm_num)).trans neg_ne_zero

end Published2.FiniteType.CrossingSegments

end
