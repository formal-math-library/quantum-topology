/-
The three trisections of genus one of the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Corner
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Faces

/-!
# Trisections of genus one of the 4-sphere

The pieces of `HandleCalculus.Stabilising.piece` form a trisection of genus one with parameters
`(0, 1, 0)`, and a cyclic relabelling of a trisection is a trisection with the parameters
relabelled in the same way: so the 4-sphere has the three trisections of genus one.

* `HandleCalculus.IsTrisection.succ`: the cyclic relabelling.
* `HandleCalculus.Stabilising.isTrisection_piece`.
* `HandleCalculus.Stabilising.exists_isTrisection_single`: all three of them, with a chart.
-/

open Set Metric Topology
open scoped Real ContDiff Manifold
open Trisection.SphereTrisection (S4 exists_mem_sector)

noncomputable section

namespace HandleCalculus



/-- Four coordinates whose last two are turned by a third of a turn. -/
def thirdTurn : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[x 0, x 1, -(1 / 2) * x 2 - √3 / 2 * x 3,
        √3 / 2 * x 2 - 1 / 2 * x 3]
      invFun := fun x => !₂[x 0, x 1, -(1 / 2) * x 2 + √3 / 2 * x 3,
        -(√3 / 2) * x 2 - 1 / 2 * x 3]
      map_add' := fun x y => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
        · linear_combination (x 2 / 4) * h
        · linear_combination (x 3 / 4) * h
      right_inv := fun x => by
        have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
        · linear_combination (x 2 / 4) * h
        · linear_combination (x 3 / 4) * h }

theorem thirdTurn_apply (x : EuclideanSpace ℝ (Fin 4)) :
    thirdTurn x = !₂[x 0, x 1, -(1 / 2) * x 2 - √3 / 2 * x 3,
      √3 / 2 * x 2 - 1 / 2 * x 3] :=
  rfl

/-- The turn adds a third of a turn to the angle of the last two coordinates. -/
theorem thirdTurn_polar {x : EuclideanSpace ℝ (Fin 4)} {r θ : ℝ}
    (h : !₂[x 2, x 3] = Trisection.polar r θ) :
    !₂[thirdTurn x 2, thirdTurn x 3] = Trisection.polar r (θ + 2 * π / 3) := by
  obtain ⟨h1, h2, -, -⟩ := Trisection.SphereTrisection.sin_cos_third
  have e2 : x 2 = r * Real.cos θ := by
    simpa [Trisection.polar] using congrArg (fun v => v.ofLp 0) h
  have e3 : x 3 = r * Real.sin θ := by
    simpa [Trisection.polar] using congrArg (fun v => v.ofLp 1) h
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [thirdTurn_apply, Trisection.polar, Real.cos_add, Real.sin_add, h1, h2, e2, e3] <;> ring

private theorem fin_three_succ (c : Fin 3) :
    ((c + 1 : Fin 3) : ℝ) = c + 1 ∨ ((c + 1 : Fin 3) : ℝ) = c + 1 - 3 := by
  fin_cases c
  · exact Or.inl (by simp)
  · exact Or.inl (by simp; norm_num)
  · exact Or.inr (by simp; norm_num)

theorem thirdTurn_preimage_sectorBlock (c : Fin 3) :
    thirdTurn ⁻¹' sectorBlock (c + 1) = sectorBlock c := by
  ext x
  constructor
  · rintro ⟨r, θ, hr, h1, h2, he⟩
    obtain ⟨j, hj⟩ : ∃ j : ℝ, (j = 0 ∨ j = 1) ∧ ((c + 1 : Fin 3) : ℝ) = c + 1 - 3 * j := by
      rcases fin_three_succ c with h | h
      · exact ⟨0, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨1, Or.inr rfl, by rw [h]; ring⟩
    rw [hj.2] at h1 h2
    refine ⟨r, θ + 2 * π * j - 2 * π / 3, hr, by linarith, by linarith, ?_⟩
    set w : EuclideanSpace ℝ (Fin 2) := Trisection.polar r (θ + 2 * π * j - 2 * π / 3)
    have hx : !₂[thirdTurn.symm (thirdTurn x) 2, thirdTurn.symm (thirdTurn x) 3] = w := by
      let y : EuclideanSpace ℝ (Fin 4) := !₂[x 0, x 1, w 0, w 1]
      have hy : thirdTurn y = thirdTurn x := by
        have h := thirdTurn_polar (x := y) (r := r) (θ := θ + 2 * π * j - 2 * π / 3)
          (by refine PiLp.ext fun i => ?_; fin_cases i <;> simp [y, w])
        rw [show θ + 2 * π * j - 2 * π / 3 + 2 * π / 3 = θ + 2 * π * j by ring] at h
        have hp : Trisection.polar r (θ + 2 * π * j) = Trisection.polar r θ := by
          rcases hj.1 with rfl | rfl <;> simp [Trisection.polar]
        rw [hp, ← he] at h
        refine PiLp.ext fun i => ?_
        fin_cases i
        · simp [thirdTurn_apply, y]
        · simp [thirdTurn_apply, y]
        · simpa using congrArg (fun v => v.ofLp 0) h
        · simpa using congrArg (fun v => v.ofLp 1) h
      rw [← hy, thirdTurn.symm_apply_apply]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [y]
    rwa [thirdTurn.symm_apply_apply] at hx
  · rintro ⟨r, θ, hr, h1, h2, he⟩
    have h := thirdTurn_polar he
    rcases fin_three_succ c with hc | hc
    · exact ⟨r, θ + 2 * π / 3, hr, by rw [hc]; linarith, by rw [hc]; linarith, h⟩
    · refine ⟨r, θ + 2 * π / 3 - 2 * π, hr, by rw [hc]; linarith, by rw [hc]; linarith, h.trans ?_⟩
      simp [Trisection.polar]

theorem thirdTurn_cornerMap (c : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    thirdTurn (cornerMap c x) = cornerMap (c + 1) x := by
  have h := thirdTurn_polar (x := cornerMap c x) (r := ‖(⟨x 2, x 3⟩ : ℂ)‖)
    (θ := 2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3)
    (by refine PiLp.ext fun i => ?_; fin_cases i <;> simp [cornerMap, Trisection.polar])
  have e2 := congrArg (fun v => v.ofLp 0) h
  have e3 := congrArg (fun v => v.ofLp 1) h
  simp [Trisection.polar] at e2 e3
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [thirdTurn_apply, cornerMap]
  · simp [thirdTurn_apply, cornerMap]
  · simp only [Fin.isValue, Fin.reduceFinMk]
    rw [e2]
    simp only [cornerMap, Fin.isValue, Matrix.cons_val]
    rcases fin_three_succ c with hc | hc <;> rw [hc]
    · ring_nf
    · rw [← Real.cos_add_two_pi (2 * π * ((c : ℝ) + 1 - 3) / 3 + _)]
      ring_nf
  · simp only [Fin.isValue, Fin.reduceFinMk]
    rw [e3]
    simp only [cornerMap, Fin.isValue, Matrix.cons_val]
    rcases fin_three_succ c with hc | hc <;> rw [hc]
    · ring_nf
    · rw [← Real.sin_add_two_pi (2 * π * ((c : ℝ) + 1 - 3) / 3 + _)]
      ring_nf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : Fin 3 → Set M} {φ : EuclideanSpace ℝ (Fin 4) → M}

/-- A chart of a trisection gives one of its cyclic relabelling. -/
theorem IsTrisectionChart.succ (h : IsTrisectionChart T φ) :
    IsTrisectionChart (fun c => T (c + 1)) (φ ∘ thirdTurn) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.comp thirdTurn.toHomeomorph.isOpenEmbedding,
    fun x => IsLocalDiffeomorphAt.comp (𝓡 4) M (thirdTurn.toDiffeomorph.isLocalDiffeomorph x)
        (h2 _),
    fun c => ?_⟩
  rw [preimage_comp, h3, thirdTurn_preimage_sectorBlock]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The common part of the pieces does not see a relabelling. -/
theorem iInter_succ (T : Fin 3 → Set M) : ⋂ c, T (c + 1) = ⋂ c, T c :=
  (Equiv.addRight (1 : Fin 3)).surjective.iInter_comp T

variable [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ}

/-- The cyclic relabelling of a trisection is a trisection. -/
theorem IsTrisection.succ (h : IsTrisection g k T) :
    IsTrisection g (fun c => k (c + 1)) (fun c => T (c + 1)) where
  iUnion_eq := ((Equiv.addRight (1 : Fin 3)).surjective.iUnion_comp T).trans h.iUnion_eq
  piece c := by
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := h.piece (c + 1)
    refine ⟨f, h1, h2, h3, by rwa [iInter_succ], fun q hq hfq => ?_⟩
    rw [iInter_succ] at hfq
    obtain ⟨a, φ, ha, ha', h0, hp, hφ, he⟩ := h5 q hq hfq
    exact ⟨a, φ ∘ thirdTurn, ha, ha', h0, hp, hφ.succ,
      fun x hx => (he x hx).trans (congrArg φ (thirdTurn_cornerMap c x).symm)⟩
  inter c := by
    obtain ⟨f, U, h1, h2, h3, h4, h5, h6, h7⟩ := h.inter (c + 1)
    refine ⟨f, U, h1, h2, h3, h4, h5, ?_, by rwa [iInter_succ]⟩
    rw [h6]
    fin_cases c <;> rfl

namespace Stabilising

theorem continuousWithinAt_cornerMap (c : Fin 3) :
    ContinuousWithinAt (cornerMap c) {x : E4 | 0 ≤ x 3} 0 := by
  have h0 : cornerMap c 0 = 0 := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [cornerMap, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  rw [ContinuousWithinAt, h0, tendsto_zero_iff_norm_tendsto_zero]
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have e : (fun x => ‖cornerMap c x‖) = fun x : E4 => ‖x‖ := by
    funext x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [cornerMap, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    linear_combination (x 2 ^ 2 + x 3 ^ 2) *
      Real.sin_sq_add_cos_sq (2 * π * (c : ℝ) / 3 + 2 * Complex.arg ⟨x 2, x 3⟩ / 3)
  rw [e]
  exact tendsto_norm_zero

theorem continuousOn_pieceMap (c : Fin 3) :
    ContinuousOn (pieceMap c) (Trisection.model (params c)) := fun q hq => by
  by_cases h0 : bip (pieceMap c q) = 0
  · have hs : pieceMap c q ∈ ⋂ c', piece c' := by rw [iInter_piece_eq]; exact h0
    obtain ⟨a, φ, ha, -, ha0, hpre, hφ, he⟩ := exists_cornerCharts c hq hs
    have h := ContinuousWithinAt.congr
      (hφ.1.continuous.continuousAt.comp_continuousWithinAt (continuousWithinAt_cornerMap c))
      (g := pieceMap c ∘ a) (fun x hx => he x hx) (he 0 (by simp))
    rw [ContinuousWithinAt] at h ⊢
    rw [← hpre] at h
    rw [← ha0, ← ha.map_nhdsWithin_preimage_eq]
    exact h
  · exact (isLocalDiffeomorphAt_pieceMap c hq h0).contMDiffAt.continuousAt.continuousWithinAt

/-- The pieces form a trisection of genus one with parameters `(0, 1, 0)`. -/
theorem isTrisection_piece : IsTrisection 1 params piece where
  iUnion_eq := eq_univ_of_forall fun p => mem_iUnion.2 (exists_mem_sector _)
  piece c := by
    refine ⟨pieceMap c, continuousOn_pieceMap c, injOn_pieceMap c, image_pieceMap c,
      fun q => isLocalDiffeomorphAt_pieceMap c q.2.1 fun h => q.2.2 ?_,
      fun q hq hs => exists_cornerCharts c hq hs⟩
    exact iInter_piece_eq.ge h
  inter c := by
    obtain ⟨h, U, h1, h2, h3, h4, h5, h6, h7⟩ := exists_face c
    exact ⟨h, U, h1, h2, h3, h4, h5, h6, h7.trans iInter_piece_eq.symm⟩

/-- The 4-sphere has a trisection of genus one with each of the three parameters, and a chart of
it at a point of the surface. -/
theorem exists_isTrisection_single (i : Fin 3) :
    ∃ (T : Fin 3 → Set S4) (ψ : E4 → S4),
      IsTrisection 1 (Pi.single i 1) T ∧ IsTrisectionChart T ψ := by
  have h1 := isTrisectionChart_chart (m := 0) (m' := 0)
  fin_cases i
  · refine ⟨_, _, ?_, h1.succ⟩
    convert isTrisection_piece.succ using 1
    funext c; fin_cases c <;> rfl
  · exact ⟨_, _, isTrisection_piece, h1⟩
  · refine ⟨_, _, ?_, h1.succ.succ⟩
    convert isTrisection_piece.succ.succ using 1
    funext c; fin_cases c <;> rfl

end Stabilising

end HandleCalculus

end
