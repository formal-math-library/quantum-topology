/-
The isotropy of a surface of cone angle `π` acts on self-dual two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedForms

/-!
# The functions and self-dual two-forms at a singular point

Let an orbifold of dimension four have a function whose derivative at a singular point is not zero.
Then the isotropy of the point keeps a covector, and so it acts on the self-dual two-forms there.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isTwistedAt_selfDualAlgebra`: functions and self-dual
  two-forms.
* `FurtherProofs.Orbifold.ConeManifold.isTwistedAt_selfDualAlgebra`: manifolds with a surface of
  cone angle `π`.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Module

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open PropertyP (quaternionTurn leftMatrix mul_leftMatrix)

/-- A rotation is determined by its value on one vector and by its action on self-dual forms. -/
private theorem eq_of_quaternionTurn_eq {R S : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : ∀ s, quaternionTurn R s = quaternionTurn S s) {v : Fin 4 → ℝ} (hv : v ≠ 0)
    (hRS : R *ᵥ v = S *ᵥ v) : R = S := by
  have h0 (w : Fin 4 → ℝ) : ∃ q : ℍ[ℝ], w = ![q.re, q.imI, q.imJ, q.imK] :=
    ⟨⟨w 0, w 1, w 2, w 3⟩, by ext i; fin_cases i <;> rfl⟩
  have h1 (s q : ℍ[ℝ]) : leftMatrix s *ᵥ ![q.re, q.imI, q.imJ, q.imK] =
      ![(s * q).re, (s * q).imI, (s * q).imJ, (s * q).imK] := by
    ext i
    fin_cases i <;> simp [leftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  obtain ⟨q, rfl⟩ := h0 v
  have hq : q ≠ 0 := fun hq => hv (by simp [hq])
  refine Matrix.ext_iff_mulVec.2 fun w => ?_
  obtain ⟨p, rfl⟩ := h0 w
  rw [← inv_mul_cancel_right₀ hq p, ← h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_leftMatrix hR, mul_leftMatrix hS, h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRS]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {x : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

/-- **The functions and self-dual two-forms** are twisted at the singular points at which the
derivative of some function is not zero. -/
theorem MetricFrame.isTwistedAt_selfDualAlgebra (T : MetricFrame I X 4) (hx : x ∈ singularSet I X)
    {f : X → N} (hf : MDifferentiableAt I J (f ∘ proj) (lift x : Cover I X))
    {v : TangentSpace I (lift x : Cover I X)} (hv : mfderiv I J (f ∘ proj) (lift x) v ≠ 0) :
    T.selfDualAlgebra.IsTwistedAt x := by
  have hk := T.cover.mem_source_index (lift x)
  obtain ⟨m, hm, hmx, h⟩ := T.exists_turn_carry_ne hx hk
  set k := T.cover.index (lift x)
  let D : E →L[ℝ] F := mfderiv I J (f ∘ proj) (lift x : Cover I X)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (show D v ≠ 0 from hv)
  -- the isotropy keeps the covector
  let c : E →L[ℝ] ℝ := ℓ.comp D
  have h1 (u : E) : c (mfderiv I I (move m) (lift x) u) = c u := by
    have h2 := mfderiv_comp (lift x) (g := f ∘ proj) (hmx.symm ▸ hf)
      (((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)).mdifferentiableAt
        (by simp))
    have h3 : (f ∘ proj) ∘ move m =ᶠ[𝓝 (lift x)] f ∘ proj := by
      filter_upwards [(move m).open_source.mem_nhds hm] with z hz using congrArg f (proj_move m hz)
    have h4 (y : Cover I X) (hy : y = lift x) (w : E) :
        (mfderiv I J (f ∘ proj) y : E →L[ℝ] F) w = D w := by
      rw [hy]
      rfl
    exact congrArg ℓ ((h4 _ hmx _).symm.trans ((congrArg (fun L : E →L[ℝ] F => L u) h2).symm.trans
      (congrArg (fun L : E →L[ℝ] F => L u) h3.mfderiv_eq)))
  let d : Fin 4 → ℝ := fun j => c (T.cover.frame j (lift x))
  have h2 (l : T.cover.Index) (i : Fin 4) :
      (T.cover.turn l (lift x) *ᵥ d) i = c (T.cover.gauge l i (lift x)) := by
    have h4 (r : Fin 4 → ℝ) (w : Fin 4 → E) : c (∑ j, r j • w j) = ∑ j, r j * c (w j) := by simp
    exact (h4 (T.cover.turn l (lift x) i) fun j => T.cover.frame j (lift x)).symm
  have h3 (i : Fin 4) :
      c (T.cover.gauge (T.carry m k) i (lift x)) = c (T.cover.gauge k i (lift x)) := by
    have h4 := T.mfderiv_gauge i hm hk
    rw [hmx] at h4
    exact (congrArg c h4).symm.trans (h1 _)
  have hd : d ≠ 0 := by
    intro hd
    refine hℓ (congrArg (fun c : E →ₗ[ℝ] ℝ => c v) (((T.cover.isLocalFrameOn_gauge k).toBasisAt
      hk).ext (f₁ := c.toLinearMap) (f₂ := 0) fun i => ?_))
    refine (congrArg c ((T.cover.isLocalFrameOn_gauge k).toBasisAt_coe hk i)).trans ?_
    rw [← h2, hd]
    simp
  obtain ⟨p, hp⟩ : ∃ p, T.selfDualAlgebra.cover.turn (T.carry m k) (lift x) p ≠
      T.selfDualAlgebra.cover.turn k (lift x) p := by
    by_contra! h4
    refine h (eq_of_quaternionTurn_eq (T.cover.turn_mem _ _) (T.cover.turn_mem _ _) (fun s => ?_)
      hd (funext fun i => by rw [h2, h2, h3]))
    exact (T.cover.selfDualAlgebra_turn _ _ s).symm.trans ((h4 s).trans
      (T.cover.selfDualAlgebra_turn _ _ s))
  exact MetricBundle.isTwistedAt_of_turn_ne _ hm hmx hk hp

/-- **Manifolds with a surface of cone angle `π`**: the functions and self-dual two-forms are
twisted at the points of the surface. -/
theorem ConeManifold.isTwistedAt_selfDualAlgebra {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type} [TopologicalSpace M]
    [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M] {D : ConeStructure J M}
    (T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) 4) {x : ConeManifold D} (hx : x ∈ D.zeros) :
    T.selfDualAlgebra.IsTwistedAt x := by
  obtain ⟨k, w, -, hw⟩ := isCoverAt (lift x : Cover 𝓘(ℝ, F) (ConeManifold D))
  have h1 : finrank ℝ F = 4 := (finrank_eq_card_basis ((T.cover.isLocalFrameOn_gauge _).toBasisAt
    (T.cover.mem_source_index (lift x)))).trans (Fintype.card_fin 4)
  let L : F →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) w (lift x)).toLinearMap
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [h1, Complex.finrank_real_complex]
    norm_num))
  exact T.isTwistedAt_selfDualAlgebra (N := M) (J := J) (f := id) (singularSet_eq (D := D) ▸ hx)
    (hw.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp))
    fun h => hv0 (hw.eq_zero v h hv)

end FurtherProofs.Orbifold
