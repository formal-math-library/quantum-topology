/-
The parity of paths of Fredholm operators.
-/
import Canon.KTheory.RepresentableKO
import Canon.Lemmas.FurtherNotions.FredholmPaths.Index
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# The parity of paths of Fredholm operators

A path of Fredholm operators of a real Hilbert space with invertible ends has a parity, the sign of
the determinant of its ends relative to a frame of the kernels of the compressions to a subspace of
finite codimension.  Homotopies with invertible ends keep it.  So the path that changes the sign of
one coordinate is not homotopic to the constant one, and `KO⁻¹` of a point is not trivial, whereas
complex K-theory has one class there.

## Main results

* `FurtherNotions.not_reflection_homotopic`: the path of a reflection.
* `FurtherNotions.exists_ne_koClasses_neg_one`: `KO⁻¹` of a point has two different classes.
-/

open Topology Set Module KTheory unitInterval ContinuousLinearMap Filter
open scoped InnerProductSpace

noncomputable section

universe u

namespace FurtherNotions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a Fredholm operator a subspace of finite dimension has an orthogonal complement on which the
adjoint is bounded below. -/
theorem exists_le_norm_adjoint {u : H →L[ℝ] H} (hu : IsFredholm u) :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ ∃ c > 0, ∀ y ∈ Vᗮ, c * ‖y‖ ≤ ‖adjoint u y‖ := by
  obtain ⟨V, hV⟩ := u.range.exists_isCompl
  have : FiniteDimensional ℝ (H ⧸ u.range) := hu.finite_coker
  have : FiniteDimensional ℝ V := (Submodule.quotientEquivOfIsCompl _ _ hV).finiteDimensional
  obtain ⟨C, hC, h⟩ := exists_preimage_norm_le (u.coprod V.subtypeL) fun y ↦ by
    obtain ⟨_, ⟨x, rfl⟩, v, hv, rfl⟩ :=
      Submodule.mem_sup.1 (hV.sup_eq_top.ge (Submodule.mem_top (x := y)))
    exact ⟨(x, ⟨v, hv⟩), rfl⟩
  refine ⟨V, this, C⁻¹, inv_pos.2 hC, fun y hy ↦ ?_⟩
  obtain ⟨⟨x, v⟩, hxv, hx⟩ := h y
  have hxy : ‖y‖ * ‖y‖ ≤ C * ‖y‖ * ‖adjoint u y‖ := by
    calc ‖y‖ * ‖y‖ = ⟪u x + v, y⟫_ℝ := by rw [← real_inner_self_eq_norm_mul_norm, ← hxv]; rfl
      _ = ⟪x, adjoint u y⟫_ℝ := by
        rw [inner_add_left, hy v v.2, add_zero, adjoint_inner_right]
      _ ≤ ‖x‖ * ‖adjoint u y‖ := real_inner_le_norm _ _
      _ ≤ C * ‖y‖ * ‖adjoint u y‖ := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans hx) (norm_nonneg _)
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [inv_mul_le_iff₀ hC]
    exact le_of_mul_le_mul_left (by linarith) h0

/-- Over a compact space one subspace of finite dimension serves all operators. -/
theorem exists_forall_le_norm_adjoint {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f : Z → H →L[ℝ] H} (hf : Continuous f) (h : ∀ z, IsFredholm (f z)) (V₀ : Submodule ℝ H)
    [FiniteDimensional ℝ V₀] : ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ V₀ ≤ V ∧
      ∀ z, ∃ c > 0, ∀ y ∈ Vᗮ, c * ‖y‖ ≤ ‖adjoint (f z) y‖ := by
  obtain ⟨V, hV, hfV⟩ := isCompact_univ.induction_on (s := (univ : Set Z))
    (p := fun S ↦ ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
      ∀ z ∈ S, ∃ c > 0, ∀ y ∈ Vᗮ, c * ‖y‖ ≤ ‖adjoint (f z) y‖) ⟨⊥, inferInstance, by simp⟩
    (fun S T hST ⟨V, hV, h⟩ ↦ ⟨V, hV, fun z hz ↦ h z (hST hz)⟩)
    (fun S T ⟨V, hV, hS⟩ ⟨W, hW, hT⟩ ↦ ⟨V ⊔ W, inferInstance, fun z hz ↦ by
      rcases hz with hz | hz
      · obtain ⟨c, hc, h⟩ := hS z hz
        exact ⟨c, hc, fun y hy ↦ h y (Submodule.orthogonal_le le_sup_left hy)⟩
      · obtain ⟨c, hc, h⟩ := hT z hz
        exact ⟨c, hc, fun y hy ↦ h y (Submodule.orthogonal_le le_sup_right hy)⟩⟩)
    fun z _ ↦ by
      obtain ⟨V, hV, c, hc, h⟩ := exists_le_norm_adjoint (h z)
      refine ⟨{w | ‖f w - f z‖ < c / 2}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hc)), V, hV,
        fun w hw ↦ ⟨c / 2, by positivity, fun y hy ↦ ?_⟩⟩
      have h1 : ‖adjoint (f w) y - adjoint (f z) y‖ ≤ c / 2 * ‖y‖ := by
        rw [← sub_apply, ← map_sub]
        refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
        rw [LinearIsometryEquiv.norm_map]
        exact hw.le
      have h2 := norm_sub_norm_le (adjoint (f z) y) (adjoint (f w) y)
      rw [norm_sub_rev] at h2
      linarith [h y hy]
  refine ⟨V₀ ⊔ V, inferInstance, le_sup_left, fun z ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := hfV z (mem_univ z)
  exact ⟨c, hc, fun y hy ↦ h y (Submodule.orthogonal_le le_sup_right hy)⟩

/-- The operator `P + Q u u† Q` for the projections `P` and `Q` to `V` and to its complement. -/
def complementGram (V : Submodule ℝ H) [V.HasOrthogonalProjection] (u : H →L[ℝ] H) : H →L[ℝ] H :=
  V.starProjection + Vᗮ.starProjection * u * adjoint u * Vᗮ.starProjection

/-- It is invertible if the adjoint is bounded below on the complement. -/
theorem isUnit_complementGram {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H} {c : ℝ}
    (hc : 0 < c) (h : ∀ y ∈ Vᗮ, c * ‖y‖ ≤ ‖adjoint u y‖) : IsUnit (complementGram V u) := by
  refine isUnit_of_forall_le_norm_inner_map _ (c := ⟨min 1 (c ^ 2), by positivity⟩)
    (show (0 : ℝ) < min 1 (c ^ 2) by positivity) fun x ↦ ?_
  have hP : ⟪V.starProjection x, x⟫_ℝ = ‖V.starProjection x‖ ^ 2 := by
    simpa using V.re_inner_starProjection_eq_normSq (𝕜 := ℝ) x
  have hQ : ⟪(Vᗮ.starProjection * u * adjoint u * Vᗮ.starProjection) x, x⟫_ℝ =
      ‖adjoint u (Vᗮ.starProjection x)‖ ^ 2 := by
    change ⟪Vᗮ.starProjection (u (adjoint u (Vᗮ.starProjection x))), x⟫_ℝ = _
    rw [Submodule.inner_starProjection_left_eq_right, ← adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  have hx := Submodule.norm_sq_eq_add_norm_sq_starProjection (𝕜 := ℝ) x V
  have hle := h _ (Vᗮ.starProjection_apply_mem x)
  have hsq : c ^ 2 * ‖Vᗮ.starProjection x‖ ^ 2 ≤ ‖adjoint u (Vᗮ.starProjection x)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle 2
  rw [complementGram, add_apply, inner_add_left, hP, hQ, Real.norm_of_nonneg (by positivity)]
  change ‖x‖ ^ 2 * min 1 (c ^ 2) ≤ _
  rw [hx]
  nlinarith [min_le_left 1 (c ^ 2), min_le_right 1 (c ^ 2), sq_nonneg ‖V.starProjection x‖,
    sq_nonneg ‖Vᗮ.starProjection x‖]

/-- A right inverse of `u` modulo `V`. -/
def complementSection (V : Submodule ℝ H) [V.HasOrthogonalProjection] (u : H →L[ℝ] H) : H →L[ℝ] H :=
  adjoint u * Vᗮ.starProjection * Ring.inverse (complementGram V u) * Vᗮ.starProjection

/-- It is one: `u` carries its values back up to vectors of `V`. -/
theorem map_complementSection_sub_mem {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H}
    (hu : IsUnit (complementGram V u)) (x : H) : u (complementSection V u x) - x ∈ V := by
  set Q := Vᗮ.starProjection
  set y := Ring.inverse (complementGram V u) (Q x)
  have hQQ : ∀ z, Q (Q z) = Q z := fun z ↦
    Submodule.starProjection_eq_self_iff.2 (Vᗮ.starProjection_apply_mem z)
  have h : complementGram V u y = Q x := by
    change (complementGram V u * Ring.inverse (complementGram V u)) (Q x) = _
    rw [Ring.mul_inverse_cancel _ hu]; rfl
  have h' : Q (u (adjoint u (Q y))) = Q x := by
    have := congrArg Q h
    rw [complementGram, add_apply, map_add, hQQ,
      show Q (V.starProjection y) = 0 from (Submodule.starProjection_apply_eq_zero_iff _).2 (by
        rw [Submodule.orthogonal_orthogonal]; exact V.starProjection_apply_mem y), zero_add] at this
    exact (hQQ _).symm.trans this
  have : Q (u (complementSection V u x) - x) = 0 := by
    change Q (u (adjoint u (Q y)) - x) = 0
    rw [map_sub, h', sub_self]
  have := (Submodule.starProjection_apply_eq_zero_iff _).1 this
  rwa [Submodule.orthogonal_orthogonal] at this

/-- A projection to the vectors that `u` carries into `V`. -/
def preimageProjection (V : Submodule ℝ H) [V.HasOrthogonalProjection] (u : H →L[ℝ] H) :
    H →L[ℝ] H :=
  1 - complementSection V u * u

/-- It fixes these vectors. -/
theorem preimageProjection_of_mem {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H}
    {x : H} (hx : u x ∈ V) : preimageProjection V u x = x := by
  have : Vᗮ.starProjection (u x) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 (by rwa [Submodule.orthogonal_orthogonal])
  simp [preimageProjection, complementSection, this]

/-- Its values are such vectors. -/
theorem preimageProjection_mem {V : Submodule ℝ H} [FiniteDimensional ℝ V] {u : H →L[ℝ] H}
    (hu : IsUnit (complementGram V u)) (x : H) : u (preimageProjection V u x) ∈ V := by
  change u (x - complementSection V u (u x)) ∈ V
  rw [map_sub, ← neg_sub]
  exact V.neg_mem (map_complementSection_sub_mem hu (u x))

/-- The inverses of a continuous family of invertible operators. -/
theorem continuous_ringInverse {Z : Type*} [TopologicalSpace Z] {g : Z → H →L[ℝ] H}
    (hg : Continuous g) (h : ∀ z, IsUnit (g z)) : Continuous fun z ↦ Ring.inverse (g z) :=
  continuous_iff_continuousAt.2 fun z ↦ by
    obtain ⟨u, hu⟩ := h z
    exact ContinuousAt.comp (g := Ring.inverse) (hu ▸ NormedRing.inverse_continuousAt u)
      hg.continuousAt

/-- The right inverse varies continuously with the operator. -/
theorem continuous_complementSection {Z : Type*} [TopologicalSpace Z] {V : Submodule ℝ H}
    [FiniteDimensional ℝ V] {f : Z → H →L[ℝ] H} (hf : Continuous f)
    (h : ∀ z, IsUnit (complementGram V (f z))) : Continuous fun z ↦ complementSection V (f z) := by
  have ha : Continuous fun z ↦ adjoint (f z) := by fun_prop
  have hg : Continuous fun z ↦ complementGram V (f z) := by unfold complementGram; fun_prop
  have hi := continuous_ringInverse hg h
  unfold complementSection
  fun_prop

/-- The projection varies continuously with the operator. -/
theorem continuous_preimageProjection {Z : Type*} [TopologicalSpace Z] {V : Submodule ℝ H}
    [FiniteDimensional ℝ V] {f : Z → H →L[ℝ] H} (hf : Continuous f)
    (h : ∀ z, IsUnit (complementGram V (f z))) : Continuous fun z ↦ preimageProjection V (f z) :=
  continuous_const.sub ((continuous_complementSection hf h).mul hf)

/-- Along a family of paths of operators the vectors carried into `V` are transported. -/
theorem exists_transport {V : Submodule ℝ H} [FiniteDimensional ℝ V] {f : I × I → H →L[ℝ] H}
    (hf : Continuous f) (h : ∀ z, IsUnit (complementGram V (f z))) :
    ∃ G : I → H →L[ℝ] H, Continuous G ∧
      ∀ s x, (f (s, 0) x ∈ V → f (s, 1) (G s x) ∈ V ∧ (G s x = 0 → x = 0)) ∧
        ((∀ t, f (s, t) x ∈ V) → G s x = x) := by
  have hP := continuous_preimageProjection hf h
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hP) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have hN0 : (0 : ℝ) < N := (inv_pos.2 hδ).trans hN
  let τ (j : ℕ) : I := projIcc 0 1 zero_le_one (j / N : ℝ)
  have key (j : ℕ) : ∃ G : I → H →L[ℝ] H, Continuous G ∧
      ∀ s x, (f (s, 0) x ∈ V → f (s, τ j) (G s x) ∈ V ∧ (G s x = 0 → x = 0)) ∧
        ((∀ t, f (s, t) x ∈ V) → G s x = x) := by
    induction j with
    | zero => exact ⟨fun _ ↦ 1, continuous_const, fun s x ↦ by simp [τ]⟩
    | succ j ih =>
      obtain ⟨G, hG, hGx⟩ := ih
      refine ⟨fun s ↦ preimageProjection V (f (s, τ (j + 1))) * G s,
        (hP.comp (by fun_prop)).mul hG, fun s x ↦ ⟨fun hx ↦ ⟨preimageProjection_mem (h _) _,
          fun h0 ↦ ((hGx s x).1 hx).2 ?_⟩, fun hx ↦ ?_⟩⟩
      · have h1 := preimageProjection_of_mem ((hGx s x).1 hx).1
        have h2 : ‖preimageProjection V (f (s, τ j)) -
            preimageProjection V (f (s, τ (j + 1)))‖ < 1 := by
          rw [← dist_eq_norm]
          refine hd ?_
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
          refine (abs_projIcc_sub_projIcc zero_le_one).trans_lt ?_
          rw [← sub_div, Nat.cast_succ, sub_add_cancel_left, abs_div, abs_neg, abs_one,
            abs_of_pos hN0, one_div]
          exact inv_lt_of_inv_lt₀ hδ hN
        have h3 := le_opNorm (preimageProjection V (f (s, τ j)) -
          preimageProjection V (f (s, τ (j + 1)))) (G s x)
        rw [sub_apply, h1, show preimageProjection V (f (s, τ (j + 1))) (G s x) = 0 from h0,
          sub_zero] at h3
        by_contra h4
        nlinarith [norm_pos_iff.2 h4]
      · change preimageProjection V (f (s, τ (j + 1))) (G s x) = x
        rw [(hGx s x).2 hx, preimageProjection_of_mem (hx _)]
  simpa [τ, hN0.ne'] using key N

/-- **The path of a reflection is not homotopic to the constant path** through paths of Fredholm
operators with invertible ends. -/
theorem not_reflection_homotopic {f : I × I → H →L[ℝ] H} (hf : Continuous f)
    (h : ∀ z, IsFredholm (f z)) (h₀ : ∀ s, IsUnit (f (s, 0))) (h₁ : ∀ s, IsUnit (f (s, 1)))
    {e : H} (he : ‖e‖ = 1) (hr : ∀ (t : I) x, f (0, t) x = x + ((2 * t - 2) * ⟪e, x⟫_ℝ) • e)
    (hc : ∀ t, f (1, t) = 1) : False := by
  obtain ⟨V, hV, heV, hVf⟩ := exists_forall_le_norm_adjoint hf h (ℝ ∙ e)
  have he' : e ∈ V := heV (Submodule.mem_span_singleton_self e)
  obtain ⟨G, hG, hGx⟩ := exists_transport (V := V) hf fun z ↦
    let ⟨c, hc, h⟩ := hVf z
    isUnit_complementGram hc h
  have hi : Continuous fun s ↦ Ring.inverse (f (s, 0)) :=
    continuous_ringInverse (hf.comp (by fun_prop)) h₀
  let D (s : I) : V →L[ℝ] V :=
    V.orthogonalProjectionOnto ∘L f (s, 1) ∘L G s ∘L Ring.inverse (f (s, 0)) ∘L V.subtypeL
  have hD : Continuous fun s ↦ (D s).det := by
    refine ContinuousLinearMap.continuous_det.comp ?_
    fun_prop
  have hf₀ (s : I) (x : H) : f (s, 0) (Ring.inverse (f (s, 0)) x) = x :=
    congr($(Ring.mul_inverse_cancel _ (h₀ s)) x)
  have hf₁ (s : I) (x : H) : Ring.inverse (f (s, 1)) (f (s, 1) x) = x :=
    congr($(Ring.inverse_mul_cancel _ (h₁ s)) x)
  have hDv (s : I) (v : V) : (D s v : H) = f (s, 1) (G s (Ring.inverse (f (s, 0)) v)) :=
    Submodule.starProjection_eq_self_iff.2
      ((hGx s (Ring.inverse (f (s, 0)) v)).1 (by rw [hf₀]; exact v.2)).1
  have h0 (s : I) : (D s).det ≠ 0 := fun hs ↦ by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 hs)
    refine hv0 (Subtype.ext ?_)
    have h1 : f (s, 1) (G s (Ring.inverse (f (s, 0)) v)) = 0 :=
      (hDv s v).symm.trans (congrArg Subtype.val hv)
    have h2 : G s (Ring.inverse (f (s, 0)) v) = 0 := by
      rw [← hf₁ s (G s _), h1, map_zero]
    rw [← hf₀ s v, ((hGx s (Ring.inverse (f (s, 0)) v)).1 (by rw [hf₀]; exact v.2)).2 h2, map_zero]
    rfl
  have hD1 : (D 1).det = 1 := by
    rw [show D 1 = 1 from ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_]
    · exact LinearMap.det_id
    · rw [hDv, hc, hc, Ring.inverse_one]
      exact (hGx 1 v).2 fun t ↦ by rw [hc]; exact v.2
  have hD0 : (D 0).det = -1 := by
    have : (D 0).toLinearMap =
        LinearMap.transvection ((-2 : ℝ) • (innerₛₗ ℝ e).domRestrict V) ⟨e, he'⟩ := by
      refine LinearMap.ext fun v ↦ Subtype.ext ?_
      change (D 0 v : H) = v + (-2 * ⟪e, (v : H)⟫_ℝ) • e
      have hw := hf₀ 0 v
      set w := Ring.inverse (f (0, 0)) v
      rw [hr] at hw
      have hew : ⟪e, (v : H)⟫_ℝ = -⟪e, w⟫_ℝ := by
        rw [← hw, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
        simp
        ring
      have hwV : w ∈ V := by
        rw [← eq_sub_iff_add_eq] at hw
        exact hw ▸ V.sub_mem v.2 (V.smul_mem _ he')
      rw [hDv, (hGx 0 w).2 fun t ↦ by rw [hr]; exact V.add_mem hwV (V.smul_mem _ he'), hr, hew,
        ← hw]
      simp
    rw [ContinuousLinearMap.det, this, LinearMap.transvection.det]
    change 1 + -2 * ⟪e, e⟫_ℝ = -1
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hD (c := 0) ⟨0, by rw [hD0]; norm_num⟩
    ⟨1, by rw [hD1]; norm_num⟩
  exact h0 s hs

/-- Families with one class are homotopic through families. -/
theorem homotopicWith_of_quot_eq {q : ℕ} {X : Type u} [TopologicalSpace X]
    {F₀ F₁ : FredholmFamily q X}
    (h : Quot.mk FredholmFamily.Homotopic F₀ = Quot.mk FredholmFamily.Homotopic F₁) :
    F₀.toMap.HomotopicWith F₁.toMap fun g ↦
      ∀ z, IsFredholm (g z) ∧ (‖(z.2 : EuclideanSpace ℝ (Fin q))‖ = 1 → IsUnit (g z)) := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel F₀ F₁ h =>
    obtain ⟨F, rfl, rfl⟩ := h
    exact ⟨{
      toContinuousMap := F.toMap.comp ⟨fun z ↦ ((z.2.1, z.1), z.2.2), by fun_prop⟩
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl
      prop' := fun t z ↦ ⟨F.isFredholm ((z.1, t), z.2), F.isUnit_of_norm_eq_one ((z.1, t), z.2)⟩ }⟩
  | refl F => exact .refl _ fun z ↦ ⟨F.isFredholm z, F.isUnit_of_norm_eq_one z⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit [CompleteSpace H] in
/-- Invertible operators are Fredholm. -/
theorem isFredholm_of_isUnit {u : H →L[ℝ] H} (h : IsUnit u) : IsFredholm u := by
  obtain ⟨u, rfl⟩ := h
  exact FloerAnalysis.isFredholm_equiv (ContinuousLinearEquiv.unitsEquiv ℝ _ u)

omit [CompleteSpace H] in
/-- The operators that multiply a unit vector by `t` and fix its complement are Fredholm, and for
`|t| = 1` they are invertible. -/
theorem exists_stretch {e : H} (he : ‖e‖ = 1) : ∃ r : C(ℝ, H →L[ℝ] H),
    (∀ t x, r t x = x + ((t - 1) * ⟪e, x⟫_ℝ) • e) ∧ (∀ t, IsFredholm (r t)) ∧
      ∀ t, |t| = 1 → IsUnit (r t) := by
  let r : C(ℝ, H →L[ℝ] H) := ⟨fun t ↦ 1 + (t - 1) • (innerSL ℝ e).smulRight e, by fun_prop⟩
  have hr (t : ℝ) (x) : r t x = x + ((t - 1) * ⟪e, x⟫_ℝ) • e := by simp [r, mul_smul]
  refine ⟨r, hr, fun t ↦ isFredholm_of_equiv (isFredholm_of_isUnit isUnit_one)
    (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2
      ((Submodule.fg_span_singleton e).of_le ?_)), fun t ht ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨(t - 1) * ⟪e, x⟫_ℝ, by simp [hr]⟩
  · have : r t * r t = 1 := ContinuousLinearMap.ext fun x ↦ by
      have ht' : t * t = 1 := by rw [← abs_mul_abs_self, ht, one_mul]
      change r t (r t x) = x
      rw [hr, hr, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, add_assoc,
        ← add_smul, add_eq_left, smul_eq_zero]
      left
      linear_combination ⟪e, x⟫_ℝ * ht'
    exact ⟨⟨_, _, this, this⟩, rfl⟩

/-- **`KO⁻¹` of a point has two different classes**, of the constant path and of the path of a
reflection. -/
theorem exists_ne_koClasses_neg_one : ∃ a b : KOClasses (-1) PUnit.{u + 1}, a ≠ b := by
  have he : ‖(lp.single 2 0 1 : RealHilbert)‖ = 1 := by simp
  obtain ⟨r, hr, hrf, hru⟩ := exists_stretch he
  have hn (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  let F₀ : FredholmFamily 1 PUnit.{u + 1} :=
    { toMap := ⟨fun z ↦ r ((z.2 : EuclideanSpace ℝ (Fin 1)) 0), by fun_prop⟩
      isFredholm := fun _ ↦ hrf _
      isUnit_of_norm_eq_one := fun _ h ↦ hru _ ((hn _).symm.trans h) }
  let F₁ : FredholmFamily 1 PUnit.{u + 1} :=
    ⟨.const _ 1, fun _ ↦ isFredholm_of_isUnit isUnit_one, fun _ _ ↦ isUnit_one⟩
  refine ⟨Quot.mk _ F₀, Quot.mk _ F₁, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := homotopicWith_of_quot_eq h
  let p (t : I) : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨WithLp.toLp 2 fun _ ↦ 2 * t - 1, by
      rw [mem_closedBall_zero_iff, hn]
      exact abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  refine not_reflection_homotopic (f := fun z ↦ g (z.1, (PUnit.unit, p z.2))) ?_
    (fun z ↦ (hg _ _).1) (fun s ↦ (hg _ _).2 ?_) (fun s ↦ (hg _ _).2 ?_)
    he (fun t x ↦ ?_) fun t ↦ g.apply_one _
  · have : Continuous p := by unfold p; fun_prop
    fun_prop
  · exact (hn _).trans (by simp [p])
  · exact (hn _).trans (by norm_num [p])
  · refine congr($(g.apply_zero _) x).trans ((hr _ x).trans ?_)
    congr 3
    change 2 * (t : ℝ) - 1 - 1 = _
    ring

end FurtherNotions
