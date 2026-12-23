/-
Operators with complex linear limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexGlued
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits

/-!
# Operators with complex linear limits

Let an operator over a manifold have limits at the ends.  It is complex linear up to limits
of operators of finite rank as soon as its limits are complex linear and the operator which it looks
like off the ends is so.

## Main results

* `FurtherProofs.InstantonKnot.isAlmostComplex_of_mem_endClass`: complex linear limits.
* `FurtherProofs.InstantonKnot.comp_sub_mem_of_mem_endClass`: two operators are compared over a
  compact set.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι κ : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

section Splitting

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : Pieces E F E' F'} {S : E' →L[ℝ] F'} {K : E' →L[ℝ] E'} {K' : F' →L[ℝ] F'}
  {c ε : ℝ}

/-- What an operator lacks to be complex linear splits if the operator does. -/
private theorem Pieces.IsSplit.commutator (h : P.IsSplit T S ε) (hP : P.IsComplex J J' K K')
    (hε : 0 ≤ ε) (h1 : ‖J‖ + ‖K'‖ ≤ c) (h2 : ‖K‖ + ‖J'‖ ≤ c) :
    P.IsSplit (T ∘L J - J' ∘L T) (S ∘L K - K' ∘L S) (ε * c) := by
  have key {a b x y z : ℝ} (hx : 0 ≤ x) (hy : y ≤ ε * (a * x)) (hz : z ≤ b * (ε * x))
      (hc : a + b ≤ c) : y + z ≤ ε * c * x := by
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg hε hx)
    linarith
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have h3 : (S ∘L K - K' ∘L S) (P.cut u) - P.cutF ((T ∘L J - J' ∘L T) u) =
        (S (P.cut (J u)) - P.cutF (T (J u))) - K' (S (P.cut u) - P.cutF (T u)) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hP.cut_comm, hP.cutF_comm]
      abel
    rw [h3]
    exact (norm_sub_le _ _).trans (key (norm_nonneg u)
      ((h.comm_cut _).trans (mul_le_mul_of_nonneg_left (J.le_opNorm u) hε))
      ((K'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.comm_cut u) (norm_nonneg K'))) h1)
  · have h3 : (T ∘L J - J' ∘L T) (P.glue v) - P.glueF ((S ∘L K - K' ∘L S) v) =
        (T (P.glue (K v)) - P.glueF (S (K v))) - J' (T (P.glue v) - P.glueF (S v)) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hP.glue_comm, hP.glueF_comm]
      abel
    rw [h3]
    exact (norm_sub_le _ _).trans (key (norm_nonneg v)
      ((h.comm_glue _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm v) hε))
      ((J'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.comm_glue v) (norm_nonneg J'))) h2)

end Splitting

variable [Fintype κ] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {D : E →L[ℝ] F} {K K₀ : ∀ k, E₀ k →L[ℝ] F₀ k}
  {J₀ : ∀ k, E₀ k →L[ℝ] E₀ k} {J₀' : ∀ k, F₀ k →L[ℝ] F₀ k} {θ : F →L[ℝ] F}

/-- Operators which are small far out on the ends are limits of what they are off the ends. -/
private theorem mem_approximable_of_tendsto_tail [l.NeBot]
    (h : ∀ k, Tendsto (fun a => T ∘L (P k a).tail) l (𝓝 0))
    (h' : ∀ᶠ a in l, T ∘L core P a ∈ approximable E F) : T ∈ approximable E F := by
  have h1 := (tendsto_const_nhds (x := T)).sub (tendsto_finsetSum .univ fun k _ => h k)
  rw [Finset.sum_const_zero, sub_zero] at h1
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h1 (h'.mono fun a ha => ?_)
  rwa [core, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_finsetSum] at ha

/-- **Operators with complex linear limits** are complex linear up to limits of operators of finite
rank. -/
theorem isAlmostComplex_of_mem_endClass [l.NeBot] (hP : ∀ k, IsExhausting l (P k))
    (hJ : ∀ k, ∀ᶠ a in l, (P k a).IsComplex J J' (J.prodMap (J₀ k)) (J'.prodMap (J₀' k)))
    (hD : ∀ᶠ a in l, (D ∘L J - J' ∘L D) ∘L core P a ∈ approximable E F)
    (hK : ∀ k, K k ∘L J₀ k = J₀' k ∘L K k) (hT : T ∈ endClass l P D K) :
    IsAlmostComplex J J' T := by
  refine mem_approximable_of_tendsto_tail (fun k => (hP k).tendsto_comp_tail fun ε hε => ?_) ?_
  · obtain ⟨c, hc⟩ : ∃ c, c = 1 + (‖J‖ + ‖J'.prodMap (J₀' k)‖ + (‖J.prodMap (J₀ k)‖ + ‖J'‖)) :=
      ⟨_, rfl⟩
    have hc0 : 0 < c := hc ▸ by positivity
    filter_upwards [hJ k, hT.2 k (ε / c) (by positivity)] with a h1 h2
    have h3 := h2.commutator h1 (by positivity) (c := c)
      (by rw [hc]; linarith [norm_nonneg (J.prodMap (J₀ k)), norm_nonneg J'])
      (by rw [hc]; linarith [norm_nonneg (J'.prodMap (J₀' k)), norm_nonneg J])
    have h4 : T.prodMap (K k) ∘L J.prodMap (J₀ k) - J'.prodMap (J₀' k) ∘L T.prodMap (K k) =
        (T ∘L J - J' ∘L T).prodMap 0 :=
      ContinuousLinearMap.ext fun x => Prod.ext rfl
        (sub_eq_zero.2 (DFunLike.congr_fun (hK k) x.2))
    rwa [h4, div_mul_cancel₀ _ hc0.ne'] at h3
  · filter_upwards [hT.1, hD, eventually_all.2 hJ] with a h3 h4 h5
    have h6 : J ∘L core P a = core P a ∘L J := ContinuousLinearMap.ext fun u => by
      have h7 (k : κ) : J ((P k a).tail u) = (P k a).tail (J u) := by
        rw [Pieces.tail_apply, Pieces.tail_apply, (h5 k).cut_comm, ← (h5 k).glue_comm]
        exact congrArg _ (Prod.ext (map_zero J) rfl)
      simp [core, h7]
    have h7 : (T ∘L J - J' ∘L T) ∘L core P a = ((T - D) ∘L core P a) ∘L J -
        J' ∘L (T - D) ∘L core P a + (D ∘L J - J' ∘L D) ∘L core P a := by
      rw [ContinuousLinearMap.comp_assoc, ← h6]
      ext u
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [h7]
    exact add_mem (sub_mem (mem_approximable_comp h3 J) (comp_mem_approximable J' h3)) h4

/-- Operators with limits at the ends look like `D` after a cut-off `θ` which lives off the ends. -/
theorem comp_sub_mem_of_mem_endClass [l.NeBot] (hP : ∀ k, IsExhausting l (P k))
    (hT : T ∈ endClass l P D K) (hD : ∀ k, IsSplitting l (P k) (fun _ => D) (D.prodMap (K₀ k)))
    (hθ : ∀ k, ∀ᶠ a in l, ∀ w, θ ((P k a).glueF (0, w)) = 0) :
    θ ∘L (T - D) ∈ approximable E F := by
  refine mem_approximable_of_tendsto_tail (fun k => ?_)
    (hT.1.mono fun a ha => comp_mem_approximable θ ha)
  obtain ⟨c, hc1, -, hc⟩ := (hP k).exists_one_le 1
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  refine squeeze_zero_norm' (a := fun a => ‖(θ ∘L (T - D)) ∘L (P k a).tail‖)
    (.of_forall fun _ => le_rfl) (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hd : 0 < 2 * c * (‖θ‖ + 1) := by positivity
  filter_upwards [hc, (hT.2 k).sub (hD k) _ (div_pos hε hd), hθ k] with a ha h h0
  rw [Real.dist_0_eq_abs, abs_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u => ?_).trans_lt
    (half_lt_self hε)
  have h1 := h.comm_glue (0, ((P k a).cut u).2)
  have h2 : (T.prodMap (K k) - D.prodMap (K₀ k)) (0, ((P k a).cut u).2) =
      (0, (K k - K₀ k) ((P k a).cut u).2) := Prod.ext (by simp) rfl
  have h3 : ‖((0 : E), ((P k a).cut u).2)‖ ≤ c * ‖u‖ :=
    norm_prod_le_iff.2 ⟨norm_zero.trans_le (by positivity), (norm_snd_le ((P k a).cut u)).trans
      (ha.norm_cut u)⟩
  have h4 : ((θ ∘L (T - D)) ∘L (P k a).tail) u = θ ((T - D) ((P k a).glue (0, ((P k a).cut u).2)) -
      (P k a).glueF (0, (K k - K₀ k) ((P k a).cut u).2)) := by
    rw [map_sub, h0, sub_zero]
    rfl
  rw [h2] at h1
  rw [h4]
  refine (θ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h1.trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))) (norm_nonneg θ)).trans ?_)
  have h5 : ‖θ‖ * (ε / (2 * c * (‖θ‖ + 1)) * (c * ‖u‖)) = ε / 2 * ‖u‖ * (‖θ‖ / (‖θ‖ + 1)) := by
    field_simp
  rw [h5]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one))

end FurtherProofs.InstantonKnot
