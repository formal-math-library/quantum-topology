/-
Framed curves that leave the cube vertically.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Transverse
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Tangent
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Strands
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Framed curves that leave the cube vertically

Near the bottom and the top of the cube, curves that leave it transversally are graphs over the
height.  So their ends can be moved to a row of points, and made vertical, along straight lines.

## Main definitions

* `FurtherTheorems.FramedCurves.IsVertical f`: the ends of the curves `f` are such vertical lines.

## Main results

* `FurtherTheorems.FramedCurves.IsCubeTangle.exists_isVertical`
-/

open Set Function Filter Topology FloerAnalysis.OneManifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace FurtherTheorems.FramedCurves

/-- A smooth monotone function with values between zero and one is constant near finitely many
points and separates them. -/
private theorem exists_steps (A : Finset ℝ) : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ Monotone q ∧
    (∀ t, q t ∈ Ioo (0 : ℝ) 1) ∧ (∀ a ∈ A, ∀ᶠ t in 𝓝 a, q t = q a) ∧ StrictMonoOn q A := by
  obtain ⟨η, h, hη⟩ : ∃ η : ℝ, (∀ a ∈ A, ∀ b ∈ A, a < b → a < b - 3 * η) ∧ 0 < η := by
    have : ∀ᶠ η : ℝ in 𝓝 0, ∀ a ∈ A, ∀ b ∈ A, a < b → a < b - 3 * η :=
      (eventually_all_finset A).2 fun a _ => (eventually_all_finset A).2 fun b _ => by
        by_cases hab : a < b
        · simp only [hab, forall_const]
          exact (by fun_prop : Continuous fun η : ℝ => b - 3 * η).continuousAt.eventually_const_lt
            (by simpa using hab)
        · simp [hab]
    exact ((this.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  let S : ℝ → ℝ → ℝ := fun a t => Real.smoothTransition ((t - a + 2 * η) / η)
  have hS0 : ∀ {a t}, t ≤ a - 2 * η → S a t = 0 := fun ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  have hS1 : ∀ {a t}, a - η ≤ t → S a t = 1 := fun ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))
  have hSm : ∀ a, Monotone (S a) := fun a s t hst => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hη.le)
  have hn : (0 : ℝ) < A.card + 2 := by positivity
  refine ⟨fun t => (1 + ∑ a ∈ A, S a t) / (A.card + 2), ?_, fun s t hst => ?_, fun t => ?_,
    fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · unfold S
    fun_prop
  · beta_reduce
    gcongr with a
    exact hSm a hst
  · have h1 : 0 ≤ ∑ a ∈ A, S a t := Finset.sum_nonneg fun _ _ => Real.smoothTransition.nonneg _
    have h2 : ∑ a ∈ A, S a t ≤ A.card := by
      simpa using Finset.sum_le_sum fun a (_ : a ∈ A) => Real.smoothTransition.le_one _
    exact ⟨div_pos (by linarith) hn, (div_lt_one hn).2 (by linarith)⟩
  · filter_upwards [Ioo_mem_nhds (by linarith : a - η < a) (by linarith : a < a + η)] with t ht
    congr 2
    refine Finset.sum_congr rfl fun b hb => ?_
    rcases le_or_gt b a with hba | hab
    · rw [hS1 (by linarith [ht.1]), hS1 (by linarith)]
    · have := h a ha b hb hab
      rw [hS0 (by linarith [ht.2]), hS0 (by linarith)]
  · refine div_lt_div_of_pos_right (add_lt_add_right (Finset.sum_lt_sum (fun c _ => hSm c hab.le)
      ⟨b, hb, ?_⟩) 1) hn
    have := h a ha b hb hab
    rw [hS0 (by linarith), hS1 (by linarith)]
    exact one_pos

/-- A linear function separates finitely many points and is positive at a given vector. -/
private theorem exists_functional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : s.Finite) {y : E} (hy : y ≠ 0) :
    ∃ ℓ : E →L[ℝ] ℝ, 0 < ℓ y ∧ InjOn ℓ s := by
  have := hs.to_subtype
  obtain ⟨ℓ, hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : Option {z : s × s // z.1 ≠ z.2} => i.elim y fun z => z.1.1.1 - z.1.2.1)
    (Option.forall.2 ⟨hy, fun z => sub_ne_zero.2 fun h => z.2 (Subtype.ext h)⟩)
  obtain ⟨h1, h2⟩ := Option.forall.1 hℓ
  have hi : InjOn ℓ s := fun a ha b hb hab => by
    by_contra hne
    exact h2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h => hne (congrArg Subtype.val h)⟩ (by simp [hab])
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨-LinearMap.toContinuousLinearMap ℓ, by simpa using h, fun a ha b hb hab =>
      hi ha hb (neg_injective hab)⟩
  · exact ⟨LinearMap.toContinuousLinearMap ℓ, h, hi⟩

variable {k : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  {f : W → EuclideanSpace ℝ (Fin (k + 2))}
  {e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The curves meet the walls of the cube only at their ends, and near these they are vertical lines
over points in a row, in the middle of the depths. -/
structure IsVertical (f : W → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  mem_Ioo (w : W) (i : Fin (k + 1)) : f w i.castSucc ∈ Ioo (0 : ℝ) 1
  height_mem (w : W) (hw : (𝓡∂ 1).IsInteriorPoint w) : f w height ∈ Ioo (0 : ℝ) 1
  exists_pos : ∃ δ > 0, ∀ c ∈ ({0, 1} : Set ℝ), ∀ x : EuclideanSpace ℝ (Fin (k + 2)),
    x height ∈ Icc (0 : ℝ) 1 → |x height - c| < δ →
      (x ∈ range f ↔ ∃ r, place r c ∈ range f ∧ x = place r (x height))

variable [CompactSpace W] [IsManifold (𝓡∂ 1) ∞ W]

/-- Near its ends a curve that leaves the cube transversally is parametrised by the height. -/
private theorem exists_ends (h : IsCubeTangle f e) (hn : IsTransverse f) {O : W → Set W}
    (hO : ∀ p, (𝓡∂ 1).IsBoundaryPoint p → O p ∈ 𝓝 p) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ U : W → Set W, (∀ p, (𝓡∂ 1).IsBoundaryPoint p → U p ⊆ O p ∧
        InjOn (fun w => f w height) (U p) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |t - f p height| ≤ δ → ∃ w ∈ U p, f w height = t) ∧
      ∀ w, f w height ∉ Icc δ (1 - δ) → ∃ p, (𝓡∂ 1).IsBoundaryPoint p ∧ w ∈ U p := by
  have key : ∀ p, (𝓡∂ 1).IsBoundaryPoint p → ∃ U ∈ 𝓝 p, U ⊆ O p ∧
      InjOn (fun w => f w height) U ∧ ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - f p height| ≤ δ →
        ∃ w ∈ U, f w height = t := by
    intro p hp
    set c := f p height with hc
    have hc' : c = 0 ∨ c = 1 := h.height_eq p hp
    let θ : EuclideanSpace ℝ (Fin (k + 2)) → ℝ := fun x => (1 - 2 * c) * (x height - c)
    have hθ : ContDiff ℝ ∞ θ := by
      unfold θ
      fun_prop
    have hθ' : ∀ u, fderiv ℝ θ (f p) u =
        (1 - 2 * c) * ⟪EuclideanSpace.single height (1 : ℝ), u⟫ := fun u => by
      have : HasFDerivAt θ ((1 - 2 * c) • EuclideanSpace.proj (𝕜 := ℝ) height) (f p) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) height).hasFDerivAt.sub_const c).const_mul _
      rw [this.fderiv]
      simp [EuclideanSpace.inner_single_left]
    obtain ⟨U, hU, hUO, hi, δ, hδ, hs⟩ := exists_injOn (hθ.contMDiff.comp h.contMDiff) hp
      (hn.transverse p hp) ((mfderiv_comp_apply (hθ.differentiable (by simp))
        ((h.contMDiff p).mdifferentiableAt (by simp)) (EuclideanSpace.single 0 1)).trans (hθ' _))
      (hO p hp)
    refine ⟨U, hU, hUO, fun w hw w' hw' he => hi hw hw' ?_, δ, hδ, fun t ht htc => ?_⟩
    · change (1 - 2 * c) * (f w height - c) = (1 - 2 * c) * (f w' height - c)
      rw [show f w height = f w' height from he]
    · obtain ⟨w, hw, he⟩ := hs (show (1 - 2 * c) * (t - c) ∈ Icc ((1 - 2 * c) * (f p height - c))
          ((1 - 2 * c) * (f p height - c) + δ) by
        rw [← hc, sub_self, mul_zero, zero_add]
        rcases hc' with h0 | h0 <;> rw [h0] at htc ⊢ <;> rw [abs_le] at htc <;>
          constructor <;> linarith [ht.1, ht.2, htc.1, htc.2])
      refine ⟨w, hw, ?_⟩
      replace he : (1 - 2 * c) * (f w height - c) = (1 - 2 * c) * (t - c) := he
      rcases hc' with h0 | h0 <;> rw [h0] at he <;> linarith
  choose! U hU hUO hUi ε hε hUs using key
  have hK : IsCompact (⋃ p ∈ (𝓡∂ 1).boundary W, interior (U p))ᶜ :=
    (isOpen_biUnion fun _ _ => isOpen_interior).isClosed_compl.isCompact
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ w ∈ (⋃ p ∈ (𝓡∂ 1).boundary W, interior (U p))ᶜ,
      f w height ∈ Ioo δ (1 - δ) := hK.eventually_forall_of_forall_eventually fun w hw => by
    have hw' := hn.height_mem w (((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hb =>
      hw (mem_biUnion hb (mem_interior_iff_mem_nhds.2 (hU w hb))))
    have hc : Continuous fun z : ℝ × W => f z.2 height := by
      have := h.contMDiff.continuous
      fun_prop
    exact (continuous_fst.continuousAt.eventually_lt hc.continuousAt hw'.1).and
      (hc.continuousAt.eventually_lt (continuous_const.sub continuous_fst).continuousAt
        (by simpa using hw'.2))
  have h2 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ p ∈ (𝓡∂ 1).boundary W, δ < ε p :=
    (finite_boundary W).eventually_all.2 fun p hp => eventually_lt_nhds (hε p hp)
  obtain ⟨δ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((h1.and h2).and (eventually_lt_nhds
    (one_half_pos (α := ℝ)))).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨δ, ⟨h4, h3⟩, U, fun p hp => ⟨hUO p hp, hUi p hp, fun t ht htp =>
    hUs p hp t ht (htp.trans (h2 p hp).le)⟩, fun w hw => ?_⟩
  by_contra! h'
  refine hw (Ioo_subset_Icc_self (h1 w fun hw' => ?_))
  obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 hw'
  exact h' p hp (interior_subset hwp)

private theorem exists_isVertical_of_isTransverse (h : IsCubeTangle f e) (hn : IsTransverse f) :
    ∃ f' e', AreCubeIsotopic f e f' e' ∧ IsVertical f' := by
  classical
  obtain ⟨ℓ, hℓ, hℓi⟩ := exists_functional ((finite_boundary W).image f)
    (y := along k) (by simp [along])
  obtain ⟨q, hq, hqm, hqI, hqc, hqs⟩ := exists_steps
    ((finite_boundary W).toFinset.image fun p => ℓ (f p))
  have hA : ∀ p, (𝓡∂ 1).IsBoundaryPoint p →
      ℓ (f p) ∈ (finite_boundary W).toFinset.image fun p => ℓ (f p) := fun p hp =>
    Finset.mem_image_of_mem _ ((finite_boundary W).mem_toFinset.2 hp)
  obtain ⟨δ, hδ, U, hU, hUc⟩ := exists_ends h hn (O := fun p => {w | q (ℓ (f w)) = q (ℓ (f p)) ∧
    |f w height - f p height| < 1 / 2 ∧
      FieldTheoryResults.FramedCurves.cross (e w) height ≠ 0}) fun p hp => by
      have hc := h.contMDiff.continuous
      refine inter_mem ?_ (inter_mem ?_ ?_)
      · exact ((ℓ.continuous.comp hc).continuousAt (x := p)).eventually (hqc _ (hA p hp))
      · have hX : Continuous fun w => |f w height - f p height| := by fun_prop
        exact hX.continuousAt.eventually_lt continuousAt_const (by simp)
      · have hX : Continuous fun w => FieldTheoryResults.FramedCurves.cross (e w) :=
          FieldTheoryResults.FramedCurves.continuous_cross.comp h.continuous
        refine ((EuclideanSpace.proj (𝕜 := ℝ) height).continuous.comp
          hX).continuousAt.eventually_ne fun h0 => ?_
        obtain ⟨c, hc⟩ := h.exists_smul_cross p (EuclideanSpace.single 0 1)
        have h1 : ⟪EuclideanSpace.single height (1 : ℝ),
            c • FieldTheoryResults.FramedCurves.cross (e p)⟫ = 0 := by
          rw [EuclideanSpace.inner_single_left, PiLp.smul_apply]
          exact (congrArg (fun r : ℝ => 1 * (c * r)) h0).trans (by simp)
        have h2 := hn.transverse p hp
        rw [hc] at h2
        exact h2.ne' ((congrArg _ h1).trans (mul_zero _))
  set κ := δ * (1 - δ) with hκ
  have hκ0 : 0 < κ := mul_pos hδ.1 (by linarith [hδ.2])
  let β : ℝ → ℝ := fun t => Real.smoothTransition (2 - 3 * (t * (1 - t)) / κ)
  let T : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) := fun x =>
    place (q (ℓ x)) (x height)
  let Θ : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) := fun x =>
    β (x height) • (T x - x)
  have hΘ : ContDiff ℝ ∞ Θ := by
    unfold Θ T β
    simp_rw [place_eq (q _)]
    fun_prop
  have hβI : ∀ t, β t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβ1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ ({0, 1} : Set ℝ), |t - c| < κ / 3 → β t = 1 := by
    intro t ht c hc htc
    refine Real.smoothTransition.one_of_one_le ?_
    have : 3 * (t * (1 - t)) / κ ≤ 1 := by
      rw [div_le_one hκ0]
      rw [abs_lt] at htc
      rcases hc with rfl | rfl <;> nlinarith [ht.1, ht.2, htc.1, htc.2]
    linarith
  have hβ0 : ∀ t ∈ Icc δ (1 - δ), ∀ᶠ s in 𝓝 t, β s = 0 := by
    intro t ht
    have h1 : 2 * κ / 3 < t * (1 - t) := by nlinarith [ht.1, ht.2, hδ.1, hδ.2]
    filter_upwards [(by fun_prop : Continuous fun s : ℝ =>
      s * (1 - s)).continuousAt.eventually_const_lt h1] with s hs
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ hκ0]
    linarith
  have hTh : ∀ x, T x height = x height := fun x => place_height _ _
  have hTi : ∀ x (i : Fin (k + 1)), T x i.castSucc ∈ Ioo (0 : ℝ) 1 := fun x i => by
    induction i using Fin.lastCases with
    | last => exact (place_row (k := k) _ _).symm ▸ hqI _
    | cast j => exact (place_depth (k := k) _ _ j).symm ▸ ⟨by norm_num, by norm_num⟩
  have hΘh : ∀ x, Θ x height = 0 := fun x => by simp [Θ, hTh]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p p', (𝓡∂ 1).IsBoundaryPoint p → (𝓡∂ 1).IsBoundaryPoint p' →
      ℓ (f p) < ℓ (f p') → ∀ w ∈ U p, ∀ w' ∈ U p', f w height = f w' height →
        f w + s • Θ (f w) ≠ f w' + s • Θ (f w') := by
    intro s hs p p' hp hp' hlt w hw w' hw' ht heq
    have h1 := hqs (hA p hp) (hA p' hp') hlt
    rw [← ((hU p hp).1 hw).1, ← ((hU p' hp').1 hw').1] at h1
    have h2 := hqm.reflect_lt h1
    have h3 := congrArg ℓ heq
    simp only [Θ, T, place_eq (q _), map_add, map_smul, map_sub, smul_eq_mul, ht] at h3
    have h4 : s * β (f w' height) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 (hβI _).1, mul_le_one₀ hs.2 (hβI _).1 (hβI _).2⟩
    rcases h4.1.eq_or_lt with h0 | h0
    · simp only [← mul_assoc, ← h0, zero_mul, add_zero] at h3
      exact h2.ne h3
    · nlinarith [mul_pos h0 (mul_pos (sub_pos.2 h1) hℓ), mul_nonneg (sub_nonneg.2 h4.2)
        (sub_pos.2 h2).le]
  have hT : ∀ w i, T (f w) i ∈ Icc (0 : ℝ) 1 := fun w i => by
    induction i using Fin.lastCases with
    | last => exact (hTh (f w)).symm ▸ h.mem_Icc w height
    | cast i => exact Ioo_subset_Icc_self (hTi _ i)
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun w => f w + s • Θ (f w) := fun s hs w w' heq => by
    have ht : f w height = f w' height := by
      simpa [hΘh] using congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) heq
    by_cases hw : f w height ∈ Icc δ (1 - δ)
    · have h0 := (hβ0 _ hw).self_of_nhds
      simpa [Θ, ← ht, h0, h.injective.eq_iff] using heq
    · obtain ⟨p, hp, hwp⟩ := hUc w hw
      obtain ⟨p', hp', hwp'⟩ := hUc w' (ht ▸ hw)
      rcases lt_trichotomy (ℓ (f p)) (ℓ (f p')) with hlt | hpp | hlt
      · exact (hne s hs p p' hp hp' hlt w hwp w' hwp' ht heq).elim
      · obtain rfl := h.injective (hℓi (mem_image_of_mem f hp) (mem_image_of_mem f hp') hpp)
        exact (hU p hp).2.1 hwp hwp' ht
      · exact (hne s hs p' p hp' hp hlt w' hwp' w hwp ht.symm heq.symm).elim
  have hΘ' : ∀ x u, (fderiv ℝ Θ x u) height = 0 := fun x u => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) height).hasFDerivAt.comp x
      (hΘ.differentiable (by simp) x).hasFDerivAt
    exact congrArg (· u) (h1.unique
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (.of_forall hΘh)))
  obtain ⟨e', he'⟩ := h.exists_line hΘ
    (fun w i => by simpa [Θ] using
      (convex_Icc (0 : ℝ) 1).add_smul_sub_mem (h.mem_Icc w i) (hT w i) (hβI (f w height)))
    (fun w _ => hΘh (f w)) hi fun w => by
      by_cases hw : f w height ∈ Icc δ (1 - δ)
      · have h1 : Θ =ᶠ[𝓝 (f w)] fun _ => 0 := by
          filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ)
            height).continuous.continuousAt.eventually (hβ0 _ hw)] with x hx
          simpa [Θ] using Or.inl hx
        have h2 := real_inner_self_pos.2
          (FieldTheoryResults.FramedCurves.cross_ne_zero (h.linearIndependent w))
        exact ⟨_, h2, by simpa [h1.fderiv_eq] using h2⟩
      · obtain ⟨p, hp, hwp⟩ := hUc w hw
        have h2 := mul_self_pos.2 ((hU p hp).1 hwp).2.2
        refine ⟨FieldTheoryResults.FramedCurves.cross (e w) height • EuclideanSpace.single height 1, ?_, ?_⟩
        · simpa [real_inner_smul_left, EuclideanSpace.inner_single_left] using h2
        · simpa [real_inner_smul_left, EuclideanSpace.inner_single_left, hΘ'] using h2
  have hfh : ∀ w, (f w + Θ (f w)) height = f w height := fun w => by simp [hΘh]
  have hfp : ∀ w, ∀ c ∈ ({0, 1} : Set ℝ), |f w height - c| < κ / 3 →
      f w + Θ (f w) = place (q (ℓ (f w))) (f w height) := fun w c hc hw => by
    simp [Θ, T, hβ1 _ (h.mem_Icc w height) c hc hw]
  have hκδ : κ < δ := by nlinarith [hδ.1]
  refine ⟨_, e', he', fun w i => ?_, fun w hw => ?_, κ / 3, by positivity, fun c hc x hx hxc =>
    ⟨?_, ?_⟩⟩
  · simpa [Θ] using (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (hn.mem_Ioo w i) (hTi (f w) i)
      (hβI (f w height))
  · exact (hfh w).symm ▸ hn.height_mem w hw
  · rintro ⟨w, rfl⟩
    rw [hfh] at hxc ⊢
    have hxc' := abs_lt.1 hxc
    obtain ⟨p, hp, hwp⟩ := hUc w fun hw => by
      rcases hc with rfl | rfl <;> linarith [hw.1, hw.2, hδ.1]
    have hpc : f p height = c := by
      have h1 := abs_lt.1 ((hU p hp).1 hwp).2.1
      rcases h.height_eq p hp with h0 | h0 <;> rcases hc with rfl | rfl <;> rw [h0] at h1 ⊢ <;>
        linarith [hδ.2]
    refine ⟨q (ℓ (f w)), ⟨p, ?_⟩, hfp w c hc hxc⟩
    change f p + Θ (f p) = _
    rw [hfp p c hc (by simpa [hpc]), hpc, ((hU p hp).1 hwp).1]
  · rintro ⟨r, ⟨p, hp⟩, hxr⟩
    replace hp : f p + Θ (f p) = place r c := hp
    have hpc : f p height = c := by
      rw [← hfh, hp, place_height]
    have hp' : (𝓡∂ 1).IsBoundaryPoint p := by
      by_contra hp'
      have := hn.height_mem p (((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint p).2 hp')
      rw [hpc] at this
      rcases hc with rfl | rfl <;> simp at this
    obtain ⟨w, hw, hwx⟩ := (hU p hp').2.2 _ hx (hpc ▸ hxc.le.trans (by linarith))
    refine ⟨w, ?_⟩
    rw [hfp p c hc (by simpa [hpc])] at hp
    have hr := congrArg (fun y : EuclideanSpace ℝ (Fin (k + 2)) => y row) hp
    simp only [place_row] at hr
    change f w + Θ (f w) = _
    rw [hfp w c hc (hwx ▸ hxc), ((hU p hp').1 hw).1, hwx, hr]
    exact hxr.symm

theorem IsCubeTangle.exists_isVertical (h : IsCubeTangle f e) :
    ∃ f' e', AreCubeIsotopic f e f' e' ∧ IsVertical f' := by
  obtain ⟨f', e', h', hn⟩ := h.exists_isTransverse
  obtain ⟨f'', e'', h'', hv⟩ := exists_isVertical_of_isTransverse h'.isCubeTangle hn
  exact ⟨f'', e'', h'.trans h'', hv⟩

end FurtherTheorems.FramedCurves
