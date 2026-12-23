/-
Framed graphs with a smooth framing.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Normal
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.PositiveFrame
import Canon.Lemmas.Manifold.OutwardFlow
import Canon.Lemmas.Manifold.TangentSection

/-!
# Smooth framings

The framing of a framed graph can be changed a little until it is the restriction of a smooth vector
field that is tangent to the boundary.

## Main results

* `FurtherTheory.GraphHQFT.FramedGraph.exists_near`: a field near the framing is transversal to all
  strata.
* `FurtherTheory.GraphHQFT.FramedGraph.exists_isotopic_smooth`: the smooth field.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {n : ℕ}

/-- Three vectors are a positive frame if a path of frames, straight in the last vector, leads to
them from a positive frame. -/
theorem IsPositiveFrame.of_segment {x : W.W} {a b f g : TangentSpace (𝓡∂ (2 + 1)) x}
    (h : IsPositiveFrame ![a, b, f])
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![a, b, (1 - t) • f + t • g]) :
    IsPositiveFrame ![a, b, g] := by
  let D : TangentSpace (𝓡∂ (2 + 1)) x → ℝ := fun v =>
    (Matrix.of fun i j => chartCoords (![a, b, v] i) j).det
  have hD : ∀ t : ℝ, D ((1 - t) • f + t • g) = (1 - t) * D f + t * D g := fun t => by
    have h1 : ∀ j, chartCoords ((1 - t) • f + t • g) j =
      (1 - t) * chartCoords f j + t * chartCoords g j := fun j => rfl
    simp only [D, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h1]
    ring
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * D f + t * D g ≠ 0 := fun t ht => by
    rw [← hD]
    have h1 := (hl t ht).map' (WithLp.linearEquiv 2 ℝ (Fin (2 + 1) → ℝ)).toLinearMap
      (LinearEquiv.ker _)
    have h2 := (Matrix.linearIndependent_rows_iff_isUnit (K := ℝ) (A := Matrix.of fun i j =>
      chartCoords (![a, b, (1 - t) • f + t • g] i) j)).1 h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero
  by_contra hg
  have h1 : 0 < ((W.orientation.sign x : ℤ) : ℝ) * D f := h
  have h2 : ((W.orientation.sign x : ℤ) : ℝ) * D g ≤ 0 := not_lt.1 hg
  generalize ((W.orientation.sign x : ℤ) : ℝ) = s at h1 h2
  have h3 : s * (D f - D g) ≠ 0 := by linarith
  have h4 : D f - D g ≠ 0 := right_ne_zero_of_mul h3
  refine hne (s * D f / (s * (D f - D g))) ⟨div_nonneg h1.le (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩ ?_
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul h3)]
  field_simp
  ring

/-- The image of a tangent vector in the Euclidean space to which `e` maps `W`. -/
def pushVector (e : W.W → EuclideanSpace ℝ (Fin n)) (x : W.W) :
    TangentSpace (𝓡∂ (2 + 1)) x →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  mfderiv (𝓡∂ (2 + 1)) (𝓡 n) e x

variable {e : W.W → EuclideanSpace ℝ (Fin n)}

theorem continuous_pushVector (he : ContMDiff (𝓡∂ (2 + 1)) (𝓡 n) ∞ e) :
    Continuous fun v : TangentBundle (𝓡∂ (2 + 1)) W.W => pushVector e v.1 v.2 :=
  (contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin n)) (𝓡 n)
    (n := ∞)).continuous.comp (he.contMDiff_tangentMap (m := ∞) (by simp)).continuous

/-- The derivative of a smooth map on a set of a normed space is continuous. -/
theorem continuousOn_pushVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set F}
    {f : F → W.W} (he : ContMDiff (𝓡∂ (2 + 1)) (𝓡 n) ∞ e)
    (hf : ContMDiffOn 𝓘(ℝ, F) (𝓡∂ (2 + 1)) ∞ f s) (hs : UniqueDiffOn ℝ s) (v : F) :
    ContinuousOn (fun q => pushVector e (f q) (mfderivWithin 𝓘(ℝ, F) (𝓡∂ (2 + 1)) f s q v)) s := by
  have h1 : ContDiffOn ℝ ∞ (e ∘ f) s := (he.comp_contMDiffOn hf).contDiffOn
  refine ((h1.continuousOn_fderivWithin hs (by simp)).clm_apply
    (continuousOn_const (c := v))).congr fun q hq => ?_
  have h2 := mfderiv_comp_mfderivWithin q (he.mdifferentiable (by simp) (f q))
    (hf.mdifferentiableOn (by simp) q hq) (hs q hq).uniqueMDiffWithinAt
  exact (DFunLike.congr_fun (h2.symm.trans mfderivWithin_eq_fderivWithin) v)

/-- Families near linearly independent ones of a compact set are linearly independent. -/
theorem exists_forall_linearIndependent {X ι E : Type*} [TopologicalSpace X] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set X} (hK : IsCompact K)
    {a : X → ι → E} (ha : ContinuousOn a K) (h : ∀ x ∈ K, LinearIndependent ℝ (a x)) :
    ∃ ε > 0, ∀ x ∈ K, ∀ b, dist b (a x) < ε → LinearIndependent ℝ b := by
  obtain ⟨ε, hε, hε'⟩ := (hK.image_of_continuousOn ha).exists_thickening_subset_open
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := E) (ι := ι)) (image_subset_iff.2 h)
  exact ⟨ε, hε, fun x hx b hb => hε' (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem a hx, hb⟩)⟩

/-- A vector that is constant in a chart is continuous at its centre. -/
theorem continuousAt_tangentCoordChange (x₀ : W.W) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    ContinuousAt (fun x => (⟨x, tangentCoordChange (𝓡∂ (2 + 1)) x₀ x x v⟩ :
      TangentBundle (𝓡∂ (2 + 1)) W.W)) x₀ := by
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id, ?_⟩
  refine continuousAt_const (y := v) |>.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) x₀] with x hx
  rw [TangentBundle.trivializationAt_apply]
  have h1 := tangentCoordChange_comp (I := 𝓡∂ (2 + 1)) (w := x₀) (x := x) (y := x₀) (z := x)
    (v := v) ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩
  rw [tangentCoordChange_self hx] at h1
  exact h1.symm

theorem dist_segment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist ((1 - t) • a + t • b) a ≤ dist b a := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_left, Real.norm_of_nonneg ht.1, dist_comm b]
  exact mul_le_of_le_one_left dist_nonneg ht.2

namespace FramedGraph

variable (Ω : FramedGraph W ι κ)

theorem isCompact_support [Finite ι] [Finite κ] : IsCompact Ω.support :=
  (isCompact_iUnion fun r => isCompact_Icc.image_of_continuousOn
    (Ω.contMDiffOn_arc r).continuousOn).union (isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (Ω.contMDiffOn_coupon c).continuousOn)

theorem continuousOn_pushVector_framing (he : ContMDiff (𝓡∂ (2 + 1)) (𝓡 n) ∞ e) :
    ContinuousOn (fun x => pushVector e x (Ω.framing x)) Ω.support :=
  (continuous_pushVector he).comp_continuousOn Ω.continuousOn_framing

/-- A field near the framing is transversal to all strata. -/
theorem exists_near [Finite ι] [Finite κ] (he : ContMDiff (𝓡∂ (2 + 1)) (𝓡 n) ∞ e)
    (hinj : ∀ x, Function.Injective (pushVector e x)) :
    ∃ ε > 0, ∀ V : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x,
      (∀ x ∈ Ω.support, dist (pushVector e x (V x)) (pushVector e x (Ω.framing x)) < ε) →
      (∀ r, ∀ τ ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![arcDeriv (Ω.arc r) τ, V (Ω.arc r τ)]) ∧
      ∀ c, ∀ q ∈ couponSquare,
        IsPositiveFrame ![couponVelocity (Ω.coupon c) q (1, 0),
          couponVelocity (Ω.coupon c) q (0, 1), V (Ω.coupon c q)] := by
  have hf := Ω.continuousOn_pushVector_framing he
  have hr : ∀ r, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ g : TangentSpace (𝓡∂ (2 + 1)) (Ω.arc r τ), dist (pushVector e (Ω.arc r τ) g)
        (pushVector e (Ω.arc r τ) (Ω.framing (Ω.arc r τ))) < ε →
          LinearIndependent ℝ ![arcDeriv (Ω.arc r) τ, g] := fun r => by
    have h1 := continuousOn_pushVector he (Ω.contMDiffOn_arc r) (uniqueDiffOn_Icc one_pos) 1
    have h2 := hf.comp (Ω.contMDiffOn_arc r).continuousOn fun τ hτ =>
      Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hτ⟩)
    obtain ⟨ε, hε, h3⟩ := exists_forall_linearIndependent isCompact_Icc
      (a := fun τ => pushVector e (Ω.arc r τ) ∘ ![arcDeriv (Ω.arc r) τ, Ω.framing (Ω.arc r τ)])
      (continuousOn_pi.2 fun i => by
        fin_cases i
        · exact h1
        · exact h2) fun τ hτ => (Ω.linearIndependent_arc r τ hτ).map'
          (pushVector e (Ω.arc r τ)).toLinearMap (LinearMap.ker_eq_bot.2 (hinj _))
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ τ hτ g hg
    refine LinearIndependent.of_comp (pushVector e (Ω.arc r τ)).toLinearMap
      (h3 τ hτ _ ((dist_pi_lt_iff hε).2 fun i => ?_))
    fin_cases i
    · simpa using hε
    · exact hg.trans hδ.2
  have hc : ∀ c, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ couponSquare,
      ∀ g : TangentSpace (𝓡∂ (2 + 1)) (Ω.coupon c q), dist (pushVector e (Ω.coupon c q) g)
        (pushVector e (Ω.coupon c q) (Ω.framing (Ω.coupon c q))) < ε →
          LinearIndependent ℝ ![couponVelocity (Ω.coupon c) q (1, 0),
            couponVelocity (Ω.coupon c) q (0, 1), g] := fun c => by
    have h1 := fun v => continuousOn_pushVector he (Ω.contMDiffOn_coupon c)
      ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc one_pos)) v
    have h2 := hf.comp (Ω.contMDiffOn_coupon c).continuousOn fun q hq =>
      Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
    obtain ⟨ε, hε, h3⟩ := exists_forall_linearIndependent (isCompact_Icc.prod isCompact_Icc)
      (a := fun q => pushVector e (Ω.coupon c q) ∘ ![couponVelocity (Ω.coupon c) q (1, 0),
        couponVelocity (Ω.coupon c) q (0, 1), Ω.framing (Ω.coupon c q)])
      (continuousOn_pi.2 fun i => by
        fin_cases i
        · exact h1 _
        · exact h1 _
        · exact h2) fun q hq => (Ω.isPositiveFrame_coupon c q hq).linearIndependent.map'
          (pushVector e (Ω.coupon c q)).toLinearMap (LinearMap.ker_eq_bot.2 (hinj _))
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ q hq g hg
    refine LinearIndependent.of_comp (pushVector e (Ω.coupon c q)).toLinearMap
      (h3 q hq _ ((dist_pi_lt_iff hε).2 fun i => ?_))
    fin_cases i
    · simpa using hε
    · simpa using hε
    · exact hg.trans hδ.2
  obtain ⟨ε, ⟨hr, hc⟩, hε⟩ := (((eventually_all.2 hr).and (eventually_all.2 hc)).and
    self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun V hV => ⟨fun r τ hτ => hr r τ hτ _
    (hV _ (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hτ⟩))), fun c q hq =>
    (Ω.isPositiveFrame_coupon c q hq).of_segment fun t ht => hc c q hq _ ?_⟩⟩
  have h1 := hV _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
  rw [map_add, map_smul, map_smul]
  exact (dist_segment_le _ _ ht).trans_lt h1

/-- **Smooth framings.**  Every framed graph is isotopic to one with the same strata whose framing
is a smooth vector field of `W`, tangent to the boundary. -/
theorem exists_isotopic_smooth [Finite ι] [Finite κ] :
    ∃ Ω' : FramedGraph W ι κ, Ω.Isotopic Ω' ∧ Ω'.arc = Ω.arc ∧ Ω'.coupon = Ω.coupon ∧
      IsTangentField Ω'.framing := by
  obtain ⟨n, e, he, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (2 + 1)) (M := W.W)
  obtain ⟨ε, hε, hnear⟩ := Ω.exists_near he hinj
  -- the framing is tangent to the boundary
  have htan : ∀ x ∈ Ω.support, x ∈ (𝓡∂ (2 + 1)).boundary W.W → chartCoords (Ω.framing x) 0 = 0 := by
    rintro x (hx | hx) hb
    · obtain ⟨r, τ, hτ, rfl⟩ := mem_iUnion.1 hx
      exact Ω.framing_tangent r τ hτ hb
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact (Ω.coupon_notMem_boundary c q hq hb).elim
  -- smooth fields near it
  let t : ∀ x : W.W, Set (EuclideanSpace ℝ (Fin (2 + 1))) := fun x =>
    {v | ((𝓡∂ (2 + 1)).IsBoundaryPoint x → v 0 = 0) ∧ (x ∈ Ω.support →
      dist (pushVector e x v) (pushVector e x (Ω.framing x)) < ε)}
  have hconv : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change a * v 0 + b * w 0 = 0
      rw [hv.1 h, hw.1 h, mul_zero, mul_zero, add_zero]
    · exact (convex_ball (pushVector e x (Ω.framing x)) ε).linear_preimage
        (pushVector e x).toLinearMap (hv.2 h) (hw.2 h) ha hb hab
  have hloc : ∀ x₀, ∃ v, ∀ᶠ x in 𝓝 x₀, tangentCoordChange (𝓡∂ (2 + 1)) x₀ x x v ∈ t x := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Ω.support
    · refine ⟨Ω.framing x₀, (Manifold.eventually_tangentCoordChange_apply_zero
        (htan x₀ hx₀)).and (eventually_nhdsWithin_iff.1 ?_)⟩
      have h1 := ((continuous_pushVector he).continuousAt.comp
        (continuousAt_tangentCoordChange x₀ (Ω.framing x₀))).continuousWithinAt (s := Ω.support)
      refine (h1.dist (Ω.continuousOn_pushVector_framing he x₀ hx₀)).eventually (gt_mem_nhds ?_)
      have h2 : @Eq (EuclideanSpace ℝ (Fin (2 + 1))) (tangentCoordChange (𝓡∂ (2 + 1)) x₀ x₀ x₀
          (Ω.framing x₀)) (Ω.framing x₀) := tangentCoordChange_self (mem_extChartAt_source x₀)
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => dist (pushVector e x₀ v)
        (pushVector e x₀ (Ω.framing x₀))) h2).trans_lt ?_
      rwa [dist_self]
    · refine ⟨0, ?_⟩
      filter_upwards [Ω.isCompact_support.isClosed.isOpen_compl.mem_nhds hx₀] with x hx
      rw [map_zero]
      exact ⟨fun _ => rfl, fun h => (hx h).elim⟩
  obtain ⟨V, hV, hV'⟩ := Manifold.exists_field_mem hconv hloc
  -- the straight path from the framing to the field
  let u : ℝ → ℝ := fun s => projIcc 0 1 zero_le_one s
  have hu : ∀ s, u s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc 0 1 zero_le_one s).2
  have huc : Continuous u := continuous_subtype_val.comp continuous_projIcc
  have hc : ContinuousOn (fun p : ℝ × W.W => (⟨p.2, (1 - u p.1) • Ω.framing p.2 + u p.1 • V p.2⟩ :
      TangentBundle (𝓡∂ (2 + 1)) W.W)) {p | p.2 ∈ Ω.support} :=
    Manifold.continuousOn_tangent_smul_add_smul
      (Ω.continuousOn_framing.comp continuousOn_snd fun _ hp => hp)
      (hV.continuous.comp continuous_snd).continuousOn (by fun_prop) (by fun_prop)
  have hn := fun s => hnear (fun x => (1 - u s) • Ω.framing x + u s • V x) fun x hx => by
    rw [map_add, map_smul, map_smul]
    exact (dist_segment_le _ _ (hu s)).trans_lt ((hV' x).2 hx)
  let G : ℝ → FramedGraph W ι κ := fun s =>
    { Ω with
      framing := fun x => (1 - u s) • Ω.framing x + u s • V x
      continuousOn_framing := hc.comp (f := fun x => (s, x)) (by fun_prop) fun _ hx => hx
      linearIndependent_arc := (hn s).1
      isPositiveFrame_coupon := (hn s).2
      framing_tangent := fun r τ hτ hb => by
        change (1 - u s) * chartCoords (Ω.framing (Ω.arc r τ)) 0 +
          u s * chartCoords (V (Ω.arc r τ)) 0 = 0
        rw [Ω.framing_tangent r τ hτ hb, show chartCoords (V (Ω.arc r τ)) 0 = 0 from (hV' _).1 hb,
          mul_zero, mul_zero, add_zero] }
  have h0 : u 0 = 0 := congrArg Subtype.val (projIcc_left zero_le_one)
  have h1 : u 1 = 1 := congrArg Subtype.val (projIcc_right zero_le_one)
  refine ⟨G 1, .single ⟨G, ⟨fun r => ?_, fun c => ?_, hc.mono fun _ hp => hp.2⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun x _ => ?_⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  · exact (Ω.contMDiffOn_arc r).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  · exact (Ω.contMDiffOn_coupon c).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  · change Ω.framing x = (1 - u 0) • Ω.framing x + u 0 • V x
    rw [h0, sub_zero, one_smul, zero_smul, add_zero]
  · have h2 : (G 1).framing = V := funext fun x => by
      change (1 - u 1) • Ω.framing x + u 1 • V x = V x
      rw [h1, sub_self, one_smul, zero_smul, zero_add]
    exact h2 ▸ ⟨hV, fun x hx => (hV' x).1 hx⟩

end FramedGraph

end FurtherTheory.GraphHQFT
