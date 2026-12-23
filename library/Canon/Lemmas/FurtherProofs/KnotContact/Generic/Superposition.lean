/-
Smooth operators on the sections of a half plane and the motions of its punctures.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.DerivativeLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionParts
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Compactness
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.OpenTests

/-!
# Superposition operators on the half plane

A family of functions with uniformly bounded derivatives, continuous in the point of the half plane
off the marked points, acts smoothly on the values of the sections there and on the parts of the
motions of the punctures.

## Main definition

* `KnotContact.pointArea X w`: the measure of the half plane, on the points off the marked ones.

## Main results

* `FloerAnalysis.HasUniformDerivBounds.isSmoothFibreFamily`: families with uniform bounds.
* `KnotContact.exists_superposition`: the operators.
-/

open Set Metric Filter MeasureTheory
open scoped ContDiff Topology ENNReal BoundedContinuousFunction

noncomputable section

namespace FloerAnalysis

universe u v

/-- A family with uniformly bounded derivatives that is continuous in the base point, for each
vector, is smooth, and its derivatives are continuous in both variables. -/
theorem HasUniformDerivBounds.isSmoothFibreFamily {α : Type v} [TopologicalSpace α]
    [FirstCountableTopology α] {V U : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U] {r : ℝ} {g : α → V → U}
    (h : HasUniformDerivBounds ⊤ g (ball 0 r))
    (hg : ∀ v ∈ ball (0 : V) r, Continuous fun x => g x v) : IsSmoothFibreFamily g r where
  contDiffOn := h.1
  continuousOn k := by
    induction k generalizing U with
    | zero =>
      rintro ⟨x, v⟩ ⟨-, hv⟩
      refine ContinuousAt.continuousWithinAt (tendsto_of_seq_tendsto fun y hy => ?_)
      have h1 := (h.tendsto_fderiv isOpen_ball (a := fun n => (y n).1) (j := x) (fun w hw =>
        ((hg w hw).tendsto x).comp ((continuous_fst.tendsto _).comp hy)) hv
          ((continuous_snd.tendsto _).comp hy)).1
      exact ((continuousMultilinearCurryFin0 ℝ V U).symm.continuous.tendsto _).comp h1
    | succ k ih =>
      have h1 : HasUniformDerivBounds ⊤ (fun x => _root_.fderiv ℝ (g x)) (ball 0 r) :=
        (h.fderivWithin isOpen_ball.uniqueDiffOn le_top).congr fun x v hv =>
          (fderivWithin_of_isOpen isOpen_ball hv).symm
      refine ((continuousMultilinearCurryRightEquiv' ℝ k V U).symm.continuous.comp_continuousOn
        (ih h1 fun v hv => continuous_iff_continuousAt.2 fun x => tendsto_of_seq_tendsto fun y hy =>
          (h.tendsto_fderiv isOpen_ball (j := x) (fun w hw => ((hg w hw).tendsto x).comp hy) hv
            tendsto_const_nhds).2)).congr fun z _ => ?_
      exact iteratedFDeriv_succ_eq_comp_right
  bounded k ρ hρ := by
    obtain ⟨C, hC⟩ := h.2 k le_top
    refine ⟨C, fun x v hv => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball (closedBall_subset_ball hρ hv)]
    exact hC x v (closedBall_subset_ball hρ hv)

end FloerAnalysis

namespace KnotContact

open Gluing (Motion)
open ScaledHalfPlane
open FloerAnalysis (IsSmoothFibreFamily quasilinear)

/-- The measure of the half plane on the points off the marked ones. -/
def pointArea (X : Finset ℂ) (w : ℂ → ℝ) : Measure ↥(upperHalf \ (X : Set ℂ)) :=
  (area X w).comap Subtype.val

variable {X : Finset ℂ} {w : ℂ → ℝ} {C κ : ℝ} {U : Type} [Fintype U] {m : Motion U} {Z : Finset ℝ}

theorem measurePreserving_pointArea (X : Finset ℂ) (w : ℂ → ℝ) :
    MeasurePreserving Subtype.val (pointArea X w) (area X w) :=
  ⟨measurable_subtype_coe, by
    rw [pointArea, (MeasurableEmbedding.subtype_coe (measurableSet_upperHalf.diff
      X.finite_toSet.measurableSet)).map_comap, Subtype.range_coe,
        Measure.restrict_eq_self_of_ae_mem (ae_mem_area X w)]⟩

theorem ae_pointArea_iff {P : ℂ → Prop} :
    (∀ᵐ z ∂area X w, P z) ↔ ∀ᵐ z : ↥(upperHalf \ (X : Set ℂ)) ∂pointArea X w, P z := by
  rw [← (measurePreserving_pointArea X w).map_eq, (MeasurableEmbedding.subtype_coe
    (measurableSet_upperHalf.diff X.finite_toSet.measurableSet)).ae_map_iff]

/-- Classes of maps off the marked points. -/
theorem exists_equiv_pointArea (X : Finset ℂ) (w : ℂ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∃ e : Lp E 4 (area X w) ≃ₗᵢ[ℝ] Lp E 4 (pointArea X w),
      ∀ f, e f =ᵐ[pointArea X w] fun z => f z := by
  have hm := measurePreserving_pointArea X w
  refine ⟨.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ Subtype.val hm) fun f => ?_,
    fun f => Lp.coeFn_compMeasurePreserving f hm⟩
  have h1 : Function.extend Subtype.val f 0 ∘ Subtype.val = f :=
    Function.extend_comp Subtype.val_injective _ _
  have h2 : MemLp (Function.extend Subtype.val f 0) 4 (area X w) := by
    rw [← hm.map_eq, (MeasurableEmbedding.subtype_coe (measurableSet_upperHalf.diff
      X.finite_toSet.measurableSet)).memLp_map_measure_iff, h1]
    exact Lp.memLp f
  exact ⟨h2.toLp _, Lp.ext ((Lp.coeFn_compMeasurePreserving _ hm).trans
    ((hm.quasiMeasurePreserving.ae_eq_comp h2.coeFn_toLp).trans (.of_eq h1)))⟩

/-- A linear family of bounded continuous maps. -/
theorem exists_boundedContinuousFunction {W V α : Type*} [TopologicalSpace α] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : W →ₗ[ℝ] α → V) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ x, Continuous (Φ x)) (hb : ∀ x a, ‖Φ x a‖ ≤ C * ‖x‖) :
    ∃ j : W →L[ℝ] α →ᵇ V, ∀ x a, j x a = Φ x a :=
  ⟨LinearMap.mkContinuous
    { toFun := fun x => .ofNormedAddCommGroup (Φ x) (hc x) _ (hb x)
      map_add' := fun x y => by
        ext a
        simp
      map_smul' := fun c x => by
        ext a
        simp } C fun x => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
          (by positivity) (hb x), fun _ _ => rfl⟩

/-- The parts of a motion are in `L⁴`. -/
theorem memLp_part (hX : IsMarking X) (hw : IsWeight X C w) (hm : m.IsMotion Z)
    (hZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (q : U → ℝ) :
    MemLp (fun z => m.part z q) 4 (area X w) := by
  obtain ⟨K, hK, hKZ, h0⟩ := hm.support
  have hK' : IsCompact (K ∩ upperHalf) :=
    hK.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKX : K ∩ upperHalf ⊆ upperHalf \ X := fun z hz => ⟨hz.2, fun hzX => by
    have h1 : (z.re : ℂ) = z := Complex.ext rfl (le_antisymm hz.2 (hX.2 z hzX))
    exact hKZ z.re (hZ _ (h1 ▸ hzX)) (h1 ▸ hz.1)⟩
  have := isFiniteMeasure_restrict.2 (area_lt_top hw hK' hKX).ne
  have hc : Continuous fun z => m.part z q := hm.continuous_part.clm_apply continuous_const
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hc.continuousOn
  have h1 : MemLp (fun z => m.part z q) 4 ((area X w).restrict (K ∩ upperHalf)) :=
    .of_bound hc.aestronglyMeasurable M ((ae_restrict_iff' hK'.measurableSet).2 (.of_forall hM))
  refine MemLp.ae_eq ?_ ((memLp_indicator_iff_restrict hK'.measurableSet).2 h1)
  filter_upwards [ae_mem_area X w] with z hz
  by_cases h : z ∈ K
  · exact indicator_of_mem (show z ∈ K ∩ upperHalf from ⟨h, hz.1⟩) _
  · rw [indicator_of_notMem fun hz => h hz.1, h0 z h, zero_apply]

theorem exists_classes (hX : IsMarking X) (hw : IsWeight X C w) (hm : m.IsMotion Z)
    (hZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) :
    ∃ A : (U → ℝ) →L[ℝ] Lp (ℂ × ℂ) 4 (pointArea X w),
      ∀ q, A q =ᵐ[pointArea X w] fun z => m.part z q := by
  obtain ⟨e, he⟩ := exists_equiv_pointArea X w (ℂ × ℂ)
  let A : (U → ℝ) →ₗ[ℝ] Lp (ℂ × ℂ) 4 (area X w) :=
    { toFun := fun q => (memLp_part hX hw hm hZ q).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z => map_add (m.part z) p q)
      map_smul' := fun c q => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z => map_smul (m.part z) c q) }
  refine ⟨(e : _ →L[ℝ] _).comp A.toContinuousLinearMap, fun q => (he _).trans ?_⟩
  exact (measurePreserving_pointArea X w).quasiMeasurePreserving.ae
    (memLp_part hX hw hm hZ q).coeFn_toLp

/-- The classes of the values of the sections and of the parts of the motions, and those of the
derivatives of the sections. -/
theorem exists_jets_pointArea (hX : IsMarking X) (hw : IsWeight X C w) (hm : m.IsMotion Z)
    (hZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (F : ℝ → Submodule ℝ Vec) :
    ∃ (ℓ : sections X w F × (U → ℝ) →L[ℝ] Lp (Vec × ℂ × ℂ) 4 (pointArea X w))
      (d : sections X w F × (U → ℝ) →L[ℝ] Lp (Vec × Vec) 4 (pointArea X w)),
      ∀ ξ, (ℓ ξ =ᵐ[pointArea X w] fun z => ((ξ.1.1 z).1, m.part z ξ.2)) ∧
        d ξ =ᵐ[pointArea X w] fun z => (ξ.1.1 z).2 := by
  obtain ⟨A, hA⟩ := exists_classes hX hw hm hZ
  obtain ⟨e, he⟩ := exists_equiv_pointArea X w (Vec × Vec × Vec)
  let E : sections X w F × (U → ℝ) →L[ℝ] Lp (Vec × Vec × Vec) 4 (pointArea X w) :=
    (e : _ →L[ℝ] _).comp ((sections X w F).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
  let P : Vec × Vec × Vec →L[ℝ] Vec × ℂ × ℂ :=
    (ContinuousLinearMap.inl ℝ Vec (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ Vec (Vec × Vec))
  let Q : ℂ × ℂ →L[ℝ] Vec × ℂ × ℂ := ContinuousLinearMap.inr ℝ Vec (ℂ × ℂ)
  refine ⟨(P.compLpL 4 (pointArea X w)).comp E +
    (Q.compLpL 4 (pointArea X w)).comp (A.comp (ContinuousLinearMap.snd ℝ _ _)),
      ((ContinuousLinearMap.snd ℝ Vec (Vec × Vec)).compLpL 4 (pointArea X w)).comp E,
        fun ξ => ⟨?_, ?_⟩⟩
  · filter_upwards [Lp.coeFn_add (P.compLpL 4 (pointArea X w) (E ξ))
      (Q.compLpL 4 (pointArea X w) (A ξ.2)), P.coeFn_compLpL (E ξ), Q.coeFn_compLpL (A ξ.2),
      he ξ.1.1, hA ξ.2] with z h1 h2 h3 h4 h5
    refine h1.trans ?_
    rw [Pi.add_apply, h2, h3, h5, show E ξ z = _ from h4]
    simp [P, Q]
  · filter_upwards [(ContinuousLinearMap.snd ℝ Vec (Vec × Vec)).coeFn_compLpL (E ξ), he ξ.1.1]
      with z h1 h2
    exact h1.trans (congrArg Prod.snd h2)

/-- The values of the sections and the parts of the motions are bounded. -/
theorem exists_values (hX : IsMarking X) (hw : IsWeight X C w) (hκ : 0 < κ)
    (hκw : ∀ z ∈ upperHalf \ X, κ ≤ w z) (hm : m.IsMotion Z) (F : ℝ → Submodule ℝ Vec) :
    ∃ j : sections X w F × (U → ℝ) →L[ℝ] ↥(upperHalf \ (X : Set ℂ)) →ᵇ Vec × ℂ × ℂ, ∀ ξ,
      j ξ =ᵐ[pointArea X w] fun z => ((ξ.1.1 z).1, m.part z ξ.2) := by
  obtain ⟨v, D, hD, hv⟩ := exists_linear_representative hX hw F
  obtain ⟨M, hM, hM'⟩ := hm.exists_norm_part_le
  have hvc (ξ : sections X w F) : ContinuousOn (v ξ) (upperHalf \ X) := fun z hz => by
    have hs := scale_pos hX.1 hz.2
    have h1 : Tendsto (fun z' => D * √(‖z' - z‖ / scale X z) * ‖ξ‖ / w z) (𝓝 z) (𝓝 0) := by
      have h2 : Continuous fun z' => D * √(‖z' - z‖ / scale X z) * ‖ξ‖ / w z := by fun_prop
      simpa using h2.tendsto z
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (h1.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds z
      (div_pos hs four_pos))] with z' hz' h2
    rw [le_div_iff₀' (hw.pos z hz)]
    exact (hv ξ).2.2 z hz z' hz' (mem_closedBall_iff_norm.1 h2)
  obtain ⟨j, hj⟩ := exists_boundedContinuousFunction (α := ↥(upperHalf \ (X : Set ℂ)))
    (W := sections X w F × (U → ℝ)) (V := Vec × ℂ × ℂ) (C := max (D / κ) M)
    { toFun := fun ξ z => (v ξ.1 z, m.part z ξ.2)
      map_add' := fun ξ η => by
        funext z
        simp
      map_smul' := fun c ξ => by
        funext z
        simp } (by positivity)
    (fun ξ => (continuousOn_iff_continuous_domRestrict.1 (hvc ξ.1)).prodMk
      ((hm.continuous_part.comp continuous_subtype_val).clm_apply continuous_const))
    fun ξ z => by
      have h1 := (hv ξ.1).2.1 z z.2
      have h2 : ‖v ξ.1 z‖ ≤ D / κ * ‖ξ.1‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hκ]
        exact (mul_le_mul_of_nonneg_right (hκw z z.2) (norm_nonneg _)).trans h1
      refine max_le (h2.trans ?_) (((m.part z).le_of_opNorm_le (hM' z) ξ.2).trans ?_)
      · exact mul_le_mul (le_max_left _ _) (norm_fst_le ξ) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (le_max_right _ _) (norm_snd_le ξ) (norm_nonneg _) (by positivity)
  refine ⟨j, fun ξ => ?_⟩
  filter_upwards [(measurePreserving_pointArea X w).quasiMeasurePreserving.ae (hv ξ.1).1] with z hz
  exact (hj _ z).trans (Prod.ext hz.symm rfl)

/-- **Superposition operators** in the values of the sections and the parts of the motions. -/
theorem exists_superposition (hX : IsMarking X) (hw : IsWeight X C w) (hκ : 0 < κ)
    (hκw : ∀ z ∈ upperHalf \ X, κ ≤ w z) (hm : m.IsMotion Z) (hZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z)
    (F : ℝ → Submodule ℝ Vec) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℝ}
    (hr : 0 < r) {a : ↥(upperHalf \ (X : Set ℂ)) → Vec × ℂ × ℂ → Vec × Vec →L[ℝ] G}
    {b : ↥(upperHalf \ (X : Set ℂ)) → Vec × ℂ × ℂ → G} (ha : IsSmoothFibreFamily a r)
    (hb : IsSmoothFibreFamily b r) (h₀ : MemLp (fun z => b z 0) 4 (pointArea X w)) :
    ∃ ρ > 0, ∃ Ψ : sections X w F × (U → ℝ) → Lp G 4 (area X w), ContDiffOn ℝ ∞ Ψ (ball 0 ρ) ∧
      ∀ ξ, ‖ξ‖ < ρ → ∀ᵐ z : ↥(upperHalf \ (X : Set ℂ)) ∂pointArea X w,
        ((ξ.1.1 z).1, m.part z ξ.2) ∈ ball (0 : Vec × ℂ × ℂ) r ∧ Ψ ξ z =
          a z ((ξ.1.1 z).1, m.part z ξ.2) (ξ.1.1 z).2 + b z ((ξ.1.1 z).1, m.part z ξ.2) := by
  obtain ⟨j, hj⟩ := exists_values hX hw hκ hκw hm F
  obtain ⟨ℓ, dt, hℓ⟩ := exists_jets_pointArea hX hw hm hZ F
  obtain ⟨e, he⟩ := exists_equiv_pointArea X w G
  have hcompat : ∀ h : sections X w F × (U → ℝ), ∀ᵐ z ∂pointArea X w,
      ∀ v ∈ ball (0 : Vec × ℂ × ℂ) r, fderiv ℝ (b z) v (j h z) = fderiv ℝ (b z) v (ℓ h z) :=
    fun h => ((hℓ h).1.trans (hj h).symm).mono fun z hz v _ => by rw [hz]
  have hj0 : ‖j 0‖ < r := by simpa using hr
  have h₀' : MemLp (fun x => b x (j 0 x)) 4 (pointArea X w) := by simpa using h₀
  obtain ⟨ρ, hρ, hρj⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage j.continuous) 0
    (mem_ball_zero_iff.2 hj0)
  refine ⟨ρ, hρ, fun ξ => e.symm (quasilinear (pointArea X w) 4 a b j 0 dt ξ),
    e.symm.contDiff.comp_contDiffOn ((FloerAnalysis.contDiffOn_quasilinear ha hb hcompat hj0
      h₀').mono hρj), fun ξ hξ => ?_⟩
  have hjξ := mem_ball_zero_iff.1 (hρj (mem_ball_zero_iff.2 hξ))
  have h1 := he (e.symm (quasilinear (pointArea X w) 4 a b j 0 dt ξ))
  rw [e.apply_symm_apply] at h1
  have h2 := FloerAnalysis.coeFn_quasilinear (ds := 0) (dt := dt) ha hb hcompat hj0 h₀' hjξ
  filter_upwards [h1, h2, hj ξ, (hℓ ξ).2, Lp.coeFn_zero G 4 (pointArea X w)] with z h1 h2 h3 h4 h5
  rw [← h3]
  refine ⟨mem_ball_zero_iff.2 (((j ξ).norm_coe_le_norm z).trans_lt hjξ),
    (h1.symm.trans h2).trans ?_⟩
  rw [h4]
  have h6 : (0 : sections X w F × (U → ℝ) →L[ℝ] Lp G 4 (pointArea X w)) ξ z = 0 := h5
  rw [h6, zero_add]

end KnotContact

end
