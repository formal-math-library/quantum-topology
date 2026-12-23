/-
The spaces of normal fields and forms along a holomorphic curve, and the linear operator on them.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign

/-!
# Normal fields along a curve

The normal fields and the normal forms along a curve are vector spaces, and the normal operator is
linear.

## Main results

* `SkeinCount.contMDiff_field_iff`: smooth fields along a curve, in charts.
* `SkeinCount.isLinearMap_normalOperator`: the normal operator is linear on smooth fields.
* `SkeinCount.exists_normalSections_eq`, `SkeinCount.exists_normalForms_eq`: the vector spaces.
-/

open Set Filter SingularInstanton Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Fields

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] {g : N → X} {w w' : N → E}

/-- A field along a map is smooth when the map is smooth and the field is smooth in charts. -/
theorem contMDiff_field_iff :
    ContMDiff K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) ↔
      ∀ p, ContMDiffAt K 𝓘(ℝ, E) ∞ g p ∧ ContMDiffAt K 𝓘(ℝ, E) ∞
        (fun q => tangentCoordChange 𝓘(ℝ, E) (g q) (g p) (g q) (w q)) p :=
  forall_congr' fun _ => Bundle.contMDiffAt_totalSpace

/-- The sum of two smooth fields along a map is smooth. -/
theorem contMDiff_field_add
    (h : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X))
    (h' : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, w' q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, w q + w' q⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  contMDiff_field_iff.2 fun p => ⟨(contMDiff_field_iff.1 h p).1,
    ((contMDiff_field_iff.1 h p).2.add (contMDiff_field_iff.1 h' p).2).congr_of_eventuallyEq
      (.of_forall fun _ => map_add _ _ _)⟩

/-- The multiples of a smooth field along a map are smooth. -/
theorem contMDiff_field_smul (a : ℝ)
    (h : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, a • w q⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  contMDiff_field_iff.2 fun p => ⟨(contMDiff_field_iff.1 h p).1,
    ((contMDiffAt_const : ContMDiffAt K 𝓘(ℝ, ℝ) ∞ (fun _ => a) p).smul
      (contMDiff_field_iff.1 h p).2).congr_of_eventuallyEq (.of_forall fun _ => map_smul _ _ _)⟩

/-- The zero field along a smooth map is smooth. -/
theorem contMDiff_field_zero (hg : ContMDiff K 𝓘(ℝ, E) ∞ g) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  contMDiff_field_iff.2 fun p => ⟨hg p, contMDiffAt_const.congr_of_eventuallyEq
    (.of_forall fun _ => map_zero _)⟩

end Fields

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}
  {I : S → E →L[ℝ] E} {w w' : S → E}

/-- The derivative along the curve is additive on smooth fields. -/
theorem alongDeriv_add (h : IsSmoothAlong u w) (h' : IsSmoothAlong u w') (p : S) :
    alongDeriv u (w + w') p = alongDeriv u w p + alongDeriv u w' p := by
  have h1 : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) ((w + w') q)) =
      (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q)) +
        fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w' q) :=
    funext fun _ => map_add _ _ _
  rw [alongDeriv, h1]
  exact mfderiv_add ((contMDiff_field_iff.1 h p).2.mdifferentiableAt (by simp))
    ((contMDiff_field_iff.1 h' p).2.mdifferentiableAt (by simp))

/-- The derivative along the curve is homogeneous on smooth fields. -/
theorem alongDeriv_smul (h : IsSmoothAlong u w) (a : ℝ) (p : S) :
    alongDeriv u (a • w) p = a • alongDeriv u w p := by
  have h1 : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) ((a • w) q)) =
      a • fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q) :=
    funext fun _ => map_smul _ _ _
  rw [alongDeriv, h1]
  exact const_smul_mfderiv ((contMDiff_field_iff.1 h p).2.mdifferentiableAt (by simp)) a

/-- The linearised equation is additive on smooth fields. -/
theorem linearisedEquation_add (h : IsSmoothAlong u w) (h' : IsSmoothAlong u w') (p : S) :
    linearisedEquation J u (w + w') p =
      linearisedEquation J u w p + linearisedEquation J u w' p := by
  ext v
  simp only [linearisedEquation, alongDeriv_add h h', Pi.add_apply, map_add, add_apply,
    ContinuousLinearMap.comp_apply]
  abel

/-- The linearised equation is homogeneous on smooth fields. -/
theorem linearisedEquation_smul (h : IsSmoothAlong u w) (a : ℝ) (p : S) :
    linearisedEquation J u (a • w) p = a • linearisedEquation J u w p := by
  ext v
  simp only [linearisedEquation, alongDeriv_smul h, Pi.smul_apply, map_smul, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, smul_add]

/-- The normal operator is linear on spaces of smooth fields. -/
theorem isLinearMap_normalOperator
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p)) {U0 : Submodule ℝ (S → E)}
    (hU : ∀ w ∈ U0, IsSmoothAlong u w) (r : ℝ) :
    IsLinearMap ℝ fun w : U0 => normalOperator J u I r w := by
  constructor
  · rintro ⟨w, hw⟩ ⟨w', hw'⟩
    have h1 : (fun q => I q ((w + w') q)) = (fun q => I q (w q)) + fun q => I q (w' q) :=
      funext fun _ => map_add _ _ _
    ext p v
    change normalOperator J u I r (w + w') p v =
      normalOperator J u I r w p v + normalOperator J u I r w' p v
    rw [normalOperator, h1, linearisedEquation_add (hU w hw) (hU w' hw'),
      linearisedEquation_add (hI w (hU w hw)) (hI w' (hU w' hw'))]
    simp only [normalOperator, map_add, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      neg_apply, smul_add, neg_add]
    abel
  · rintro a ⟨w, hw⟩
    have h1 : (fun q => I q ((a • w) q)) = a • fun q => I q (w q) :=
      funext fun _ => map_smul _ _ _
    ext p v
    change normalOperator J u I r (a • w) p v = a • normalOperator J u I r w p v
    rw [normalOperator, h1, linearisedEquation_smul (hU w hw),
      linearisedEquation_smul (hI w (hU w hw))]
    simp only [normalOperator, map_smul, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      neg_apply, smul_add, map_add, smul_comm a, smul_neg]

/-- The normal forms along a smooth curve are a vector space. -/
theorem exists_normalForms_eq [BorderedRiemannSurface S] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) :
    ∃ T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      (T0 : Set _) = normalForms J u I := by
  refine ⟨⟨⟨⟨normalForms J u I, fun {f g} hf hg => ⟨contMDiff_field_add hf.1 hg.1, fun p v => ?_,
    ?_⟩⟩, ⟨?_, fun p v => ?_, ?_⟩⟩, fun a f hf => ⟨contMDiff_field_smul a hf.1, fun p v => ?_, ?_⟩⟩,
      rfl⟩
  · simp only [Pi.add_apply, add_apply, map_add, (hf.2.1 p v).1, (hg.2.1 p v).1, (hf.2.1 p v).2,
      (hg.2.1 p v).2, neg_add, and_self]
  · filter_upwards [hf.2.2, hg.2.2] with p h1 h2
    rw [Pi.add_apply, h1, h2, add_zero]
  · exact contMDiff_field_zero (hu.comp (Bundle.contMDiff_proj _))
  · simp
  · exact .of_forall fun _ => rfl
  · simp only [Pi.smul_apply, smul_apply, map_smul, (hf.2.1 p v).1, (hf.2.1 p v).2, smul_neg,
      and_self]
  · filter_upwards [hf.2.2] with p h1
    rw [Pi.smul_apply, h1, smul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- The normal fields along a smooth curve with boundary on an embedded threefold are a vector
space. -/
theorem exists_normalSections_eq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hi : ∀ p ∈ (𝓡∂ 2).boundary S, ∃! m, i m = u p) :
    ∃ U0 : Submodule ℝ (S → E), (U0 : Set _) = normalSections u i I := by
  refine ⟨⟨⟨⟨normalSections u i I, fun {w w'} hw hw' => ⟨contMDiff_field_add hw.1 hw'.1,
    fun p => ?_, fun p hp => ?_⟩⟩, ⟨contMDiff_field_zero hu, fun p => by simp, fun p hp => ?_⟩⟩,
      fun a w hw => ⟨contMDiff_field_smul a hw.1, fun p => ?_, fun p hp => ?_⟩⟩, rfl⟩
  · simp only [Pi.add_apply, map_add, hw.2.1 p, hw'.2.1 p, neg_add]
  · obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
    obtain ⟨m', hm', v', hv'⟩ := hw'.2.2 p hp
    obtain rfl := (hi p hp).unique hm hm'
    exact ⟨m, hm, v + v', by simp only [Pi.add_apply, hv, hv', map_add, neg_add]⟩
  · obtain ⟨m, hm⟩ := (hi p hp).exists
    exact ⟨m, hm, 0, by simp⟩
  · simp only [Pi.smul_apply, map_smul, hw.2.1 p, smul_neg]
  · obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
    exact ⟨m, hm, a • v, by simp only [Pi.smul_apply, hv, map_smul, smul_neg]⟩

end SkeinCount
