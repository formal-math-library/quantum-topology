/-
Signs of classes of operators which move with a parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Signs of moving classes of operators

A class of comparable operators may depend on a parameter, for example on a metric.  If the
parameters form a simply connected space, signs for one parameter are continued to all parameters.
If the operators are glued from those of two other classes and if signs multiply for one parameter,
they do so for all parameters, and locally uniformly.

## Main definitions

* `FurtherProofs.InstantonKnot.moved D z z' S`: the operator `S`, moved by `D z' - D z`.
* `FurtherProofs.InstantonKnot.IsMoving D 𝒟`: the classes `𝒟 z` move along with the operators
  `D z`.
* `FurtherProofs.InstantonKnot.OrientsMoving D 𝒟 σ`: the signs `σ z` for the classes `𝒟 z` do not
  jump.
* `FurtherProofs.InstantonKnot.OrientsMoving.orientation`: the orientation of the family of all
  operators of the classes.

## Main results

* `FurtherProofs.InstantonKnot.IsMoving.exists_orientsMoving_eq`: an orientation of operators of
  the classes gives signs for the classes.
* `FurtherProofs.InstantonKnot.IsMoving.exists_orientsMoving`: signs are continued.
* `FurtherProofs.InstantonKnot.OrientsMoving.multiplies`: signs which multiply for one parameter
  multiply for all parameters.
* `FurtherProofs.InstantonKnot.OrientsMoving.eventually_multiplies`: the same for late cuts.
* `FurtherProofs.InstantonKnot.OrientsMoving.exists_nhds_glued`: they do so locally uniformly.
* `FurtherProofs.InstantonKnot.OrientsMoving.isMultiple`: signs are unique up to one sign.
* `FurtherProofs.InstantonKnot.HasEnds.exists_orientsMoving`: coherent signs on a manifold with
  ends, for all parameters.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {Z E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q p' q' : ℕ}

section Moved

variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D : Z → E →L[ℝ] F}

/-- The operator `S` with further unknowns and equations moves along with the operators `D z`. -/
noncomputable def moved (D : Z → E →L[ℝ] F) (z z' : Z) (S : E × U →L[ℝ] F × W) :
    E × U →L[ℝ] F × W :=
  withCorner S (corner S + (D z' - D z))

@[simp]
theorem moved_self (D : Z → E →L[ℝ] F) (z : Z) (S : E × U →L[ℝ] F × W) : moved D z z S = S := by
  rw [moved, sub_self, add_zero, withCorner_corner]

theorem corner_moved (z z' : Z) (S : E × U →L[ℝ] F × W) :
    corner (moved D z z' S) = corner S + (D z' - D z) := corner_withCorner _ _

theorem continuous_moved [TopologicalSpace Z] (hD : Continuous D) (z : Z) (S : E × U →L[ℝ] F × W) :
    Continuous fun z' => moved D z z' S :=
  (continuous_withCorner S).comp (continuous_const.add (hD.sub continuous_const))

theorem tendsto_moved [TopologicalSpace Z] (hD : Continuous D) (z : Z) (S : E × U →L[ℝ] F × W) :
    Tendsto (fun z' => moved D z z' S) (𝓝 z) (𝓝 S) := by
  have h := (continuous_moved hD z S).tendsto z
  rwa [moved_self] at h

end Moved

section Segment

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : Pieces E F E' F'} {T T' : E →L[ℝ] F} {ε c : ℝ}

private theorem isSplit_smul {S : E' →L[ℝ] F'} (h : P.IsSplit T S ε) {a : ℝ} (ha : 0 ≤ a) :
    P.IsSplit (a • T) (a • S) (a * ε) where
  comm_cut u := by
    rw [smul_apply, smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.comm_cut u) ha
  comm_glue v := by
    rw [smul_apply, smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.comm_glue v) ha

private theorem isSplit_zero (hP : P.IsBoundedBy c) (hc : 0 ≤ c) (U : E' →L[ℝ] F') :
    P.IsSplit 0 U (c * ‖U‖) where
  comm_cut u := by
    rw [zero_apply, map_zero, sub_zero, mul_right_comm, mul_comm]
    exact U.le_opNorm_of_le (hP.norm_cut u)
  comm_glue v := by
    rw [zero_apply, zero_sub, norm_neg, mul_assoc]
    exact (hP.norm_glueF (U v)).trans (mul_le_mul_of_nonneg_left (U.le_opNorm v) hc)

/-- Operators between two glued operators are glued from the operators in between. -/
theorem isInvertible_of_mem_segment {U W : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {S : E' × U →L[ℝ] F' × W}
    (h : ∀ T, P.IsSplit T (corner S) ε → (P.glued T S).IsInvertible)
    (hT : P.IsSplit T (corner S) ε) (hT' : P.IsSplit T' (corner S) ε) {R : E × U →L[ℝ] F × W}
    (hR : R ∈ segment ℝ (P.glued T S) (P.glued T' S)) : R.IsInvertible := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hR
  have h1 : a • P.glued T S + b • P.glued T' S = P.glued (a • T + b • T') S := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (Convex.combo_self hab _)
    change a • (T x.1 + P.glueF (S (0, x.2)).1) + b • (T' x.1 + P.glueF (S (0, x.2)).1) =
      a • T x.1 + b • T' x.1 + P.glueF (S (0, x.2)).1
    rw [smul_add, smul_add, add_add_add_comm, Convex.combo_self hab]
  have h2 := (isSplit_smul hT ha).add (isSplit_smul hT' hb)
  rw [Convex.combo_self hab, ← add_mul, hab, one_mul] at h2
  exact h1 ▸ h _ h2

end Segment

section Glueing

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {D₁ : Z → E₁ →L[ℝ] F₁} {D₂ : Z → E₂ →L[ℝ] F₂}

/-- The corners do not matter if operators are glued. -/
theorem glued_together_moved (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) (T : E →L[ℝ] F) (z z' : Z)
    (S₁ : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ))
    (S₂ : E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ)) :
    P.glued T (together (moved D₁ z z' S₁) (moved D₂ z z' S₂)) = P.glued T (together S₁ S₂) := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p p').surjective y
  rw [Pieces.glued_apply, Pieces.glued_apply]
  dsimp only
  rw [together_apply, together_apply, together_apply, together_apply]
  simp [moved, withCorner]

end Glueing

variable [TopologicalSpace Z]

/-- The classes `𝒟 z` of operators move along with the operators `D z`. -/
structure IsMoving (D : Z → E →L[ℝ] F) (𝒟 : Z → Set (E →L[ℝ] F)) : Prop where
  continuous : Continuous D
  isOperatorClass (z : Z) : IsOperatorClass (𝒟 z)
  add_mem {z : Z} {T : E →L[ℝ] F} : T ∈ 𝒟 z → ∀ z', T + (D z' - D z) ∈ 𝒟 z'

/-- The signs `σ z` orient the classes `𝒟 z` which move along with the operators `D z`, and the sign
of an operator which moves a little does not change. -/
structure OrientsMoving (D : Z → E →L[ℝ] F) (𝒟 : Z → Set (E →L[ℝ] F))
    (σ : Z → BorderFunction E F) : Prop extends IsMoving D 𝒟 where
  orients (z : Z) : Orients (𝒟 z) (σ z)
  eventually_eq {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} :
    corner S ∈ 𝒟 z → S.IsInvertible → ∀ᶠ z' in 𝓝 z, σ z' (moved D z z' S) = σ z S

theorem IsMoving.corner_moved_mem {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
    (h : IsMoving D 𝒟) {z : Z} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟 z)
    (z' : Z) : corner (moved D z z' S) ∈ 𝒟 z' := by
  rw [corner_moved]
  exact h.add_mem hS z'

variable {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)} {σ : Z → BorderFunction E F}
  [CompleteSpace E] [CompleteSpace F]

/-- Each operator of a class is the corner of an invertible operator. -/
theorem IsOperatorClass.exists_corner_eq {𝒟 : Set (E →L[ℝ] F)} (h : IsOperatorClass 𝒟)
    {T : E →L[ℝ] F} (hT : T ∈ 𝒟) :
    ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S = T ∧ S.IsInvertible := by
  obtain ⟨p, q, S, hS, hi⟩ := h.exists_isInvertible
  have h1 := (FloerAnalysis.isFredholm_add_compact (isFredholm_of_prod hi).1
    (isCompactOperator_of_mem_approximable (h.sub_mem hS hT))).1
  exact InstantonKnot.exists_corner_eq (add_sub_cancel (corner S) T ▸ h1)

/-- Relative signs are locally constant. -/
private theorem eventually_sign_eq {A : Z → E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    {B : Z → E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ z, corner (B z) - corner (A z) ∈ approximable E F) {z : Z} (i : (A z).IsInvertible)
    (j : (B z).IsInvertible) : ∀ᶠ z' in 𝓝 z, (A z').IsInvertible ∧ (B z').IsInvertible ∧
      sign (A z') (B z') = sign (A z) (B z) := by
  filter_upwards [hA.continuousAt.eventually i.eventually_nhds,
    hB.continuousAt.eventually j.eventually_nhds,
    ((continuous_padded.comp hA).prodMk (continuous_padded.comp hB)).continuousAt.eventually
      (eventually_relSign_eq (isInvertible_padded i) (isInvertible_padded j)
        (padded_sub_padded_mem i j (h z)))] with z' i' j' h'
  exact ⟨i', j', h' (padded_sub_padded_mem i' j' (h z'))⟩

/-- Relative signs are constant along segments of invertible operators. -/
theorem sign_eq_of_segment {A A' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    {B B' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)} (hA : ∀ R ∈ segment ℝ A A', R.IsInvertible)
    (hB : ∀ R ∈ segment ℝ B B', R.IsInvertible) (h : corner B - corner A ∈ approximable E F)
    (h' : corner B' - corner A' ∈ approximable E F) : sign A B = sign A' B' := by
  rw [segment_eq_image_lineMap, Set.forall_mem_image] at hA hB
  have h1 (t : ℝ) : corner (AffineMap.lineMap B B' t) - corner (AffineMap.lineMap A A' t) ∈
      approximable E F := by
    convert add_mem (Submodule.smul_mem _ (1 - t) h) (Submodule.smul_mem _ t h') using 1
    rw [smul_sub, smul_sub, ← add_sub_add_comm, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module]
    rfl
  have h2 : ContinuousOn (fun t : ℝ => sign (AffineMap.lineMap A A' t) (AffineMap.lineMap B B' t))
      (Set.Icc 0 1) := fun t ht => tendsto_const_nhds.congr' (nhdsWithin_le_nhds
    ((eventually_sign_eq AffineMap.lineMap_continuous AffineMap.lineMap_continuous h1 (hA ht)
      (hB ht)).mono fun _ h3 => h3.2.2.symm))
  simpa using isPreconnected_Icc.constant h2 (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)

/-- Signs for a class which does not move. -/
theorem Orients.orientsMoving {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} (hσ : Orients 𝒟 σ)
    (h : IsMoving D fun _ => 𝒟) : OrientsMoving D (fun _ => 𝒟) fun _ => σ where
  toIsMoving := h
  orients _ := hσ
  eventually_eq {z _ _ S} hS i := by
    have h1 := eventually_sign_eq (continuous_const (y := S)) (continuous_moved h.continuous z S)
      (fun z' => (h.isOperatorClass z').sub_mem hS (h.corner_moved_mem hS z')) (z := z) i
        ((moved_self D z S).symm ▸ i)
    filter_upwards [h1] with z' ⟨_, i', e⟩
    rw [hσ.eq_mul_sign hS (h.corner_moved_mem hS z') i i', e, moved_self, sign_self, mul_one]

/-- **An orientation of operators of the classes** gives signs for the whole classes. -/
theorem IsMoving.exists_orientsMoving_eq (h : IsMoving D 𝒟) (hD : ∀ z, D z ∈ 𝒟 z)
    (o : Orientation D) : ∃ σ, OrientsMoving D 𝒟 σ ∧ ∀ ⦃z : Z⦄ ⦃m n : ℕ⦄
      ⦃S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)⦄, corner S = D z → S.IsInvertible →
        σ z S = o.sign z S := by
  have h1 (z : Z) := (h.isOperatorClass z).exists_corner_eq (hD z)
  choose p q R hR hi using h1
  have h2 (z : Z) : ∃ σ : BorderFunction E F, Orients (𝒟 z) σ ∧ σ (R z) = o.sign z (R z) :=
    (h.isOperatorClass z).exists_orients ((hR z).symm ▸ hD z) (hi z) (o.sign_mul_self (hR z) (hi z))
  choose σ hσ hσ' using h2
  have h3 {z : Z} {m n : ℕ} {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hS : corner S = D z)
      (hSi : S.IsInvertible) : σ z S = o.sign z S := by
    rw [(hσ z).eq_mul_sign ((hR z).symm ▸ hD z) (hS ▸ hD z) (hi z) hSi, hσ',
      o.sign_eq_mul_relSign (hR z) hS (hi z) hSi, sign]
  refine ⟨σ, ⟨h, hσ, fun {z m n S} hS i => ?_⟩, fun _ _ _ _ => h3⟩
  have hRD (z' : Z) : corner (moved D z z' (R z)) = D z' := by
    rw [corner_moved, hR, add_sub_cancel]
  have h4 := eventually_sign_eq (continuous_moved h.continuous z (R z))
    (continuous_moved h.continuous z S) (fun z' => (h.isOperatorClass z').sub_mem
      ((hRD z').symm ▸ hD z') (h.corner_moved_mem hS z'))
    (z := z) ((moved_self D z (R z)).symm ▸ hi z) ((moved_self D z S).symm ▸ i)
  have h5 : Tendsto (fun z' => (z', moved D z z' (R z))) (𝓝 z) (𝓝 (z, R z)) :=
    tendsto_id.prodMk_nhds (tendsto_moved h.continuous z (R z))
  filter_upwards [h4, h5.eventually (o.eventually_sign_eq (hR z) (hi z))] with z' ⟨j, j', e⟩ e'
  rw [(hσ z').eq_mul_sign ((hRD z').symm ▸ hD z') (h.corner_moved_mem hS z') j j', h3 (hRD z') j, e,
    e' (hRD z'), moved_self, moved_self, ← hσ',
    ← (hσ z).eq_mul_sign ((hR z).symm ▸ hD z) hS (hi z) i]

/-- **Signs are continued** from one parameter to all parameters of a simply connected space. -/
theorem IsMoving.exists_orientsMoving [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (h : IsMoving D 𝒟) {z₀ : Z} {σ₀ : BorderFunction E F} (hσ₀ : Orients (𝒟 z₀) σ₀) :
    ∃ σ, OrientsMoving D 𝒟 σ ∧ IsMultiple 1 (𝒟 z₀) σ₀ (σ z₀) := by
  obtain ⟨_, _, S₀, hS₀, -⟩ := (h.isOperatorClass z₀).exists_isInvertible
  let K (z : Z) : E →L[ℝ] F := corner S₀ + (D z - D z₀)
  have hK (z : Z) : K z ∈ 𝒟 z := h.add_mem hS₀ z
  have hKD (z z' : Z) : K z' - K z = D z' - D z :=
    (add_sub_add_left_eq_sub _ _ _).trans (sub_sub_sub_cancel_right _ _ _)
  have hK' : IsMoving K 𝒟 := ⟨continuous_const.add (h.continuous.sub continuous_const),
    h.isOperatorClass, fun hT z' => hKD _ z' ▸ h.add_mem hT z'⟩
  obtain ⟨o⟩ := Orientation.nonempty hK'.continuous fun z =>
    (h.isOperatorClass z).exists_corner_eq (hK z)
  obtain ⟨σ, hσ, -⟩ := hK'.exists_orientsMoving_eq hK o
  obtain ⟨c, hc, hc'⟩ := (hσ.orients z₀).exists_isMultiple hσ₀ (h.isOperatorClass z₀)
  refine ⟨fun z => ⟨fun S => c * σ z S⟩, ⟨h, fun z => (hσ.orients z).of_isMultiple
    (fun _ _ _ _ _ => rfl) hc, fun {z m n S} hS i => ?_⟩, fun _ _ S hS i => by
      rw [hc' S hS i, one_mul]⟩
  filter_upwards [hσ.eventually_eq hS i] with z' e
  rw [moved, hKD] at e
  exact congrArg (c * ·) e

namespace OrientsMoving

/-- **Signs are constant along segments of invertible operators**, also if the class moves. -/
theorem exists_nhds (h : OrientsMoving D 𝒟 σ) (z₀ : Z) :
    ∃ V ∈ 𝓝 z₀, ∀ z ∈ V, ∀ z' ∈ V, ∀ {p q : ℕ} {S S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)},
      corner S ∈ 𝒟 z → corner S' ∈ 𝒟 z' → (∀ R ∈ segment ℝ S S', R.IsInvertible) →
        σ z S = σ z' S' := by
  obtain ⟨p₀, q₀, S₀, hS₀, i₀⟩ := (h.isOperatorClass z₀).exists_isInvertible
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 i₀.eventually_nhds
  have h1 : ∀ᶠ z in 𝓝 z₀, moved D z₀ z S₀ ∈ Metric.ball S₀ r :=
    tendsto_moved h.continuous z₀ S₀ (Metric.ball_mem_nhds S₀ hr)
  refine ⟨_, h1.and (h.eventually_eq hS₀ i₀), fun z ⟨hz, e⟩ z' ⟨hz', e'⟩ p q S S' hS hS' hi => ?_⟩
  have hM (z) := h.corner_moved_mem hS₀ z
  rw [(h.orients z).eq_mul_sign (hM z) hS (hb _ hz) (hi _ (left_mem_segment ..)),
    (h.orients z').eq_mul_sign (hM z') hS' (hb _ hz') (hi _ (right_mem_segment ..)), e, e',
    sign_eq_of_segment (fun R hR => hb R ((convex_ball S₀ r).segment_subset hz hz' hR)) hi
      ((h.isOperatorClass z).sub_mem (hM z) hS) ((h.isOperatorClass z').sub_mem (hM z') hS')]

/-- **The orientation of the family of all operators** of the classes. -/
def orientation (h : OrientsMoving D 𝒟 σ) :
    Orientation fun z : {z : Z × (E →L[ℝ] F) // z.2 ∈ 𝒟 z.1} => z.1.2 where
  sign z _ _ S := σ z.1.1 S
  sign_eq_one_or {z p q S} hS hi :=
    mul_self_eq_one_iff.1 ((h.orients z.1.1).mul_self (hS ▸ z.2) hi)
  sign_eq_mul_relSign {z _ _ _ _ S S'} hS hS' hi hi' :=
    (h.orients z.1.1).eq_mul_sign (hS ▸ z.2) (hS' ▸ z.2) hi hi'
  eventually_sign_eq {z p q S} hS hi := by
    obtain ⟨V, hV, h1⟩ := h.exists_nhds z.1.1
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hi.eventually_nhds
    have h2 : ∀ᶠ z' : {z : Z × (E →L[ℝ] F) // z.2 ∈ 𝒟 z.1} in 𝓝 z, z'.1.1 ∈ V :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.eventually hV
    have h3 : ∀ᶠ S' in 𝓝 S, S' ∈ Metric.ball S r := Metric.ball_mem_nhds S hr
    filter_upwards [h2.prod_inl_nhds S, h3.prod_inr_nhds z] with x hx hx' hc
    exact (h1 _ (mem_of_mem_nhds hV) _ hx (hS ▸ z.2) (hc ▸ x.1.2) fun R hR =>
      hb R ((convex_ball S r).segment_subset (Metric.mem_ball_self hr) hx' hR)).symm

variable {ι : Type*} {l : Filter ι} {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {D₁ : Z → E₁ →L[ℝ] F₁} {D₂ : Z → E₂ →L[ℝ] F₂}
  {𝒟₁ : Z → Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Z → Set (E₂ →L[ℝ] F₂)} {σ₁ : Z → BorderFunction E₁ F₁}
  {σ₂ : Z → BorderFunction E₂ F₂} {χ : ℤ}

/-- **Signs multiply locally uniformly.** -/
theorem exists_nhds_glued (h : OrientsMoving D 𝒟 σ)
    (hP : ∀ z, IsGlueing l P (𝒟 z) (𝒟₁ z) (𝒟₂ z))
    (hχ : ∀ z, Multiplies l P χ (𝒟 z) (σ z) (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z)) (z₀ : Z) :
    ∃ V ∈ 𝓝 z₀, ∀ z₁ ∈ V, ∀ {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
      {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}, corner S₁ ∈ 𝒟₁ z₁ → corner S₂ ∈ 𝒟₂ z₁ →
        S₁.IsInvertible → S₂.IsInvertible → ∃ ε > 0, ∀ᶠ i in l, ∀ z ∈ V, ∀ T ∈ 𝒟 z,
          (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε →
            σ z ((P i).glued T (together S₁ S₂)) =
              (-1) ^ (p₁ * (p₂ + q₂)) * (χ * (σ₁ z₁ S₁ * σ₂ z₁ S₂)) := by
  obtain ⟨V, hV, h1⟩ := h.exists_nhds z₀
  refine ⟨V, hV, fun z₁ hz₁ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂ => ?_⟩
  obtain ⟨ε, hε, e⟩ := hχ z₁ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε', hε', e'⟩ :=
    (hP z₁).isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  refine ⟨ε', hε', ?_⟩
  filter_upwards [e, e', (hP z₁).exists_isSplit hS₁ hS₂ (lt_min hε hε')] with i e e' ⟨T₁, hT₁, s₁⟩ z
    hz T hT s
  rw [← e T₁ hT₁ (s₁.mono (min_le_left _ _))]
  rw [← corner_together] at s s₁
  exact h1 z hz z₁ hz₁ (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) fun R =>
    isInvertible_of_mem_segment e' s (s₁.mono (min_le_right _ _))

section Multiplies

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- Signs which multiply for one parameter also do so for near parameters, uniformly in the places
of the cuts. -/
private theorem exists_nhds_multiplies (h : OrientsMoving D 𝒟 σ) (h₁ : OrientsMoving D₁ 𝒟₁ σ₁)
    (h₂ : OrientsMoving D₂ 𝒟₂ σ₂) (c : ℝ) (z₀ : Z) :
    ∃ V ∈ 𝓝 z₀, ∀ z ∈ V, ∀ z' ∈ V, ∀ P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂),
      (∀ᶠ i in l, (P i).IsBoundedBy c) → IsGlueing l P (𝒟 z) (𝒟₁ z) (𝒟₂ z) →
        IsGlueing l P (𝒟 z') (𝒟₁ z') (𝒟₂ z') →
          Multiplies l P χ (𝒟 z) (σ z) (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z) →
            Multiplies l P χ (𝒟 z') (σ z') (𝒟₁ z') (σ₁ z') (𝒟₂ z') (σ₂ z') := by
  obtain ⟨V, hV, h3⟩ := h.exists_nhds z₀
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := (h₁.isOperatorClass z₀).exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := (h₂.isOperatorClass z₀).exists_isInvertible
  obtain ⟨k, hk⟩ := exists_isInvertibleBy (isInvertible_together i₁ i₂)
  have hm : 1 ≤ max 1 (max k c) := le_max_left _ _
  have hkm : k ≤ max 1 (max k c) := (le_max_left _ _).trans (le_max_right _ _)
  have hcm : c ≤ max 1 (max k c) := (le_max_right _ _).trans (le_max_right _ _)
  generalize max 1 (max k c) = m at hm hkm hcm
  let ε := 1 / (4 * m ^ 2)
  have hε : 0 < ε := by positivity
  let U (z : Z) : E₁ × E₂ →L[ℝ] F₁ × F₂ := (D₁ z - D₁ z₀).prodMap (D₂ z - D₂ z₀)
  have hU : ∀ᶠ z in 𝓝 z₀, m * ‖U z‖ < ε / 2 := by
    have h4 : Continuous fun z => m * ‖U z‖ := continuous_const.mul
      ((h₁.continuous.sub continuous_const).prod_mapL ℝ (h₂.continuous.sub continuous_const)).norm
    refine h4.continuousAt.eventually_lt continuousAt_const ?_
    have h5 : U z₀ = 0 := by
      ext <;> simp [U]
    rw [h5, norm_zero, mul_zero]
    exact half_pos hε
  have a₁ := (tendsto_moved h₁.continuous z₀ S₁).eventually i₁.eventually_nhds
  have a₂ := (tendsto_moved h₂.continuous z₀ S₂).eventually i₂.eventually_nhds
  refine ⟨_, inter_mem hV (hU.and ((a₁.and a₂).and ((h₁.eventually_eq hS₁ i₁).and
    (h₂.eventually_eq hS₂ i₂)))), fun z ⟨hz, hUz, ⟨a₁, a₂⟩, b₁, b₂⟩ z' ⟨hz', hUz', ⟨a₁', a₂'⟩, b₁',
      b₂'⟩ P hc hP hP' hχ => ?_⟩
  have m₁ (z : Z) := h₁.corner_moved_mem hS₁ z
  have m₂ (z : Z) := h₂.corner_moved_mem hS₂ z
  refine hP'.multiplies_of_pair (h.orients z') (h₁.orients z') (h₂.orients z') (m₁ z') (m₂ z')
    a₁' a₂' ?_
  rw [b₁', b₂', ← b₁, ← b₂]
  obtain ⟨ε', hε', e'⟩ := hχ _ _ (m₁ z) (m₂ z) a₁ a₂
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hc, hP.isExhausting.eventually_isFar (together S₁ S₂) hε, e',
    hP.exists_isSplit (m₁ z) (m₂ z) (lt_min hε' (half_pos hε))] with i hi hf e' ⟨T', hT', s'⟩ T hT s
  replace hi := hi.mono hcm
  have e (T : E →L[ℝ] F) (hT : (P i).IsSplit T (corner (E := E₁ × E₂) (F := F₁ × F₂)
      (together S₁ S₂)) ε) : ((P i).glued T (together S₁ S₂)).IsInvertible :=
    ((hT.glued hf.norm_cutF_le hf.norm_cut_le hε.le hε.le).isInvertibleBy (hi.extend hm)
      (hk.mono hkm) hm (by positivity) (by simp only [ε]; field_simp; norm_num)).isInvertible
  have h4 {z : Z} {T : E →L[ℝ] F} (hz : m * ‖U z‖ < ε / 2) (s : (P i).IsSplit T
      ((corner (moved D₁ z₀ z S₁)).prodMap (corner (moved D₂ z₀ z S₂))) (ε / 2)) :
      (P i).IsSplit T (corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂)) ε := by
    have h5 := s.add (isSplit_zero hi (zero_le_one.trans hm) (U z)).neg
    have h6 : (corner S₁ + (D₁ z - D₁ z₀)).prodMap (corner S₂ + (D₂ z - D₂ z₀)) + -U z =
        (corner S₁).prodMap (corner S₂) := by
      refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_ <;> exact add_neg_cancel_right _ _
    rw [corner_moved, corner_moved, neg_zero, add_zero, h6] at h5
    rw [corner_together]
    exact h5.mono (by linarith)
  rw [← e' T' hT' (s'.mono (min_le_left _ _)), glued_together_moved, glued_together_moved]
  exact h3 z' hz' z hz (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) fun R =>
    isInvertible_of_mem_segment e (h4 hUz' s) (h4 hUz (s'.mono (min_le_right _ _)))

/-- **Signs which multiply for one parameter** if the operators are cut at late places multiply for
all parameters of a connected space. -/
theorem eventually_multiplies [PreconnectedSpace Z] {κ : Type*} {m : Filter κ}
    {P : κ → ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} (h : OrientsMoving D 𝒟 σ)
    (h₁ : OrientsMoving D₁ 𝒟₁ σ₁) (h₂ : OrientsMoving D₂ 𝒟₂ σ₂)
    (hc : ∃ c, ∀ᶠ a in m, ∀ᶠ i in l, (P a i).IsBoundedBy c)
    (hP : ∀ z, ∀ᶠ a in m, IsGlueing l (P a) (𝒟 z) (𝒟₁ z) (𝒟₂ z)) {z₀ : Z}
    (hχ : ∀ᶠ a in m, Multiplies l (P a) χ (𝒟 z₀) (σ z₀) (𝒟₁ z₀) (σ₁ z₀) (𝒟₂ z₀) (σ₂ z₀)) (z : Z) :
    ∀ᶠ a in m, Multiplies l (P a) χ (𝒟 z) (σ z) (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z) := by
  obtain ⟨c, hc⟩ := hc
  refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun z =>
    ∀ᶠ a in m, Multiplies l (P a) χ (𝒟 z) (σ z) (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_) z₀ z).mp hχ
  obtain ⟨V, hV, h3⟩ := exists_nhds_multiplies (χ := χ) (l := l) h h₁ h₂ c z
  have h4 {y y' : Z} (hy : y ∈ V) (hy' : y' ∈ V) (h5 : ∀ᶠ a in m,
      Multiplies l (P a) χ (𝒟 y) (σ y) (𝒟₁ y) (σ₁ y) (𝒟₂ y) (σ₂ y)) : ∀ᶠ a in m,
        Multiplies l (P a) χ (𝒟 y') (σ y') (𝒟₁ y') (σ₁ y') (𝒟₂ y') (σ₂ y') := by
    filter_upwards [hc, hP y, hP y', h5] with a h6 h7 h8 h9
    exact h3 y hy y' hy' (P a) h6 h7 h8 h9
  filter_upwards [hV] with z' hz'
  exact propext ⟨h4 hz' (mem_of_mem_nhds hV), h4 (mem_of_mem_nhds hV) hz'⟩

/-- **Signs which multiply for one parameter** multiply for all parameters of a connected space. -/
theorem multiplies [PreconnectedSpace Z] (h : OrientsMoving D 𝒟 σ) (h₁ : OrientsMoving D₁ 𝒟₁ σ₁)
    (h₂ : OrientsMoving D₂ 𝒟₂ σ₂) (hP : ∀ z, IsGlueing l P (𝒟 z) (𝒟₁ z) (𝒟₂ z)) {z₀ : Z}
    (hχ : Multiplies l P χ (𝒟 z₀) (σ z₀) (𝒟₁ z₀) (σ₁ z₀) (𝒟₂ z₀) (σ₂ z₀)) (z : Z) :
    Multiplies l P χ (𝒟 z) (σ z) (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z) := by
  obtain ⟨c, hc⟩ := (hP z₀).isExhausting.exists_isBoundedBy
  exact eventually_pure.1 (eventually_multiplies (m := pure ()) (P := fun _ => P) h h₁ h₂
    ⟨c, eventually_pure.2 hc⟩ (fun z => eventually_pure.2 (hP z)) (eventually_pure.2 hχ) z)

end Multiplies

/-- **Signs are constant along continuous families** of invertible operators. -/
theorem eq_of_continuous [PreconnectedSpace Z] (h : OrientsMoving D 𝒟 σ)
    {S : Z → E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : Continuous S)
    (hc : ∀ z, corner (S z) ∈ 𝒟 z) (hi : ∀ z, (S z).IsInvertible) (z z' : Z) :
    σ z (S z) = σ z' (S z') := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun z => σ z (S z))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_) z z'
  obtain ⟨V, hV, h1⟩ := h.exists_nhds z
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hi z).eventually_nhds
  filter_upwards [hV, hS.continuousAt.eventually (Metric.ball_mem_nhds (S z) hr)] with z' hz' h2
  exact h1 z' hz' z (mem_of_mem_nhds hV) (hc z') (hc z) fun R hR =>
    hb R ((convex_ball (S z) r).segment_subset h2 (Metric.mem_ball_self hr) hR)

omit [CompleteSpace F] in
/-- **Signs are unique** up to one sign for all parameters of a connected space. -/
theorem isMultiple [PreconnectedSpace Z] {τ : Z → BorderFunction E F} (h : OrientsMoving D 𝒟 σ)
    (h' : OrientsMoving D 𝒟 τ) {c : ℤ} {z₀ : Z} (hc : IsMultiple c (𝒟 z₀) (σ z₀) (τ z₀)) (z : Z) :
    IsMultiple c (𝒟 z) (σ z) (τ z) := by
  choose s hs hs' using fun z =>
    (h.orients z).exists_isMultiple (h'.orients z) (h.isOperatorClass z)
  have h1 : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass z).exists_isInvertible
    filter_upwards [(tendsto_moved h.continuous z S).eventually i.eventually_nhds,
      h.eventually_eq hS i, h'.eventually_eq hS i] with z' j e e'
    have h2 := hs' z' _ (h.corner_moved_mem hS z') j
    rw [e, e', hs' z S hS i] at h2
    have h3 := (h.orients z).mul_self hS i
    linear_combination -σ z S * h2 + (s z - s z') * h3
  obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass z₀).exists_isInvertible
  have h2 : s z₀ = c := by
    have h3 := (hs' z₀ S hS i).symm.trans (hc S hS i)
    have h4 := (h.orients z₀).mul_self hS i
    linear_combination σ z₀ S * h3 - (s z₀ - c) * h4
  rw [← h2, h1.apply_eq_of_preconnectedSpace z₀ z]
  exact hs' z

end OrientsMoving

section Ends

variable {ι κ : Type*} {l : Filter ι} {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  [DecidableEq κ] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)} {𝓛 : κ → Type*}
  {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)} [l.NeBot]

/-- **The operators with given limits** at the ends move along with an operator which only changes
off the ends. -/
theorem AreEndCuts.isMoving [Fintype κ] {K : ∀ k, 𝓛 k → E₀ k →L[ℝ] F₀ k} (hP : AreEndCuts l P Y)
    (h₀ : ∀ k, HasCylinder l (P k) (Y k) (K k) (𝒟₀ k)) (hD : Continuous D)
    (hD' : ∀ z z' k, IsSplitting l (P k) (fun _ => D z' - D z) ((D z' - D z).prodMap 0))
    (hi : ∀ z, ∃ (x : ∀ k, 𝓛 k) (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      corner S ∈ endClass l P (D z) (fun k => K k (x k)) ∧ S.IsInvertible) (x : ∀ k, 𝓛 k) :
    IsMoving D fun z => endClass l P (D z) fun k => K k (x k) where
  continuous := hD
  isOperatorClass z := by
    obtain ⟨y, p, q, S, hS, i⟩ := hi z
    exact (hP.hasEnds h₀ hS i).isOperatorClass x
  add_mem {z T} hT z' := by
    refine ⟨hT.1.mono fun a ha => ?_, fun k => ?_⟩
    · rwa [add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg]
    · have h1 := (hT.2 k).add (hD' z z' k)
      have h2 : T.prodMap (K k (x k)) + (D z' - D z).prodMap 0 =
          (T + (D z' - D z)).prodMap (K k (x k)) :=
        ContinuousLinearMap.ext fun v => Prod.ext rfl (add_zero _)
      rwa [h2] at h1

variable [Finite κ] [∀ k, CompleteSpace (E₀ k)] [∀ k, CompleteSpace (F₀ k)]
  {𝒟 : (∀ k, 𝓛 k) → Z → Set (E →L[ℝ] F)}
  {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)} {χ₀ : ∀ k, 𝓛 k → 𝓛 k → 𝓛 k → ℤ}
  {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ} {e : ∀ k, 𝓛 k → 𝓛 k → ZMod 2}

/-- **Coherent signs exist** for all parameters of a simply connected space. -/
theorem HasEnds.exists_orientsMoving [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (h : ∀ z, HasEnds l P Y (fun x => 𝒟 x z) 𝒟₀) (hD : ∀ x, IsMoving D (𝒟 x))
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
    (hY : ∀ k r s t, ∃ᶠ a in l, Multiplies l (Y k a) (χ₀ k r s t) (𝒟₀ k r t) (σ₀ k r t) (𝒟₀ k r s)
      (σ₀ k r s) (𝒟₀ k s t) (σ₀ k s t))
    (he : ∀ k s t, HasParity (𝒟₀ k s t) (e k s t)) (h₀ : ∀ x k t, χ x k t * χ x k t = 1)
    (h₁ : ∀ x k s t, χ (update x k s) k t * χ x k s * χ x k t = χ₀ k (x k) s t)
    (h₂ : ∀ x j k u t, j ≠ k → χ (update x j u) k t * χ x j u =
      (-1) ^ (e j (x j) u * e k (x k) t).val * (χ (update x k t) j u * χ x k t)) :
    ∃ σ : (∀ k, 𝓛 k) → Z → BorderFunction E F, (∀ x, OrientsMoving D (𝒟 x) (σ x)) ∧
      ∀ x k t z, Multiplies l (P k) (χ x k t) (𝒟 (update x k t) z) (σ (update x k t) z) (𝒟 x z)
        (σ x z) (𝒟₀ k (x k) t) (σ₀ k (x k) t) := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  obtain ⟨τ, hτ, hτ'⟩ := (h z₀).exists_multiplies hσ₀ hY he h₀ h₁ h₂
  choose σ hσ hσ' using fun x => (hD x).exists_orientsMoving (hτ x)
  refine ⟨σ, hσ, fun x k t => (hσ _).multiplies (hσ x) ((hσ₀ k (x k) t).orientsMoving (D := 0)
    ⟨continuous_const, fun _ => ((h z₀).isGlueing x k t).second, fun hT _ => by
      rwa [Pi.zero_apply, Pi.zero_apply, sub_self, add_zero]⟩) (fun z => (h z).isGlueing x k t) (z₀ := z₀) ?_⟩
  have h3 := ((h z₀).isGlueing x k t).multiplies_of_isMultiple (hτ' x k t) (hσ' _) (hσ' x)
    (.refl _ _) (one_mul 1) (one_mul 1)
  rwa [one_mul, one_mul, one_mul] at h3

end Ends

end FurtherProofs.InstantonKnot
