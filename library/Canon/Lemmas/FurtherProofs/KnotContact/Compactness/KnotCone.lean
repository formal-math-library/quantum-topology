/-
The cone over the conormal of a knot, with or without a fibre, is a conical Lagrangian.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.ContactCurves.ConormalDGA.BoundaryTangent
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target

/-!
# The cones of a knot and of a point

Near a point of a knot the parameter extends to a smooth function of the points of space, and in the
coordinates made of it the cone over the conormal is linear.  Disjoint conical Lagrangians have a
conical Lagrangian as union, so the fibre over a point off the knot may be added.

## Main results

* `KnotContact.Compactness.isLagrangianCone_conormalCone`,
  `KnotContact.Compactness.isLagrangianCone_union`: the two boundary conditions.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {K : SpaceKnot} {p : Space}

/-- The dimension of a product of subspaces. -/
theorem finrank_submodule_prod (V W : Submodule ℝ Space) :
    Module.finrank ℝ (V.prod W) = Module.finrank ℝ V + Module.finrank ℝ W := by
  have h : Function.Injective (V.subtype.prodMap W.subtype) :=
    V.injective_subtype.prodMap W.injective_subtype
  rw [← Module.finrank_prod, ← LinearMap.finrank_range_of_inj h, LinearMap.range_prodMap,
    V.range_subtype, W.range_subtype]

/-- **The parameter of a knot** extends to a smooth function near a point of the knot. -/
theorem exists_smooth_parameter (K : SpaceKnot) (s₀ : ℝ) :
    ∃ (σ : Space → ℝ) (U : Set Space), IsOpen U ∧ K 0 s₀ ∈ U ∧ ContDiffOn ℝ ∞ σ U ∧
      σ (K 0 s₀) = s₀ ∧ (∀ q ∈ U, ⟪deriv (K 0) s₀, q - K 0 (σ q)⟫ = 0) ∧
      ∀ q ∈ U, q ∈ range (K 0) → K 0 (σ q) = q := by
  set v := deriv (K 0) s₀ with hv
  have hv0 : v ≠ 0 := K.deriv_ne_zero 0 s₀
  have hG : ContDiff ℝ ∞ fun s => ⟪v, K 0 s⟫ := contDiff_const.inner ℝ (K.contDiff 0)
  have hd : HasDerivAt (fun s => ⟪v, K 0 s⟫) ⟪v, v⟫ s₀ :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s₀
      ((K.contDiff 0).differentiable (by simp) s₀).hasDerivAt
  have hvv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 hv0
  obtain ⟨Γ, h0, -, hΓ, -, hΓ'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ s₀) hG.contDiffOn (A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hvv))
    (by
      refine hd.hasFDerivAt.congr_fderiv ?_
      ext
      simp)
  have hinner : Continuous fun q : Space => ⟪v, q⟫ := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Γ.open_source s₀ h0
  have hnear := ContactCurves.ConormalDGA.eventually_small_parameter K s₀ hε
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 hnear
  refine ⟨fun q => Γ.symm ⟪v, q⟫, (fun q => ⟪v, q⟫) ⁻¹' Γ.target ∩ W,
    (Γ.open_target.preimage hinner).inter hWo, ⟨?_, hW0⟩, ?_, ?_, fun q hq => ?_, fun q hq hK => ?_⟩
  · change ⟪v, K 0 s₀⟫ ∈ Γ.target
    rw [← hΓ]
    exact Γ.map_source h0
  · exact hΓ'.comp (contDiff_const.inner ℝ contDiff_id).contDiffOn fun q hq => hq.1
  · change Γ.symm ⟪v, K 0 s₀⟫ = s₀
    rw [← hΓ, Γ.left_inv h0]
  · rw [inner_sub_right, sub_eq_zero]
    change _ = ⟪v, K 0 (Γ.symm ⟪v, q⟫)⟫
    rw [← hΓ (Γ.symm ⟪v, q⟫), Γ.right_inv hq.1]
  · obtain ⟨τ, hτ, rfl⟩ := hW q hq.2 hK
    change K 0 (Γ.symm ⟪v, K 0 τ⟫) = _
    rw [← hΓ, Γ.left_inv (hball (by rwa [Metric.mem_ball, Real.dist_eq]))]

/-- Near a point of the cone over the conormal there are coordinates in which it is linear. -/
theorem exists_chart_conormalCone {x : Phase} (hx : x ∈ conormalCone K) :
    ∃ (φ : OpenPartialHomeomorph Phase Phase) (V : Submodule ℝ Phase),
      x ∈ φ.source ∧ φ.source ⊆ punctured ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧ Module.finrank ℝ V = 3 ∧
      ∀ y ∈ φ.source, (y ∈ conormalCone K ↔ φ y ∈ V) := by
  obtain ⟨hx0, s₀, hs₀, hxs⟩ := hx
  obtain ⟨σ, U, hU, hU0, hσ, hσ0, hσv, hσK⟩ := exists_smooth_parameter K s₀
  rw [hs₀] at hU0 hσ0
  set v := deriv (K 0) s₀ with hv
  have hv0 : v ≠ 0 := K.deriv_ne_zero 0 s₀
  have hvv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 hv0
  let B : Space → Space := fun q => ⟪v, v⟫⁻¹ • (deriv (K 0) (σ q) - v)
  let φ : Phase → Phase := fun y =>
    (y.1 - K 0 (σ y.1) + (σ y.1 - s₀) • v, y.2 + ⟪y.2, B y.1⟫ • v)
  have hK' : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
  have hB : ContDiffOn ℝ ∞ B U :=
    ((hK'.comp_contDiffOn hσ).sub contDiffOn_const).const_smul _
  have hB0 : B x.1 = 0 := by simp [B, hσ0, hv]
  have hUo : IsOpen (Prod.fst ⁻¹' U ∩ punctured) :=
    (hU.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hfst : ContDiffOn ℝ ∞ Prod.fst (Prod.fst ⁻¹' U ∩ punctured) := contDiff_fst.contDiffOn
  have hm : MapsTo Prod.fst (Prod.fst ⁻¹' U ∩ punctured) U := fun y hy => hy.1
  have hφ : ContDiffOn ℝ ∞ φ (Prod.fst ⁻¹' U ∩ punctured) := by
    have h1 := hσ.comp hfst hm
    have h2 := hB.comp hfst hm
    exact ((hfst.sub ((K.contDiff 0).comp_contDiffOn h1)).add
      ((h1.sub contDiffOn_const).smul contDiffOn_const)).prodMk
      (contDiff_snd.contDiffOn.add ((contDiff_snd.contDiffOn.inner ℝ h2).smul contDiffOn_const))
  obtain ⟨S, hS⟩ : ∃ S, HasFDerivAt σ S x.1 :=
    ⟨_, ((hσ.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨T, hT⟩ : ∃ T, HasFDerivAt B T x.1 :=
    ⟨_, ((hB.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp)).hasFDerivAt⟩
  let A : Phase ≃L[ℝ] Phase := (ContinuousLinearEquiv.refl ℝ Space).skewProd
    (ContinuousLinearEquiv.refl ℝ Space) (((innerSL ℝ x.2).comp T).smulRight v)
  have hA : HasFDerivAt φ (A : Phase →L[ℝ] Phase) x := by
    have hK : HasFDerivAt (K 0) (ContinuousLinearMap.toSpanSingleton ℝ v) (σ x.1) := by
      rw [hσ0]
      exact ((K.contDiff 0).differentiable (by simp) s₀).hasDerivAt.hasFDerivAt
    have h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ Space Space) x := hasFDerivAt_fst
    have h2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ Space Space) x := hasFDerivAt_snd
    have hs := hS.comp x h1
    have hb := hT.comp x h1
    refine (((h1.sub (hK.comp x hs)).add ((hs.sub_const s₀).smul_const v)).prodMk
      (h2.add ((h2.inner ℝ hb).smul_const v))).congr_fderiv ?_
    ext <;> simp [A, hB0]
  obtain ⟨Γ, h0, hΓU, hΓ, hΓs, hΓ'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hUo ⟨hU0, hx0⟩ hφ hA
  have hspan : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
  refine ⟨Γ, (Submodule.span ℝ {v}).prod (Submodule.span ℝ {v})ᗮ, h0, fun y hy => (hΓU hy).2, hΓs,
    hΓ', ?_, fun y hy => ?_⟩
  · have h3 := (Submodule.span ℝ {v}).finrank_add_finrank_orthogonal
    rw [finrank_submodule_prod, h3]
    simp
  obtain ⟨hyU, hy0⟩ := hΓU hy
  rw [hΓ, Submodule.mem_prod, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hin : ⟪v, (φ y).2⟫ = ⟪y.2, deriv (K 0) (σ y.1)⟫ := by
    simp only [φ, B, inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_comm v]
    field_simp
    ring
  rw [hin]
  constructor
  · rintro ⟨-, s, hs, hys⟩
    have hKs := hσK _ hyU ⟨s, hs⟩
    refine ⟨Submodule.mem_span_singleton.2 ⟨σ y.1 - s₀, ?_⟩, ?_⟩
    · simp [φ, hKs]
    · rw [← (deriv_parameter K (σ y.1)).1, hKs, ← hs, (deriv_parameter K s).1, hys]
  · rintro ⟨h1, h2⟩
    refine ⟨hy0, σ y.1, ?_, h2⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    have h3 : y.1 - K 0 (σ y.1) = (c - (σ y.1 - s₀)) • v := by
      rw [sub_smul, hc]
      simp [φ]
    have h4 := hσv _ hyU
    rw [h3, real_inner_smul_right] at h4
    rw [(mul_eq_zero.1 h4).resolve_right hvv, zero_smul, sub_eq_zero] at h3
    exact h3.symm

/-- The cone over the conormal of a knot is a conical Lagrangian. -/
theorem isLagrangianCone_conormalCone (K : SpaceKnot) : IsLagrangianCone (conormalCone K) where
  subset _ hx := hx.1
  mem_of_mem_closure x hx hx0 := by
    have hr : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous
      (by positivity) (K.contDiff 0).continuous).isClosed
    obtain ⟨s₀, hs₀⟩ : x.1 ∈ range (K 0) :=
      hr.closure_eq ▸ map_mem_closure continuous_fst hx fun y ⟨_, s, hs, _⟩ => ⟨s, hs⟩
    obtain ⟨σ, U, hU, hU0, hσ, hσ0, -, hσK⟩ := exists_smooth_parameter K s₀
    rw [hs₀] at hU0 hσ0
    refine ⟨hx0, s₀, hs₀, by_contra fun h => ?_⟩
    have hK' : Continuous (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.continuous
    have hc : ContinuousAt (fun y : Phase => ⟪y.2, deriv (K 0) (σ y.1)⟫) x :=
      continuousAt_snd.inner (hK'.continuousAt.comp
        (ContinuousAt.comp (f := Prod.fst) (hσ.continuousOn.continuousAt (hU.mem_nhds hU0))
          continuousAt_fst))
    rw [← hσ0] at h
    obtain ⟨y, ⟨-, s, hs, hys⟩, hy, hyU⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      ((hc.eventually_ne h).and (continuousAt_fst.eventually (hU.mem_nhds hU0)))).exists
    refine hy ?_
    rw [← (deriv_parameter K (σ y.1)).1, hσK _ hyU ⟨s, hs⟩, ← hs, (deriv_parameter K s).1, hys]
  scale_mem x hx c hc := by
    obtain ⟨h0, s, hs, h⟩ := hx
    exact ⟨smul_ne_zero hc.ne' h0, s, hs, by simp [scaleFibre, real_inner_smul_left, h]⟩
  straight _ hx := exists_chart_conormalCone hx
  inner_eq_zero γ hγ hγL t := by
    obtain ⟨-, s, hs, h⟩ := hγL t
    have hd : HasDerivAt (fun t => (γ t).1) (deriv γ t).1 t :=
      (hasFDerivAt_fst (p := γ t)).comp_hasDerivAt t ((hγ.differentiable (by simp) t).hasDerivAt)
    exact ContactCurves.ConormalDGA.inner_deriv_eq_zero K h hs.symm hd
      (.of_forall fun t' => let ⟨_, s', hs', _⟩ := hγL t'; ⟨s', hs'⟩)

/-- The fibre over a point is a conical Lagrangian. -/
theorem isLagrangianCone_fibreCone (p : Space) : IsLagrangianCone (fibreCone p) where
  subset _ hx := hx.2
  mem_of_mem_closure x hx hx0 :=
    ⟨closure_minimal (fun _ hy => hy.1) (isClosed_eq continuous_fst continuous_const) hx, hx0⟩
  scale_mem x hx c hc := ⟨hx.1, smul_ne_zero hc.ne' hx.2⟩
  straight x hx := by
    let e : Phase ≃ₜ Phase := (Homeomorph.subRight p).prodCongr (Homeomorph.refl _)
    refine ⟨e.toOpenPartialHomeomorph.restrOpen punctured
      (isOpen_ne_fun continuous_snd continuous_const), Submodule.prod ⊥ ⊤, ?_, ?_, ?_, ?_, ?_,
      fun y hy => ?_⟩
    · exact ⟨mem_univ _, hx.2⟩
    · exact fun y hy => hy.2
    · exact ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
    · exact ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
    · rw [finrank_submodule_prod]
      simp
    · rw [Submodule.mem_prod, Submodule.mem_bot]
      exact ⟨fun h => ⟨sub_eq_zero.2 h.1, trivial⟩, fun h => ⟨sub_eq_zero.1 h.1, hy.2⟩⟩
  inner_eq_zero γ hγ hγL t := by
    have hd : HasDerivAt (fun t => (γ t).1) (deriv γ t).1 t :=
      (hasFDerivAt_fst (p := γ t)).comp_hasDerivAt t ((hγ.differentiable (by simp) t).hasDerivAt)
    have h : (fun t => (γ t).1) = fun _ => p := funext fun t => (hγL t).1
    rw [h] at hd
    rw [hd.unique (hasDerivAt_const t p), inner_zero_right]

/-- A disjoint conical Lagrangian does not matter for the coordinates. -/
theorem IsLagrangianCone.exists_chart_union {A B : Set Phase} (hA : IsLagrangianCone A)
    (hB : IsLagrangianCone B) (h : Disjoint A B) {x : Phase} (hx : x ∈ A) :
    ∃ (φ : OpenPartialHomeomorph Phase Phase) (V : Submodule ℝ Phase),
      x ∈ φ.source ∧ φ.source ⊆ punctured ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧ Module.finrank ℝ V = 3 ∧
      ∀ y ∈ φ.source, (y ∈ A ∪ B ↔ φ y ∈ V) := by
  obtain ⟨φ, V, h0, hp, hφ, hφ', hV, hL⟩ := hA.straight x hx
  refine ⟨φ.restrOpen (closure B)ᶜ isClosed_closure.isOpen_compl, V, ⟨h0, fun hxB =>
    disjoint_left.1 h hx (hB.mem_of_mem_closure x hxB (hA.subset hx))⟩, fun y hy => hp hy.1,
    hφ.mono fun y hy => hy.1, hφ'.mono fun y hy => hy.1, hV, fun y hy => ?_⟩
  exact (or_iff_left fun hyB => hy.2 (subset_closure hyB)).trans (hL y hy.1)

/-- The union of two disjoint conical Lagrangians is one. -/
theorem IsLagrangianCone.union {A B : Set Phase} (hA : IsLagrangianCone A)
    (hB : IsLagrangianCone B) (h : Disjoint A B) : IsLagrangianCone (A ∪ B) where
  subset := union_subset hA.subset hB.subset
  mem_of_mem_closure x hx hx0 := by
    rw [closure_union] at hx
    exact hx.imp (fun hx => hA.mem_of_mem_closure x hx hx0) fun hx => hB.mem_of_mem_closure x hx hx0
  scale_mem x hx c hc := hx.imp (fun hx => hA.scale_mem x hx c hc) fun hx => hB.scale_mem x hx c hc
  straight x hx :=
    hx.elim (hA.exists_chart_union hB h) (union_comm B A ▸ hB.exists_chart_union hA h.symm)
  inner_eq_zero γ hγ hγL t := by
    have hcl : ∀ {C : Set Phase}, IsLagrangianCone C → IsClosed (γ ⁻¹' C) := fun {C} hC =>
      isClosed_of_closure_subset fun s hs => hC.mem_of_mem_closure _
        (map_mem_closure hγ.continuous hs fun _ h => h) (union_subset hA.subset hB.subset (hγL s))
    have hAB : (γ ⁻¹' A)ᶜ = γ ⁻¹' B := by
      ext s
      exact ⟨(hγL s).resolve_left, fun hs hs' => disjoint_left.1 h hs' hs⟩
    rcases isClopen_iff.1 ⟨hcl hA, isClosed_compl_iff.1 (hAB ▸ hcl hB)⟩ with h0 | h1
    · rw [h0, compl_empty] at hAB
      exact hB.inner_eq_zero γ hγ (fun s => (hAB ▸ mem_univ s : s ∈ γ ⁻¹' B)) t
    · exact hA.inner_eq_zero γ hγ (fun s => (h1 ▸ mem_univ s : s ∈ γ ⁻¹' A)) t

/-- The cone over the link of the conormal torus and the fibre sphere is a conical Lagrangian. -/
theorem isLagrangianCone_union (hp : ∀ s, K 0 s ≠ p) :
    IsLagrangianCone (conormalCone K ∪ fibreCone p) :=
  (isLagrangianCone_conormalCone K).union (isLagrangianCone_fibreCone p)
    (disjoint_left.2 fun _ ⟨_, s, hs, _⟩ hx => hp s (hs.trans hx.1))

end KnotContact.Compactness
