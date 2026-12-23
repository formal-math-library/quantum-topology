/-
Spin-c structures glued along isomorphisms.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Prescribed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Pull

/-!
# Gluing spin-c structures

Let a four-manifold be covered by two pieces with spin-c structures which are isomorphic on the
overlap.  Then it has a spin-c structure whose parts are isomorphic to them.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_union`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ G K} {W : Type*} [TopologicalSpace W]
  [ChartedSpace K W] [IsManifold J ∞ W]
  {T : MetricFrame I M 4} {T' : MetricFrame I' M' 4}
  {j : OpenPartialHomeomorph M W} {j' : OpenPartialHomeomorph M' W} {g : M → ℂ}

omit [FiniteDimensional ℝ G] in
/-- Metrics which are identified by the identity have the same frame. -/
private theorem frame_eq {T₁ T₂ : MetricFrame J W 4} {e : OpenPartialHomeomorph W W}
    (h : T₁.IsIdentification T₂ e) (he : EqOn e id e.source) (i : Fin 4) {p : W}
    (hp : p ∈ e.source) : T₁.frame i p = T₂.frame i p := by
  have h1 := h.mfderiv_frame i p hp
  have h2 : e =ᶠ[𝓝 p] id := he.eventuallyEq_of_mem (e.open_source.mem_nhds hp)
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  exact h1.trans (congrArg (fun q => (T₂.frame i q : G)) (he hp))

omit [ChartedSpace H M] [ChartedSpace K W] in
private theorem target_subtypeRestr (hM : Nonempty (⟨j.source, j.open_source⟩ : Opens M)) :
    (j.subtypeRestr hM).target = j.target := by
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    Opens.openPartialHomeomorphSubtypeCoe_target]
  exact inter_eq_left.2 fun y hy => j.map_target hy

omit [ChartedSpace H M] [ChartedSpace K W] in
/-- A function on the part of a manifold which is carried over. -/
private theorem pushFun_subtypeRestr (hM : Nonempty (⟨j.source, j.open_source⟩ : Opens M))
    {X : Type*} (c : X) (f : M → X) :
    pushFun (j.subtypeRestr hM) c (fun x => f x) = pushFun j c f := by
  funext p
  have ht := target_subtypeRestr hM
  by_cases hp : p ∈ j.target
  · rw [pushFun_of_mem _ _ hp, pushFun_of_mem _ _ (ht ▸ hp)]
    exact congrArg f (j.subtypeRestr_symm_apply hM (ht ▸ hp))
  · exact (if_neg (ht ▸ hp)).trans (if_neg hp).symm

omit [ChartedSpace H M] [ChartedSpace K W] in
private theorem inter_subtypeRestr (hM : Nonempty (⟨j.source, j.open_source⟩ : Opens M))
    (s : Set M) : (j.subtypeRestr hM).target ∩ (j.subtypeRestr hM).symm ⁻¹' (Subtype.val ⁻¹' s) =
      j.target ∩ j.symm ⁻¹' s := by
  rw [target_subtypeRestr hM]
  exact Set.ext fun p => and_congr_right fun hp => iff_of_eq
    (congrArg (· ∈ s) (j.subtypeRestr_symm_apply hM ((target_subtypeRestr hM).ge hp)))

omit [FiniteDimensional ℝ G] in
/-- The union of the parts of the pieces which are used is the same metric. -/
private theorem union_pull (h : T.IsUnion J T' j j')
    (hM : Nonempty (⟨j.source, j.open_source⟩ : Opens M))
    (hM' : Nonempty (⟨j'.source, j'.open_source⟩ : Opens M')) :
    ∃ h₀ : (T.pull (isLocalDiffeomorph_subtype_val ⟨j.source, j.open_source⟩)).IsUnion J
      (T'.pull (isLocalDiffeomorph_subtype_val ⟨j'.source, j'.open_source⟩)) (j.subtypeRestr hM)
      (j'.subtypeRestr hM'), h₀.union = h.union := by
  have hU := (T.isIdentification_pull (isLocalDiffeomorph_subtype_val ⟨j.source, j.open_source⟩)
    (e := Opens.openPartialHomeomorphSubtypeCoe _ hM) fun _ _ => rfl).trivial (V := ℝ)
  have hU' := (T'.isIdentification_pull
    (isLocalDiffeomorph_subtype_val ⟨j'.source, j'.open_source⟩)
    (e := Opens.openPartialHomeomorphSubtypeCoe _ hM') fun _ _ => rfl).trivial (V := ℝ)
  have h1 := hU.trans h.isIdentification_left.trivial
  have h1' := hU'.trans h.isIdentification_right.trivial
  have h₀ : (T.pull (isLocalDiffeomorph_subtype_val ⟨j.source, j.open_source⟩)).IsUnion J
      (T'.pull (isLocalDiffeomorph_subtype_val ⟨j'.source, j'.open_source⟩)) (j.subtypeRestr hM)
      (j'.subtypeRestr hM') := by
    refine ⟨h1.contMDiffOn, h1.contMDiffOn_symm, h1'.contMDiffOn, h1'.contMDiffOn_symm, ?_, ?_⟩
    · rw [target_subtypeRestr, target_subtypeRestr, h.union_target]
    · have h2 := (hU.trans (h.isIdentification.trivial.trans hU'.symm)).toIsIdentification
      rwa [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.subtypeRestr_def,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc j]
  refine ⟨h₀, ?_⟩
  have hf : h₀.union.frame = h.union.frame := by
    funext i p
    rcases h₀.union_target.ge (mem_univ p) with hp | hp
    · exact frame_eq (h₀.isIdentification_left.trivial.symm.trans h1).toIsIdentification
        (fun y hy => (j.subtypeRestr hM).right_inv hy.1) i
        ⟨hp, (j.subtypeRestr hM).map_target hp⟩
    · exact frame_eq (h₀.isIdentification_right.trivial.symm.trans h1').toIsIdentification
        (fun y hy => (j'.subtypeRestr hM').right_inv hy.1) i
        ⟨hp, (j'.subtypeRestr hM').map_target hp⟩
  unfold MetricFrame.IsUnion.union
  congr 1
  · exact funext (Sum.rec (fun k => inter_subtypeRestr hM (T.source k)) fun k =>
      inter_subtypeRestr hM' (T'.source k))
  · exact funext (Sum.rec (fun k => pushFun_subtypeRestr hM 1 (T.turn k)) fun k =>
      pushFun_subtypeRestr hM' 1 (T'.turn k))

namespace SpincBundle

/-- The case of pieces which are open manifolds of their own. -/
private theorem exists_union_of_univ [T2Space W] [SigmaCompactSpace W] (h : T.IsUnion J T' j j')
    (hj : j.source = univ) (hj' : j'.source = univ) {S : SpincBundle T} {S' : SpincBundle T'}
    (hS : S.IsIso S' (j.trans j'.symm) g) : ∃ (S₁ : SpincBundle h.union) (f : M → ℂ) (f' : M' → ℂ),
      S.IsIso S₁ j f ∧ S'.IsIso S₁ j' f' := by
  have : LocallyCompactSpace K := J.locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace K W
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed J (n := ⊤)
    j.open_target.isClosed_compl j'.open_target.isClosed_compl (disjoint_left.2 fun y h1 h2 =>
      (h.union_target.ge (mem_univ y)).elim h1 h2)
  obtain ⟨θ, hθ, hθp, hθm⟩ := hS.exists_isSmoothAt_form
  set d := j.trans j'.symm with hd
  have hjx (x : M) : x ∈ j.source := hj ▸ mem_univ x
  have hjy (y : M') : y ∈ j'.source := hj' ▸ mem_univ y
  have hds (x : M) : x ∈ d.source ↔ j x ∈ j'.target := ⟨fun h => h.2, fun h => ⟨hjx x, h⟩⟩
  have hdt (y : M') : y ∈ d.target ↔ j' y ∈ j.target := ⟨fun h => h.2, fun h => ⟨hjy y, h⟩⟩
  have hχ (x : M) := χ.contMDiff.contMDiffAt.comp x
    (h.contMDiffOn_left.contMDiffAt (j.open_source.mem_nhds (hjx x)))
  have hχ' (y : M') := χ.contMDiff.contMDiffAt.comp y
    (h.contMDiffOn_right.contMDiffAt (j'.open_source.mem_nhds (hjy y)))
  have ha : (MetricBundle.trivial T ℝ).forms.IsSmooth fun x => (χ (j x) - 1) • θ x := by
    refine MetricBundle.isSmooth_iff.2 fun x => ?_
    by_cases hx : j x ∈ j'.target
    · exact MetricBundle.IsSmoothAt.smul ((hχ x).sub contMDiffAt_const) (hθ x ((hds x).2 hx))
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(j.continuousAt (hjx x)).eventually (nhds_le_nhdsSet hx h1)] with z hz
      rw [hz, sub_self, zero_smul]
      rfl
  have ha' : (MetricBundle.trivial T' ℝ).forms.IsSmooth fun y => χ (j' y) • θ (d.symm y) := by
    refine MetricBundle.isSmooth_iff.2 fun y => ?_
    by_cases hy : j' y ∈ j.target
    · refine MetricBundle.IsSmoothAt.smul (hχ' y) ?_
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ d.source, d x = y :=
        ⟨d.symm y, d.map_target ((hdt y).2 hy), d.right_inv ((hdt y).2 hy)⟩
      refine ((hS.toIsIdentification.trivial (V := ℝ)).forms.isSmoothAt_comp_iff hx).1
        ((hθ x hx).congr_of_eventuallyEq ?_)
      filter_upwards [d.open_source.mem_nhds hx] with z hz
      exact congrArg θ (d.left_inv hz)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [(j'.continuousAt (hjy y)).eventually (nhds_le_nhdsSet hy h0)] with z hz
      rw [hz, zero_smul]
      rfl
  obtain ⟨f, hfm, hf1, hfO, -⟩ := hS.exists_measurable d.open_target subset_rfl
  have hS' : (S.twist ha).IsIso S' d g := ⟨hS.1, hS.2, hS.3⟩
  have h2 (c : ℝ) (p q : ℍ[ℝ]) (x : M) (i : Fin 4) :
      phase (g x) (p + θ x i • phase Complex.I q) + (c • θ x) i • phase Complex.I (phase (g x) q) =
        phase (g x) (p + (θ x + c • θ x) i • phase Complex.I q) := by
    rw [phase_comm Complex.I, PiLp.add_apply, add_smul, ← add_assoc]
    simp only [map_add, map_smul]
  have h3 := hS'.isIdentification_twist (θ := fun x => θ x + (χ (j x) - 1) • θ x)
    (fun φ x hx hφ i => ?_) (fun φ x hx hφ i => ?_) hf1 hfm ha' (fun x hx => ?_) fun x hx => ?_
  · have hl := (isIso_union_left h h3.1 h3.2)
    have hr := (S'.isIso_rephase hf1 hfm).symm.trans
      (⟨(isIso_union_right h h3.1 h3.2).1, (isIso_union_right h h3.1 h3.2).2,
        (isIso_union_right h h3.1 h3.2).3⟩ : (S'.rephase hf1 hfm).IsIso _ j' 1)
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at hr
    exact ⟨_, _, _, ⟨hl.1, hl.2, hl.3⟩, hr⟩
  · rw [plus_deriv_twist, covariant, hθp φ x hx hφ, h2]
  · have h4 := MetricBundle.deriv_twist (MetricBundle.isSkewForm_smul S.isParallel_minus
      inner_phase_I ha) i (fun y => phase (g y) (φ (d y))) x
    rw [hθm φ x hx hφ] at h4
    exact h4.trans (h2 _ _ _ _ _)
  · rw [hfO _ (d.map_source hx), d.left_inv hx]
  · have h4 : j' (d x) = j x := j'.right_inv ((hds x).1 hx)
    rw [h4, d.left_inv hx, sub_smul, one_smul, add_sub_cancel]

/-- An isomorphism of the part of a piece which is used. -/
private theorem isIso_of_pull {T₁ : MetricFrame J W 4} (h : T.IsIdentification T₁ j)
    (hM : Nonempty (⟨j.source, j.open_source⟩ : Opens M)) {S : SpincBundle T} {S₁ : SpincBundle T₁}
    {f : (⟨j.source, j.open_source⟩ : Opens M) → ℂ}
    (hS : (S.pull (isLocalDiffeomorph_subtype_val ⟨j.source, j.open_source⟩)).IsIso S₁
      (j.subtypeRestr hM) f) : ∃ f, S.IsIso S₁ j f := by
  let i := Opens.openPartialHomeomorphSubtypeCoe ⟨j.source, j.open_source⟩ hM
  have hi (z : (⟨j.source, j.open_source⟩ : Opens M)) : i.symm z = z := i.left_inv (mem_univ z)
  have hs (x) (hx : x ∈ j.source) :
      (⟨x, hx⟩ : (⟨j.source, j.open_source⟩ : Opens M)) ∈ (j.subtypeRestr hM).source :=
    ⟨mem_univ _, hx⟩
  refine ⟨fun y => f (i.symm y), isIso_of_forall h (fun x hx => ?_) fun x hx => ?_⟩
  · exact (congrArg (fun z => ‖f z‖) (hi ⟨x, hx⟩)).trans (hS.norm_eq_one _ (hs x hx))
  · obtain ⟨ψ, hψ, h1, -⟩ := S₁.plus.exists_isSmoothAt_eq (k := T₁.index (j x)) (z := j x) 1
    have hψ := hψ _ (T₁.mem_source_index _)
    have h2 := S.plus.isIdentification_pull
      (isLocalDiffeomorph_subtype_val ⟨j.source, j.open_source⟩) (e := i) fun _ _ => rfl
    exact ⟨ψ, hψ, .of_forall fun y => (h1 y).trans norm_one,
      (h2.isSmoothAt_comp_iff (f := fun y => phase (f (i.symm y)) (ψ (j y))) (mem_univ ⟨x, hx⟩)).1
        (((hS.isSmoothAt_iff ψ _ (hs x hx)).2 hψ).congr_of_eventuallyEq
          (.of_forall fun z => congrArg (fun z' => phase (f z') (ψ (j z))) (hi z)))⟩

/-- **Gluing.**  Spin-c structures on the pieces of a union which are isomorphic on the overlap are
isomorphic to the parts of one on the union. -/
theorem exists_union [T2Space W] [SigmaCompactSpace W] (h : T.IsUnion J T' j j')
    {S : SpincBundle T} {S' : SpincBundle T'} (hS : S.IsIso S' (j.trans j'.symm) g) :
    ∃ (S₁ : SpincBundle h.union) (f : M → ℂ) (f' : M' → ℂ),
      S.IsIso S₁ j f ∧ S'.IsIso S₁ j' f' := by
  by_cases hd : (j.trans j'.symm).source = ∅
  · have h1 {F : MetricBundle T ℍ[ℝ]} {F' : MetricBundle T' ℍ[ℝ]} :
        F.IsIdentification F' (j.trans j'.symm) :=
      MetricBundle.isIdentification_of_forall h.isIdentification fun φ x hx => (hd.le hx).elim
    exact ⟨S.union h S' h1 h1, 1, 1, isIso_union_left h h1 h1, isIso_union_right h h1 h1⟩
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hd
  obtain ⟨h₀, he⟩ := union_pull h ⟨x, hx.1⟩ ⟨j'.symm (j x), j'.map_target hx.2⟩
  have hp := S.isIso_pull (isLocalDiffeomorph_subtype_val ⟨j.source, j.open_source⟩)
    (e := Opens.openPartialHomeomorphSubtypeCoe _ ⟨x, hx.1⟩) fun _ _ => rfl
  have hp' := S'.isIso_pull (isLocalDiffeomorph_subtype_val ⟨j'.source, j'.open_source⟩)
    (e := Opens.openPartialHomeomorphSubtypeCoe _ ⟨j'.symm (j x), j'.map_target hx.2⟩) fun _ _ =>
      rfl
  have h1 := hp.trans (hS.trans hp'.symm)
  rw [OpenPartialHomeomorph.trans_assoc j, ← OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    ← OpenPartialHomeomorph.trans_assoc] at h1
  obtain ⟨S₁, f, f', h2, h3⟩ := exists_union_of_univ h₀ (by simp) (by simp) h1
  rw [← he]
  obtain ⟨F, hF⟩ := isIso_of_pull (he ▸ h.isIdentification_left) _ h2
  obtain ⟨F', hF'⟩ := isIso_of_pull (he ▸ h.isIdentification_right) _ h3
  exact ⟨S₁, F, F', hF, hF'⟩

end SpincBundle

end FurtherProofs.MonopoleKnot
