/-
The closed four-manifold which is pasted crosswise from two given ones.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.FourModel
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union

/-!
# The manifold pasted crosswise

A manifold consists of the lower part of one manifold and of the upper part of another one.  Then
the two other parts can be pasted together as well, with their metrics and bundles.  If they are
compact, the new manifold is closed.

## Main results

* `FurtherProofs.InstantonKnot.exists_openPartialHomeomorph_of_span`: two manifolds with a common
  open piece are partially diffeomorphic.
* `FurtherProofs.InstantonKnot.exists_glued`: two parts glued along their necks.
* `FurtherProofs.InstantonKnot.exists_isBundlePasting`: the closed four-manifold.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology Manifold Module
open BordismPresentation.Signature (OverFour)
open TopologicalSpace (Opens)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Two manifolds with a common open piece are partially diffeomorphic. -/
theorem exists_openPartialHomeomorph_of_span {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {J : ModelWithCorners ℝ E'' H''} {A M N : Type*} [TopologicalSpace A] [ChartedSpace H'' A]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] [Nonempty A]
    {i : A → M} {j : A → N} (hi : Injective i) (hj : Injective j) (hi' : IsLocalDiffeomorph J I ∞ i)
    (hj' : IsLocalDiffeomorph J I' ∞ j) :
    ∃ e : OpenPartialHomeomorph M N, e.source = range i ∧ e.target = range j ∧
      (∀ a, e (i a) = j a) ∧ ContMDiffOn I I' ∞ e e.source ∧
      ContMDiffOn I' I ∞ e.symm e.target := by
  have h1 := hi'.isLocalHomeomorph.isOpenEmbedding_of_injective hi
  have h2 := hj'.isLocalHomeomorph.isOpenEmbedding_of_injective hj
  set e := (h1.toOpenPartialHomeomorph i).symm.trans (h2.toOpenPartialHomeomorph j)
  have hs : e.source = range i := by simp [e]
  have ht : e.target = range j := by simp [e]
  have he (a : A) : e (i a) = j a := congrArg j
    ((h1.toOpenPartialHomeomorph i).left_inv (mem_univ a))
  have he' (a : A) : e.symm (j a) = i a := by
    rw [← he, e.left_inv (hs.ge (mem_range_self a))]
  refine ⟨e, hs, ht, he, ?_, ?_⟩
  · rw [hs]
    rintro _ ⟨a, rfl⟩
    exact (isLocalDiffeomorphAt_of_eventually_comp_eq (hi' a) (hj' a)
      (Eventually.of_forall he)).contMDiffAt.contMDiffWithinAt
  · rw [ht]
    rintro _ ⟨a, rfl⟩
    exact (isLocalDiffeomorphAt_of_eventually_comp_eq (hj' a) (hi' a)
      (Eventually.of_forall he')).contMDiffAt.contMDiffWithinAt

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  [IsManifold I₁ ∞ N₁]
  {E₃ : Type} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {H₃ : Type} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃} [I₃.Boundaryless]
  {N₃ : Type} [TopologicalSpace N₃] [ChartedSpace H₃ N₃] [IsManifold I₃ ∞ N₃] [T2Space N₃]
  [SecondCountableTopology N₃]
  {N₄ : Type} [TopologicalSpace N₄] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N₄]
  [IsManifold (𝓡 4) ∞ N₄] [T2Space N₄] [SecondCountableTopology N₄]
  {h₁ : N₁ → ℝ} {h₃ : N₃ → ℝ} {h₄ : N₄ → ℝ}

/-- The part of a manifold below `1` and the part of another one above `-1`, glued along their
necks. -/
theorem exists_glued (hE : finrank ℝ E₃ = 4) {e : OpenPartialHomeomorph N₄ N₃}
    (he : ContMDiffOn (𝓡 4) I₃ ∞ e e.source) (he' : ContMDiffOn I₃ (𝓡 4) ∞ e.symm e.target)
    (hs : e.source = {y | |h₄ y| < 1}) (ht : e.target = {x | |h₃ x| < 1})
    (hh : ∀ y, |h₄ y| < 1 → h₃ (e y) = h₄ y)
    (c₃ : ContMDiff I₃ 𝓘(ℝ) ∞ h₃) (c₄ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ h₄)
    (k₃ : IsCompact {x | -(1 / 2) ≤ h₃ x}) (k₄ : IsCompact {x | h₄ x ≤ 1 / 2})
    (hn : ∃ y, |h₄ y| < 1) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Z)
      (h₂ : Z → ℝ) (j₄ : OpenPartialHomeomorph N₄ Z) (j₃ : OpenPartialHomeomorph N₃ Z),
      IsManifold (𝓡 4) ∞ Z ∧ T2Space Z ∧ CompactSpace Z ∧ SecondCountableTopology Z ∧
      ContMDiff (𝓡 4) 𝓘(ℝ) ∞ h₂ ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ j₄ j₄.source ∧ ContMDiffOn (𝓡 4) (𝓡 4) ∞ j₄.symm j₄.target ∧
      ContMDiffOn I₃ (𝓡 4) ∞ j₃ j₃.source ∧ ContMDiffOn (𝓡 4) I₃ ∞ j₃.symm j₃.target ∧
      IsLowerPart j₄ h₄ h₂ ∧ IsLowerPart j₃ (fun x => -h₃ x) (fun x => -h₂ x) ∧
      ∀ y, |h₄ y| < 1 → j₃ (e y) = j₄ y := by
  let M : Opens N₄ := ⟨{y | h₄ y < 1}, isOpen_lt c₄.continuous continuous_const⟩
  let N : Opens N₃ := ⟨{x | -1 < h₃ x}, isOpen_lt continuous_const c₃.continuous⟩
  let A : Opens N₄ := ⟨{y | |h₄ y| < 1}, isOpen_lt c₄.continuous.abs continuous_const⟩
  let d := OverFour.diffeomorph I₃ hE N
  obtain ⟨y₀, hy₀⟩ := hn
  have : Nonempty A := ⟨⟨y₀, hy₀⟩⟩
  have hA' (a : A) : |h₄ a| < 1 := a.2
  have hAM (a : A) : (a : N₄) ∈ M := show h₄ a < 1 from (abs_lt.1 (hA' a)).2
  have hAN (a : A) : e a ∈ N := show -1 < h₃ (e a) from
    (abs_lt.1 (hA' a)).1.trans_eq (hh a (hA' a)).symm
  have : Nonempty M := ⟨⟨y₀, hAM ⟨y₀, hy₀⟩⟩⟩
  have : Nonempty N := ⟨⟨e y₀, hAN ⟨y₀, hy₀⟩⟩⟩
  have hA (a : A) : (a : N₄) ∈ e.source := hs.ge (hA' a)
  let i : A → M := fun a => ⟨a.1, hAM a⟩
  let k : A → N := fun a => ⟨e a.1, hAN a⟩
  have l1 : IsLocalDiffeomorph (𝓡 4) I₃ ∞ fun a : A => e a := fun a =>
    (isLocalDiffeomorph_subtype_val A a).comp _ _ ⟨⟨e.toPartialEquiv, e.open_source,
      e.open_target, he, he'⟩, hA a, eqOn_refl _ _⟩
  obtain ⟨φ, hφs, hφt, hφ, c1, c2⟩ := exists_openPartialHomeomorph_of_span (i := i) (j := d ∘ k)
    (fun a b hab => Subtype.ext (congrArg (Subtype.val : M → N₄) hab))
    (fun a b hab => Subtype.ext (e.injOn (hA a) (hA b) (congrArg Subtype.val (d.injective hab))))
    (isLocalDiffeomorph_codRestrict_opens (isLocalDiffeomorph_subtype_val A) M hAM)
    (fun a => (isLocalDiffeomorph_codRestrict_opens l1 N hAN a).comp _ _ (d.isLocalDiffeomorph _))
  let D : OpenGluing M (OverFour I₃ hE N) :=
    { U := ⟨φ.source, φ.open_source⟩
      V := ⟨φ.target, φ.open_target⟩
      σ := φ
      τ := φ.symm
      σ_mem := fun _ => φ.map_source
      τ_mem := fun _ => φ.map_target
      τ_σ := fun _ => φ.left_inv
      σ_τ := fun _ => φ.right_inv
      continuousOn_σ := φ.continuousOn
      continuousOn_τ := φ.continuousOn_symm }
  have hD : D.IsSmooth (𝓡 4) ∞ := ⟨fun x hx => c1.contMDiffAt (φ.open_source.mem_nhds hx),
    fun y hy => c2.contMDiffAt (φ.open_target.mem_nhds hy)⟩
  have hU (x : M) : x ∈ D.U ↔ -1 < h₄ x := by
    rw [← SetLike.mem_coe]
    show x ∈ φ.source ↔ _
    rw [hφs]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (abs_lt.1 (hA' a)).1, fun hx => ⟨⟨x, abs_lt.2 ⟨hx, x.2⟩⟩, rfl⟩⟩
  have hσ (a : A) : D.σ (i a) = d (k a) := hφ a
  let f₂ : OverFour I₃ hE N → ℝ := fun x => h₃ (d.symm x)
  have hf (x : M) (hx : x ∈ D.U) : h₄ x = f₂ (D.σ x) := by
    obtain ⟨a, rfl⟩ := hφs.le hx
    rw [hσ]
    show h₄ a = h₃ (d.symm (d (k a)))
    rw [d.symm_apply_apply]
    exact (hh a (hA' a)).symm
  have hV (y : OverFour I₃ hE N) : f₂ y < 1 → y ∈ D.V := fun hy => by
    have h1 : -1 < f₂ y := (d.symm y).2
    have h2 : (d.symm y : N₃) ∈ e.target := ht.ge (abs_lt.2 ⟨h1, hy⟩)
    refine hφt.ge ⟨⟨e.symm (d.symm y), hs.le (e.map_target h2)⟩, ?_⟩
    exact (congrArg d (Subtype.ext (e.right_inv h2))).trans (d.apply_symm_apply y)
  let h₂ : D.Space → ℝ := D.desc (fun x => h₄ x) f₂
  have hr (x : N) : h₂ (D.inr (d x)) = h₃ x := by
    show D.desc _ _ _ = _
    rw [D.desc_inr hf]
    show h₃ (d.symm (d x)) = h₃ x
    rw [d.symm_apply_apply]
  have := OpenGluing.isManifold hD
  obtain ⟨j₄, h4s, h4t, h4, c3, c4⟩ := exists_openPartialHomeomorph_of_span (I := 𝓡 4) (I' := 𝓡 4)
    (i := (Subtype.val : M → N₄)) (j := D.inl) Subtype.val_injective D.inl_injective
    (isLocalDiffeomorph_subtype_val M) (OpenGluing.isLocalDiffeomorphAt_inl hD)
  obtain ⟨j₃, h3s, h3t, h3, c5, c6⟩ := exists_openPartialHomeomorph_of_span (I := I₃) (I' := 𝓡 4)
    (i := (Subtype.val : N → N₃)) (j := fun x => D.inr (d x)) Subtype.val_injective
    (D.inr_injective.comp d.injective) (isLocalDiffeomorph_subtype_val N)
    fun x => (d.isLocalDiffeomorph x).comp _ _ (OpenGluing.isLocalDiffeomorphAt_inr hD _)
  refine ⟨D.Space, inferInstance, inferInstance, h₂, j₄, j₃, this, ?_, ?_, ?_, ?_, c3, c4, c5, c6,
    ?_, ?_, fun y hy => ?_⟩
  · have : T2Space (OverFour I₃ hE N) := d.toHomeomorph.symm.isEmbedding.t2Space
    refine D.t2Space fun x y hx hy => ⟨{x | h₄ x < 0}, {y | 0 < f₂ y}, ?_, ?_, ?_, ?_, ?_⟩
    · exact isOpen_lt (c₄.continuous.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt continuous_const
        ((c₃.continuous.comp continuous_subtype_val).comp d.symm.continuous)
    · exact (not_lt.1 ((hU x).not.1 hx)).trans_lt (by norm_num)
    · exact one_pos.trans_le (not_lt.1 fun h => hy (hV y h))
    · intro x hx hx' h
      have hx1 : h₄ x < 0 := hx
      have hx2 : 0 < f₂ (D.σ x) := h
      rw [← hf x hx'] at hx2
      exact lt_asymm hx1 hx2
  · have h1 : IsCompact {x : M | h₄ x ≤ 1 / 2} := IsInducing.subtypeVal.isCompact_preimage' k₄
      fun x (hx : h₄ x ≤ 1 / 2) => ⟨⟨x, show h₄ x < 1 by linarith⟩, rfl⟩
    have h2 : IsCompact {x : N | -(1 / 2) ≤ h₃ x} := IsInducing.subtypeVal.isCompact_preimage' k₃
      fun x (hx : -(1 / 2) ≤ h₃ x) => ⟨⟨x, show -1 < h₃ x by linarith⟩, rfl⟩
    refine D.compactSpace h1 (h2.image d.continuous) (fun x => ?_) fun y => ?_
    · refine (le_or_gt (h₄ x) (1 / 2)).imp id fun hx => ?_
      have h3 := (hU x).2 (lt_trans (by norm_num) hx)
      refine ⟨h3, d.symm (D.σ x), ?_, d.apply_symm_apply _⟩
      have h4 : -(1 / 2) < f₂ (D.σ x) := (hf x h3).symm ▸ lt_trans (by norm_num) hx
      exact le_of_lt h4
    · refine (le_or_gt (-(1 / 2)) (f₂ y)).imp (fun hy => ⟨d.symm y, hy, d.apply_symm_apply y⟩)
        fun hy => ?_
      have h3 := hV y (lt_trans hy (by norm_num))
      have h4 : h₄ (D.τ y) = f₂ y := (hf _ (D.τ_mem y h3)).trans (congrArg f₂ (D.σ_τ y h3))
      exact ⟨h3, (h4.trans_lt (lt_trans hy (by norm_num))).le⟩
  · have : SecondCountableTopology (OverFour I₃ hE N) := d.toHomeomorph.secondCountableTopology
    exact D.secondCountableTopology
  · exact OpenGluing.contMDiff_desc hD hf (c₄.comp contMDiff_subtype_val)
      ((c₃.comp contMDiff_subtype_val).comp d.symm.contMDiff)
  · refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [h4s, Subtype.range_coe]
      rfl
    · rw [h4t]
      refine subset_antisymm (range_subset_iff.2 fun x => x.2) fun z hz => ?_
      obtain ⟨x | y, rfl⟩ := D.surjective_proj z
      · exact ⟨x, rfl⟩
      · have h5 : f₂ y < 1 := (D.desc_inr hf y).symm.trans_lt hz
        exact ⟨D.τ y, (D.inr_of_mem (hV y h5)).symm⟩
    · exact congrArg h₂ (h4 ⟨x, hx⟩)
  · refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [h3s, Subtype.range_coe]
      exact Set.ext fun x => neg_lt (a := 1) (b := h₃ x)
    · rw [h3t]
      refine subset_antisymm (range_subset_iff.2 fun x => ?_) fun z hz => ?_
      · exact neg_lt.1 (x.2.trans_eq (hr x).symm)
      · obtain ⟨x | y, rfl⟩ := D.surjective_proj z
        · have h5 : -1 < h₄ x := neg_lt.1 hz
          refine ⟨d.symm (D.σ x), ?_⟩
          exact (congrArg D.inr (d.apply_symm_apply _)).trans (D.inr_σ ((hU x).2 h5))
        · exact ⟨d.symm y, congrArg D.inr (d.apply_symm_apply y)⟩
    · exact congrArg Neg.neg ((congrArg h₂ (h3 ⟨x, neg_lt.1 hx⟩)).trans (hr _))
  · rw [h4 (i ⟨y, hy⟩), h3 (k ⟨y, hy⟩), ← hσ]
    exact D.inr_σ (hφs.ge (mem_range_self _))

variable {T₁ : MetricFrame I₁ N₁ 4} {T₃ : MetricFrame I₃ N₃ 4} {T₄ : MetricFrame (𝓡 4) N₄ 4}
  {F₁ : QuaternionBundle T₁} {F₃ : QuaternionBundle T₃} {F₄ : QuaternionBundle T₄}
  {lower₁₃ : OpenPartialHomeomorph N₁ N₃} {upper₁₄ : OpenPartialHomeomorph N₁ N₄}

/-- **The manifold pasted crosswise.**  The first manifold consists of the lower part of the third
one and of the upper part of the fourth one.  If the two other parts are compact, they can be pasted
to a closed manifold with a bundle. -/
theorem exists_isBundlePasting (h₁₃ : IsLowerPart lower₁₃ h₁ h₃)
    (h₁₄ : IsLowerPart upper₁₄ (fun x => -h₁ x) fun x => -h₄ x)
    (i₁₃ : F₁.IsIdentification F₃.toMetricBundle lower₁₃)
    (i₁₄ : F₁.IsIdentification F₄.toMetricBundle upper₁₄) (c₁ : ContMDiff I₁ 𝓘(ℝ) ∞ h₁)
    (c₃ : ContMDiff I₃ 𝓘(ℝ) ∞ h₃) (c₄ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ h₄)
    (k₃ : IsCompact {x | -(1 / 2) ≤ h₃ x}) (k₄ : IsCompact {x | h₄ x ≤ 1 / 2})
    (h : ∃ x, |h₁ x| < 1) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Z)
      (_ : IsManifold (𝓡 4) ∞ Z) (T₂ : MetricFrame (𝓡 4) Z 4) (F₂ : QuaternionBundle T₂)
      (h₂ : Z → ℝ) (lower₂₄ : OpenPartialHomeomorph Z N₄) (upper₂₃ : OpenPartialHomeomorph Z N₃),
      T2Space Z ∧ CompactSpace Z ∧ SecondCountableTopology Z ∧
      IsBundlePasting F₁.toMetricBundle F₂.toMetricBundle F₃.toMetricBundle F₄.toMetricBundle
        h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃ := by
  obtain ⟨x₀, hx₀⟩ := h
  have h4 (x : N₁) (hx : -1 < h₁ x) : h₄ (upper₁₄ x) = h₁ x :=
    neg_injective (h₁₄.apply_eq x (neg_lt.1 hx))
  have h4' (y : N₄) (hy : -1 < h₄ y) : h₁ (upper₁₄.symm y) = h₄ y :=
    neg_injective (h₁₄.symm.apply_eq y (neg_lt.1 hy))
  have m4 (y : N₄) (hy : -1 < h₄ y) : y ∈ upper₁₄.target := h₁₄.target_eq.ge (neg_lt.1 hy)
  have m1 (x : N₁) (hx : h₁ x < 1) : x ∈ lower₁₃.source := h₁₃.source_eq.ge hx
  set e := upper₁₄.symm.trans lower₁₃
  have i₄₃ : F₄.IsIdentification F₃.toMetricBundle e := i₁₄.symm.trans i₁₃
  have hE : finrank ℝ E₃ = 4 := (finrank_eq_card_basis ((T₃.isLocalFrameOn
    (T₃.index (lower₁₃ x₀))).toBasisAt (T₃.mem_source_index _))).trans (Fintype.card_fin 4)
  have hs : e.source = {y | |h₄ y| < 1} := by
    ext y
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, h₁₄.target_eq,
      h₁₃.source_eq]
    refine ⟨fun ⟨hy, hy'⟩ => ?_, fun (hy : |h₄ y| < 1) => ?_⟩
    · have hy1 : -1 < h₄ y := neg_lt.1 hy
      exact abs_lt.2 ⟨hy1, (h4' y hy1).symm.trans_lt hy'⟩
    · obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
      exact ⟨neg_lt.1 hy1, (h4' y hy1).trans_lt hy2⟩
  have hh (y : N₄) (hy : |h₄ y| < 1) : h₃ (e y) = h₄ y := by
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    exact (h₁₃.apply_eq _ ((h4' y hy1).trans_lt hy2)).trans (h4' y hy1)
  have ht : e.target = {x | |h₃ x| < 1} := by
    refine subset_antisymm (fun x hx => ?_) fun x (hx : |h₃ x| < 1) => ?_
    · have h1 := hh _ (hs.le (e.map_target hx))
      rw [e.right_inv hx] at h1
      exact (congrArg abs h1).trans_lt (hs.le (e.map_target hx))
    · obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
      have h1 : h₁ (lower₁₃.symm x) = h₃ x := h₁₃.symm.apply_eq x hx2
      refine ⟨h₁₃.target_eq.ge hx2, h₁₄.source_eq.ge ?_⟩
      exact neg_lt.1 (hx1.trans_eq h1.symm)
  obtain ⟨Z, _, _, h₂, j₄, j₃, _, hZ, hZ', hZ'', c₂, c4, c4', c3, c3', l4, l3, hj⟩ :=
    exists_glued hE i₄₃.contMDiffOn i₄₃.contMDiffOn_symm hs ht hh c₃ c₄ k₃ k₄
      ⟨upper₁₄ x₀, (congrArg abs (h4 x₀ (abs_lt.1 hx₀).1)).trans_lt hx₀⟩
  have hj' (y : N₄) (hy : |h₄ y| < 1) : j₃.symm (j₄ y) = e y := by
    rw [← hj y hy]
    exact j₃.left_inv (l3.source_eq.ge (neg_lt.1 ((abs_lt.1 hy).1.trans_eq (hh y hy).symm)))
  have he : j₄.trans j₃.symm ≈ e := by
    have h1 : (j₄.trans j₃.symm).source = e.source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, l4.source_eq,
        l3.target_eq, hs]
      ext y
      refine ⟨fun ⟨hy, hy'⟩ => ?_, fun (hy : |h₄ y| < 1) => ?_⟩
      · have hy1 : -1 < h₂ (j₄ y) := neg_lt.1 hy'
        exact abs_lt.2 ⟨hy1.trans_eq (l4.apply_eq y hy), hy⟩
      · obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
        exact ⟨hy2, neg_lt.1 (hy1.trans_eq (l4.apply_eq y hy2).symm)⟩
    exact ⟨h1, fun y hy => hj' y (hs.le (h1.le hy))⟩
  have hF := i₄₃.of_eqOnSource he
  have hU : T₄.IsUnion (𝓡 4) T₃ j₄ j₃ := by
    refine ⟨c4, c4', c3, c3', eq_univ_of_forall fun z => ?_, hF.toIsIdentification⟩
    rw [l4.target_eq, l3.target_eq]
    exact (lt_or_ge (h₂ z) 1).imp id fun hz => neg_lt.1 (lt_of_lt_of_le (by norm_num) hz)
  refine ⟨Z, inferInstance, inferInstance, inferInstance, hU.union, F₄.union hU F₃ hF, h₂, j₄.symm,
    j₃.symm, hZ, hZ', hZ'',
    { isLowerPart₁₃ := h₁₃
      isLowerPart₂₄ := l4.symm
      isLowerPart₁₄ := h₁₄
      isLowerPart₂₃ := l3.symm
      eq_iff := fun x y hx hy => ?_
      isIdentification₁₃ := i₁₃
      isIdentification₂₄ := (MetricBundle.isIdentification_union_left hU hF).symm
      isIdentification₁₄ := i₁₄
      isIdentification₂₃ := (MetricBundle.isIdentification_union_right hU hF).symm
      contMDiff₁ := c₁
      contMDiff₂ := c₂
      contMDiff₃ := c₃
      contMDiff₄ := c₄
      isCompact₁ := ?_
      isCompact₂ := (isClosed_le c₂.continuous.abs continuous_const).isCompact }⟩
  · obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    obtain ⟨a, ha, rfl⟩ : ∃ a, |h₄ a| < 1 ∧ j₄ a = y := ⟨j₄.symm y,
      (congrArg abs (l4.symm.apply_eq y hy2)).trans_lt hy, j₄.right_inv (l4.target_eq.ge hy2)⟩
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
    rw [hj' a ha, j₄.left_inv (l4.source_eq.ge ha2)]
    constructor
    · intro h
      rw [lower₁₃.injOn (m1 x hx2) (m1 _ ((h4' a ha1).trans_lt ha2)) h,
        upper₁₄.right_inv (m4 a ha1)]
    · rintro rfl
      exact (congrArg lower₁₃ (upper₁₄.left_inv (h₁₄.source_eq.ge (neg_lt.1 hx1)))).symm
  · have h1 : IsCompact {x | |h₃ x| ≤ 1 / 2} := k₃.of_isClosed_subset
      (isClosed_le c₃.continuous.abs continuous_const) fun x (hx : |h₃ x| ≤ 1 / 2) =>
        show -(1 / 2) ≤ h₃ x from (abs_le.1 hx).1
    have h2 (x : N₃) (hx : |h₃ x| ≤ 1 / 2) : h₃ x < 1 := (abs_le.1 hx).2.trans_lt (by norm_num)
    refine (h1.image_of_continuousOn (lower₁₃.continuousOn_symm.mono fun x hx =>
      h₁₃.target_eq.ge (h2 x hx))).of_isClosed_subset
        (isClosed_le c₁.continuous.abs continuous_const) fun x hx => ?_
    have h3 : h₁ x < 1 := (abs_le.1 hx).2.trans_lt (by norm_num)
    exact ⟨lower₁₃ x, (congrArg abs (h₁₃.apply_eq x h3)).trans_le hx, lower₁₃.left_inv (m1 x h3)⟩

end FurtherProofs.InstantonKnot
