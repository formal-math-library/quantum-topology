/-
The change of a foliation near a minimal set to a confoliation.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFlat
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.LeafHeights
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TubeExists
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Twisting

/-!
# Confoliations near a leaf loop

Let the holonomy along a loop in a leaf move points near the loop.  Then the form of the foliation
is changed near the loop by a small twist, so that its contact volume is non-negative, and positive
in a region that is reached from the leaves near the loop.

## Main results

* `FurtherProofs.TautFoliation.exists_isLocalConfoliation`: the change near one loop.
* `FurtherProofs.TautFoliation.exists_confoliation`: the changes near all minimal sets.
-/

open Filter Manifold Set Topology.Pseudogroup
open scoped ContDiff NNReal Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {F : CodimensionFoliation 3 1 M} {o : Manifold.Orientation (𝓡 3) M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))} {Z : (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M}

/-- The contact volume of the form of a foliation is zero. -/
theorem IsLipschitzFoliation.hasNonnegVolumeAt (hS : IsFlowAtlas F S)
    (h : IsLipschitzFoliation S Z α) (x : M) : HasNonnegVolumeAt o α x := by
  have h1 := (h.isLipschitzAt x).volumeInChart_eq_zero (.of_forall fun y => ?_)
  · intro b _
    filter_upwards [h1] with w hw
    rw [hw]
    exact le_rfl
  obtain ⟨φ, hφ, hy⟩ := hS.exists_mem_source y
  let s : Plane → Plane := fun u => (φ y).1 + u
  let π : Plane → M := fun u => φ.symm (u, (φ y).2)
  have hs0 : s 0 = (φ y).1 := add_zero _
  have hs : ∀ u, HasFDerivAt s (ContinuousLinearMap.id ℝ Plane) u := fun u =>
    (hasFDerivAt_id u).const_add _
  have ht : ∀ᶠ u in 𝓝 (0 : Plane), (s u, (φ y).2) ∈ φ.target := by
    have h2 : Continuous fun u : Plane => (s u, (φ y).2) := by fun_prop
    refine h2.continuousAt.eventually_mem (φ.open_target.mem_nhds ?_)
    rw [hs0]
    exact φ.map_source hy
  have hπ : ∀ u, (s u, (φ y).2) ∈ φ.target → ContMDiffAt 𝓘(ℝ, Plane) (𝓡 3) ∞ π (s u) :=
    fun u hu => h.contMDiffAt_plaque φ hφ _ hu
  have hd : ∀ u, (s u, (φ y).2) ∈ φ.target → ∀ v : Plane,
      (mfderiv 𝓘(ℝ, Plane) (𝓡 3) (π ∘ s) u v : Space3) = mfderiv 𝓘(ℝ, Plane) (𝓡 3) π (s u) v :=
    fun u hu v => DFunLike.congr_fun (((hπ u hu).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
      (hs u).hasMFDerivAt).mfderiv v
  have ht0 := ht.self_of_nhds
  refine ⟨π ∘ s, ?_, ((hπ 0 ht0).comp 0
    (by fun_prop : ContDiff ℝ ∞ s).contMDiff.contMDiffAt).of_le ENat.LEInfty.out, ?_, ?_⟩
  · change φ.symm (s 0, (φ y).2) = y
    rw [hs0]
    exact φ.left_inv hy
  · have h2 : (fun u => (φ ((π ∘ s) u)).1) =ᶠ[𝓝 0] s := by
      filter_upwards [ht] with u hu
      exact congrArg Prod.fst (φ.right_inv hu)
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) ((π ∘ s) 0) :=
      ((h.contMDiffOn_fst φ hφ).contMDiffAt
        (φ.open_source.mem_nhds (φ.map_target ht0))).mdifferentiableAt (by simp)
    have h4 := (h3.hasMFDerivAt.comp 0 (((hπ 0 ht0).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      (hs 0).hasMFDerivAt).mdifferentiableAt.hasMFDerivAt).mfderiv.symm.trans
        (h2.mfderiv_eq.trans (hs 0).hasMFDerivAt.mfderiv)
    intro v v' hv
    exact (DFunLike.congr_fun h4 v).symm.trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Plane)
      (fun x => (φ x).1) ((π ∘ s) 0)) hv).trans (DFunLike.congr_fun h4 v'))
  · filter_upwards [ht] with u hu v
    exact (congrArg (α ((π ∘ s) u)) (funext fun _ => hd u hu v)).trans (h.apply_plaque φ hφ _ hu v)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The leaves in a smaller tube. -/
theorem IsLeafHeight.mono {ε ρ₀ ρ₁ : ℝ} {X : Space3 → M} {L : ℝ≥0} {w : ℝ → ℝ → ℝ → ℝ}
    (h : IsLeafHeight α ε X ρ₀ L w) (h0 : 0 < ρ₁) (h1 : ρ₁ ≤ ρ₀) :
    IsLeafHeight α ε X ρ₁ L w := by
  have h2 : Ioo (-ρ₁) ρ₁ ⊆ Ioo (-ρ₀) ρ₀ := Ioo_subset_Ioo (neg_le_neg h1) h1
  have h3 : Ioo (-ρ₁) (1 + ρ₁) ⊆ Ioo (-ρ₀) (1 + ρ₀) := Ioo_subset_Ioo (neg_le_neg h1) (by gcongr)
  exact ⟨h0, fun t ht y hy l hl => h.mem t (h3 ht) y (h2 hy) l (h2 hl),
    fun t ht y hy l hl => h.contDiffAt t (h3 ht) y (h2 hy) l (h2 hl),
    fun t ht y hy l hl => h.apply_eq_zero t (h3 ht) y (h2 hy) l (h2 hl),
    fun t ht => h.apply_zero t (h3 ht),
    fun t ht y hy l hl => h.eq_self t (h2 ht) y (h2 hy) l (h2 hl),
    h.lipschitzOnWith.mono (prod_mono h3 (prod_mono h2 h2)),
    fun t ht y hy l hl l' hl' => h.sub_le t (h3 ht) y (h2 hy) l (h2 hl) l' (h2 hl')⟩

/-- **A change of a foliation near a leaf loop.**  If the holonomy along a leaf loop moves points of
`K` near the loop, then there is a change of the form of the foliation, in a given neighbourhood of
the loop, to a confoliation with a region of positive volume that is reached from an open set that
meets `K`. -/
theorem exists_isLocalConfoliation [T2Space M] [CompactSpace M] (hS : IsFlowAtlas F S)
    (h : IsLipschitzFoliation S Z α) (hγ : IsLeafLoop S γ) {K : Set M} (hK : MovesNear S K γ)
    (hf : ∃ f : M → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (γ 0) ∧
      ∀ᶠ x in 𝓝 (γ 0), ∀ v : TangentSpace (𝓡 3) x,
        α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (hp : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x)
    {U : Set M} (hU : IsOpen U) (hγU : range γ ⊆ U) : ∃ α₁, IsLocalConfoliation o S α η K U α₁ := by
  obtain ⟨ε, hε, X, hX⟩ := hγ.exists_isTube hS h hf o
  obtain ⟨ρ₁, L, w, hw₁, hne⟩ := hX.exists_isLeafHeight hS h hγ hε hK
  set ρ₀ := min ρ₁ ε
  have hw := hw₁.mono (lt_min hw₁.pos hε) (min_le_left ρ₁ ε)
  obtain ⟨r, ρ, H, g, hF, hr, hρ, -, hH⟩ := hX.exists_isLeafFamily hε h.apply_eq_one hw
  have hr0 := hF.pos
  have hρ0 := hF.pos'
  -- the tube is in `U`
  obtain ⟨δ, hδ, hXU⟩ : ∃ δ > 0, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ y ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ,
      X !₂[t, y, s] ∈ U := by
    have h1 : Continuous fun p : ℝ × ℝ × ℝ => X !₂[p.1, p.2.1, p.2.2] :=
      hX.contMDiff.continuous.comp (by fun_prop)
    obtain ⟨δ, hδ, h2⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).image
      (by fun_prop : Continuous fun t : ℝ => (t, (0 : ℝ), (0 : ℝ)))).exists_thickening_subset_open
        (hU.preimage h1) (by
          rintro _ ⟨t, -, rfl⟩
          exact hγU ⟨t, (hX.apply_axis t).symm⟩)
    refine ⟨δ, hδ, fun t ht y hy s hs => h2 (a := (t, y, s)) ?_⟩
    refine Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ht, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right, dist_zero_right]
    exact max_lt hδ (max_lt (abs_lt.2 hy) (abs_lt.2 hs))
  -- a small twist
  let b : Space3 → Space3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.pullback (𝓡 3) (𝓡 3) (M := Space3) X η
  have hb : Continuous b :=
    ((Manifold.isSmoothForm_self_iff b).1 (hη.pullback hX.contMDiff)).continuous
  have hm : Ioo (-min ε δ) (min ε δ) ⊆ Ioo (-ε) ε :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hgK : ∀ δ > 0, ∃ l, |l| < δ ∧ g l ≠ l ∧ X !₂[0, 0, l] ∈ K := fun δ hδ => by
    obtain ⟨l, -, h1, h2, h3⟩ := hne (min δ ρ) (lt_min hδ hρ0)
    refine ⟨l, h1.trans_le (min_le_left _ _), ?_, h2⟩
    have h4 := hF.eq_holonomy 0 ⟨by linarith, hr0⟩ 0 ⟨by linarith, hρ0⟩ l
    rw [zero_add, hH 1 ⟨by linarith, by linarith⟩ 0 ⟨by linarith, hρ0⟩ l
      (abs_lt.1 (h1.trans_le (min_le_right _ _)))] at h4
    rwa [← h4]
  obtain ⟨κ, κ', f, k, σ, J, hκ, hκ', ⟨l, hl, hlK⟩, T, hT⟩ := hF.exists_isTwistedTube
    (exists_lipschitzOnWith_pullbackForm hX.contMDiff h.isLipschitzAt) hb (lt_min hε hδ)
    (fun z hz1 hz2 => by
      rw [wedgeOneAt_pullbackForm]
      exact (preservesAt_euclidean_iff (hp (X z))).1 (hX.preservesAt_of_mem (hm hz1) (hm hz2))) hgK
  have hκε := hκ.trans (min_le_left _ _)
  have hκε' := hκ'.trans (min_le_left _ _)
  have hκδ := hκ.trans (min_le_right _ _)
  have hκδ' := hκ'.trans (min_le_right _ _)
  have hTU : ∀ z ∈ region r κ κ', X z ∈ U := fun z hz => by
    rw [← atHeight_self z, atHeight_eq]
    have hr1 := hF.le
    exact hXU _ ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ _
      (Ioo_subset_Ioo (neg_le_neg hκδ) hκδ hz.2.1) _ (Ioo_subset_Ioo (neg_le_neg hκδ') hκδ' hz.2.2)
  obtain ⟨α₁, hα₁⟩ := hX.exists_isTwisting T hκε hκε'
  refine ⟨α₁, ⟨X '' core κ κ', ?_, hX.isClosed_core,
      fun x hx => hα₁.eq_of_notMem_core hX hκε hκε' hx⟩,
    hα₁.isLipschitzAt hX hκε hκε' h.isLipschitzAt,
    hα₁.hasNonnegVolumeAt hX hκε hκε' (h.hasNonnegVolumeAt hS), hα₁.isPositiveAt hX hκε hκε' hp hT,
    X '' T.moved, ?_, ⟨X !₂[0, 0, l], hlK, ?_⟩, fun x hx φ hφ hxφ =>
      hα₁.eventually_eq hX hκε hκε' h hw (min_le_right _ _) hr.le hρ.le hH hx hφ hxφ,
    fun R hR hc => hα₁.image_moved_subset hX hκε hκε' hTU hR hc⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hTU z (T.core_subset hz)
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact image_mem_nhds_of_preservesAt hX.contMDiff (hX.preservesAt_of_mem_region hκε hκε' hz.1)
      (T.isOpen_moved.mem_nhds hz)
  · have h0 : (0 : ℝ) ∈ Ioo (-r) (1 + r) := ⟨by linarith, by linarith⟩
    have h1 : (0 : ℝ) ∈ Ioo (-κ) κ := ⟨by linarith [T.pos], T.pos⟩
    have h2 : H (0, 0) l = l := hF.eq_self 0 ⟨h0.1, by linarith⟩ 0 ⟨by linarith, hρ0⟩ l
    have h3 := T.mem 0 h0 0 h1 l (T.isTwist.subset hl)
    have h4 := T.isLeafFamily.isBilipschitzFamily.inverse_apply (0, 0) l
    rw [h2] at h3 h4
    refine mem_image_of_mem X ⟨⟨h0, h1, ?_, ?_⟩, ?_⟩
    · change -κ' < l
      linarith [h3.1, h3.2]
    · change l < κ'
      linarith [h3.1, h3.2]
    · change T.isLeafFamily.isBilipschitzFamily.inverse (0, 0) l ∈ J
      rwa [h4]

/-- **A confoliation near a foliation.**  Let each minimal set have a leaf loop whose holonomy moves
its points near the loop.  Then near the form of the foliation there is a form with a non-negative
contact volume, and from every point a chain of steps in its kernel leads to a point of positive
volume. -/
theorem exists_confoliation [T2Space M] [CompactSpace M] (hS : IsFlowAtlas F S)
    (h : IsLipschitzFoliation S Z α) (hfin : {K | IsMinimalSet F K}.Finite)
    (hK : ∀ K, IsMinimalSet F K → ∃ γ, IsLeafLoop S γ ∧ MovesNear S K γ ∧
      ∃ f : M → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (γ 0) ∧
        ∀ᶠ x in 𝓝 (γ 0), ∀ v : TangentSpace (𝓡 3) x,
          α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (hp : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x) :
    ∃ α₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt α₁ x) ∧
      (∀ x, HasNonnegVolumeAt o α₁ x) ∧
      (∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α₁ η) x) ∧
      ∀ x, ∃ y, Relation.ReflTransGen (IsLegendrianStep α₁) x y ∧ HasPositiveVolumeAt o α₁ y := by
  refine exists_confoliation_of_isLocalConfoliation hS h hfin fun K hK' U hU hKU => ?_
  obtain ⟨γ, hγ, hm, hf⟩ := hK K hK'
  exact exists_isLocalConfoliation hS h hγ hm hf hη hp hU ((hγ.range_subset hS hK' hm).trans hKU)

end FurtherProofs.TautFoliation
