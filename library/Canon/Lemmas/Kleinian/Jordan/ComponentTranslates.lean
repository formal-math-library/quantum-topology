/-
The frontier of a precisely invariant disc, from the frontier of the union of its translates.
-/
import Canon.Lemmas.Kleinian.Jordan.DomainCover
import Canon.Lemmas.Kleinian.Jordan.FrontierPoints
import Canon.Lemmas.Kleinian.Jordan.Model
import Canon.Lemmas.Kleinian.Jordan.NoInvariantPair
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Precisely invariant discs

Let a discrete group move a simply connected open set only onto itself or off itself, the elements
that keep it forming a finitely generated subgroup. If every frontier point of the union of the
translates is radial or bounded parabolic for the group, a compact set and half-planes cover the
union up to the group; cut along the translates they cover the set up to the subgroup, and so
every frontier point of the set is radial or bounded parabolic for the subgroup.

## Main results

* `Kleinian.Jordan.frontier_subset_frontier_translates`: the frontier of the set lies in that of
  the union.
* `Kleinian.Jordan.accPt_of_mem_frontier_translates`: that frontier has no isolated point.
* `Kleinian.Jordan.exists_cover_of_translates`: the cover of the set.
* `Kleinian.Jordan.isRadialPoint_or_isBoundedParabolicPoint_of_translates`: the frontier points.
-/

open Filter Topology Set
open Hyperbolic
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

variable {G H : Subgroup SL(2, ℂ)} {U : Set (OnePoint ℂ)}

/-- A group maps the union of the translates of a set onto itself. -/
theorem moebiusAtInfinity_mem_translates_iff {g : SL(2, ℂ)} (hg : g ∈ G) (x : OnePoint ℂ) :
    moebiusAtInfinity g x ∈ ⋃ γ : G, moebiusAtInfinity γ.1 '' U ↔
      x ∈ ⋃ γ : G, moebiusAtInfinity γ.1 '' U := by
  suffices h : ∀ g ∈ G, ∀ x ∈ ⋃ γ : G, moebiusAtInfinity γ.1 '' U,
      moebiusAtInfinity g x ∈ ⋃ γ : G, moebiusAtInfinity γ.1 '' U by
    refine ⟨fun hx => ?_, h g hg x⟩
    simpa only [moebiusAtInfinity_inv_apply] using h g⁻¹ (inv_mem hg) _ hx
  intro g hg x hx
  obtain ⟨⟨γ, hγ⟩, u, hu, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨⟨g * γ, mul_mem hg hγ⟩, ?_⟩
  exact ⟨u, hu, moebiusAtInfinity_mul g γ u⟩

/-- The set is one of its translates. -/
theorem subset_translates : U ⊆ ⋃ γ : G, moebiusAtInfinity γ.1 '' U := fun u hu =>
  mem_iUnion.2 ⟨1, ⟨u, hu, moebiusAtInfinity_one u⟩⟩

variable (hU : IsOpen U) (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ U ↔ x ∈ U)
  (hprec : ∀ γ ∈ G, ∀ x ∈ U, moebiusAtInfinity γ x ∈ U → γ ∈ H)

include hinv in
/-- An element of the subgroup maps the set onto itself. -/
theorem moebiusAtInfinity_image_eq_of_mem {h : SL(2, ℂ)} (hh : h ∈ H) :
    moebiusAtInfinity h '' U = U :=
  Subset.antisymm (image_subset_iff.2 fun x hx => (hinv h hh x).2 hx) fun x hx =>
    ⟨moebiusAtInfinity h⁻¹ x, (hinv _ (inv_mem hh) x).2 hx, moebiusAtInfinity_apply_inv h x⟩

include hinv hprec in
/-- Translates that meet are equal. -/
theorem image_eq_image_of_nonempty {γ δ : SL(2, ℂ)} (hγ : γ ∈ G) (hδ : δ ∈ G)
    (hne : (moebiusAtInfinity γ '' U ∩ moebiusAtInfinity δ '' U).Nonempty) :
    moebiusAtInfinity γ '' U = moebiusAtInfinity δ '' U := by
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, e⟩ := hne
  have hh : γ⁻¹ * δ ∈ H := hprec _ (mul_mem (inv_mem hγ) hδ) v hv (by
    rwa [moebiusAtInfinity_mul, e, moebiusAtInfinity_inv_apply])
  conv_lhs => rw [← moebiusAtInfinity_image_eq_of_mem hinv hh]
  rw [← image_comp]
  refine image_congr fun x _ => ?_
  rw [Function.comp_apply, ← moebiusAtInfinity_mul, mul_inv_cancel_left]

include hU in
/-- The translates are open. -/
theorem isOpen_moebiusAtInfinity_image (γ : SL(2, ℂ)) : IsOpen (moebiusAtInfinity γ '' U) :=
  (Deformation.moebiusHomeomorph γ).isOpenMap _ hU

include hU hinv hprec in
/-- **The frontier of the set lies in that of the union of the translates.** -/
theorem frontier_subset_frontier_translates :
    frontier U ⊆ frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U) := by
  rw [hU.frontier_eq, (isOpen_iUnion fun γ : G => isOpen_moebiusAtInfinity_image hU γ.1).frontier_eq]
  rintro x ⟨hcl, hx⟩
  refine ⟨closure_mono subset_translates hcl,
    fun hxΩ => ?_⟩
  obtain ⟨γ, hγx⟩ := mem_iUnion.1 hxΩ
  obtain ⟨y, hyγ, hy⟩ := mem_closure_iff.1 hcl _ (isOpen_moebiusAtInfinity_image hU γ.1) hγx
  refine hx ?_
  rwa [image_eq_image_of_nonempty hinv hprec γ.2 (one_mem G)
    ⟨y, hyγ, y, hy, moebiusAtInfinity_one y⟩,
    show moebiusAtInfinity (1 : SL(2, ℂ)) '' U = U from
      (image_congr fun x _ => moebiusAtInfinity_one x).trans (image_id' U)] at hγx

include hU hinv hprec in
/-- **The frontier of the union of the translates has no isolated point.** -/
theorem accPt_of_mem_frontier_translates [SimplyConnectedSpace U] (hext : (closure U)ᶜ.Nonempty)
    (hfront : (frontier U).Nontrivial) {x : OnePoint ℂ}
    (hx : x ∈ frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U)) :
    AccPt x (𝓟 (frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U))) := by
  have : LocallyConnectedSpace (OnePoint ℂ) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : LocallyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    exact (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).locallyConnectedSpace
  set Ω := ⋃ γ : G, moebiusAtInfinity γ.1 '' U
  have hT : ∀ γ : G, IsOpen (moebiusAtInfinity γ.1 '' U) := fun γ =>
    isOpen_moebiusAtInfinity_image hU γ.1
  -- the frontier of every translate is a connected part of the frontier
  have hsub : ∀ γ : G, frontier (moebiusAtInfinity γ.1 '' U) ⊆ frontier Ω := fun γ => by
    set e := Deformation.moebiusHomeomorph γ.1
    have he : e '' Ω = Ω := Subset.antisymm
      (image_subset_iff.2 fun z hz => (moebiusAtInfinity_mem_translates_iff γ.2 z).2 hz)
      fun z hz => ⟨moebiusAtInfinity γ.1⁻¹ z,
        (moebiusAtInfinity_mem_translates_iff (inv_mem γ.2) z).2 hz,
        moebiusAtInfinity_apply_inv γ.1 z⟩
    show frontier (e '' U) ⊆ _
    rw [← e.image_frontier, ← he, ← e.image_frontier]
    exact image_mono (frontier_subset_frontier_translates hU hinv hprec)
  obtain ⟨φ, f, m, hUφ, hd, hi, hφ⟩ := exists_riemannMap hU hext
  obtain ⟨hφc, hφi, hφo⟩ := continuousOn_injOn_isOpen_image_of_chart hd hi hφ
  have hL : IsPreconnected (frontier U) := hUφ ▸ isPreconnected_frontier_image hφc hφi hφo
  rw [(isOpen_iUnion hT).frontier_eq] at hx
  obtain ⟨hcl, hxΩ⟩ := hx
  by_cases h : ∃ γ : G, x ∈ closure (moebiusAtInfinity γ.1 '' U)
  · obtain ⟨γ, hγ⟩ := h
    have hxfr : x ∈ frontier (moebiusAtInfinity γ.1 '' U) := by
      rw [(hT γ).frontier_eq]
      exact ⟨hγ, fun h => hxΩ (mem_iUnion.2 ⟨γ, h⟩)⟩
    set e := Deformation.moebiusHomeomorph γ.1
    have hxfr' : x ∈ e '' frontier U := by
      rw [e.image_frontier]
      exact hxfr
    have hpre : IsPreconnected (e '' frontier U) := hL.image _ e.continuous.continuousOn
    refine (hpre.preperfect_of_nontrivial (hfront.image e.injective) x hxfr').mono
      (principal_mono.2 ?_)
    rw [e.image_frontier]
    exact hsub γ
  · push Not at h
    refine accPt_iff_nhds.2 fun N hN => by_contra fun hno => ?_
    push Not at hno
    obtain ⟨V, hVN, hVo, hxV, hV⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      this x N hN
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hcl V hVo hxV
    obtain ⟨γ, hyγ⟩ := mem_iUnion.1 hy
    have hcover : V ⊆ moebiusAtInfinity γ.1 '' U ∪ (closure (moebiusAtInfinity γ.1 '' U))ᶜ := by
      intro z hz
      by_cases hzc : z ∈ closure (moebiusAtInfinity γ.1 '' U)
      · refine Or.inl (by_contra fun hzU => ?_)
        have hzfr : z ∈ frontier (moebiusAtInfinity γ.1 '' U) := by
          rw [(hT γ).frontier_eq]
          exact ⟨hzc, hzU⟩
        exact h γ (hno z ⟨hVN hz, hsub γ hzfr⟩ ▸ hzc)
      · exact Or.inr hzc
    exact hxΩ (mem_iUnion.2 ⟨γ, hV.isPreconnected.subset_left_of_subset_union (hT γ)
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcover
      ⟨y, hyV, hyγ⟩ hxV⟩)

variable [DiscreteTopology G]

include hU hinv hprec in
/-- **The cover of the set**: a compact set and finitely many half-planes at parabolic points of
the subgroup. -/
theorem exists_cover_of_translates (hfront : (frontier U).Nontrivial)
    (hG : ∀ x ∈ frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U), IsRadialPoint G x ∨
      IsBoundedParabolicPoint G (frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U)) x) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∃ (n : ℕ) (M τ : Fin n → SL(2, ℂ)),
      (∀ j, τ j ∈ H ∧ ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
        moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ)) ∧
      (∀ j (z : ℂ), 0 < z.im → moebiusAtInfinity (M j) z ∈ U) ∧
      ∀ w ∈ U, ∃ h ∈ H, moebiusAtInfinity h w ∈ K ∨
        ∃ j, ∃ z : ℂ, 1 ≤ z.im ∧ moebiusAtInfinity h w = moebiusAtInfinity (M j) z := by
  classical
  set T : G → Set (OnePoint ℂ) := fun γ => moebiusAtInfinity γ.1 '' U
  have hT : ∀ γ, IsOpen (T γ) := fun γ => isOpen_moebiusAtInfinity_image hU γ.1
  obtain ⟨K, hK, hKΩ, n, M, τ, hτ, hMΩ, hcov⟩ := exists_isCompact_halfPlanes_cover
    (isOpen_iUnion hT) (fun γ hγ x hx => (moebiusAtInfinity_mem_translates_iff hγ x).2 hx)
    (hfront.mono (frontier_subset_frontier_translates hU hinv hprec)) hG
  -- a translate and the union of the others
  set O : G → Set (OnePoint ℂ) := fun γ => ⋃ δ : {δ : G // T δ ≠ T γ}, T δ.1
  have hdisj : ∀ γ x, x ∈ T γ → x ∉ O γ := fun γ x hx hx' => by
    obtain ⟨⟨δ, hδ⟩, hxδ⟩ := mem_iUnion.1 hx'
    exact hδ (image_eq_image_of_nonempty hinv hprec δ.2 γ.2 ⟨x, hxδ, hx⟩)
  have hsplit : ∀ γ x, x ∈ ⋃ δ, T δ → x ∈ T γ ∨ x ∈ O γ := fun γ x hx => by
    obtain ⟨δ, hδ⟩ := mem_iUnion.1 hx
    by_cases h : T δ = T γ
    · exact Or.inl (h ▸ hδ)
    · exact Or.inr (mem_iUnion.2 ⟨⟨δ, h⟩, hδ⟩)
  have hKT : ∀ γ, IsCompact (K ∩ T γ) := fun γ => by
    rw [show K ∩ T γ = K \ O γ from ext fun x => ⟨fun ⟨h, h'⟩ => ⟨h, hdisj γ x h'⟩,
      fun ⟨h, h'⟩ => ⟨h, (hsplit γ x (hKΩ h)).resolve_right h'⟩⟩]
    exact hK.diff (isOpen_iUnion fun δ => hT δ.1)
  -- elements moving points of the set into one translate
  have hback : ∀ (w : OnePoint ℂ) (γ : SL(2, ℂ)) (δ : G), w ∈ U → γ ∈ G →
      moebiusAtInfinity γ w ∈ T δ → δ.1⁻¹ * γ ∈ H := fun w γ δ hw hγ h => by
    refine hprec _ (mul_mem (inv_mem δ.2) hγ) w hw ?_
    obtain ⟨u, hu, e⟩ := h
    rwa [moebiusAtInfinity_mul, ← e, moebiusAtInfinity_inv_apply]
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover T hT hKΩ
  have hj : ∀ j, ∃ δ : G, ∀ z : ℂ, 0 < z.im → moebiusAtInfinity (M j) z ∈ T δ := fun j => by
    set S := (fun z : ℂ => moebiusAtInfinity (M j) z) '' {z : ℂ | 0 < z.im}
    have hI : (0 : ℝ) < Complex.I.im := by simp
    obtain ⟨δ, hδ⟩ := mem_iUnion.1 (hMΩ j Complex.I hI)
    refine ⟨δ, fun z hz => ?_⟩
    have hS : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected.image _
      ((Deformation.moebiusHomeomorph (M j)).continuous.comp
        OnePoint.continuous_coe).continuousOn
    have hIS : moebiusAtInfinity (M j) Complex.I ∈ S := mem_image_of_mem _ hI
    have hne : (S ∩ T δ).Nonempty := ⟨moebiusAtInfinity (M j) Complex.I, hIS, hδ⟩
    have hcover : S ⊆ T δ ∪ O δ := image_subset_iff.2 fun w hw =>
      hsplit δ (moebiusAtInfinity (M j) w) (hMΩ j w hw)
    have hOo : IsOpen (O δ) := isOpen_iUnion fun δ' => hT δ'.1
    have hSsub : S ⊆ T δ := hS.subset_left_of_subset_union (hT δ) hOo
      (Set.disjoint_left.2 (hdisj δ)) hcover hne
    exact hSsub (mem_image_of_mem (fun z : ℂ => moebiusAtInfinity (M j) z) hz)
  choose d hd using hj
  refine ⟨⋃ δ ∈ F, moebiusAtInfinity δ.1⁻¹ '' (K ∩ T δ), F.finite_toSet.isCompact_biUnion
    fun δ _ => (hKT δ).image (Deformation.moebiusHomeomorph δ.1⁻¹).continuous,
    iUnion₂_subset fun δ _ => ?_, n, fun j => (d j).1⁻¹ * M j,
    fun j => (d j).1⁻¹ * τ j * (d j).1, fun j => ?_, fun j z hz => ?_, fun w hw => ?_⟩
  · rintro _ ⟨_, ⟨-, u, hu, rfl⟩, rfl⟩
    rwa [moebiusAtInfinity_inv_apply]
  · have hmove : ∀ z : ℂ, moebiusAtInfinity ((d j).1⁻¹ * τ j * (d j).1)
        (moebiusAtInfinity ((d j).1⁻¹ * M j) z) =
        moebiusAtInfinity ((d j).1⁻¹ * M j) ((z + 1 : ℂ) : OnePoint ℂ) := fun z => by
      rw [← moebiusAtInfinity_mul, show (d j).1⁻¹ * τ j * (d j).1 * ((d j).1⁻¹ * M j) =
        (d j).1⁻¹ * (τ j * M j) by group, moebiusAtInfinity_mul, moebiusAtInfinity_mul (τ j),
        (hτ j).2.2.2 z, ← moebiusAtInfinity_mul]
    have hin : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity ((d j).1⁻¹ * M j) z ∈ U := fun z hz => by
      obtain ⟨u, hu, e⟩ := hd j z hz
      rwa [moebiusAtInfinity_mul, ← e, moebiusAtInfinity_inv_apply]
    refine ⟨hprec _ (mul_mem (mul_mem (inv_mem (d j).2) (hτ j).1) (d j).2) _
      (hin Complex.I (by simp)) ?_, hmove⟩
    rw [hmove]
    exact hin _ (by simp)
  · obtain ⟨u, hu, e⟩ := hd j z hz
    rwa [moebiusAtInfinity_mul, ← e, moebiusAtInfinity_inv_apply]
  · obtain ⟨γ, hγ, hc | ⟨j, z, hz, e⟩⟩ := hcov w (subset_translates hw)
    · obtain ⟨δ, hδF, hδ⟩ := mem_iUnion₂.1 (hF hc)
      exact ⟨_, hback w γ δ hw hγ hδ, Or.inl (mem_biUnion hδF ⟨_, ⟨hc, hδ⟩,
        (moebiusAtInfinity_mul _ _ _).symm⟩)⟩
    · refine ⟨_, hback w γ (d j) hw hγ (e ▸ hd j z (one_pos.trans_le hz)), Or.inr ⟨j, z, hz, ?_⟩⟩
      rw [moebiusAtInfinity_mul, e, ← moebiusAtInfinity_mul]

include hU hinv hprec in
/-- **The frontier points of a precisely invariant disc** are radial or bounded parabolic for its
group if those of the union of its translates are for the whole group. -/
theorem isRadialPoint_or_isBoundedParabolicPoint_of_translates [SimplyConnectedSpace U]
    (hHG : H ≤ G) (hFG : H.FG) (hneg : -1 ∈ H) (hext : (closure U)ᶜ.Nonempty)
    (hfront : (frontier U).Nontrivial)
    (hG : ∀ x ∈ frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U), IsRadialPoint G x ∨
      IsBoundedParabolicPoint G (frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U)) x)
    {x : OnePoint ℂ} (hx : x ∈ frontier U) :
    IsRadialPoint H x ∨ IsBoundedParabolicPoint H (frontier U) x := by
  have hopen : IsOpen (⋃ γ : G, moebiusAtInfinity γ.1 '' U) :=
    isOpen_iUnion fun γ => isOpen_moebiusAtInfinity_image hU γ.1
  have hsub := frontier_subset_frontier_translates hU hinv hprec
  have hΛinv : ∀ g ∈ G, ∀ y ∈ frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U),
      moebiusAtInfinity g y ∈ frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U) := fun g hg y hy => by
    set e := Deformation.moebiusHomeomorph g
    have he : e ⁻¹' (⋃ γ : G, moebiusAtInfinity γ.1 '' U) = ⋃ γ : G, moebiusAtInfinity γ.1 '' U :=
      ext fun z => moebiusAtInfinity_mem_translates_iff hg z
    rw [← he, ← e.preimage_frontier] at hy
    exact hy
  have huniv : frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U) ≠ univ := fun h => by
    obtain ⟨y, hy⟩ := hfront.nonempty
    rw [hU.frontier_eq] at hy
    obtain ⟨u, hu⟩ : U.Nonempty := closure_nonempty_iff.1 ⟨y, hy.1⟩
    have hu' : u ∈ frontier (⋃ γ : G, moebiusAtInfinity γ.1 '' U) := h ▸ mem_univ u
    rw [hopen.frontier_eq] at hu'
    exact hu'.2 (subset_translates hu)
  obtain ⟨φ, f, m, hUφ, hd, hi, hφ⟩ := exists_riemannMap hU hext
  obtain ⟨K, hK, hKU, n, M, τ, hτ, hMU, hcov⟩ :=
    exists_cover_of_translates hU hinv hprec hfront hG
  have : DiscreteTopology H :=
    DiscreteTopology.of_subset (s := (G : Set SL(2, ℂ))) ‹_› (SetLike.coe_subset_coe.2 hHG)
  obtain ⟨y, hy⟩ := hfront.nonempty
  rw [hU.frontier_eq] at hy
  have hH := exists_notMem_pair_of_cover hU (closure_nonempty_iff.1 ⟨y, hy.1⟩) hext hfront hinv
    hK hKU one_pos hτ hMU hcov
  exact isRadialPoint_or_isBoundedParabolicPoint_of_cover_of_le hHG hFG hneg isClosed_frontier
    hΛinv (hfront.mono hsub) huniv hH hd hi hφ hUφ
    (hfront.mono fun y hy hyU => (hU.frontier_eq ▸ hy).2 hyU) hfront hinv hK hKU one_pos hτ hMU
    hcov (fun y hy => hG y (hsub hy)) hx

end Kleinian.Jordan
