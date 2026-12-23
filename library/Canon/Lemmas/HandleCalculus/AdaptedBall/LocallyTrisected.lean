/-
Triples of sets with a connected surface and a trisection chart at each of its points.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Sum
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Locally trisected triples

What the uniqueness of stabilisations needs of a trisection is a chart at every point of the
surface and the connectedness of the surface.  Both pass to sums.

## Main results

* `HandleCalculus.IsLocallyTrisected`: the condition.
* `HandleCalculus.IsTrisection.isLocallyTrisected`: trisections satisfy it.
* `HandleCalculus.IsLocallyTrisected.exists_chart_subset`: small positive charts.
* `HandleCalculus.IsSumData.isLocallyTrisected`: sums satisfy it.
-/

open Set Function Metric Filter Manifold Module Topology
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {T : Fin 3 → Set M} {φ : EuclideanSpace ℝ (Fin 4) → M}

/-- A trisection chart at every point of the common part, which is connected. -/
structure IsLocallyTrisected (T : Fin 3 → Set M) : Prop where
  /-- The charts. -/
  exists_chart : ∀ x ∈ ⋂ c, T c, ∃ φ, IsTrisectionChart T φ ∧ φ 0 = x
  /-- The surface is connected. -/
  isConnected : IsConnected (⋂ c, T c)

/-- Trisections are locally trisected. -/
theorem IsTrisection.isLocallyTrisected {g : ℕ} {k : Fin 3 → ℕ} (h : IsTrisection g k T) :
    IsLocallyTrisected T := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨f, -, -, hfe, -, hcorner⟩ := h.piece 0
    obtain ⟨q, hq, rfl⟩ := hfe.symm.subset (Set.mem_iInter.1 hx 0)
    obtain ⟨a, φ, -, -, ha0, -, hφ, hfa⟩ := hcorner q hq hx
    refine ⟨φ, hφ, ?_⟩
    have := hfa 0 (by simp)
    rw [ha0, cornerMap_zero] at this
    exact this.symm
  · obtain ⟨e, U, -, hU, he, -, -, -, hsurf⟩ := h.inter 0
    rw [← hsurf]
    have hfr := (Manifold3.isClosed_smoothHandlebody g).frontier_subset
    refine IsConnected.image ?_ e (he.continuousOn.mono (hfr.trans hU))
    obtain ⟨T₁, hT₁⟩ := Manifold3.exists_homeomorph_smoothHandlebody_handlebody g
    have hsub := (Manifold3.isCompact_handlebody g).isClosed.frontier_subset
    have e1 : frontier (Manifold3.smoothHandlebody g) =
        (fun y => ((T₁.symm y : Manifold3.smoothHandlebody g) : EuclideanSpace ℝ (Fin 3))) ''
          ((↑) ⁻¹' frontier (Manifold3.handlebody g)) := by
      ext x
      constructor
      · exact fun hx => ⟨T₁ ⟨x, hfr hx⟩, (hT₁ _).1 hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        rw [hT₁, T₁.apply_symm_apply]
        exact hy
    rw [e1]
    refine IsConnected.image ?_ _ (continuous_subtype_val.comp T₁.symm.continuous).continuousOn
    have hc := Manifold3.isConnected_frontier_handlebody g
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := hc.1
      exact ⟨⟨y, hsub hy⟩, hy⟩
    · rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm,
        Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact hc.2

/-- A chart has a companion with the same centre and image which is positive for a given
orientation of `ℝ⁴`. -/
theorem IsTrisectionChart.exists_positive (hφ : IsTrisectionChart T φ)
    (o : Manifold.Orientation (𝓡 4) M) (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    ∃ φ', IsTrisectionChart T φ' ∧ φ' 0 = φ 0 ∧ range φ' = range φ ∧
      (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ' := by
  obtain ⟨oE', h⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hφ.2.1 o
  rcases _root_.Orientation.eq_or_eq_neg oE oE' (Fintype.card_fin _) with e | e
  · exact ⟨φ, hφ, rfl, rfl, e ▸ h⟩
  · exact ⟨_, hφ.comp_reflect, by simp, by rw [range_comp, reflect.surjective.range_eq, image_univ],
      e ▸ preserves_comp_reflect hφ.2.1 h⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- A chart shrinks into any neighbourhood of its centre. -/
theorem IsTrisectionChart.exists_subset (hφ : IsTrisectionChart T φ) {O : Set M}
    (hO : O ∈ 𝓝 (φ 0)) : ∃ φ', IsTrisectionChart T φ' ∧ φ' 0 = φ 0 ∧ range φ' ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hφ.1.continuous.continuousAt.preimage_mem_nhds hO)
  let h := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 4)) r
  have hsrc : h.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hlocal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ h := fun x =>
    (partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 4)) hr).isLocalDiffeomorphAt
      (𝓡 4) (𝓡 4) ∞ (by simp [partialDiffeomorphUnivBall])
  have happly : ∀ x, h x = (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x := fun x => by
    simp [h, OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.unitBallBall,
      OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  have hinj : Injective h := fun x y e => h.injOn (by simp [hsrc]) (by simp [hsrc]) e
  refine ⟨φ ∘ h, ⟨hφ.1.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap
      hlocal.contMDiff.continuous hinj hlocal.isOpenMap),
      fun x => IsLocalDiffeomorphAt.comp _ _ (hlocal x) (hφ.2.1 _), fun c => ?_⟩,
    by simp [happly], ?_⟩
  · ext x
    refine (Set.ext_iff.1 (hφ.2.2 c) (h x)).trans ?_
    rw [happly]
    exact smul_mem_sectorBlock_iff (by positivity)
  · rintro _ ⟨x, rfl⟩
    refine hball ?_
    have := h.map_source (x := x) (by simp [hsrc])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this

/-- At every point of the surface there are arbitrarily small charts that are positive. -/
theorem IsLocallyTrisected.exists_chart_subset (hT : IsLocallyTrisected T)
    (o : Manifold.Orientation (𝓡 4) M) (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) {x : M} (hx : x ∈ ⋂ c, T c) {O : Set M}
    (hO : O ∈ 𝓝 x) :
    ∃ φ, IsTrisectionChart T φ ∧ φ 0 = x ∧ range φ ⊆ O ∧
      (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ := by
  obtain ⟨φ, hφ, rfl⟩ := hT.exists_chart x hx
  obtain ⟨φ₁, h₁, e₁, hr₁⟩ := hφ.exists_subset hO
  obtain ⟨φ₂, h₂, e₂, hr₂, ho⟩ := h₁.exists_positive o oE
  exact ⟨φ₂, h₂, e₂.trans e₁, hr₂ ▸ hr₁, ho⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- The surface of a chart is a plane. -/
theorem IsTrisectionChart.apply_mem_iInter_iff (hφ : IsTrisectionChart T φ)
    (z : EuclideanSpace ℝ (Fin 4)) : φ z ∈ ⋂ c, T c ↔ (splitPlane z).2 = 0 := by
  rw [← forall_mem_sectorBlock_iff, Set.mem_iInter]
  exact forall_congr' fun c => Set.ext_iff.1 (hφ.2.2 c) z

omit [IsManifold (𝓡 4) ∞ M] in
/-- The connected surface stays connected without the centre of a chart. -/
theorem IsTrisectionChart.isConnected_iInter_diff (hφ : IsTrisectionChart T φ)
    [T1Space M] (hS : IsPreconnected (⋂ c, T c)) : IsConnected ((⋂ c, T c) \ {φ 0}) := by
  set S := ⋂ c, T c with hSdef
  let D : Set M := (fun x : EuclideanSpace ℝ (Fin 2) => φ (splitPlane.symm (x, 0))) '' {0}ᶜ
  have hD : IsConnected D := by
    refine IsConnected.image ?_ _ (by have := hφ.1.continuous; fun_prop)
    exact isConnected_compl_singleton_of_one_lt_rank
      (Module.lt_rank_of_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0
  have hDS : D ⊆ S \ {φ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(hφ.apply_mem_iInter_iff _).2 (by simp), fun e => hx ?_⟩
    have e' := congrArg (fun z => (splitPlane z).1) (hφ.1.injective (mem_singleton_iff.1 e))
    simpa using e'
  have hrest : ∀ y ∈ S ∩ range φ, y ≠ φ 0 → y ∈ D := by
    rintro _ ⟨hy, z, rfl⟩ hne
    have hz := (hφ.apply_mem_iInter_iff z).1 hy
    refine ⟨(splitPlane z).1, fun e => hne ?_, by simp [← hz]⟩
    rw [show z = 0 from splitPlane.injective (by rw [map_zero]; exact Prod.ext e hz)]
  refine ⟨hD.nonempty.mono hDS, fun u v hu hv hsub hnu hnv => ?_⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → S \ {φ 0} ⊆ u ∪ v →
      (S \ {φ 0}) ∩ (u ∩ v) = ∅ → ((S \ {φ 0}) ∩ v).Nonempty → D ⊆ u → False := by
    intro u v hu hv hsub hempty hnv hDu
    have hnon : ((S \ {φ 0}) ∩ v ∩ range φ) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      exact eq_empty_iff_forall_notMem.1 hempty y
        ⟨hy.1.1, hDu (hrest y ⟨hy.1.1.1, hy.2⟩ hy.1.1.2), hy.1.2⟩
    obtain ⟨y, hy⟩ := hnv
    have hyr : y ∉ range φ := fun hr => eq_empty_iff_forall_notMem.1 hnon y ⟨hy, hr⟩
    obtain ⟨w, hwS, hwu, hwv⟩ := hS (u ∪ range φ) (v ∩ {φ 0}ᶜ)
      (hu.union hφ.1.isOpen_range) (hv.inter isOpen_compl_singleton)
      (fun w hw => by
        by_cases hwr : w ∈ range φ
        · exact Or.inl (Or.inr hwr)
        · have hne : w ≠ φ 0 := fun e => hwr (e ▸ mem_range_self 0)
          rcases hsub ⟨hw, hne⟩ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h, hne⟩)
      ⟨φ 0, (hφ.apply_mem_iInter_iff 0).2 (by simp), Or.inr (mem_range_self 0)⟩
      ⟨y, hy.1.1, hy.2, hy.1.2⟩
    rcases hwu with h | h
    · exact eq_empty_iff_forall_notMem.1 hempty w ⟨⟨hwS, hwv.2⟩, h, hwv.1⟩
    · exact eq_empty_iff_forall_notMem.1 hnon w ⟨⟨⟨hwS, hwv.2⟩, hwv.1⟩, h⟩
  rcases (em (D ∩ u).Nonempty) with hDu | hDu
  · refine key u v hu hv hsub hempty hnv fun y hy => ?_
    by_contra hyu
    have hyv : y ∈ v := (hsub (hDS hy)).resolve_left hyu
    obtain ⟨w, hw, hwu, hwv⟩ := hD.isPreconnected u v hu hv (hDS.trans hsub) hDu ⟨y, hy, hyv⟩
    exact eq_empty_iff_forall_notMem.1 hempty w ⟨hDS hw, hwu, hwv⟩
  · refine key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) hnu fun y hy => ?_
    exact (hsub (hDS hy)).resolve_left fun h => hDu ⟨y, hy, h⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Images of a locally trisected triple by a diffeomorphism. -/
theorem IsLocallyTrisected.image (hT : IsLocallyTrisected T) (F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) :
    IsLocallyTrisected fun c => F '' T c := by
  have hi : (⋂ c, F '' T c) = F '' ⋂ c, T c := (image_iInter F.bijective _).symm
  refine ⟨fun x hx => ?_, hi ▸ hT.isConnected.image F F.continuous.continuousOn⟩
  rw [hi] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨φ, hφ, rfl⟩ := hT.exists_chart y hy
  exact ⟨F ∘ φ, ⟨F.toHomeomorph.isOpenEmbedding.comp hφ.1,
    fun z => IsLocalDiffeomorphAt.comp _ _ (hφ.2.1 z) (F.isLocalDiffeomorph _),
    fun c => by ext z; exact F.injective.mem_set_image.trans (Set.ext_iff.1 (hφ.2.2 c) z)⟩, rfl⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N] [T2Space M] [T2Space N]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N] [T2Space M] [T2Space N] in
/-- A chart off the centre of a ball of sum data gives a chart of the sum. -/
theorem IsTrisectionChart.comp_sumMap {U : Fin 3 → Set N} {T' : Fin 3 → Set M} {p : N}
    {f : N → M} (hf : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f {p}ᶜ) (hinj : InjOn f {p}ᶜ)
    (hmem : ∀ y ≠ p, ∀ c, f y ∈ T' c ↔ y ∈ U c) {χ : EuclideanSpace ℝ (Fin 4) → N}
    (hχ : IsTrisectionChart U χ) (hsub : range χ ⊆ {p}ᶜ) : IsTrisectionChart T' (f ∘ χ) := by
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (f ∘ χ) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hχ.2.1 z) (hf ⟨_, hsub (mem_range_self z)⟩)
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (fun a b e => hχ.1.injective (hinj (hsub (mem_range_self a)) (hsub (mem_range_self b)) e))
    hl.isOpenMap, hl, fun c => ?_⟩
  ext z
  exact (hmem _ (hsub (mem_range_self z)) c).trans (Set.ext_iff.1 (hχ.2.2 c) z)

/-- **Sums are locally trisected.** -/
theorem IsSumData.isLocallyTrisected {o : Manifold.Orientation (𝓡 4) M}
    {oN : Manifold.Orientation (𝓡 4) N} {T' : Fin 3 → Set M} {T₀ : Fin 3 → Set N}
    {ψ : EuclideanSpace ℝ (Fin 4) → N} {j : M → M} {j₀ : N → M}
    (h : IsSumData o oN T T₀ T' φ ψ j j₀) (hT : IsLocallyTrisected T)
    (hT₀ : IsLocallyTrisected T₀) : IsLocallyTrisected T' := by
  have hmem : ∀ x ≠ φ 0, (j x ∈ ⋂ c, T' c) ↔ x ∈ ⋂ c, T c := fun x hx => by
    simp only [Set.mem_iInter, h.apply_mem_iff hx]
  have hmem₀ : ∀ y ≠ ψ 0, (j₀ y ∈ ⋂ c, T' c) ↔ y ∈ ⋂ c, T₀ c := fun y hy => by
    simp only [Set.mem_iInter, h.apply₀_mem_iff hy]
  have hcases : ∀ z : M, (∃ x ≠ φ 0, j x = z) ∨ ∃ y ≠ ψ 0, j₀ y = z := fun z =>
    (h.cover.symm.subset (mem_univ z)).imp (fun ⟨x, hx, e⟩ => ⟨x, hx, e⟩)
      fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hcases z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨χ, hχ, e⟩ := hT.exists_chart x ((hmem x hx).1 hz)
      obtain ⟨χ', hχ', e', hsub⟩ := hχ.exists_subset (isOpen_compl_singleton.mem_nhds (e.trans_ne hx))
      exact ⟨_, IsTrisectionChart.comp_sumMap h.smooth h.injOn (fun _ => h.apply_mem_iff) hχ' hsub,
        congrArg j (e'.trans e)⟩
    · obtain ⟨χ, hχ, e⟩ := hT₀.exists_chart y ((hmem₀ y hy).1 hz)
      obtain ⟨χ', hχ', e', hsub⟩ := hχ.exists_subset (isOpen_compl_singleton.mem_nhds (e.trans_ne hy))
      exact ⟨_, IsTrisectionChart.comp_sumMap h.smooth₀ h.injOn₀ (fun _ => h.apply₀_mem_iff) hχ' hsub,
        congrArg j₀ (e'.trans e)⟩
  · have hset : (⋂ c, T' c) = j '' ((⋂ c, T c) \ {φ 0}) ∪ j₀ '' ((⋂ c, T₀ c) \ {ψ 0}) := by
      ext z
      refine ⟨fun hz => ?_, ?_⟩
      · rcases hcases z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Or.inl ⟨x, ⟨(hmem x hx).1 hz, hx⟩, rfl⟩
        · exact Or.inr ⟨y, ⟨(hmem₀ y hy).1 hz, hy⟩, rfl⟩
      · rintro (⟨x, ⟨hx, hx0⟩, rfl⟩ | ⟨y, ⟨hy, hy0⟩, rfl⟩)
        exacts [(hmem x hx0).2 hx, (hmem₀ y hy0).2 hy]
    rw [hset]
    refine IsConnected.union ?_ ?_ ?_
    · let v := splitPlane.symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0)
      have hv : v ≠ 0 := fun e => by
        have := congrArg (fun z => (splitPlane z).1 0) e
        simp [v] at this
      have hv2 : (splitPlane (inv₄ v)).2 = 0 := by
        rw [inv₄_eq_smul, map_smul]; simp [v]
      refine ⟨j (φ v), ⟨φ v, ⟨(h.left.apply_mem_iInter_iff v).2 (by simp [v]),
        fun e => hv (h.left.1.injective e)⟩, rfl⟩,
        ψ (inv₄ v), ⟨(h.right.apply_mem_iInter_iff _).2 hv2,
          fun e => inv₄_ne_zero hv (h.right.1.injective e)⟩, (h.glue v hv).symm⟩
    · exact (h.left.isConnected_iInter_diff hT.isConnected.isPreconnected).image j
        fun x hx => (h.smooth ⟨x, hx.2⟩).contMDiffAt.continuousAt.continuousWithinAt
    · exact (h.right.isConnected_iInter_diff hT₀.isConnected.isPreconnected).image j₀
        fun x hx => (h.smooth₀ ⟨x, hx.2⟩).contMDiffAt.continuousAt.continuousWithinAt

end HandleCalculus
