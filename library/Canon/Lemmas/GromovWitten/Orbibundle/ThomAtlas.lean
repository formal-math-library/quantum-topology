/-
Orbibundles and their homotopy quotients have a Thom class.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.BorelChart
import Canon.Lemmas.OpenCochains.Thom.OrbiAtlas

/-!
# The atlases of an orbibundle and of its homotopy quotient

The charts of an orbibundle over a compact space form an atlas in the sense of the Thom
isomorphism, and so do those of its homotopy quotient by the multiplicative group.

## Main definitions

* `GromovWitten.Orbibundle.orbiAtlas`, `GromovWitten.Orbibundle.borelAtlas`: the atlases.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {D m : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- Countably many charts cover a compact base. -/
theorem exists_cover [CompactSpace B] [Nonempty B] : ∃ f : ℕ → B, ∀ b, ∃ i,
    ∃ u ∈ (E.chartAt (f i)).source, (chart (f i)).toFun u = b := by
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun b => (chart b).toFun '' (E.chartAt b).source) fun b _ =>
      ((chart b).isOpen_image _ (E.chartAt b).source_subset (E.chartAt b).isOpen_source).mem_nhds
        ⟨0, (E.chartAt b).zero_mem, E.apply_zero b⟩
  have hne : (t : Set B).Nonempty := by
    obtain ⟨b, hb, -⟩ := mem_iUnion₂.1 (ht (mem_univ (Classical.arbitrary B)))
    exact ⟨b, hb⟩
  obtain ⟨f, hf⟩ := t.countable_toSet.exists_eq_range hne
  refine ⟨f, fun b => ?_⟩
  obtain ⟨c, hc, u, hu, hb⟩ := mem_iUnion₂.1 (ht (mem_univ b))
  obtain ⟨i, rfl⟩ : c ∈ range f := hf ▸ hc
  exact ⟨i, u, hu, hb⟩

/-- A chart of an orbibundle. -/
def orbiChart (b : B) : OrbiChart E.proj (range E.zero)ᶜ m where
  G := (chart b).G
  N := Fin D → ℂ
  act :=
    { toFun := fun γ => ((chart b).act γ : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)).restrictScalars ℝ
      map_one' := by rw [map_one]; rfl
      map_mul' := fun γ γ' => by rw [map_mul]; rfl }
  rep :=
    { toFun := fun γ => ((E.chartAt b).rep γ : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ))
      map_one' := by rw [map_one]; rfl
      map_mul' := fun γ γ' => by rw [map_mul]; rfl }
  source := (E.chartAt b).source
  isOpen_source := (E.chartAt b).isOpen_source
  act_mem := (E.chartAt b).act_mem
  toBase := (chart b).toFun
  continuousOn_toBase := (chart b).continuousOn.mono (E.chartAt b).source_subset
  isOpen_image_toBase O hO := (chart b).isOpen_image O (hO.trans (E.chartAt b).source_subset)
  toBase_eq_iff u hu u' hu' := (chart b).eq_iff u ((E.chartAt b).source_subset hu) u'
    ((E.chartAt b).source_subset hu')
  toTotal := (E.chartAt b).toFun
  continuousOn_toTotal := (E.chartAt b).continuousOn
  isOpen_image_toTotal := (E.chartAt b).isOpen_image
  toTotal_eq_iff := (E.chartAt b).eq_iff
  proj_toTotal := (E.chartAt b).proj_apply
  exists_toTotal _ hu _ hx := E.exists_toFun_eq hu hx
  mem_iff _ hu _ := (E.toFun_mem_range_zero hu).not

/-- The atlas of an orbibundle over a compact space. -/
def orbiAtlas [CompactSpace B] [Nonempty B] : OrbiAtlas E.proj (range E.zero)ᶜ m where
  chart i := E.orbiChart (E.exists_cover.choose i)
  cover := E.exists_cover.choose_spec
  change i j u hu u' hu' h := by
    obtain ⟨A, hA⟩ := E.exists_linear _ _ u' hu' u hu h.symm
    exact ⟨A, A.injective, hA⟩

/-- A chart of the homotopy quotient of an orbibundle. -/
def borelOrbiChart (b : B) (k : ℕ) : OrbiChart E.borelProj (range E.borelZero)ᶜ m where
  G := (chart b).G
  N := (Fin D → ℂ) × Hyperplane k
  act :=
    { toFun := fun γ => (((chart b).act γ : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)).restrictScalars
        ℝ).prodMap (ContinuousLinearMap.id ℝ _)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun γ γ' => by rw [map_mul]; rfl }
  rep := (E.orbiChart b).rep
  source := (E.chartAt b).source ×ˢ univ
  isOpen_source := (E.chartAt b).isOpen_source.prod isOpen_univ
  act_mem γ q hq := ⟨(E.chartAt b).act_mem γ _ hq.1, mem_univ _⟩
  toBase := baseSlice chart b k
  continuousOn_toBase := (continuousOn_baseSlice chart b k).mono
    (prod_mono_left (E.chartAt b).source_subset)
  isOpen_image_toBase O h hO := isOpen_image_baseSlice chart b k hO
    (h.trans (prod_mono_left (E.chartAt b).source_subset))
  toBase_eq_iff q hq q' hq' := baseSlice_eq_iff ((E.chartAt b).source_subset hq.1)
    ((E.chartAt b).source_subset hq'.1)
  toTotal := E.totalSlice b k
  continuousOn_toTotal := E.continuousOn_totalSlice b k
  isOpen_image_toTotal O h hO := E.isOpen_image_totalSlice b k hO h
  toTotal_eq_iff q hq q' hq' y y' := (E.totalSlice_eq_iff b k hq.1 hq'.1).trans
    (exists_congr fun γ => ⟨fun h => ⟨Prod.ext h.1 h.2.1, h.2.2⟩,
      fun h => ⟨(Prod.ext_iff.1 h.1).1, (Prod.ext_iff.1 h.1).2, h.2⟩⟩)
  proj_toTotal q hq y := E.borelProj_totalSlice b k hq.1 y
  exists_toTotal q hq z hz := E.exists_totalSlice_eq b k hq.1 hz
  mem_iff q hq y := (E.totalSlice_mem_range_borelZero b k hq.1).not

/-- The atlas of the homotopy quotient of an orbibundle over a compact space. -/
def borelAtlas [CompactSpace B] [Nonempty B] :
    OrbiAtlas E.borelProj (range E.borelZero)ᶜ m where
  chart i := E.borelOrbiChart (E.exists_cover.choose i.unpair.1) i.unpair.2
  cover z := by
    obtain ⟨k, ⟨b, n⟩, rfl⟩ := exists_sliceMap z
    obtain ⟨i, u, hu, hb⟩ := E.exists_cover.choose_spec b
    refine ⟨Nat.pair i k, ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨(u, n), ⟨hu, mem_univ _⟩, congrArg (fun c : B => sliceMap (Still B) k (c, n)) hb⟩
  change i j q hq q' hq' h := by
    obtain ⟨A, hA⟩ := E.exists_linear_totalSlice hq'.1 hq.1 h.symm
    exact ⟨A, A.injective, hA⟩

end GromovWitten.Orbibundle
