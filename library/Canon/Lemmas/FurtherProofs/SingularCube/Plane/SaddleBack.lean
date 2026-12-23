/-
Two circles in a plane which merge and split again.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.CircleFactor
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Nested
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleMaps

/-!
# A saddle and the way back

Two circles in a plane merge and split again.  The map of this surface is not zero if the groups of
links with one circle are not: before it one of the two circles is born, and afterwards it dies, and
what results is an isotopy.

## Main results

* `FurtherProofs.SingularCube.LinkGroups.exists_eq_smul_of_areInOrder`: **isotopies of a circle**.
* `FurtherProofs.SingularCube.LinkGroups.IsGrowth.comp_ne_zero`: **a saddle and the way back**.
-/

open Set Filter Jordan
open scoped Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {o : ℂ → ℝ}

/-- A Jordan curve in the cell of another one has its cell there. -/
private theorem cell_subset_cell {b c : Set ℂ} (hb : IsJordanCurve b) (hc : IsJordanCurve c)
    (h : b ⊆ cell c) : cell b ⊆ cell c := by
  refine union_subset (fun z hz => by_contra fun hzc => ?_) h
  exact not_isBounded_outside hc.isCompact ((isBounded_inside hb.isCompact).subset
    (subset_inside_of_isPreconnected hc.isConnected_outside.isPreconnected
      ((disjoint_cell_outside c).symm.mono_right h)
      ((mem_inside_or_mem_outside fun h => hzc (.inr h)).resolve_left fun h => hzc (.inl h)) hz))

/-- A function whose zeros are one circle has one sign off its cell. -/
private theorem mul_pos_of_notMem_cell {f : ℂ → ℝ} (hf : Continuous f)
    (hC : IsJordanCurve (f ⁻¹' {0})) {z w : ℂ} (hz : z ∉ cell (f ⁻¹' {0}))
    (hw : w ∉ cell (f ⁻¹' {0})) : 0 < f z * f w := by
  have h1 {z} (hz : z ∉ cell (f ⁻¹' {0})) : z ∈ outside (f ⁻¹' {0}) :=
    (mem_inside_or_mem_outside fun h => hz (.inr h)).resolve_left fun h => hz (.inl h)
  rcases forall_pos_or_forall_neg hf hC.isConnected_outside.isPreconnected (disjoint_outside _)
    with h | h
  · exact mul_pos (h z (h1 hz)) (h w (h1 hw))
  · exact mul_pos_of_neg_of_neg (h z (h1 hz)) (h w (h1 hw))

/-- Of two circles whose functions are in order, one lies in the cell of the other one. -/
theorem AreInOrder.cell_subset_or {b c : Set ℂ} (hb : IsJordanCurve b) (hc : IsJordanCurve c)
    (h : AreInOrder o b b c) : cell b ⊆ cell c ∨ cell c ⊆ cell b := by
  obtain ⟨_, f, g, -, hf, hg, -, rfl, rfl, h⟩ := h
  refine or_iff_not_imp_left.2 fun h1 => cell_subset_cell hc hb fun z hz => by_contra fun h2 =>
    h1 <| cell_subset_cell hb hc fun w hw => by_contra fun h3 => ?_
  obtain ⟨y, ⟨hy, hy'⟩, hyf, hyg⟩ := Filter.nonempty_of_mem
    (inter_mem (inter_mem hf.eventuallyEq hg.eventuallyEq)
      (inter_mem hb.isCompact_cell.compl_mem_cocompact hc.isCompact_cell.compl_mem_cocompact))
  have h4 := mul_pos_of_notMem_cell hf.contDiff.continuous hb h2 hyf
  have h5 := mul_pos_of_notMem_cell hg.contDiff.continuous hc h3 hyg
  have hz : g z = 0 := hz
  have hw : f w = 0 := hw
  rw [hy] at h4
  rw [hy'] at h5
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> rcases mul_pos_iff.1 h4 with h6 | h6 <;> nlinarith [h z, h w]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {U L₀ K : Set Y} {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y}

/-- **Composites** of the maps of growing regions. -/
theorem LinkGroups.IsGrowth.exists_apply_eq_of_areInOrder (hκ : IsChartOff U κ)
    (hK : Disjoint K (range κ)) {Z₁ Z₂ Z₃ : Set ℂ} (h : AreInOrder o Z₁ Z₂ Z₃)
    {m : T.Group (planeLink κ K Z₁) →+ T.Group (planeLink κ K Z₂)}
    {m' : T.Group (planeLink κ K Z₂) →+ T.Group (planeLink κ K Z₃)}
    {m'' : T.Group (planeLink κ K Z₁) →+ T.Group (planeLink κ K Z₃)} (hm : T.IsGrowth κ _ _ m)
    (hm' : T.IsGrowth κ _ _ m') (hm'' : T.IsGrowth κ _ _ m'') :
    ∃ s : ℤˣ, ∀ x, m' (m x) = s • m'' x := by
  obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃, rfl, rfl, rfl, h⟩ := h
  exact hm.exists_apply_eq hκ (isChange_planeLink hκ.injective hK h₁ h₂)
    (isChange_planeLink hκ.injective hK h₂ h₃) h hm' hm''

/-- **Isotopies of one circle** have inverses up to sign. -/
theorem LinkGroups.exists_eq_smul_of_areInOrder (hκ : IsChartOff U κ) (hL : IsLink U L₀ K)
    (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {b c : Set ℂ}
    (hb : IsJordanCurve b) (hc : IsJordanCurve c) (h : AreInOrder o b b c)
    {u : T.Group (planeLink κ K b) →+ T.Group (planeLink κ K c)}
    {v : T.Group (planeLink κ K c) →+ T.Group (planeLink κ K b)} (hu : T.IsGrowth κ _ _ u)
    (hv : T.IsGrowth κ _ _ v) : ∃ s : ℤˣ, ∀ x, v (u x) = s • x := by
  obtain ⟨B, hB⟩ : ∃ B, b = ∅ ∪ B := ⟨b, (empty_union b).symm⟩
  obtain ⟨C, hC⟩ : ∃ C, c = ∅ ∪ C := ⟨c, (empty_union c).symm⟩
  have hbc := h.cell_subset_or hb hc
  have hb' := hB ▸ hb
  have hc' := hC ▸ hc
  subst hB hC
  rw [empty_union] at hb' hc'
  rw [empty_union, empty_union] at hbc
  exact hbc.elim (fun hbc => (exists_eq_smul_of_nested hκ hL hK ho hb' hc' hbc isClosed_empty
    (disjoint_empty _) h hu hv).1) fun hbc => (exists_eq_smul_of_nested hκ hL hK ho hc' hb' hbc
      isClosed_empty (disjoint_empty _) h.reverse hv hu).2

/-- **Two circles merge and split again**: the composite is not zero. -/
theorem LinkGroups.IsGrowth.comp_ne_zero (hκ : IsChartOff U κ) (hL : IsLink U L₀ K)
    (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hT : ∀ {f}, IsPicture o f → Nontrivial (T.Group (planeLink κ K (f ⁻¹' {0})))) {f g : ℂ → ℝ}
    (hf : IsPicture o f) (hg : IsPicture o g) (hfg : f ≤ g ∨ g ≤ f) {a b : Set ℂ}
    (ha : IsJordanCurve a) (hb : IsJordanCurve b) (hc : IsJordanCurve (g ⁻¹' {0}))
    (hab : Disjoint a b) (hf0 : f ⁻¹' {0} = a ∪ b) {p q : ℂ} (hp : p ∈ a) (hq : q ∈ b)
    (hpf : ∀ᶠ z in 𝓝 p, f z = 0 ↔ g z = 0) (hqf : ∀ᶠ z in 𝓝 q, f z = 0 ↔ g z = 0)
    {m : T.Group (planeLink κ K (f ⁻¹' {0})) →+ T.Group (planeLink κ K (g ⁻¹' {0}))}
    {m' : T.Group (planeLink κ K (g ⁻¹' {0})) →+ T.Group (planeLink κ K (f ⁻¹' {0}))}
    (hm : T.IsGrowth κ _ _ m) (hm' : T.IsGrowth κ _ _ m') : m'.comp m ≠ 0 := by
  wlog h : Disjoint (cell a) b generalizing a b p q
  · obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h
    exact this hb ha hab.symm (hf0.trans (union_comm a b)) hq hp hqf hpf
      ((disjoint_inside a).mono_left (ha.cell_subset_inside_of_mem hb hab.symm hz' hz))
  have hp' : g p = 0 := hpf.self_of_nhds.1 (hf0.superset (.inl hp))
  have hq' : g q = 0 := hqf.self_of_nhds.1 (hf0.superset (.inr hq))
  have h1 := (hf.areInOrder_of_saddle hg hfg (Z := ∅) (a := a) (b := b) isClosed_empty ha hb hc
    (by rw [hf0, empty_union, union_comm]) (empty_union _).symm h (disjoint_empty _) ⟨hp, hp'⟩
    ⟨hq, hq'⟩ hpf hqf).1
  rw [empty_union, empty_union, union_comm, ← hf0] at h1
  obtain ⟨β, hβ⟩ := T.exists_isGrowth_planeLink hκ hL hK ho h1.left
  obtain ⟨δ, hδ⟩ := T.exists_isGrowth_planeLink hκ hL hK ho h1.left.reverse
  obtain ⟨u, hu⟩ := T.exists_isGrowth_planeLink hκ hL hK ho h1.outer
  obtain ⟨v, hv⟩ := T.exists_isGrowth_planeLink hκ hL hK ho h1.outer.reverse
  obtain ⟨s, hs⟩ := hβ.exists_apply_eq_of_areInOrder hκ hK h1 hm hu
  obtain ⟨t, ht⟩ := hm'.exists_apply_eq_of_areInOrder hκ hK h1.symm hδ hv
  obtain ⟨r, hr⟩ := exists_eq_smul_of_areInOrder hκ hL hK ho hb hc h1.outer hu hv
  obtain ⟨f', -, -, hf', -, -, rfl, -⟩ := h1
  have := hT hf'
  obtain ⟨x, hx⟩ := exists_ne (0 : T.Group (planeLink κ K (f' ⁻¹' {0})))
  intro h0
  have h2 : δ (m' (m (β x))) = 0 := (congrArg δ (DFunLike.congr_fun h0 (β x))).trans (map_zero δ)
  rw [hs, Units.smul_def, map_zsmul, map_zsmul, ht, hr] at h2
  simp [Units.smul_def, hx] at h2

end FurtherProofs.SingularCube
