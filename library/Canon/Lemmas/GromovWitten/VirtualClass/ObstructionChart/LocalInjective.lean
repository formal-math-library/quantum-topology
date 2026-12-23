/-
Charts of obstruction theories without obstructions are locally injective.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ChartStabilizer
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Degree

/-!
# Charts without obstructions

A chart of an obstruction theory without obstructions describes the objects by an open set of
deformations.  Where the number of automorphisms of the objects is locally constant, it is the same
for the deformations, and different deformations in the chart of an orbifold are different objects.

## Main results

* `GromovWitten.ObstructionChart.isOpen_domain`: the deformations are an open set.
* `GromovWitten.ObstructionChart.exists_injOn_toSpace`: different deformations are different
  objects.
-/

open Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)}

namespace ObstructionChart

variable (K : ObstructionChart aut chart i)

/-- **Without obstructions** the deformations that are objects are an open set. -/
theorem isOpen_domain (h0 : K.obstructionRank = 0) :
    IsOpen {x : K.deformations.Total | x ∈ K.domain} := by
  have h {v : ℕ} (hv : v = 0) {w : Fin v → ℕ} (E : Orbibundle chart w) (x : E.Total) :
      x ∈ range E.zero := by
    subst hv
    exact E.mem_range_zero x
  obtain ⟨U, hU, hUh⟩ := K.exists_isOpen
  convert hU using 1
  exact Set.ext fun x => (hUh x).trans (and_iff_left (h h0 _ _))

variable [T2Space B] {weight : B → ℕ}

/-- Near a deformation there are as many automorphisms as at it, and different deformations are
different objects, where the number of automorphisms of the objects is constant. -/
theorem exists_isOpen_injOn (hB : IsOrbifoldAtlas weight chart) {y : K.domain}
    (hy : ∀ᶠ x in 𝓝 (K.toSpace y), aut x = aut (K.toSpace y)) :
    ∃ O : Set K.domain, IsOpen O ∧ y ∈ O ∧ InjOn K.toSpace O ∧ ∀ z ∈ O,
      K.deformations.stabilizerCard z.1 = K.deformations.stabilizerCard y.1 := by
  classical
  have : T2Space K.action.Space := K.deformations.t2Space
  let σ (z : K.domain) : ℕ := K.deformations.stabilizerCard z.1
  have hσ (z : K.domain) : (0 : ℚ) < σ z := Nat.cast_pos.2 (K.deformations.stabilizerCard_pos z.1)
  have hP := K.finite_preimage y
  obtain ⟨U, hU, hUd⟩ := hP.t2_separation
  -- near a preimage there are not more automorphisms
  have hA (z : K.domain) : ∃ A : Set K.domain, IsOpen A ∧ z ∈ A ∧ A ⊆ U z ∧
      ∀ z' ∈ A, σ z' ≤ σ z := by
    have h : ∀ᶠ z' in 𝓝 z, σ z' ≤ σ z := (continuous_subtype_val.tendsto z).eventually
      (K.deformations.eventually_stabilizerCard_le hB z.1)
    obtain ⟨A, hA, hAo, hzA⟩ := eventually_nhds_iff.1 h
    exact ⟨A ∩ U z, hAo.inter (hU z).2, ⟨hzA, (hU z).1⟩, inter_subset_right, fun z' h => hA z' h.1⟩
  choose A hAo hzA hAU hAσ using hA
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 hy
  -- over nearby objects there is exactly one deformation near each preimage
  have key : ∀ z ∈ A y ∩ K.toSpace ⁻¹' (V ∩ ⋂ z ∈ hP.toFinset, K.toSpace '' A z), σ z = σ y ∧
      ∀ z' ∈ A y, K.toSpace z' = K.toSpace z → z' = z := by
    rintro z ⟨hz, hzV, hzA'⟩
    have hQ := K.finite_preimage z
    have h1 (z₀ : K.domain) : ∃ w, (z₀ = y → w = z) ∧ (z₀ ∈ hP.toFinset →
        w ∈ A z₀ ∧ K.toSpace w = K.toSpace z) := by
      by_cases h : z₀ = y
      · exact ⟨z, fun _ => rfl, fun _ => ⟨h ▸ hz, rfl⟩⟩
      · by_cases h' : z₀ ∈ hP.toFinset
        · obtain ⟨w, hw, hwz⟩ := mem_iInter₂.1 hzA' z₀ h'
          exact ⟨w, fun h1 => absurd h1 h, fun _ => ⟨hw, hwz⟩⟩
        · exact ⟨z, fun _ => rfl, fun h1 => absurd h1 h'⟩
    choose g hgy hg using h1
    have hyP : y ∈ hP.toFinset := hP.mem_toFinset.2 rfl
    have hinj : InjOn g hP.toFinset := fun z₁ h₁ z₂ h₂ h => hUd.elim_set
      (hP.mem_toFinset.1 h₁) (hP.mem_toFinset.1 h₂) (g z₁) (hAU _ (hg z₁ h₁).1)
        (h ▸ hAU _ (hg z₂ h₂).1)
    have hsub : hP.toFinset.image g ⊆ hQ.toFinset :=
      Finset.image_subset_iff.2 fun z₀ h => hQ.mem_toFinset.2 (hg z₀ h).2
    -- the number of sheets
    have hsum : ∑ w ∈ hQ.toFinset, (σ w : ℚ)⁻¹ = ∑ w ∈ hP.toFinset, (σ w : ℚ)⁻¹ := by
      have h2 := K.finsum_div_stabilizerCard z
      have h3 := K.finsum_div_stabilizerCard y
      have ha : (aut (K.toSpace y) : ℚ) ≠ 0 := fun ha => K.degree_pos.ne' (by
        simpa [ha] using h3.symm)
      rw [finsum_mem_eq_finite_toFinset_sum _ hQ, hV _ hzV] at h2
      rw [finsum_mem_eq_finite_toFinset_sum _ hP, ← h2] at h3
      simp only [div_eq_mul_inv, ← Finset.mul_sum] at h3
      exact (mul_left_cancel₀ ha h3).symm
    have hle : ∀ w ∈ hP.toFinset, (σ w : ℚ)⁻¹ ≤ (σ (g w) : ℚ)⁻¹ := fun w hw =>
      inv_anti₀ (hσ _) (Nat.cast_le.2 (hAσ w _ (hg w hw).1))
    have h4 := Finset.sum_le_sum hle
    rw [← Finset.sum_image (f := fun w => (σ w : ℚ)⁻¹) hinj] at h4
    have h5 : hP.toFinset.image g = hQ.toFinset := by
      by_contra hne
      obtain ⟨w, hw, hw'⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne hne)
      exact (h4.trans_lt (Finset.sum_lt_sum_of_subset hsub hw hw' (inv_pos.2 (hσ w))
        fun w _ _ => (inv_pos.2 (hσ w)).le)).ne hsum.symm
    constructor
    · have h6 := (Finset.sum_eq_sum_iff_of_le hle).1 (by
        rw [← Finset.sum_image (f := fun w => (σ w : ℚ)⁻¹) hinj, h5, hsum]) y hyP
      rw [hgy y rfl] at h6
      exact (Nat.cast_injective (inv_injective h6)).symm
    · intro z' hz' h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (h5 ▸ hQ.mem_toFinset.2 h)
      exact hgy w (hUd.elim_set (hP.mem_toFinset.1 hw) (hP.mem_toFinset.1 hyP) _
        (hAU _ (hg w hw).1) (hAU _ hz'))
  refine ⟨A y ∩ K.toSpace ⁻¹' (V ∩ ⋂ z ∈ hP.toFinset, K.toSpace '' A z), ?_, ?_, ?_, ?_⟩
  · exact (hAo y).inter ((hVo.inter (isOpen_biInter_finset fun z _ =>
      K.isOpenMap_toSpace _ (hAo z))).preimage K.toSpace.continuous)
  · exact ⟨hzA y, hyV, mem_iInter₂.2 fun z hz => ⟨z, hzA z, hP.mem_toFinset.1 hz⟩⟩
  · exact fun z hz z' hz' h => (key z' hz').2 z hz.1 h
  · exact fun z hz => (key z hz).1

/-- **Different deformations are different objects**, in a chart of the orbifold of deformations,
for an obstruction theory without obstructions, where the number of automorphisms of the objects is
locally constant. -/
theorem exists_injOn_toSpace (hB : IsOrbifoldAtlas weight chart) (h0 : K.obstructionRank = 0)
    {y : K.domain} (hy : ∀ᶠ x in 𝓝 (K.toSpace y), aut x = aut (K.toSpace y)) {b : B}
    {q : (K.deformations.chartAt b).total.source}
    (hq : (K.deformations.chartAt b).total.map q = y.1) :
    ∃ N : Set (K.deformations.chartAt b).total.source, IsOpen N ∧ q ∈ N ∧
      ∃ f : C(N, K.domain), (∀ p, (f p).1 = (K.deformations.chartAt b).total.map p.1) ∧
        Function.Injective (K.toSpace ∘ f) := by
  let e := (K.deformations.chartAt b).total
  obtain ⟨O, hO, hyO, hinj, hσ⟩ := K.exists_isOpen_injOn hB hy
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨W, hW, hqW, hWq⟩ := e.exists_isOpen_smul_eq q
  refine ⟨W ∩ e.map ⁻¹' (O' ∩ {x | x ∈ K.domain}), hW.inter ((hO'.inter
    (K.isOpen_domain h0)).preimage e.map.continuous), ⟨hqW, ?_, ?_⟩,
      ⟨fun p => ⟨e.map p.1, p.2.2.2⟩, (e.map.continuous.comp continuous_subtype_val).subtype_mk _⟩,
        fun _ => rfl, fun p p' h => Subtype.ext ?_⟩
  · exact hq ▸ hyO
  · exact hq ▸ y.2
  obtain ⟨γ, hγ⟩ := (e.map_eq_iff p.1 p'.1).1 (congrArg Subtype.val (hinj p.2.2.1 p'.2.2.1 h))
  -- the stabilizer of the point is that of `q`
  have h1 : MulAction.stabilizer e.G p.1 = MulAction.stabilizer e.G q := by
    refine Subgroup.eq_of_le_of_card_ge (fun δ hδ => hWq δ p.1 p.2.1 (by
      rw [MulAction.mem_stabilizer_iff.1 hδ]
      exact p.2.1)) (le_of_eq ?_)
    rw [← K.deformations.stabilizerCard_map hB q, ← K.deformations.stabilizerCard_map hB p.1, hq]
    exact (hσ ⟨e.map p.1, p.2.2.2⟩ p.2.2.1).symm
  rw [← hγ]
  exact (MulAction.mem_stabilizer_iff.1 (h1 ▸ MulAction.mem_stabilizer_iff.2
    (hWq γ p.1 p.2.1 (hγ ▸ p'.2.1)))).symm

end ObstructionChart

end GromovWitten
