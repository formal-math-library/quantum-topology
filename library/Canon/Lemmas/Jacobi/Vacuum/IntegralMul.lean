import Canon.Lemmas.Jacobi.Vacuum.Glue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The configuration space integral of a disjoint union of trivalent graphs

The density of a union is the product of the densities, as a permutation of the slots that moves
one slot to the other part gives nothing, and the configurations in which a point of one part
meets a point of the other are null. So by Fubini the integral of a union is the product of the
integrals.

## Main results

* `Jacobi.Vacuum.configurationDensity_glue`;
* `Jacobi.Vacuum.integral_glue`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Vacuum

open Diagram

variable {N a b : ℕ}

/-- Three-space. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

/-- The slots of a union, from those of the parts. -/
def slotEquiv (e : Fin a ⊕ Fin b ≃ Fin N) : (Fin a × Fin 3) ⊕ (Fin b × Fin 3) ≃ Fin N × Fin 3 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (e.prodCongr (Equiv.refl _))

theorem slotEquiv_inl (e : Fin a ⊕ Fin b ≃ Fin N) (h : Fin a × Fin 3) :
    slotEquiv e (Sum.inl h) = (e (Sum.inl h.1), h.2) := rfl

theorem slotEquiv_inr (e : Fin a ⊕ Fin b ≃ Fin N) (h : Fin b × Fin 3) :
    slotEquiv e (Sum.inr h) = (e (Sum.inr h.1), h.2) := rfl

/-- With increasing numberings the tails of a union are the tails of the parts. -/
theorem tailSlots_glue (e : Fin a ⊕ Fin b ≃ Fin N) (hl : StrictMono fun i => e (Sum.inl i))
    (hr : StrictMono fun i => e (Sum.inr i)) (D : Diagram (Fin a) Empty)
    (E : Diagram (Fin b) Empty) :
    (glue e D E).tailSlots = (D.tailSlots.disjSum E.tailSlots).map (slotEquiv e).toEmbedding := by
  ext h
  obtain ⟨h | h, rfl⟩ := (slotEquiv e).surjective h
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.inl_mem_disjSum]
    simp only [tailSlots, Finset.mem_filter, Finset.mem_univ, true_and, slotEquiv_inl,
      slotPair_glue_inl, Prod.mk.eta, Prod.Lex.toLex_lt_toLex]
    simp only [hl.lt_iff_lt, hl.injective.eq_iff]
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.inr_mem_disjSum]
    simp only [tailSlots, Finset.mem_filter, Finset.mem_univ, true_and, slotEquiv_inr,
      slotPair_glue_inr, Prod.mk.eta, Prod.Lex.toLex_lt_toLex]
    simp only [hr.lt_iff_lt, hr.injective.eq_iff]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The value of a two-form on the components at two vertices of two vectors of a frame. -/
def edgeValue {m : ℕ} (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (u : Fin m × Fin 3 → 𝔼) (p q : Fin m) (k l : Fin m × Fin 3) : ℝ :=
  η (x p, x q) ![(slotVector p u k, slotVector q u k), (slotVector p u l, slotVector q u l)]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value vanishes when the first vector is at neither vertex. -/
theorem edgeValue_eq_zero_left {m : ℕ}
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (u : Fin m × Fin 3 → 𝔼) {p q : Fin m} {k l : Fin m × Fin 3} (hp : k.1 ≠ p)
    (hq : k.1 ≠ q) : edgeValue η x u p q k l = 0 :=
  (η _).map_coord_zero 0 <| by
    change ((slotVector p u k, slotVector q u k) : 𝔼 × 𝔼) = 0
    rw [slotVector, slotVector, if_neg hp, if_neg hq]
    rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value vanishes when the second vector is at neither vertex. -/
theorem edgeValue_eq_zero_right {m : ℕ}
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (u : Fin m × Fin 3 → 𝔼) {p q : Fin m} {k l : Fin m × Fin 3} (hp : l.1 ≠ p)
    (hq : l.1 ≠ q) : edgeValue η x u p q k l = 0 :=
  (η _).map_coord_zero 1 <| by
    change ((slotVector p u l, slotVector q u l) : 𝔼 × 𝔼) = 0
    rw [slotVector, slotVector, if_neg hp, if_neg hq]
    rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value on the components of a part is that of the part. -/
theorem edgeValue_comp {m n : ℕ}
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin n → M) (u : Fin n × Fin 3 → 𝔼) {f : Fin m → Fin n} (hf : Function.Injective f)
    (p q : Fin m) (k l : Fin m × Fin 3) :
    edgeValue η x u (f p) (f q) (f k.1, k.2) (f l.1, l.2) =
      edgeValue η (fun v => x (f v)) (fun h => u (f h.1, h.2)) p q k l := by
  simp only [edgeValue, slotVector, hf.eq_iff]

/-- The density of a union is the product of the densities. -/
theorem configurationDensity_glue (e : Fin a ⊕ Fin b ≃ Fin N)
    (hl : StrictMono fun i => e (Sum.inl i)) (hr : StrictMono fun i => e (Sum.inr i))
    (D : Diagram (Fin a) Empty) (E : Diagram (Fin b) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin N → M)
    (u : Fin N × Fin 3 → 𝔼) :
    (glue e D E).configurationDensity η x u =
      D.configurationDensity η (fun v => x (e (Sum.inl v))) (fun h => u (e (Sum.inl h.1), h.2)) *
      E.configurationDensity η (fun v => x (e (Sum.inr v))) (fun h => u (e (Sum.inr h.1), h.2)) := by
  classical
  set G := glue e D E
  set Φ := slotEquiv e
  let T : Equiv.Perm (Fin N × Fin 3) → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ h ∈ G.tailSlots, edgeValue η x u h.1 (G.slotPair h).1 (σ h) (σ (G.slotPair h))
  let ι : Equiv.Perm (Fin a × Fin 3) × Equiv.Perm (Fin b × Fin 3) →
      Equiv.Perm (Fin N × Fin 3) := fun p => Φ.permCongr (Equiv.Perm.sumCongrHom _ _ p)
  have hι : Function.Injective ι :=
    Φ.permCongr.injective.comp Equiv.Perm.sumCongrHom_injective
  have hzero : ∀ σ, σ ∉ Finset.univ.image ι → T σ = 0 := by
    intro σ hσ
    have hmap : ¬ MapsTo (Φ.permCongr.symm σ) (range Sum.inl) (range Sum.inl) := by
      intro hm
      obtain ⟨p, hp⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      refine hσ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, ?_⟩)
      simp only [ι, hp, Equiv.apply_symm_apply]
    simp only [MapsTo, forall_mem_range, not_forall] at hmap
    obtain ⟨h, hh⟩ := hmap
    obtain ⟨k, hk⟩ : ∃ k, Φ.permCongr.symm σ (Sum.inl h) = Sum.inr k := by
      rcases hy : Φ.permCongr.symm σ (Sum.inl h) with k | k
      · exact absurd ⟨k, hy.symm⟩ hh
      · exact ⟨k, rfl⟩
    have hσh : σ (Φ (Sum.inl h)) = Φ (Sum.inr k) := by
      rw [← hk]; simp [Equiv.permCongr_def]
    have hne : ∀ v : Fin a, (σ (Φ (Sum.inl h))).1 ≠ e (Sum.inl v) := fun v => by
      rw [hσh]
      simp [Φ, slotEquiv_inr]
    have hfst : ∀ h' : Fin a × Fin 3, (Φ (Sum.inl h')).1 = e (Sum.inl h'.1) := fun _ => rfl
    have hpair : ∀ h' : Fin a × Fin 3, G.slotPair (Φ (Sum.inl h')) = Φ (Sum.inl (D.slotPair h')) :=
      fun h' => slotPair_glue_inl e D E h'.1 h'.2
    refine mul_eq_zero_of_right _ ?_
    rcases lt_or_gt_of_ne (fun q => slotPair_ne G (Φ (Sum.inl h)) (toLex.injective q)) with hlt | hlt
    · have hmem : G.slotPair (Φ (Sum.inl h)) ∈ G.tailSlots := by
        simp [tailSlots, slotPair_slotPair, hlt]
      refine Finset.prod_eq_zero hmem ?_
      rw [slotPair_slotPair, hpair, hfst, hfst]
      exact edgeValue_eq_zero_right η x u (hne _) (hne _)
    · have hmem : Φ (Sum.inl h) ∈ G.tailSlots := by simp [tailSlots, hlt]
      refine Finset.prod_eq_zero hmem ?_
      rw [hpair, hfst, hfst]
      exact edgeValue_eq_zero_left η x u (hne _) (hne _)
  have hcard : G.tailSlots.card = D.tailSlots.card + E.tailSlots.card := by
    rw [tailSlots_glue e hl hr, Finset.card_map, Finset.card_disjSum]
  simp only [configurationDensity, edgeWedge]
  change ((2 : ℝ) ^ G.tailSlots.card)⁻¹ * ∑ σ, T σ = _
  rw [← Finset.sum_subset (Finset.subset_univ _) fun σ _ => hzero σ,
    Finset.sum_image hι.injOn, hcard, pow_add, mul_inv,
    Fintype.sum_prod_type, mul_mul_mul_comm]
  congr 1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
  have happ : ∀ p, ι (σ₁, σ₂) (Φ p) = Φ (Sum.map σ₁ σ₂ p) := fun p => by
    simp [ι, Equiv.permCongr_def]
  simp only [T]
  rw [mul_mul_mul_comm]
  congr 1
  · simp [ι, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rw [tailSlots_glue e hl hr, Finset.prod_map, Finset.prod_disjSum]
  have hpl : ∀ h, G.slotPair (Φ (Sum.inl h)) = Φ (Sum.inl (D.slotPair h)) := fun h =>
    slotPair_glue_inl e D E h.1 h.2
  have hpr : ∀ h, G.slotPair (Φ (Sum.inr h)) = Φ (Sum.inr (E.slotPair h)) := fun h =>
    slotPair_glue_inr e D E h.1 h.2
  congr 1
  · refine Finset.prod_congr rfl fun h _ => ?_
    change edgeValue η x u (Φ (Sum.inl h)).1 (G.slotPair (Φ (Sum.inl h))).1
      (ι (σ₁, σ₂) (Φ (Sum.inl h))) (ι (σ₁, σ₂) (G.slotPair (Φ (Sum.inl h)))) = _
    rw [hpl, happ, happ]
    exact edgeValue_comp η x u hl.injective h.1 (D.slotPair h).1 (σ₁ h) (σ₁ (D.slotPair h))
  · refine Finset.prod_congr rfl fun h _ => ?_
    change edgeValue η x u (Φ (Sum.inr h)).1 (G.slotPair (Φ (Sum.inr h))).1
      (ι (σ₁, σ₂) (Φ (Sum.inr h))) (ι (σ₁, σ₂) (G.slotPair (Φ (Sum.inr h)))) = _
    rw [hpr, happ, happ]
    exact edgeValue_comp η x u hr.injective h.1 (E.slotPair h).1 (σ₂ h) (σ₂ (E.slotPair h))

/-- The weighted integrand of a union is the product of those of the parts. -/
theorem weightedIntegrand_glue (o : Manifold.Orientation (𝓡 3) M) (e : Fin a ⊕ Fin b ≃ Fin N)
    (hl : StrictMono fun i => e (Sum.inl i)) (hr : StrictMono fun i => e (Sum.inr i))
    (D : Diagram (Fin a) Empty) (E : Diagram (Fin b) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (ρ : M → M → ℝ)
    (c : Fin N → M) (y : Fin N → 𝔼) :
    weightedIntegrand o ((glue e D E).configurationDensity η) ρ c y =
      weightedIntegrand o (D.configurationDensity η) ρ (fun v => c (e (Sum.inl v)))
          (fun v => y (e (Sum.inl v))) *
        weightedIntegrand o (E.configurationDensity η) ρ (fun v => c (e (Sum.inr v)))
          (fun v => y (e (Sum.inr v))) := by
  simp only [weightedIntegrand, configurationSign, configurationDensity_glue e hl hr]
  simp only [← Equiv.prod_comp e, Fintype.prod_sum_type]
  unfold configurationChartFrame
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates at which two points of a configuration are one point of the manifold are
null. -/
theorem volume_collision_eq_zero (c : Fin N → M) {p q : Fin N} (hpq : p ≠ q) :
    volume {y : Fin N → 𝔼 | y p ∈ (extChartAt (𝓡 3) (c p)).target ∧
      y q ∈ (extChartAt (𝓡 3) (c q)).target ∧
      (extChartAt (𝓡 3) (c p)).symm (y p) = (extChartAt (𝓡 3) (c q)).symm (y q)} = 0 := by
  classical
  set P := extChartAt (𝓡 3) (c p)
  set Q := extChartAt (𝓡 3) (c q)
  set S : Set 𝔼 := Q.target ∩ Q.symm ⁻¹' P.source with hS
  have hSo : IsOpen S :=
    (continuousOn_extChartAt_symm (I := 𝓡 3) (c q)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) (isOpen_extChartAt_source _)
  set g : 𝔼 → 𝔼 := S.piecewise (fun z => P (Q.symm z)) 0 with hg
  have hgm : Measurable g := by
    refine ContinuousOn.measurable_piecewise ?_ continuous_zero.continuousOn hSo.measurableSet
    exact (continuousOn_extChartAt (I := 𝓡 3) (c p)).comp
      ((continuousOn_extChartAt_symm (I := 𝓡 3) (c q)).mono inter_subset_left) fun z hz => hz.2
  refine measure_mono_null (t := {y : Fin N → 𝔼 | y p = g (y q)}) ?_ ?_
  · rintro y ⟨hp, hq, h⟩
    have hy : y q ∈ S := ⟨hq, by rw [mem_preimage, ← h]; exact P.map_target hp⟩
    change y p = g (y q)
    rw [hg, piecewise_eq_of_mem _ _ _ hy, ← h, P.right_inv hp]
  · cases N with
    | zero => exact p.elim0
    | succ n =>
      obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hpq.symm
      have hset : MeasurableSet {z : 𝔼 × (Fin n → 𝔼) | z.1 = g (z.2 q')} :=
        measurableSet_eq_fun measurable_fst
          (hgm.comp ((measurable_pi_apply q').comp measurable_snd))
      have hpre : {y : Fin (n + 1) → 𝔼 | y p = g (y (p.succAbove q'))} =
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝔼) p ⁻¹'
            {z : 𝔼 × (Fin n → 𝔼) | z.1 = g (z.2 q')} := rfl
      rw [hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => 𝔼) p).measure_preimage
        hset.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hset]
      refine (lintegral_congr fun r => ?_).trans lintegral_zero
      exact measure_singleton (g (r q'))

variable [T2Space M] [CompactSpace M]

/-- The integral of a union is the product of the integrals of the parts. -/
theorem integral_glue (o : Manifold.Orientation (𝓡 3) M) (e : Fin a ⊕ Fin b ≃ Fin N)
    (hl : StrictMono fun i => e (Sum.inl i)) (hr : StrictMono fun i => e (Sum.inr i))
    {D : Diagram (Fin a) Empty} {E : Diagram (Fin b) Empty}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {r r₁ r₂ : ℝ}
    (h : (glue e D E).IsConfigurationIntegral o η r) (h₁ : D.IsConfigurationIntegral o η r₁)
    (h₂ : E.IsConfigurationIntegral o η r₂) : r = r₁ * r₂ := by
  classical
  replace h := h.2.2
  replace h₁ := h₁.2.2
  replace h₂ := h₂.2.2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  rw [← (h ρ hρ).2, ← (h₁ ρ hρ).2, ← (h₂ ρ hρ).2]
  have hfin : {i : M | (Function.support (ρ i)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  have hsupp : ∀ {m : ℕ} (G : Diagram (Fin m) Empty), (Function.support fun c : Fin m → M =>
      ∫ y in configurationChartDomain c,
        weightedIntegrand o (G.configurationDensity η) (fun i j => ρ i j) c y).Finite := by
    intro m G
    refine (Set.Finite.pi' fun _ => hfin).subset fun c hc v => ?_
    by_contra hv
    refine hc ?_
    have h0 : ∀ z, ρ (c v) z = 0 := by
      intro z
      by_contra hz
      exact hv ⟨z, hz⟩
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    rw [weightedIntegrand, Finset.prod_eq_zero (Finset.mem_univ v) (h0 _), zero_mul, zero_mul]
  let Ψ : (Fin N → 𝔼) ≃ᵐ (Fin a → 𝔼) × (Fin b → 𝔼) :=
    (MeasurableEquiv.piCongrLeft (fun _ => 𝔼) e).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => 𝔼)
  have hΨ : MeasurePreserving Ψ volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ => 𝔼) e).symm _).trans
      (volume_measurePreserving_sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => 𝔼)
  have hΨ_apply : ∀ y, Ψ y = (fun v => y (e (Sum.inl v)), fun v => y (e (Sum.inr v))) :=
    fun _ => rfl
  have hmul : ∀ c : Fin N → M,
      ∫ y in configurationChartDomain c,
          weightedIntegrand o ((glue e D E).configurationDensity η) (fun i j => ρ i j) c y =
        (∫ y in configurationChartDomain (fun v => c (e (Sum.inl v))),
            weightedIntegrand o (D.configurationDensity η) (fun i j => ρ i j)
              (fun v => c (e (Sum.inl v))) y) *
        ∫ y in configurationChartDomain (fun v => c (e (Sum.inr v))),
            weightedIntegrand o (E.configurationDensity η) (fun i j => ρ i j)
              (fun v => c (e (Sum.inr v))) y := by
    intro c
    rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod,
      ← hΨ.setIntegral_preimage_emb Ψ.measurableEmbedding]
    simp only [weightedIntegrand_glue o e hl hr, hΨ_apply]
    refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun y hy => hy.2 ?_) measure_empty
      rw [mem_preimage, hΨ_apply]
      obtain ⟨hy1, hy2⟩ := hy.1
      exact ⟨⟨fun v => hy1 _, fun v w hvw => hl.injective (hy2 hvw)⟩,
        ⟨fun v => hy1 _, fun v w hvw => hr.injective (hy2 hvw)⟩⟩
    · refine measure_mono_null (t := ⋃ p : Fin a × Fin b,
          {y : Fin N → 𝔼 | y (e (Sum.inl p.1)) ∈ (extChartAt (𝓡 3) (c (e (Sum.inl p.1)))).target ∧
            y (e (Sum.inr p.2)) ∈ (extChartAt (𝓡 3) (c (e (Sum.inr p.2)))).target ∧
            (extChartAt (𝓡 3) (c (e (Sum.inl p.1)))).symm (y (e (Sum.inl p.1))) =
              (extChartAt (𝓡 3) (c (e (Sum.inr p.2)))).symm (y (e (Sum.inr p.2)))}) ?_
        (measure_iUnion_null fun p => volume_collision_eq_zero c (by simp))
      rintro y ⟨⟨⟨hy1, hi1⟩, hy2, hi2⟩, hny⟩
      by_contra hne
      refine hny ⟨fun v => ?_, fun v w hvw => ?_⟩
      · obtain ⟨v | v, rfl⟩ := e.surjective v
        · exact hy1 v
        · exact hy2 v
      · obtain ⟨v | v, rfl⟩ := e.surjective v <;> obtain ⟨w | w, rfl⟩ := e.surjective w
        · exact congrArg (fun i => e (Sum.inl i)) (hi1 hvw)
        · exact (hne (mem_iUnion.2 ⟨(v, w), hy1 v, hy2 w, hvw⟩)).elim
        · exact (hne (mem_iUnion.2 ⟨(w, v), hy1 w, hy2 v, hvw.symm⟩)).elim
        · exact congrArg (fun i => e (Sum.inr i)) (hi2 hvw)
  simp only [hmul]
  let C : (Fin N → M) ≃ (Fin a → M) × (Fin b → M) :=
    (Equiv.arrowCongr e.symm (Equiv.refl M)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let F₁ : (Fin a → M) → ℝ := fun c => ∫ y in configurationChartDomain c,
    weightedIntegrand o (D.configurationDensity η) (fun i j => ρ i j) c y
  let F₂ : (Fin b → M) → ℝ := fun c => ∫ y in configurationChartDomain c,
    weightedIntegrand o (E.configurationDensity η) (fun i j => ρ i j) c y
  change ∑ᶠ c, F₁ (C c).1 * F₂ (C c).2 = (∑ᶠ c, F₁ c) * ∑ᶠ c, F₂ c
  rw [finsum_comp_equiv C (f := fun p => F₁ p.1 * F₂ p.2), finsum_curry, finsum_mul _ _]
  · simp only [mul_finsum]
  · refine ((hsupp D).prod (hsupp E)).subset fun p hp => ?_
    exact Set.mem_prod.2 ⟨fun h0 => hp (by simp only [F₁] at h0 ⊢; simp [h0]),
      fun h0 => hp (by simp only [F₂] at h0 ⊢; simp [h0])⟩

end Jacobi.Vacuum
