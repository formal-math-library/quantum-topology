/-
The signs of a topological triangulation of an oriented three-manifold.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.FurtherTheory.TuraevViro.Cofaces
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# The signs of a topological triangulation

Every triangulation of a compact oriented three-manifold with boundary, differentiable or not, has
signs on its tetrahedra whose chain is a fundamental cycle relative to the boundary.

## Main results

* `TriangulationB.exists_sign`: the sign of a top simplex.
* `TriangulationB.exists_isFundamentalCycle_signedChain`: the signs.
-/

open Set Filter Topology Module AlgebraicTopology
open scoped Manifold

noncomputable section

namespace TriangulationB

section Sign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {T : TriangulationB M}

/-- **The sign of a top simplex** of a topological triangulation: with it the simplex represents the
orientation at all its inner points. -/
theorem exists_sign (o : Manifold.Orientation I M) {d : ℕ} (hd : finrank ℝ E = d + 1)
    (s : T.Simplex (d + 1)) (hint : ∀ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) →
      I.IsInteriorPoint (s.toSingular b)) :
    ∃ c : ℤˣ, ∀ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) →
      Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet (c : ℤ)) (s.toSingular b) := by
  obtain ⟨b₀, hb₀, hgen⟩ := exists_stdSimplex_point_forall_homologousRel.{0} d
  have hb₀' : ∀ i, b₀ i ≠ 0 := fun i => (hb₀ i).ne'
  have hmax : ∀ t ∈ T.complex.faces, s.1 ⊆ t → t = s.1 := fun t ht hst =>
    (Finset.eq_of_subset_of_card_le hst (by
      have hk := Simplex.le_finrank I
        (⟨t, ht, (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem t ht))).symm⟩ :
          T.Simplex (t.card - 1))
      rw [s.2.2]
      omega)).symm
  obtain ⟨h0, h1⟩ := hgen s.toSingular s.isEmbedding_toSingular
    (s.range_toSingular_mem_nhds hmax hb₀')
  change ∀ k : ℤ, HomologousRel {s.toSingular b₀}ᶜ (Finsupp.single s.toSSet k) 0 → k = 0 at h0
  obtain ⟨z, -, hz, hzo⟩ := Manifold.exists_isLocalCycleAt_mem (o := o) hd (hint b₀ hb₀') univ_mem
  obtain ⟨m, hm⟩ : ∃ m : ℤ, HomologousRel {s.toSingular b₀}ᶜ z (Finsupp.single s.toSSet m) :=
    h1 z hz
  -- the boundary of the simplex lies on its faces
  set B : Set M := s.toSingular '' {b | ∃ i, b i = 0}
  have hbd (c : ℤ) : singularChainBoundary M (d + 1) (Finsupp.single s.toSSet c) ∈
      singularChainsIn M B d := by
    rw [singularChainBoundary_single_eq_sum_single]
    refine Submodule.sum_mem _ fun i _ =>
      single_mem_singularChainsIn_of_forall_mem _ (fun y => ?_) _
    rw [Simplex.toSSet_δ, Simplex.toMap_toSSet, ← Simplex.toSingular_map_succAbove]
    exact ⟨_, ⟨i, stdFace_apply_self i y⟩, rfl⟩
  have hB : ∀ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) → s.toSingular b ∉ B := by
    rintro b hb ⟨b', ⟨i, hi⟩, e⟩
    exact hb i (s.isEmbedding_toSingular.injective e ▸ hi)
  -- the coefficient at the point `b₀` is a sign
  obtain ⟨n, hn⟩ := hzo.exists_homologousRel_zsmul hd (hint b₀ hb₀') (singularChainsIn_mono
    (subset_compl_singleton_iff.2 (hB b₀ hb₀')) _ (hbd 1))
  have hnm : n * m = 1 := by
    have h := ((hm.zsmul n).symm.trans hn).symm
    rw [Finsupp.smul_single, smul_eq_mul] at h
    have h2 := h.symm.add (HomologousRel.refl _ (-Finsupp.single s.toSSet 1))
    rw [← Finsupp.single_neg, ← Finsupp.single_add, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero] at h2
    linarith [h0 _ h2]
  refine ⟨⟨m, n, by rwa [mul_comm], hnm⟩, fun b hb => ?_⟩
  -- the inner points are connected
  have hconn : IsPreconnected {b : stdSimplex ℝ (Fin (d + 2)) | ∀ i, b i ≠ 0} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have hval : (Subtype.val '' {b : stdSimplex ℝ (Fin (d + 2)) | ∀ i, b i ≠ 0} :
        Set (Fin (d + 2) → ℝ)) = stdSimplex ℝ (Fin (d + 2)) ∩ ⋂ i, {y | 0 < y i} := by
      ext y
      simp only [mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨z, hz, he⟩ => he ▸ ⟨z.2, fun i => (z.2.1 i).lt_of_ne' (hz i)⟩,
        fun ⟨hy, h⟩ => ⟨⟨y, hy⟩, fun i => (h i).ne', rfl⟩⟩
    rw [hval]
    exact ((convex_stdSimplex ℝ _).inter (convex_iInter fun i =>
      convex_halfSpace_gt (LinearMap.proj (R := ℝ) i).isLinear 0)).isPreconnected
  have hclosed : IsClosed B := by
    refine (IsCompact.image ?_ s.toSingular.continuous).isClosed
    refine IsClosed.isCompact ?_
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  refine FurtherTheory.isLocalCycleAt_of_isPreconnected hd (hconn.image _
    s.toSingular.continuous.continuousOn) ?_ hclosed.isOpen_compl ?_ ?_
    (mem_image_of_mem _ hb₀') (mem_image_of_mem _ hb) (hzo.of_homologousRel hm)
  · rintro _ ⟨b, hb, rfl⟩
    exact hint b hb
  · rintro _ ⟨b, hb, rfl⟩
    exact hB b hb
  · rw [compl_compl]
    exact hbd m

/-- **Signs cancel** on a simplex of codimension one in the interior of the manifold. -/
theorem sign_add_sign_eq_zero {o : Manifold.Orientation I M} {d : ℕ} (hd : finrank ℝ E = d + 1)
    {σ : T.Simplex (d + 1) → ℤˣ} (hσ : ∀ s b, (∀ i, b i ≠ 0) → Manifold.IsLocalCycleAt o
      (Finsupp.single s.toSSet ((σ s : ℤˣ) : ℤ)) (s.toSingular b)) {s₁ s₂ : T.Simplex (d + 1)}
    (h12 : s₁ ≠ s₂) {i₁ i₂ : Fin (d + 2)} (h : s₁.face i₁ = s₂.face i₂)
    (hx : I.IsInteriorPoint ((s₁.face i₁).toSingular stdSimplex.barycenter)) :
    (-1 : ℤ) ^ (i₁ : ℕ) * ((σ s₁ : ℤˣ) : ℤ) + (-1) ^ (i₂ : ℕ) * ((σ s₂ : ℤˣ) : ℤ) = 0 := by
  classical
  set t := s₁.face i₁ with ht
  have hb₀ : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  -- the other `d`-simplices form a closed set that misses the barycentre of `t`
  let K : Set M := ⋃ t' ∈ (Finset.univ.erase t : Finset (T.Simplex d)), range t'.toSingular
  have hK : IsClosed K := Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t' _ =>
    (isCompact_range t'.toSingular.continuous).isClosed
  have hxK : t.toSingular stdSimplex.barycenter ∉ K := by
    intro hx
    obtain ⟨t', ht', y, hy⟩ := mem_iUnion₂.1 hx
    exact (Finset.mem_erase.1 ht').1 (Simplex.eq_of_toSingular_eq hb₀ hy)
  obtain ⟨N, hN, hNK, hNi, -, hprop⟩ :=
    Manifold.exists_nhds_isLocalCycleAt o hd hx (hK.isOpen_compl.mem_nhds hxK)
  obtain ⟨b₁, hb₁, hy₁⟩ := s₁.exists_toSingular_mem_of_face i₁ stdSimplex.barycenter hN
  obtain ⟨b₂, hb₂, hy₂⟩ := s₂.exists_toSingular_mem_of_face i₂ stdSimplex.barycenter (h ▸ hN)
  -- a combination of the two simplices in whose boundary `t` cancels
  let e₂ : ℤ := -((-1) ^ (i₁ : ℕ) * (-1) ^ (i₂ : ℕ) * ((σ s₁ : ℤˣ) : ℤ))
  have hsq : ((-1 : ℤ) ^ (i₂ : ℕ)) * ((-1) ^ (i₂ : ℕ)) = 1 := by
    rw [← mul_pow]
    norm_num
  have he₂ : (-1 : ℤ) ^ (i₁ : ℕ) * ((σ s₁ : ℤˣ) : ℤ) + (-1) ^ (i₂ : ℕ) * e₂ = 0 := by
    linear_combination (-((-1 : ℤ) ^ (i₁ : ℕ) * ((σ s₁ : ℤˣ) : ℤ))) * hsq
  have hbd : ∀ (s : T.Simplex (d + 1)) (i₀ : Fin (d + 2)) (a : ℤ), s.face i₀ = t →
      ∃ u ∈ singularChainsIn M Nᶜ d, singularChainBoundary M (d + 1) (Finsupp.single s.toSSet a) =
        (Finsupp.single t.toSSet ((-1) ^ (i₀ : ℕ) * a) + u : singularChain M d) := by
    intro s i₀ a hi₀
    refine ⟨∑ i ∈ Finset.univ.erase i₀, Finsupp.single (s.face i).toSSet ((-1) ^ (i : ℕ) * a),
      Submodule.sum_mem _ fun i hi =>
        single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _, ?_⟩
    · rw [Simplex.toMap_toSSet] at hy
      refine hNK hy (mem_iUnion₂.2 ⟨s.face i, Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩,
        y, rfl⟩)
      exact (Finset.mem_erase.1 hi).1 (s.face_injective (e.trans hi₀.symm))
    · rw [singularChainBoundary_single_eq_sum_single,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Simplex.toSSet_δ, hi₀]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Simplex.toSSet_δ])
  have hc : singularChainBoundary M (d + 1)
      (Finsupp.single s₁.toSSet ((σ s₁ : ℤˣ) : ℤ) + Finsupp.single s₂.toSSet e₂) ∈
      singularChainsIn M Nᶜ d := by
    obtain ⟨u₁, hu₁, e₁'⟩ := hbd s₁ i₁ ((σ s₁ : ℤˣ) : ℤ) rfl
    obtain ⟨u₂, hu₂, e₂'⟩ := hbd s₂ i₂ e₂ h.symm
    rw [map_add, e₁', e₂', add_add_add_comm, ← Finsupp.single_add, he₂, Finsupp.single_zero,
      zero_add]
    exact Submodule.add_mem _ hu₁ hu₂
  have hmiss : ∀ {s s' : T.Simplex (d + 1)} {b} (a : ℤ), s ≠ s' → (∀ i, b i ≠ 0) →
      HomologousRel {s'.toSingular b}ᶜ (Finsupp.single s.toSSet a) 0 := fun {s s' b} a hs hb => by
    refine .of_mem (single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _)
    rw [Simplex.toMap_toSSet] at hy
    exact hs (Simplex.eq_of_toSingular_eq hb hy)
  -- it represents the orientation inside the first simplex, and so inside the second
  have hloc := hprop _ hc _ hy₁ _ hy₂ ((hσ s₁ b₁ hb₁).of_homologousRel (by
    simpa using (HomologousRel.refl _ (Finsupp.single s₁.toSSet ((σ s₁ : ℤˣ) : ℤ))).add
      (hmiss e₂ h12.symm hb₁).symm))
  have h2 := (hloc.homologousRel hd (hNi _ hy₂) (hσ s₂ b₂ hb₂)).symm.trans
    ((hmiss ((σ s₁ : ℤˣ) : ℤ) h12 hb₂).add (HomologousRel.refl _ (Finsupp.single s₂.toSSet e₂)))
  have hs₂ : e₂ = ((σ s₂ : ℤˣ) : ℤ) := by
    by_contra hne
    have hu : ((σ s₂ : ℤˣ) : ℤ) * ((σ s₂ : ℤˣ) : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    refine (hσ s₂ b₂ hb₂).zsmul_not_homologousRel_zero hd (hNi _ hy₂)
      (N := (((σ s₂ : ℤˣ) : ℤ) - e₂) * ((σ s₂ : ℤˣ) : ℤ))
      (mul_ne_zero (sub_ne_zero.2 (Ne.symm hne)) (Units.ne_zero _)) ?_
    have h3 := h2.add (HomologousRel.refl _ (-Finsupp.single s₂.toSSet e₂))
    rw [Finsupp.smul_single, smul_eq_mul, mul_assoc, hu, mul_one]
    simpa [sub_eq_add_neg] using h3
  rwa [← hs₂]

end Sign

open DefectTQFT in
/-- **The signs of a topological triangulation** of a compact oriented three-manifold. -/
theorem exists_isFundamentalCycle_signedChain {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (T : TriangulationB M) (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ ε : T.Simplex 3 → ℤˣ, Manifold.IsFundamentalCycle o (T.signedChain ε) := by
  classical
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  have hint (s : T.Simplex 3) (b : stdSimplex ℝ (Fin 4)) (hb : ∀ i, b i ≠ 0) :
      (𝓡∂ 3).IsInteriorPoint (s.toSingular b) := by
    refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
    obtain ⟨j, hj, -⟩ := (TetraSystem.toSingular_mem_boundary_iff T s b (by simp [hb])).1 h
    exact hb j hj
  choose σ hσ using fun s : T.Simplex 3 => exists_sign o hd s (hint s)
  have hface {a : TetraSystem.TetFace T} {y : stdSimplex ℝ (Fin 3)} (hy : ∀ i, y i ≠ 0) :
      (a.1.face a.2).toSingular y ∈ (𝓡∂ 3).boundary M ↔ TetraSystem.partner T a = none := by
    have hz (j : Fin 4) : stdFace a.2 y j = 0 ↔ j = a.2 := by
      refine ⟨fun h => by_contra fun hj => ?_, fun h => h ▸ stdFace_apply_self _ _⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hy i (by rwa [stdFace_apply_succAbove] at h)
    rw [← Simplex.toSingular_map_succAbove]
    refine (TetraSystem.toSingular_mem_boundary_iff T a.1 (stdFace a.2 y)
      (by simp [hz, Finset.filter_eq'])).trans ?_
    simp [hz]
  have hbd : singularChainBoundary M 3 (T.signedChain σ) ∈
      singularChainsIn M ((𝓡∂ 3).boundary M) 2 := by
    rw [singularChainBoundary_signedChain]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [← Fintype.sum_prod_type' (f := fun (s : T.Simplex 3) (i : Fin 4) =>
      if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((σ s : ℤˣ) : ℤ) else 0)]
    have hif (a : TetraSystem.TetFace T) : a.1.1.erase (a.1.vertex a.2) = t.1 ↔ a.1.face a.2 = t :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [hif]
    by_cases h : ∃ a : TetraSystem.TetFace T, a.1.face a.2 = t
    · obtain ⟨a, rfl⟩ := h
      cases hp : TetraSystem.partner T a with
      | none =>
        -- a triangle with one tetrahedron is on the boundary
        refine single_mem_singularChainsIn_of_forall_mem _ (fun p => ?_) _
        rw [Simplex.toMap_toSSet]
        by_contra hn
        obtain ⟨y, hy, hy'⟩ := (a.1.face a.2).exists_toSingular_mem_of_mem_nhds p
          (((𝓡∂ 3).isClosed_boundary one_ne_zero).isOpen_compl.mem_nhds hn)
        exact hy' ((hface hy).2 hp)
      | some b =>
        obtain ⟨hne, hb⟩ := (TetraSystem.partner_eq_some_iff T a b).1 hp
        have hx : (𝓡∂ 3).IsInteriorPoint ((a.1.face a.2).toSingular stdSimplex.barycenter) := by
          refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
          have := (hface fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h
          simp [hp] at this
        rw [Fintype.sum_eq_add a b (fun h => hne (congrArg Prod.fst h).symm) fun c hc => if_neg
          fun e => ?_, if_pos rfl, if_pos hb,
          sign_add_sign_eq_zero hd hσ hne.symm hb.symm hx, Finsupp.single_zero]
        · exact Submodule.zero_mem _
        · by_cases hca : c.1 = a.1
          · exact hc.1 (TetraSystem.eq_of_face_eq T hca e)
          · have := (TetraSystem.partner_eq_some_iff T a c).2 ⟨hca, e⟩
            rw [hp] at this
            exact hc.2 (Option.some.inj this).symm
    · push Not at h
      simp [h]
  refine ⟨σ, hd, hbd, fun x hx => ?_⟩
  obtain ⟨N, hN, -, hNi, -, hprop⟩ :=
    Manifold.exists_nhds_isLocalCycleAt o hd hx (Filter.univ_mem (f := 𝓝 x))
  obtain ⟨s, b, hb, hbN⟩ : ∃ (s : T.Simplex 3) (b : stdSimplex ℝ (Fin 4)),
      (∀ i, 0 < b i) ∧ s.toSingular b ∈ N := by
    have h := T.exists_simplex_toSingular_mem hx hN
    rw [hd] at h
    exact h
  refine hprop _ (singularChainsIn_mono (fun y hy hyN => ?_) _ hbd) _ hbN _ (mem_of_mem_nhds hN)
    ((hσ s b fun i => (hb i).ne').of_homologousRel
      (homologousRel_signedChain_single σ s fun i => (hb i).ne'))
  rw [← (𝓡∂ 3).compl_interior] at hy
  exact hy (hNi y hyN)

end TriangulationB

end
