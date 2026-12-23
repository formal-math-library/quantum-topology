/-
The boundary of a chain on a surface along two closed sets, and the cap product.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.EulerStructure.Correspondence.Linked
import Canon.Lemmas.EulerStructure.DifferenceClass.CapResidue
import Canon.Lemmas.Topology.ClassicalManifoldBundle

/-!
# Chains on a surface with boundary on two closed sets

Let `A` and `B` be closed subsets of a closed surface `S` with finitely many common points, and let
`f` be an integral function which is continuous off `A ∪ B`.  Let the coboundary of `f` be the
difference `b - a` of two cocycles of which `a` vanishes off `A` and `b` vanishes off `B`.  A
two-chain `c` which has the multiplicities `f` with respect to a two-cycle `ζ` has a boundary
`u + v` on `A` and `B`, and the part `v` on `B` is homologous to the cap product `b ∩ ζ`.

## Main results

* `AlgebraicTopology.exists_boundary_eq_sub_capChain_of_surface`: the statement above.
-/

open CategoryTheory Simplicial Opposite Set SingularSimplex
open scoped Manifold

noncomputable section

namespace AlgebraicTopology

variable {S : Type} [TopologicalSpace S]

/-- Two closed sets which meet in an open set `W` have open neighbourhoods which meet in `W`. -/
theorem exists_isOpen_inter_eq [NormalSpace S] {A B W : Set S} (hA : IsClosed A) (hB : IsClosed B)
    (hW : IsOpen W) (hABW : A ∩ B ⊆ W) :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ U ∩ V = W := by
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation
    (hA.sdiff hW) (hB.sdiff hW) (disjoint_left.2 fun x hx hx' => hx.2 (hABW ⟨hx.1, hx'.1⟩))
  refine ⟨U ∪ W, V ∪ W, hU.union hW, hV.union hW, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · by_cases h : x ∈ W
    exacts [Or.inr h, Or.inl (hAU ⟨hx, h⟩)]
  · by_cases h : x ∈ W
    exacts [Or.inr h, Or.inl (hBV ⟨hx, h⟩)]
  · rw [← inter_union_distrib_right, hUV.inter_eq, empty_union]

/-- Finitely many points of a surface have an open neighbourhood in which every one-cycle bounds. -/
theorem exists_isOpen_of_finite [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {Z : Set S} (hZ : Z.Finite) :
    ∃ W : Set S, IsOpen W ∧ Z ⊆ W ∧ ∀ x ∈ singularChainsIn S W 1,
      singularChainBoundary S 1 x = 0 → ∃ w, singularChainBoundary S 2 w = x := by
  have := hZ.to_subtype
  obtain ⟨U, hU, hd⟩ := hZ.t2_separation
  choose V hVo hzV hVU hVc using fun z : Z =>
    VectorFieldTrace.exists_isOpen_contractibleSpace (I := 𝓡 2) ((hU z).2.mem_nhds (hU z).1)
  refine ⟨⋃ z, V z, isOpen_iUnion hVo, fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzV _⟩,
    fun x hx hx₀ => ?_⟩
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_mem_iUnion (fun z z' h =>
    (hd z.2 z'.2 fun e => h (Subtype.ext e)).mono (hVU z) (hVU z')) (Or.inl hVo) hVc hx hx₀
  exact ⟨w, hw⟩

/-- The cap product of a chain with the cochain of a function which is constant along the
simplices through `p` is the multiple of the chain by the value at `p`, up to a chain which
misses `p`. -/
theorem capChain_functionCochain_sub_mem {f : S → ℤ} {p : S} {c : singularChain S 2}
    (h : ∀ τ ∈ c.support, p ∈ range (toMap τ) → ∀ t, f (toMap τ t) = f p) :
    capChain 2 0 2 (functionCochain ℤ f) c - f p • c ∈ singularChainsIn S {p}ᶜ 2 := by
  have hc : f p • c = c.sum fun τ k => k • (f p • Finsupp.single τ (1 : ℤ)) := by
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun τ _ => ?_
    rw [smul_comm, Finsupp.smul_single_one]
  rw [capChain, Finsupp.linearCombination_apply, hc, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have hid : (TopCat.toSSet.obj (TopCat.of S)).map (frontFace 2 2).op τ = τ := by
    rw [show frontFace 2 2 = 𝟙 ⦋2⦌ from simplexHom_ext_val _ _ fun i =>
      (frontFace_val 2 2 i).trans (min_eq_left (Nat.le_of_lt_succ i.2)), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [hid]
  by_cases hp : p ∈ range (toMap τ)
  · rw [functionCochain, toMap_map_op_apply, h τ hτ hp, Finsupp.smul_single_one, sub_self]
    exact zero_mem _
  · have hmem (k : ℤ) : Finsupp.single τ k ∈ singularChainsIn S {p}ᶜ 2 :=
      single_mem_singularChainsIn_of_forall_mem τ (fun t => show toMap τ t ≠ p from
        fun e => hp ⟨t, e⟩) k
    exact sub_mem (hmem _) (Submodule.smul_mem _ _ (hmem _))

/-- Every two-cycle is homologous to a cycle with simplices small for a family of sets whose
interiors cover the space. -/
theorem exists_small_cycle {𝒰 : Set (Set S)} (h𝒰 : ⋃ T ∈ 𝒰, interior T = univ)
    {ζ : singularChain S 2} (hζ : singularChainBoundary S 2 ζ = 0) :
    ∃ ζ' : singularChain S 2, singularChainBoundary S 2 ζ' = 0 ∧
      (∀ τ ∈ ζ'.support, ∃ T ∈ 𝒰, ∀ t, toMap τ t ∈ T) ∧
      ∃ w : singularChain S 3, singularChainBoundary S 3 w = ζ - ζ' := by
  have hempty : ∀ {n : ℕ} {e : singularChain S n}, e ∈ singularChainsIn S ∅ n → e = 0 :=
    fun he => eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) he he
  obtain ⟨ζ', hζ', hs, r, hr, w₀, hw₀⟩ := exists_small_boundary_eq_sub_sub (S := ∅) h𝒰 (n := 1)
    (μ := ζ) (by rw [hζ]; exact zero_mem _)
  rw [hempty hr, sub_zero] at hw₀
  exact ⟨ζ', hempty hζ', hs, w₀, hw₀⟩

/-- **The part of the boundary on one of two closed sets.** -/
theorem exists_boundary_eq_sub_capChain_of_surface [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {A B : Set S} (hA : IsClosed A) (hB : IsClosed B) (hAB : (A ∩ B).Finite)
    {f : S → ℤ} (hf : ContinuousOn f (A ∪ B)ᶜ) {a b : singularCochain S ℤ 1}
    (hb₀ : singularCoboundary ℤ S ℤ 1 b = 0)
    (hab : singularCoboundary ℤ S ℤ 0 (functionCochain ℤ f) = b - a)
    (ha : ∀ τ, (∀ t, toMap τ t ∈ Aᶜ) → a τ = 0) (hb : ∀ τ, (∀ t, toMap τ t ∈ Bᶜ) → b τ = 0)
    {ζ c : singularChain S 2} {u v : singularChain S 1} (hζ : singularChainBoundary S 2 ζ = 0)
    (hc : ∀ p ∉ A ∪ B, HomologousRel {p}ᶜ c (f p • ζ))
    (hu : u ∈ singularChainsIn S A 1) (hv : v ∈ singularChainsIn S B 1)
    (hcuv : singularChainBoundary S 2 c = u + v) (hv₀ : singularChainBoundary S 1 v = 0) :
    ∃ w, singularChainBoundary S 2 w = v - capChain 1 1 2 b ζ := by
  obtain ⟨W, hW, hABW, hW₁⟩ := exists_isOpen_of_finite hAB
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := exists_isOpen_inter_eq hA hB hW hABW
  -- a cycle homologous to `ζ` with small simplices
  set 𝒰 : Set (Set S) := {(A ∪ B)ᶜ, U \ B, V \ A, U ∩ V} with h𝒰
  have hcov : ⋃ T ∈ 𝒰, interior T = univ := by
    rw [eq_univ_iff_forall]
    intro x
    have h1 := (hA.union hB).isOpen_compl.interior_eq
    have h2 := (hU.sdiff hB).interior_eq
    have h3 := (hV.sdiff hA).interior_eq
    have h4 := (hU.inter hV).interior_eq
    simp only [h𝒰, mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, h1, h2, h3, h4]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · exact Or.inr (Or.inr (Or.inr ⟨hAU hxA, hBV hxB⟩))
    · exact Or.inr (Or.inl ⟨hAU hxA, hxB⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hBV hxB, hxA⟩))
    · exact Or.inl fun h => h.elim hxA hxB
  obtain ⟨ζ', hζ', hs, w₀, hw₀⟩ := exists_small_cycle hcov hζ
  have hsU : IsSmallFor U Aᶜ ζ' := fun τ hτ => by
    obtain ⟨T, hT, h⟩ := hs τ hτ
    rcases hT with rfl | rfl | rfl | rfl
    · exact Or.inr fun t hA => h t (Or.inl hA)
    · exact Or.inl fun t => (h t).1
    · exact Or.inr fun t => (h t).2
    · exact Or.inl fun t => (h t).1
  have hsV : IsSmallFor V Bᶜ ζ' := fun τ hτ => by
    obtain ⟨T, hT, h⟩ := hs τ hτ
    rcases hT with rfl | rfl | rfl | rfl
    · exact Or.inr fun t hB => h t (Or.inr hB)
    · exact Or.inr fun t => (h t).2
    · exact Or.inl fun t => (h t).1
    · exact Or.inl fun t => (h t).2
  have hau : capChain 1 1 2 a ζ' ∈ singularChainsIn S U 1 := capChain_mem_singularChainsIn ha hsU
  have hbv : capChain 1 1 2 b ζ' ∈ singularChainsIn S V 1 := capChain_mem_singularChainsIn hb hsV
  -- the chain less its model
  set e := c - capChain 2 0 2 (functionCochain ℤ f) ζ' with he
  have hde : singularChainBoundary S 2 e =
      (u + capChain 1 1 2 a ζ') + (v - capChain 1 1 2 b ζ') := by
    have h := singularChainBoundary_capChain 1 0 2 rfl (functionCochain ℤ f) ζ'
    rw [hζ', map_zero, zero_add, hab, capChain_sub_left] at h
    rw [he, map_sub, hcuv]
    refine (congrArg (u + v - ·) h).trans ?_
    norm_num
    abel
  -- it vanishes relative to the neighbourhoods
  have hrel : HomologousRel (U ∪ V)ᶜᶜ e 0 := by
    refine (isLocallyDetected_of_isCompact (hU.union hV).isClosed_compl.isCompact
      fun x _ => (chartAt (EuclideanSpace ℝ (Fin 2)) x).exists_isOpen_homeomorph_euclideanSpace
        (mem_chart_source _ x)).2 e ?_ fun p hp => ?_
    · rw [compl_compl, hde]
      exact add_mem (singularChainsIn_mono subset_union_left _
          (add_mem (singularChainsIn_mono hAU _ hu) hau))
        (singularChainsIn_mono subset_union_right _
          (sub_mem (singularChainsIn_mono hBV _ hv) hbv))
    · have hpAB : p ∉ A ∪ B := fun h => hp (h.imp (fun h => hAU h) fun h => hBV h)
      obtain ⟨w, s, hs', hw⟩ := hc p hpAB
      have hs₁ := capChain_functionCochain_sub_mem (f := f) (p := p) (c := ζ')
        fun τ hτ ⟨t₀, ht₀⟩ t => by
          obtain ⟨T, hT, h⟩ := hs τ hτ
          have hT' : T = (A ∪ B)ᶜ := by
            rcases hT with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd (Or.inl (ht₀ ▸ (h t₀).1)) hp
            · exact absurd (Or.inr (ht₀ ▸ (h t₀).1)) hp
            · exact absurd (Or.inl (ht₀ ▸ (h t₀).1)) hp
          subst hT'
          have : PreconnectedSpace (stdSimplex ℝ (Fin 3)) :=
            Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 3)).isPreconnected
          rw [← ht₀]
          exact PreconnectedSpace.constant inferInstance
            (hf.comp_continuous (toMap τ).continuous h)
      refine ⟨w - f p • w₀, s + (capChain 2 0 2 (functionCochain ℤ f) ζ' - f p • ζ'),
        add_mem hs' hs₁, ?_⟩
      rw [map_sub, map_zsmul, hw, hw₀, he, smul_sub]
      abel
  obtain ⟨w, s, hs', hw⟩ := hrel
  rw [compl_compl] at hs'
  have hds : singularChainBoundary S 2 s =
      -((u + capChain 1 1 2 a ζ') + (v - capChain 1 1 2 b ζ')) := by
    have h := congrArg (singularChainBoundary S 2) hw
    rw [singularChainBoundary_singularChainBoundary_succ 2 w, zero_sub, map_sub, map_neg, hde] at h
    exact (sub_eq_zero.1 h.symm).symm
  have hu' : u + capChain 1 1 2 a ζ' ∈ singularChainsIn S U 1 :=
    add_mem (singularChainsIn_mono hAU 1 hu) hau
  have hv' : v - capChain 1 1 2 b ζ' ∈ singularChainsIn S V 1 :=
    sub_mem (singularChainsIn_mono hBV 1 hv) hbv
  obtain ⟨e₂, -, cU, hcU, cV, hcV, he₂⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hU hV hs' (by
      rw [hds]
      exact neg_mem (add_mem (Submodule.mem_sup_left hu') (Submodule.mem_sup_right hv')))
  have hsum : singularChainBoundary S 2 s =
      singularChainBoundary S 2 cU + singularChainBoundary S 2 cV := by
    have h := congrArg (singularChainBoundary S 2) he₂
    rw [singularChainBoundary_singularChainBoundary_succ 2 e₂, map_sub, map_sub] at h
    rw [← sub_eq_zero, h]
    abel
  have hx : v - capChain 1 1 2 b ζ' + singularChainBoundary S 2 cV =
      -(u + capChain 1 1 2 a ζ' + singularChainBoundary S 2 cU) := by
    rw [← sub_eq_zero, ← sub_eq_zero.2 (hsum.symm.trans hds)]
    abel
  have hdcap : singularChainBoundary S 1 (capChain 1 1 2 b ζ') = 0 :=
    singularChainBoundary_capChain_eq_zero 1 1 2 rfl b hb₀ ζ' hζ'
  have hdU : singularChainBoundary S 2 cU ∈ singularChainsIn S U 1 :=
    singularChainBoundary_mem_singularChainsIn (n := 2) hcU
  have hdV : singularChainBoundary S 2 cV ∈ singularChainsIn S V 1 :=
    singularChainBoundary_mem_singularChainsIn (n := 2) hcV
  have hxW : v - capChain 1 1 2 b ζ' + singularChainBoundary S 2 cV ∈ singularChainsIn S W 1 := by
    rw [← hUV]
    exact mem_singularChainsIn_inter (hx ▸ neg_mem (add_mem hu' hdU)) (add_mem hv' hdV)
  obtain ⟨w₁, hw₁⟩ := hW₁ (v - capChain 1 1 2 b ζ' + singularChainBoundary S 2 cV) hxW (by
    rw [map_add, map_sub, hv₀, hdcap, singularChainBoundary_singularChainBoundary_succ 1 cV]
    simp)
  have hw₂ : singularChainBoundary S 2 (capChain 2 1 3 b w₀) =
      capChain 1 1 2 b ζ - capChain 1 1 2 b ζ' := by
    rw [← map_sub, ← hw₀]
    exact (capChain_singularChainBoundary 1 1 3 rfl b hb₀ w₀).symm
  refine ⟨w₁ - cV - capChain 2 1 3 b w₀, ?_⟩
  rw [map_sub, map_sub, hw₁, hw₂]
  abel

end AlgebraicTopology
