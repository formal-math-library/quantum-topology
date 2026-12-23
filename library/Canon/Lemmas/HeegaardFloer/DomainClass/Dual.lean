/-
The homology class of a periodic domain is Poincaré dual to the map to the circle with its jumps.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided
import Canon.Lemmas.HeegaardFloer.DomainClass
import Canon.Lemmas.HeegaardFloer.DomainClass.LiftCochain
import Canon.Lemmas.HeegaardFloer.DomainClass.SurfaceDual
import Canon.Lemmas.Manifold3.HandlebodyHomology
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# The dual of the class of a periodic domain

Let `θ` be a map of a closed three-manifold with a Heegaard splitting to the circle, with real
lifts on the Heegaard surface off the lower circles and off the upper circles.  The difference of
the lifts is the function of multiplicities of a periodic domain, and the class of the domain,
closed by discs, is the cap product of the class of `θ` with the fundamental class.

## Main results

* `HeegaardFloer.exists_boundary_eq_sub_capChain`: the statement on chains.
-/

open CategoryTheory Simplicial Opposite Set SingularSimplex AlgebraicTopology Manifold3

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] {g : ℕ} {H H₁ H₂ A B : Set M}

/-- Every two-cycle in a handlebody bounds in it. -/
theorem exists_boundary_eq_of_handlebody (e : H ≃ₜ handlebody g) {z : singularChain M 2}
    (hz : z ∈ singularChainsIn M H 2) (hz₀ : singularChainBoundary M 2 z = 0) :
    ∃ w : singularChain M 3, singularChainBoundary M 3 w = z := by
  obtain ⟨y, rfl⟩ := hz
  change singularChainBoundary M 2 (singularChainPush 2 ((ContinuousMap.id M).restrict H) y) = 0
    at hz₀
  rw [singularChainBoundary_singularChainPush] at hz₀
  have hy : singularChainBoundary H 2 y = 0 := singularChainPush_injective 1
    (f := (ContinuousMap.id M).restrict H) Subtype.val_injective (hz₀.trans (map_zero _).symm)
  have := subsingleton_homology_of_homeomorph_handlebody le_rfl e
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff y 0 hy (map_zero _)).1 (Subsingleton.elim _ _)
  refine ⟨singularChainPush 3 ((ContinuousMap.id M).restrict H) a, ?_⟩
  rw [singularChainBoundary_singularChainPush, ha, sub_zero]
  rfl

/-- A chain carried by a subset of `S` comes from a chain of `S` carried by the subset. -/
theorem exists_push_eq {S T : Set M} (hT : T ⊆ S) {n : ℕ} {c : singularChain M n}
    (hc : c ∈ singularChainsIn M T n) :
    ∃ c' ∈ singularChainsIn S (Subtype.val ⁻¹' T) n,
      singularChainPush n ((ContinuousMap.id M).restrict S) c' = c := by
  obtain ⟨c', rfl⟩ := singularChainsIn_mono hT n hc
  refine ⟨c', mem_singularChainsIn_of_singularChainPush_mem
    (f := (ContinuousMap.id M).restrict S) Subtype.val_injective ?_, rfl⟩
  rw [show ⇑((ContinuousMap.id M).restrict S) = Subtype.val from rfl,
    Subtype.image_preimage_coe, inter_eq_self_of_subset_right hT]
  exact hc

/-- The cap product of a chain carried by a set is carried by it. -/
theorem capChain_mem {p q n : ℕ} (b : singularCochain M ℤ q) {m : singularChain M n}
    (hm : m ∈ singularChainsIn M H n) : capChain p q n b m ∈ singularChainsIn M H p :=
  capChain_mem_singularChainsIn (A := ∅) (fun _ h => (h (stdSimplex.vertex 0)).elim)
    fun _ hτ => Or.inl ((mem_singularChainsIn_iff m).1 hm _ hτ)

/-- **The dual of a domain closed by chains in the two handlebodies.** -/
theorem exists_boundary_eq_sub_capChain [T2Space M] [CompactSpace M]
    (h : IsHeegaardSplitting g H₁ H₂) (hA : IsClosed A) (hB : IsClosed B) (hAB : (A ∩ B).Finite)
    (hAS : A ⊆ H₁ ∩ H₂) (hBS : B ⊆ H₁ ∩ H₂) {θ : M → ℂ} (hθ : Continuous θ) {g₁ g₂ : M → ℝ}
    (h₁ : ∀ x, θ x = Circle.exp (2 * Real.pi * g₁ x))
    (h₂ : ∀ x, θ x = Circle.exp (2 * Real.pi * g₂ x))
    (hg₁ : ContinuousOn g₁ ((H₁ ∩ H₂) \ A)) (hg₂ : ContinuousOn g₂ ((H₁ ∩ H₂) \ B))
    {b : singularCochain M ℤ 1} (hb : IsLiftCochain θ g₂ b) {m₁ m₂ : singularChain M 3}
    (hm₁ : m₁ ∈ singularChainsIn M H₁ 3) (hm₂ : m₂ ∈ singularChainsIn M H₂ 3)
    (hm : singularChainBoundary M 3 (m₁ + m₂) = 0) {c d₁ d₂ : singularChain M 2}
    (hc : c ∈ singularChainsIn M (H₁ ∩ H₂) 2)
    (hcm : ∀ p ∈ (H₁ ∩ H₂) \ (A ∪ B), ∃ m : ℤ, g₁ p - g₂ p = m ∧
      HasChainMultiplicity (H₁ ∩ H₂) (singularChainBoundary M 3 m₁) c p m)
    (hd₁ : d₁ ∈ singularChainsIn M H₁ 2) (hd₂ : d₂ ∈ singularChainsIn M H₂ 2)
    (hu : singularChainBoundary M 2 d₁ ∈ singularChainsIn M A 1)
    (hv : singularChainBoundary M 2 d₂ ∈ singularChainsIn M B 1)
    (hcd : singularChainBoundary M 2 (c + d₁ + d₂) = 0) :
    ∃ w, singularChainBoundary M 3 w = c + d₁ + d₂ - capChain 2 1 3 b (m₁ + m₂) := by
  have hn : ∀ x, ‖θ x‖ = 1 := fun x => by rw [h₁]; exact Circle.norm_coe _
  have hb₀ := hb.singularCoboundary_eq_zero hθ hn
  -- the surface as a space
  choose φ hφ using FiniteTypeFoundations.Regluing.exists_surface_chart h
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥(H₁ ∩ H₂) :=
    { atlas := range φ
      chartAt := φ
      mem_chart_source := hφ
      chart_mem_atlas := mem_range_self }
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (h.isClosed_fst.inter h.isClosed_snd).isCompact
  let ι : C(↥(H₁ ∩ H₂), M) := (ContinuousMap.id M).restrict (H₁ ∩ H₂)
  have hι : Function.Injective ι := Subtype.val_injective
  -- the fundamental cycle of the surface and the chains on it
  have hm₁₂ : singularChainBoundary M 3 m₁ = -singularChainBoundary M 3 m₂ :=
    eq_neg_of_add_eq_zero_left ((map_add _ _ _).symm.trans hm)
  have hm₂' : -singularChainBoundary M 3 m₂ ∈ singularChainsIn M H₂ 2 :=
    neg_mem (singularChainBoundary_mem_singularChainsIn (n := 3) hm₂)
  obtain ⟨ζ, -, hζ⟩ := exists_push_eq (subset_refl (H₁ ∩ H₂)) (mem_singularChainsIn_inter
    (singularChainBoundary_mem_singularChainsIn (n := 3) hm₁) (hm₁₂ ▸ hm₂'))
  obtain ⟨c', -, hc'⟩ := exists_push_eq (subset_refl (H₁ ∩ H₂)) hc
  obtain ⟨u, hu', hu⟩ := exists_push_eq hAS (neg_mem hu)
  obtain ⟨v, hv', hv⟩ := exists_push_eq hBS (neg_mem hv)
  replace hζ : singularChainPush 2 ι ζ = singularChainBoundary M 3 m₁ := hζ
  replace hc' : singularChainPush 2 ι c' = c := hc'
  replace hu : singularChainPush 1 ι u = -singularChainBoundary M 2 d₁ := hu
  replace hv : singularChainPush 1 ι v = -singularChainBoundary M 2 d₂ := hv
  -- the multiplicities
  choose f hf using fun p : ↥(H₁ ∩ H₂) => exists_int_sub_of_exp_eq ((h₁ p).symm.trans (h₂ p))
  let A' : Set ↥(H₁ ∩ H₂) := Subtype.val ⁻¹' A
  let B' : Set ↥(H₁ ∩ H₂) := Subtype.val ⁻¹' B
  have hg₁' : ContinuousOn (g₁ ∘ ι) A'ᶜ :=
    hg₁.comp continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩
  have hg₂' : ContinuousOn (g₂ ∘ ι) B'ᶜ :=
    hg₂.comp continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩
  have hfc : ContinuousOn f (A' ∪ B')ᶜ := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact ((hg₁'.mono (compl_subset_compl.2 subset_union_left)).sub
      (hg₂'.mono (compl_subset_compl.2 subset_union_right))).congr fun p _ => (hf p).symm
  have hAB' : (Subtype.val ⁻¹' (A ∩ B) : Set ↥(H₁ ∩ H₂)).Finite :=
    hAB.preimage Subtype.val_injective.injOn
  obtain ⟨a, ha⟩ := exists_isLiftCochain (θ := θ ∘ ι) (hθ.comp ι.continuous) (g := g₁ ∘ ι)
    fun x => h₁ x
  have hb' := hb.map ι
  have hinj := fun n => singularChainPush_injective (X := ↥(H₁ ∩ H₂)) (Y := M) n hι
  have hpush : ∀ {n : ℕ} (x : singularChain ↥(H₁ ∩ H₂) (n + 1)),
      singularChainBoundary M (n + 1) (singularChainPush (n + 1) ι x) =
        singularChainPush n ι (singularChainBoundary _ (n + 1) x) := fun x =>
    singularChainBoundary_singularChainPush _ ι x
  have hdd : ∀ {n : ℕ} (x : singularChain M (n + 2)),
      singularChainBoundary M (n + 1) (singularChainBoundary M (n + 2) x) = 0 := fun {n} x =>
    singularChainBoundary_singularChainBoundary_succ (n + 1) x
  have hcuv : singularChainBoundary _ 2 c' = u + v := by
    refine hinj 1 ?_
    rw [← hpush, map_add]
    rw [hc', hu, hv, ← neg_add]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← add_assoc, ← map_add, ← map_add, hcd]
  have hrel : ∀ p ∉ A' ∪ B', HomologousRel {p}ᶜ c' (f p • ζ) := fun p hp => by
    obtain ⟨m, hm, w, hw, u, hu, hwu⟩ := hcm p ⟨p.2, hp⟩
    obtain rfl : f p = m := Int.cast_injective ((hf p).symm.trans hm)
    obtain ⟨w', -, hw'⟩ := exists_push_eq (subset_refl (H₁ ∩ H₂)) hw
    obtain ⟨u', hu', huu⟩ := exists_push_eq sdiff_subset hu
    replace hw' : singularChainPush 3 ι w' = w := hw'
    replace huu : singularChainPush 2 ι u' = u := huu
    refine ⟨-w', -u', neg_mem (singularChainsIn_mono
      (fun x hx e => hx.2 (congrArg Subtype.val e)) 2 hu'), hinj 2 ?_⟩
    rw [map_neg, map_neg, ← hpush, hw', hwu, map_sub, map_sub, map_zsmul, map_neg, hζ, hc', huu]
    abel
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_capChain_of_surface (A := A') (B := B')
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hAB' hfc
    (hb'.singularCoboundary_eq_zero (hθ.comp ι.continuous) fun x => hn x)
    (ha.singularCoboundary_functionCochain hb' (hθ.comp ι.continuous) (fun x => hn x)
      fun x => (hf x).symm)
    (ha.eq_zero_of_continuousOn (fun x => h₁ x) hg₁')
    (hb'.eq_zero_of_continuousOn (fun x => h₂ x) hg₂')
    (ζ := ζ) (c := c') (u := u) (v := v) (hinj 1 (by
      rw [← hpush, map_zero, hζ, hdd m₁])) hrel hu' hv' hcuv (hinj 0 (by
      rw [← hpush, map_zero, hv, map_neg, hdd d₂, neg_zero]))
  have hιw : singularChainBoundary M 2 (singularChainPush 2 ι w) =
      -singularChainBoundary M 2 d₂ - capChain 1 1 2 b (singularChainBoundary M 3 m₁) := by
    rw [hpush, hw, map_sub, ← capChain_singularChainPush, hv, hζ]
  have hιw' : ∀ {H : Set M}, H₁ ∩ H₂ ⊆ H →
      singularChainPush 2 ι w ∈ singularChainsIn M H 2 := fun hH =>
    singularChainPush_mem_singularChainsIn_of_forall 2 ι (fun x => hH x.2) w
  have hcap : ∀ m : singularChain M 3, singularChainBoundary M 2 (capChain 2 1 3 b m) =
      capChain 1 1 2 b (singularChainBoundary M 3 m) := fun m =>
    (capChain_singularChainBoundary 1 1 3 rfl b hb₀ m).symm
  -- the two parts are cycles of the handlebodies
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := h.exists_homeomorph_snd
  have hz₂ : singularChainBoundary M 2
      (d₂ - capChain 2 1 3 b m₂ + singularChainPush 2 ι w) = 0 := by
    rw [map_add, map_sub, hcap, hιw, hm₁₂, map_neg]
    abel
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_of_handlebody e₂
    (add_mem (sub_mem hd₂ (capChain_mem b hm₂)) (hιw' inter_subset_right)) hz₂
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_of_handlebody e₁
    (z := c + d₁ - capChain 2 1 3 b m₁ - singularChainPush 2 ι w)
    (sub_mem (sub_mem (add_mem (singularChainsIn_mono inter_subset_left 2 hc) hd₁)
      (capChain_mem b hm₁)) (hιw' inter_subset_left)) (by
      have h1 := hcap (m₁ + m₂)
      rw [hm, map_zero] at h1
      have h2 : c + d₁ - capChain 2 1 3 b m₁ - singularChainPush 2 ι w = (c + d₁ + d₂) -
          capChain 2 1 3 b (m₁ + m₂) -
            (d₂ - capChain 2 1 3 b m₂ + singularChainPush 2 ι w) := by
        rw [map_add]
        abel
      rw [h2, map_sub, map_sub, hcd, h1, hz₂, sub_zero, sub_zero])
  refine ⟨w₁ + w₂, ?_⟩
  rw [map_add, hw₁, hw₂, map_add]
  abel

end HeegaardFloer
