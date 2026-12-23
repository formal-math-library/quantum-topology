/-
Small moves of crossing points into general position.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Chains
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.CirclePush
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.InfiniteSets
import Canon.Lemmas.Manifold.FamilyInverse
import Mathlib.Topology.Separation.Connected

/-!
# Small moves into general position

A set meets disjoint smooth circles on a closed surface in finitely many points.  Moves of the
surface along the circles, as small as one likes, bring these points into general position.

## Main results

* `FurtherProofs.ContactClass.exists_family_isInGeneralPosition`
-/

open Set Function Filter FloerAnalysis.Diag FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

section Push

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {c : Circle → S}

/-- **Pushes along a circle** that move a point at once. -/
theorem exists_isIsotopyOn_infinite (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (s : Circle) {N : Set S} (hN : N ∈ 𝓝 (c s)) :
    ∃ K ⊆ N, ∃ φ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsIsotopyOn K ∅ φ ∧
      (∀ t, φ t '' range c = range c) ∧
        ∀ δ > 0, ((fun t => φ t (c s)) '' Metric.ball 0 δ).Infinite := by
  obtain ⟨K, hKN, -, φ, hφ, hφc, hφs⟩ := exists_circlePush hc s hN
  have hcont : Continuous fun t => φ t (c s) :=
    hφ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  -- the last time at rest
  set Z := {t | φ t (c s) = c s}
  have hZ : IsClosed Z := isClosed_eq hcont continuous_const
  have hZu : Z ≠ univ := fun h => hφs ((finite_singleton (c s)).subset (range_subset_iff.2 fun t =>
    (h ▸ mem_univ t : t ∈ Z)))
  obtain ⟨t₀, ht₀⟩ : (frontier Z).Nonempty := nonempty_frontier_iff.2 ⟨⟨0, hφ.apply_zero _⟩, hZu⟩
  have ht₀Z : φ t₀ (c s) = c s := hZ.frontier_subset ht₀
  have hs : (φ t₀).symm (c s) = c s := by rw [← ht₀Z, (φ t₀).symm_apply_apply, ht₀Z]
  refine ⟨K, hKN, fun t => (φ t₀).symm.trans (φ (t₀ + t)), ⟨?_, fun x => ?_, fun t x hx => ?_,
    fun _ _ h => h.elim⟩, fun t => ?_, fun δ hδ => ?_⟩
  · exact hφ.contMDiff.comp (((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      ((φ t₀).symm.contMDiff.comp contMDiff_snd))
  · simp
  · have h1 : (φ t₀).symm x = x :=
      (congrArg (φ t₀).symm (hφ.eq_of_notMem t₀ x hx)).symm.trans ((φ t₀).symm_apply_apply x)
    exact (congrArg _ h1).trans (hφ.eq_of_notMem _ x hx)
  · have h1 : (φ t₀).symm '' range c = range c := by
      conv_lhs => rw [← hφc t₀, ← image_comp]
      simp
    rw [Diffeomorph.coe_trans, image_comp, h1, hφc]
  · have h1 : Continuous fun t => φ (t₀ + t) (c s) := hcont.comp (continuous_const_add t₀)
    simp only [Diffeomorph.coe_trans, comp_apply, hs]
    refine ((convex_ball (0 : ℝ) δ).isPreconnected.image _ h1.continuousOn).infinite_of_nontrivial
      ?_
    obtain ⟨t, ht, htZ⟩ := Metric.mem_closure_iff.1 (frontier_eq_closure_inter_closure (s := Z) ▸
      ht₀ : t₀ ∈ closure Z ∩ closure Zᶜ).2 δ hδ
    refine ⟨_, mem_image_of_mem _ (Metric.mem_ball_self hδ), _,
      mem_image_of_mem _ (x := t - t₀) ?_, ?_⟩
    · rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    · simp only [add_zero, add_sub_cancel, ht₀Z]
      exact fun h => ht h.symm

end Push

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {d : ℕ} {κ : Type*} [Finite κ] {a : κ → Circle → S}

/-- **Small moves along the circles** bring the crossing points into general position. -/
theorem exists_family_isInGeneralPosition (X : MarkedSurface S)
    (hS : Surface.IsOfType S d 0 0) (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hdis : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {C O : Set S}
    (hC : ((⋃ i, range (a i)) ∩ C).Finite) (hO : IsOpen O) (hCO : (⋃ i, range (a i)) ∩ C ⊆ O) :
    ∃ (m : ℕ) (e : (Fin m → ℝ) → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S),
      ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (Fin m → ℝ) × S => e p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (Fin m → ℝ) × S => (e p.1).symm p.2) ∧
      (∀ z, e 0 z = z) ∧ (∀ τ, ∀ z ∉ O, e τ z = z) ∧ (∀ τ i, e τ '' range (a i) = range (a i)) ∧
      ∃ᶠ τ in 𝓝 0, ∀ c : Fin d → S, Injective c → (∀ k, c k ∈ (⋃ i, range (a i)) ∩ C) →
        IsInGeneralPosition (X.map ∘ e τ ∘ c) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex S
  set Q := (⋃ i, range (a i)) ∩ C
  have := hC.to_subtype
  obtain ⟨m, ⟨en⟩⟩ := Finite.exists_equiv_fin Q
  set q : Fin m → S := fun k => (en.symm k).1
  have hq : ∀ k, q k ∈ Q := fun k => (en.symm k).2
  have hqi : Injective q := Subtype.val_injective.comp en.symm.injective
  obtain ⟨U, hU, hUdis⟩ := hC.t2_separation
  choose i u hu using fun k => mem_iUnion.1 (hq k).1
  -- disjoint neighbourhoods of the crossing points that meet one circle only
  have hN : ∀ k, U (q k) ∩ O ∩ ⋂ j ∈ ({i k}ᶜ : Set κ), (range (a j))ᶜ ∈ 𝓝 (a (i k) (u k)) :=
    fun k => by
      rw [hu]
      refine inter_mem (inter_mem ((hU _).2.mem_nhds (hU _).1) (hO.mem_nhds (hCO (hq k))))
        ((biInter_mem (toFinite _)).2 fun j hj => ?_)
      exact (isCompact_range (ha j).isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
        fun h => disjoint_left.1 (hdis hj) h ⟨u k, hu k⟩
  choose K hKN φ hφ hφa hφq using fun k => exists_isIsotopyOn_infinite (ha (i k)) (u k) (hN k)
  simp only [hu] at hφq
  have hφr : ∀ k t j, φ k t '' range (a j) = range (a j) := fun k t j => by
    rcases eq_or_ne j (i k) with rfl | hj
    · exact hφa k t
    · exact EqOn.image_eq_self fun x hx => (hφ k).eq_of_notMem t x fun hxK =>
        mem_iInter₂.1 (hKN k hxK).2 j hj hx
  have hφU : ∀ k t, φ k t (q k) ∈ U (q k) := fun k t => by
    by_contra h
    have h1 : φ k t (q k) = q k :=
      (φ k t).injective ((hφ k).eq_of_notMem t _ fun hK => h (hKN k hK).1.1)
    exact h (h1.symm ▸ (hU _).1)
  have hUK : ∀ k l, k ≠ l → ∀ x ∈ U (q k), x ∉ K l := fun k l hkl x hx hxK =>
    disjoint_left.1 (hUdis (hq k) (hq l) (hqi.ne hkl)) hx (hKN l hxK).1.1
  -- the composite of the pushes
  have key : ∀ F : Finset (Fin m), ∃ e : (Fin m → ℝ) → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (Fin m → ℝ) × S => e p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (Fin m → ℝ) × S => (e p.1).symm p.2) ∧
      (∀ z, e 0 z = z) ∧ (∀ τ, ∀ z ∉ ⋃ k ∈ F, K k, e τ z = z) ∧
      (∀ τ j, e τ '' range (a j) = range (a j)) ∧ ∀ τ, ∀ k ∈ F, e τ (q k) = φ k (τ k) (q k) :=
    fun F => by
      induction F using Finset.induction_on with
      | empty =>
        exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, contMDiff_snd, fun _ => rfl,
          fun _ _ _ => rfl, fun _ _ => image_id _, fun _ k hk => by simp at hk⟩
      | insert l F hl ih =>
        obtain ⟨e, he, he', he0, heK, hea, heq⟩ := ih
        have hpr : ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
            fun p : (Fin m → ℝ) × S => p.1 l := (contDiff_apply ℝ ℝ l).contMDiff.comp contMDiff_fst
        have hsymm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
            fun p : ℝ × S => (φ l p.1).symm p.2 := fun p =>
          Manifold.contMDiffAt_symm_family (hφ l).contMDiff BoundarylessManifold.isInteriorPoint
        refine ⟨fun τ => (e τ).trans (φ l (τ l)), (hφ l).contMDiff.comp (hpr.prodMk he),
          he'.comp (contMDiff_fst.prodMk (hsymm.comp (hpr.prodMk contMDiff_snd))), fun z => ?_,
          fun τ z hz => ?_, fun τ j => ?_, fun τ k hk => ?_⟩
        · change φ l 0 (e 0 z) = z
          rw [he0, (hφ l).apply_zero]
        · rw [Finset.set_biUnion_insert, mem_union, not_or] at hz
          change φ l (τ l) (e τ z) = z
          rw [heK τ z hz.2, (hφ l).eq_of_notMem _ z hz.1]
        · rw [Diffeomorph.coe_trans, image_comp, hea, hφr]
        · change φ l (τ l) (e τ (q k)) = _
          rcases eq_or_ne k l with rfl | hkl
          · rw [heK τ (q k) fun h => ?_]
            obtain ⟨k', hk', hqK⟩ := mem_iUnion₂.1 h
            exact hUK k k' (fun h => hl (h ▸ hk')) _ (hU _).1 hqK
          · rw [heq τ k ((Finset.mem_insert.1 hk).resolve_left hkl)]
            exact (hφ l).eq_of_notMem _ _ (hUK k l hkl _ (hφU k _))
  obtain ⟨e, he, he', he0, heK, hea, heq⟩ := key Finset.univ
  refine ⟨m, e, he, he', he0, fun τ z hz => heK τ z fun h => ?_, hea, frequently_iff.2 fun {W} hW =>
    ?_⟩
  · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 h
    exact hz (hKN k hk).1.2
  · obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
    obtain ⟨x, hx, hgen⟩ := exists_forall_isInGeneralPosition (X.finrank_holomorphicOneForms hS)
      fun k => (hφq k δ hδ).image X.map.injective.injOn
    choose y hy hyx using hx
    choose τ hτ hτy using hy
    refine ⟨τ, hδW ?_, fun c hc hcQ => ?_⟩
    · exact (dist_pi_lt_iff hδ).2 hτ
    · have h : X.map ∘ e τ ∘ c = x ∘ fun k => en ⟨c k, hcQ k⟩ := funext fun k => by
        have h1 : q (en ⟨c k, hcQ k⟩) = c k := by simp [q]
        exact (congrArg (X.map ∘ e τ) h1.symm).trans ((congrArg X.map
          ((heq τ _ (Finset.mem_univ _)).trans (hτy _))).trans (hyx _))
      exact h ▸ hgen _ fun k l hkl => hc (congrArg Subtype.val (en.injective hkl))

end FurtherProofs.ContactClass
