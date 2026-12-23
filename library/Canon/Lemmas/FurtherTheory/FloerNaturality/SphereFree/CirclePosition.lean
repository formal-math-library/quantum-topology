/-
Moving the crossing points of two systems of circles into general position along one system.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Chains
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.CirclePush
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.InfiniteSets

/-!
# General position by pushes along circles

Let a set `C`, such as the union of a second system of circles, meet disjoint smooth circles on a
closed surface in finitely many points, and let a complex structure be given.  An isotopy of the
surface that is supported near these points and maps each of the circles to itself moves the points
so that any of them, as many as the genus, are in general position.

## Main results

* `FurtherTheory.FloerNaturality.MarkedSurface.exists_isotopy_isInGeneralPosition`
-/

open Set Function FloerAnalysis.Diag

open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {d : ℕ} {κ : Type*} [Finite κ] {a : κ → Circle → S}

/-- **Crossing points are moved into general position along the circles.** -/
theorem MarkedSurface.exists_isotopy_isInGeneralPosition (X : MarkedSurface S)
    (hS : Surface.IsOfType S d 0 0) (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hdis : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {C O : Set S}
    (hC : ((⋃ i, range (a i)) ∩ C).Finite) (hO : IsOpen O) (hCO : (⋃ i, range (a i)) ∩ C ⊆ O) :
    ∃ K ⊆ O, IsCompact K ∧ ∃ ψ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsIsotopyOn K ∅ ψ ∧
      (∀ t i, ψ t '' range (a i) = range (a i)) ∧
      ∀ c : Fin d → S, Injective c → (∀ k, c k ∈ (⋃ i, range (a i)) ∩ C) →
        IsInGeneralPosition (X.map ∘ ψ 1 ∘ c) := by
  classical
  have := hC.fintype
  set Q := (⋃ i, range (a i)) ∩ C
  obtain ⟨U, hU, hUdis⟩ := hC.t2_separation
  choose i u hu using fun q : Q => mem_iUnion.1 q.2.1
  -- disjoint neighbourhoods of the crossing points that meet one circle only
  have hN : ∀ q : Q, U q ∩ O ∩ ⋂ j ∈ ({i q}ᶜ : Set κ), (range (a j))ᶜ ∈ 𝓝 (a (i q) (u q)) :=
    fun q => by
      rw [hu]
      refine Filter.inter_mem (Filter.inter_mem ((hU q).2.mem_nhds (hU q).1)
        (hO.mem_nhds (hCO q.2))) ((Filter.biInter_mem (toFinite _)).2 fun j hj => ?_)
      exact (isCompact_range (ha j).isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
        fun h => disjoint_left.1 (hdis hj) h ⟨u q, hu q⟩
  choose K hKN hK φ hφ hφa hφq using fun q => exists_circlePush (ha (i q)) (u q) (hN q)
  simp only [hu] at hφq
  have hφr : ∀ q t j, φ q t '' range (a j) = range (a j) := fun q t j => by
    rcases eq_or_ne j (i q) with rfl | hj
    · exact hφa q t
    · exact EqOn.image_eq_self fun x hx => (hφ q).eq_of_notMem t x fun hxK =>
        mem_iInter₂.1 (hKN q hxK).2 j hj hx
  have hφU : ∀ (q : Q) t, φ q t q ∈ U q := fun q t => by
    by_contra h
    have h1 : φ q t q = q :=
      (φ q t).injective ((hφ q).eq_of_notMem t _ fun hK => h (hKN q hK).1.1)
    exact h (h1.symm ▸ (hU q).1)
  have hUK : ∀ q r : Q, q ≠ r → ∀ x ∈ U q, x ∉ K r := fun q r hqr x hx hxK =>
    disjoint_left.1 (hUdis q.2 r.2 (Subtype.coe_ne_coe.2 hqr)) hx (hKN r hxK).1.1
  obtain ⟨x, hx, hgen⟩ := exists_forall_isInGeneralPosition (X.finrank_holomorphicOneForms hS)
    fun q => (hφq q).image X.map.injective.injOn
  choose y hy hyx using hx
  choose τ hτ using hy
  -- the composite of the pushes
  have key : ∀ F : Finset Q, ∃ ψ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      IsIsotopyOn (⋃ q ∈ F, K q) ∅ ψ ∧ (∀ t j, ψ t '' range (a j) = range (a j)) ∧
        ∀ q ∈ F, ψ 1 q = y q := fun F => by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Diffeomorph.refl _ _ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩, fun _ _ => image_id _, fun q hq => by simp at hq⟩
    | insert r F hr ih =>
      obtain ⟨ψ, hψ, hψa, hψx⟩ := ih
      refine ⟨fun t => (ψ t).trans (φ r (t * τ r)), ⟨?_, fun z => ?_, fun t z hz => ?_,
        fun _ _ h => h.elim⟩, fun t j => ?_, fun q hq => ?_⟩
      · exact (hφ r).contMDiff.comp (((contDiff_id.mul contDiff_const).contMDiff.comp
          contMDiff_fst).prodMk hψ.contMDiff)
      · show φ r (0 * τ r) (ψ 0 z) = z
        rw [zero_mul, hψ.apply_zero, (hφ r).apply_zero]
      · rw [Finset.set_biUnion_insert, mem_union, not_or] at hz
        show φ r (t * τ r) (ψ t z) = z
        rw [hψ.eq_of_notMem t z hz.2, (hφ r).eq_of_notMem _ z hz.1]
      · rw [Diffeomorph.coe_trans, image_comp, hψa, hφr]
      · show φ r (1 * τ r) (ψ 1 q) = y q
        rw [one_mul]
        rcases eq_or_ne q r with rfl | hqr
        · rw [hψ.eq_of_notMem 1 q fun h => ?_]
          · exact hτ q
          · obtain ⟨q', hq', hqK⟩ := mem_iUnion₂.1 h
            exact hUK q q' (fun h => hr (h ▸ hq')) q (hU q).1 hqK
        · rw [hψx q ((Finset.mem_insert.1 hq).resolve_left hqr), ← hτ q]
          exact (hφ r).eq_of_notMem _ _ (hUK q r hqr _ (hφU q _))
  obtain ⟨ψ, hψ, hψa, hψx⟩ := key Finset.univ
  refine ⟨⋃ q, K q, iUnion_subset fun q y hy => (hKN q hy).1.2, isCompact_iUnion hK, ψ,
    by simpa using hψ, hψa, fun c hc hcQ => ?_⟩
  have h : X.map ∘ ψ 1 ∘ c = x ∘ fun k => ⟨c k, hcQ k⟩ := funext fun k =>
    (congrArg X.map (hψx ⟨c k, hcQ k⟩ (Finset.mem_univ _))).trans (hyx _)
  exact h ▸ hgen _ fun k l hkl => hc (congrArg Subtype.val hkl)

end FurtherTheory.FloerNaturality
