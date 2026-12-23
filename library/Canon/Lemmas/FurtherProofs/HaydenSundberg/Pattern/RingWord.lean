/-
The words of loops off a knot with its rings.
-/
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.CocycleLoop
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.RingGroup
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingLink

/-!
# Words of loops off a knot with its rings

The rings of a knot bound disjoint flat discs.  The crossings of a loop with some of the discs give a
homomorphism from the group of the link onto a free group.  It kills exactly the meridians of the
knot and of the other rings.

## Main results

* `FurtherProofs.HaydenSundberg.exists_wordHom`
-/

noncomputable section

open Set Metric Topology Function FundamentalGroup
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

namespace FurtherProofs.HaydenSundberg

section Sites

variable {M ι ι' H : Type*} {κ : ι → ℂ × ℝ → M} [Group H] [TopologicalSpace M]

/-- Sites of twists have disjoint discs. -/
theorem IsTwistSites.isDiscSites {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    (hκ : IsTwistSites I κ) : IsDiscSites κ where
  isOpenEmbedding i :=
    (hκ.isLocalDiffeomorph i).isLocalHomeomorph.isOpenEmbedding_of_injective (hκ.injective i)
  disjoint _ _ hij := (hκ.disjoint hij).mono (image_mono flatDisc_subset_twistCylinder)
    (image_mono flatDisc_subset_twistCylinder)

/-- Some of the sites. -/
theorem IsDiscSites.comp (hκ : IsDiscSites κ) {e : ι' → ι} (he : Injective e) :
    IsDiscSites (κ ∘ e) where
  isOpenEmbedding i := hκ.isOpenEmbedding (e i)
  disjoint _ _ hij := hκ.disjoint (he.ne hij)

/-- The crossings with some of the discs, as crossings with all discs. -/
theorem IsCrossingCocycle.of_comp {e : ι' → ι} (he : Injective e) {x : ι → H}
    (hx : ∀ i ∉ range e, x i = 1) {Ψ : ∀ a b : M, Path a b → H}
    (hΨ : IsCrossingCocycle (κ ∘ e) (x ∘ e) Ψ) : IsCrossingCocycle κ x Ψ where
  isCocycleOn := hΨ.isCocycleOn.mono (compl_subset_compl.2
    (iUnion_subset fun j => subset_iUnion (fun i => κ i '' twistCircle) (e j)))
  eq_one p hp := hΨ.eq_one p fun t h => hp t (mem_iUnion.2 ((mem_iUnion.1 h).elim fun j hj => ⟨e j, hj⟩))
  eq_sideLabel i a b p hp := by
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      refine hΨ.eq_sideLabel j p fun t => ⟨(hp t).1, fun h => (hp t).2 ?_⟩
      obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨e k, he.ne hk, hk'⟩
    · rw [hΨ.eq_one p fun t h => (hp t).2 ?_]
      · simp [sideLabel, hx i hi]
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact mem_iUnion₂.2 ⟨e k, fun h => hi ⟨k, h⟩, hk⟩

end Sites

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]

/-- **Filling components** between sets that are complements of components: the inclusion is onto on
fundamental groups, and homomorphisms that kill the meridians factor. -/
theorem map_inclusion_of_eq [PathConnectedSpace N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}
    (T : Knot.Tube L) {S S' : Finset (Fin n)} (hS : S' ⊆ S) {V W : Set N}
    (hV : V = L.complementOf S) (hW : W = L.complementOf S') (j : C(V, W))
    (hj : ∀ x, (j x : N) = x) (x : V) : Surjective (FundamentalGroup.map j x) ∧
      ∀ {G : Type*} [Group G] (φ : FundamentalGroup V x →* G), (∀ i ∈ S, i ∉ S' →
        ∀ γ : C(Circle, V), (∀ z, (γ z : N) = T i (0, z)) → KillsLoop φ γ) →
          ∃ ψ : FundamentalGroup W (j x) →* G, ψ.comp (FundamentalGroup.map j x) = φ := by
  subst hV hW
  obtain rfl : j = L.inclusionOf hS := ContinuousMap.ext fun y => Subtype.ext (hj y)
  exact ⟨T.map_inclusionOf_surjective hS x, fun φ hφ =>
    T.exists_monoidHom_comp_map_inclusionOf hS φ fun i hi hi' =>
      hφ i hi hi' (T.meridianOf S i) fun _ => rfl⟩

variable {r k : ℕ} {κ : Fin r → ℂ × ℝ → N} {K : Knot.Link (𝓡 3) N 1} (hκ : IsTwistSites (𝓡 3) κ)
  (hK : Disjoint K.carrier (twistCircles κ))

/-- The complement of some of the rings. -/
theorem compl_twistCircles_comp (e : Fin k ↪ Fin r) : (twistCircles (κ ∘ e))ᶜ =
    ((ringLink hκ hK).complementOf (Finset.univ.map (e.trans (Fin.succEmb r))) : Set N) := by
  ext x
  show x ∉ twistCircles (κ ∘ e) ↔ x ∈ (ringLink hκ hK).complementOf _
  rw [Knot.Link.mem_complementOf]
  constructor
  · intro h i hi t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact h (mem_iUnion.2 ⟨j, _, ⟨(Circle.exp t).norm_coe, rfl⟩, ht⟩)
  · intro h hx
    obtain ⟨j, ⟨w, _⟩, ⟨hw, rfl⟩, hp⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    refine h (e j).succ (Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩) t ?_
    rw [ringLink_succ, ht]
    exact hp

/-- **Words of loops.**  The crossings with the discs of some of the rings give a homomorphism from
the group of the link onto the free group.  Its kernel lies in every normal subgroup that contains
the meridians of the knot and of the other rings. -/
theorem exists_wordHom [SimplyConnectedSpace N] (T : Knot.Tube (ringLink hκ hK)) (e : Fin k ↪ Fin r)
    {Ψ : ∀ a b : N, Path a b → FreeGroup (Fin k)}
    (hΨ : IsCrossingCocycle (κ ∘ e) FreeGroup.of Ψ) (y : (ringLink hκ hK).complement) :
    ∃ F : FundamentalGroup (ringLink hκ hK).complement y →* FreeGroup (Fin k),
      Surjective F ∧ (∀ (γ : C(Circle, (ringLink hκ hK).complement)) g, RepresentsLoop g γ →
        IsConj (F g) (VanKampen.segOn Ψ (fun s => (γ (Circle.exp s) : N)) 0 (2 * Real.pi))⁻¹) ∧
      ∀ (Q : Subgroup (FundamentalGroup (ringLink hκ hK).complement y)) [Q.Normal],
        (∀ i, (∀ j, i ≠ (e j).succ) → ∀ γ : C(Circle, (ringLink hκ hK).complement),
          (∀ z, (γ z : N) = T i (0, z)) → ∀ g, RepresentsLoop g γ → g ∈ Q) → F.ker ≤ Q := by
  have hW := compl_twistCircles_comp hκ hK e
  have hV : ((ringLink hκ hK).complement : Set N) = (ringLink hκ hK).complementOf Finset.univ := by
    rw [Knot.Link.complementOf_univ]
  have hmem : ∀ z : (ringLink hκ hK).complement, (z : N) ∈ (twistCircles (κ ∘ e))ᶜ := fun z =>
    hW.symm.subset ((ringLink hκ hK).complementOf_anti (Finset.subset_univ _) (hV.subset z.2))
  obtain ⟨F, hF, hFγ⟩ := hΨ.isCocycleOn.exists_monoidHom_isConj
    (⟨Subtype.val, continuous_subtype_val⟩ : C((ringLink hκ hK).complement, N)) hmem y
  let j : C((ringLink hκ hK).complement, ↥(twistCircles (κ ∘ e))ᶜ) :=
    ⟨fun z => ⟨z, hmem z⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨F₀, hF₀, -⟩ := hΨ.isCocycleOn.exists_monoidHom_isConj
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(twistCircles (κ ∘ e))ᶜ, N)) Subtype.prop (j y)
  have hb : Bijective F₀ := hΨ.bijective (hκ.isDiscSites.comp e.injective) hF₀
  have hFj : ∀ g, F g = F₀ (FundamentalGroup.map j y g) := fun g => by
    induction g using Quotient.inductionOn with | _ l =>
    exact (hF l).trans (hF₀ (l.map j.continuous)).symm
  obtain ⟨hs, hfac⟩ := map_inclusion_of_eq T (Finset.subset_univ _) hV hW j (fun _ => rfl) y
  refine ⟨F, fun w => ?_, hFγ, fun Q _ hQ g hg => ?_⟩
  · obtain ⟨g, hg⟩ := (hb.surjective.comp hs) w
    exact ⟨g, (hFj g).trans hg⟩
  · obtain ⟨ψ, hψ⟩ := hfac (QuotientGroup.mk' Q) fun i _ hi γ hγ g hg =>
      (QuotientGroup.eq_one_iff g).2 (hQ i (fun j hj => hi
        (Finset.mem_map.2 ⟨j, Finset.mem_univ j, hj.symm⟩)) γ hγ g hg)
    have h1 : FundamentalGroup.map j y g = 1 :=
      hb.injective (((hFj g).symm.trans hg).trans (map_one F₀).symm)
    refine (QuotientGroup.eq_one_iff g).1 ((DFunLike.congr_fun hψ g).symm.trans ?_)
    rw [MonoidHom.comp_apply, h1, map_one]

end FurtherProofs.HaydenSundberg

end
