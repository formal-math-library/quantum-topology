/-
Isotopic families of circles have equivalent compression bodies.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FurtherNotions.CompressionBody.Isotopy
import Canon.Lemmas.FurtherNotions.CompressionBody.TubeUnique

/-!
# Isotopies of circles and compression bodies

Tubes of a circle are unique up to isotopy, so an isotopy of the surface that carries the circles
of one family to those of another one gives a diffeomorphism of the compression bodies.

## Main results

* `FurtherNotions.CompressionBody.isEquivalent_of_image_eq`: isotopies of the surface.
* `FurtherNotions.CompressionBody.isEquivalent_of_isSmoothCircleIsotopy`: isotopies of the circles.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions.CompressionBody

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {ι ι' : Type*} [Finite ι] {δ : ι → Circle → X}
  {δ' : ι' → Circle → X}

/-- **Isotopies of the surface extend over compression bodies** when they carry circles to
circles. -/
theorem isEquivalent_of_image_eq (C : CompressionBody δ) (C' : CompressionBody δ') (τ : ι ≃ ι')
    {L : Set X} (hL : IsCompact L) {D : ℝ → X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X} (hD : IsIsotopyOn L D)
    (h : ∀ i, D 1 '' range (δ i) = range (δ' (τ i))) : C.IsEquivalent C' := by
  classical
  cases nonempty_fintype ι
  have hT := C.isTubeFamily
  have hT' := C'.isTubeFamily
  have hcore : ∀ i, (range fun u => D 1 (C.tube i (u, 0))) = range fun u => C'.tube (τ i) (u, 0) :=
    fun i => by
      rw [hT'.range_core, ← h, ← hT.range_core, ← range_comp]
      rfl
  have key : ∀ s : Finset ι, ∃ (K : Set X) (E : ℝ → X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X), IsCompact K ∧
      (∀ k ∉ s, Disjoint K (range (C'.tube (τ k)))) ∧ IsIsotopyOn K E ∧
      ∀ i ∈ s, ∃ (c : Circle → Circle) (e r : ℝ), (c = id ∨ c = fun u => u⁻¹) ∧
        (e = 1 ∨ e = -1) ∧ 0 < r ∧
        ∀ u x, |x| < r → E 1 (D 1 (C.tube i (u, x))) = C'.tube (τ i) (c u, e * x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨∅, fun _ => Diffeomorph.refl _ _ _, isCompact_empty, fun _ _ => disjoint_bot_left,
        ⟨contMDiff_snd, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩,
        fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert k s hk ih =>
      obtain ⟨K, E, hK, hKd, hE, hEs⟩ := ih
      have hfix : ∀ u, E 1 (C'.tube (τ k) u) = C'.tube (τ k) u := fun u =>
        hE.apply_of_notMem 1 _ (disjoint_right.1 (hKd k hk) (mem_range_self _))
      have hk' : (range fun u => E 1 (D 1 (C.tube k (u, 0)))) =
          range fun u => C'.tube (τ k) (u, 0) := by
        rw [range_comp' (E 1), hcore, ← range_comp]
        exact congrArg range (funext fun u => hfix _)
      have hopen : IsOpen (range (C'.tube (τ k))) :=
        (hT'.isLocalDiffeomorph _).isOpen_range
      obtain ⟨E', K', c, e, r, hE', hE'', hE0, hK', hKV, hEK, hc, he, hr, hcE⟩ :=
        exists_diffeotopy_tube (J := 𝓘(ℝ, ℂ)) (c := fun p => E 1 (D 1 (C.tube k p)))
          (e := C'.tube (τ k))
          (fun p => ((hT.isLocalDiffeomorph k p).comp 𝓘(ℝ, ℂ) X
            ((D 1).isLocalDiffeomorph _)).comp 𝓘(ℝ, ℂ) X ((E 1).isLocalDiffeomorph _))
          ((E 1).injective.comp ((D 1).injective.comp (hT.injective k)))
          (hT'.isLocalDiffeomorph _) (hT'.injective _) hk' hopen fun u => by
            obtain ⟨v, hv⟩ := hk'.subset (mem_range_self u)
            exact ⟨_, hv⟩
      refine ⟨K ∪ K', fun t => (E t).trans (E' t), hK.union hK', fun l hl => ?_,
        hE.comp ⟨hE', hE'', hE0, hEK⟩, fun i hi => ?_⟩
      · rw [Finset.mem_insert, not_or] at hl
        exact (hKd l hl.2).union_left
          ((hT'.disjoint fun h => hl.1 (τ.injective h.symm)).mono_left hKV)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ⟨c, e, r, hc, he, hr, hcE⟩
        · obtain ⟨c, e, r, hc, he, hr, hcE⟩ := hEs i hi
          refine ⟨c, e, r, hc, he, hr, fun u x hx => ?_⟩
          rw [Diffeomorph.coe_trans, comp_apply, hcE u x hx]
          have hki : τ k ≠ τ i := fun h => hk (τ.injective h ▸ hi)
          exact hEK 1 _ fun hmem => disjoint_left.1 (hT'.disjoint hki) (hKV hmem) (mem_range_self _)
  obtain ⟨K, E, hK, -, hE, hEs⟩ := key Finset.univ
  exact isEquivalent_of_isotopy C C' τ (hL.union hK) (hD.comp hE) fun i => hEs i (Finset.mem_univ i)

/-- Compression bodies of the same circles are equivalent, whatever the tubes. -/
theorem isEquivalent_of_range_eq (C : CompressionBody δ) (C' : CompressionBody δ') (τ : ι ≃ ι')
    (h : ∀ i, range (δ i) = range (δ' (τ i))) : C.IsEquivalent C' :=
  isEquivalent_of_image_eq C C' τ isCompact_empty (D := fun _ => Diffeomorph.refl _ _ _)
    ⟨contMDiff_snd, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩
    fun i => (image_id _).trans (h i)

omit [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [Finite ι] in
/-- The circles of a compression body are different. -/
theorem injective_range (C : CompressionBody δ) : Injective fun i => range (δ i) := fun i k h => by
  by_contra hik
  have hsub : ∀ l, range (δ l) ⊆ range (C.tube l) := fun l => by
    rw [← C.isTubeFamily.range_core]
    exact range_comp_subset_range _ (C.tube l)
  have h1 : δ i 1 ∈ range (δ k) := h.subset (mem_range_self 1)
  exact disjoint_left.1 (C.isTubeFamily.disjoint hik) (hsub i (mem_range_self 1)) (hsub k h1)

/-- **Isotopic circles have equivalent compression bodies.** -/
theorem isEquivalent_of_isSmoothCircleIsotopy {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [SigmaCompactSpace X] {n m : ℕ} {γ : Fin n → Circle → X}
    {γ' : Fin m → Circle → X} (C : CompressionBody γ) (C' : CompressionBody γ')
    (h : FloerAnalysis.IsSmoothCircleIsotopy ∅ γ γ') : C.IsEquivalent C' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨F, hF, h0, h1, hFt⟩ := h
  have hK : IsCompact (⋃ i, F i '' Icc 0 1 ×ˢ univ) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_univ).image (hF i).continuous
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, Disjoint (range fun u => F i (t, u)) (interior L)ᶜ := by
    intro t ht i
    rw [disjoint_compl_right_iff_subset]
    rintro _ ⟨u, rfl⟩
    exact hKL (mem_iUnion.2 ⟨i, ⟨(t, u), ⟨ht, mem_univ u⟩, rfl⟩⟩)
  obtain ⟨D, hD, hD', hD0, hDL, hDγ⟩ :=
    FloerAnalysis.BP.exists_diffeotopy_of_isSmoothCircleIsotopy isOpen_interior.isClosed_compl hL
      (by rw [compl_compl]; exact interior_subset)
      ⟨F, hF, h0, h1, fun t ht => ⟨fun i => ⟨((hFt t ht).1 i).1, hd t ht i⟩, (hFt t ht).2⟩⟩
  have hi : Injective fun i => D 1 '' range (γ i) :=
    (D 1).injective.image_injective.comp C.injective_range
  refine isEquivalent_of_image_eq C C' (((Equiv.ofInjective _ hi).trans
    (Equiv.setCongr hDγ)).trans (Equiv.ofInjective _ C'.injective_range).symm) hL
    ⟨hD, hD', hD0, fun s x hx => hDL s x fun h => hx (interior_subset h)⟩ fun i => ?_
  exact (Equiv.apply_ofInjective_symm C'.injective_range
    (Equiv.setCongr hDγ (Equiv.ofInjective _ hi i))).symm

end FurtherNotions.CompressionBody

end
