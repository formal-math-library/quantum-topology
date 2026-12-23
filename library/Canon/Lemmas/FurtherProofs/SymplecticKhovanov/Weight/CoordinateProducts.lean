/-
Products of manifolds with complex coordinates that have simple poles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductTarget

/-!
# Products and coordinates with poles

Let a manifold be covered by two parts with complex coordinates, of which one has simple poles.  So
is its product with a closed complex submanifold of a vector space, with joined charts.

## Main results

* `SymplecticKhovanov.IsProperPart.prodMap`: products of closed parts.
* `SymplecticKhovanov.HasPoleCoordinates.prodMap`: products with a closed submanifold.
* `SymplecticKhovanov.HasPoleCoordinates.totalSpace`: products with planes and the pair of planes.
-/

open FarFloer.Sutured Filter Function HeegaardFloer SeidelSmith Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The part of a compact set that a continuous map sends to a closed set is compact. -/
theorem isCompact_inter_preimage_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set X} {K : Set Y} {f : X → Y} (hC : IsCompact C)
    (hf : ContinuousOn f C) (hK : IsClosed K) : IsCompact (C ∩ f ⁻¹' K) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have h1 := (hK.preimage (continuousOn_iff_continuous_domRestrict.1 hf)).isCompact.image
    continuous_subtype_val
  convert h1 using 1
  ext x
  simp [and_comm]

variable {d n : ℕ} {X B : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

section Part

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {U : Set X} {U' : Set B} {f : X → W} {g : B → W'}

/-- The derivative of a product of maps, with joined charts. -/
theorem derivAt_prodMap_joined {p : X × B}
    (hf : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) f p.1)
    (hg : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, W') g p.2) (v : Fin d → ℂ) (t : Fin n → ℂ) :
    derivAt (Prod.map f g) p (joinEquiv d n (v, t)) = (derivAt f p.1 v, derivAt g p.2 t) :=
  (derivAt_prodMk (hf.comp p (hasMFDerivAt_joinFst p).mdifferentiableAt)
    (hg.comp p (hasMFDerivAt_joinSnd p).mdifferentiableAt) _).trans
      (congrArg₂ Prod.mk (derivAt_comp_fst v t hf) (derivAt_comp_snd v t hg))

theorem IsProperPart.mdifferentiableAt (h : IsProperPart (E := Fin d → ℂ) U f) {x : X}
    (hx : x ∈ U) : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) f x :=
  ((h.contMDiffOn x hx).contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

/-- **Products of closed parts** are closed, with joined charts. -/
theorem IsProperPart.prodMap (h : IsProperPart (E := Fin d → ℂ) U f)
    (h' : IsProperPart (E := Fin n → ℂ) U' g) :
    IsProperPart (E := Fin (d + n) → ℂ) (U ×ˢ U') (Prod.map f g) where
  isOpen := h.isOpen.prod h'.isOpen
  contMDiffOn := (h.contMDiffOn.comp (contMDiff_fst.comp contMDiff_ofJoined).contMDiffOn
    fun p hp => hp.1).prodMk_space (h'.contMDiffOn.comp
      (contMDiff_snd.comp contMDiff_ofJoined).contMDiffOn fun p hp => hp.2)
  injOn p hp q hq h0 := Prod.ext (h.injOn hp.1 hq.1 (congrArg Prod.fst h0))
    (h'.injOn hp.2 hq.2 (congrArg Prod.snd h0))
  injective_mfderiv p hp v w hvw := by
    obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    obtain ⟨⟨w, s⟩, rfl⟩ := (joinEquiv d n).surjective w
    have key := derivAt_prodMap_joined (h.mdifferentiableAt hp.1) (h'.mdifferentiableAt hp.2)
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((key v t).symm.trans (hvw.trans (key w s)))
    rw [h.injective_mfderiv p.1 hp.1 h1, h'.injective_mfderiv p.2 hp.2 h2]
  isCompact_preimage K hK := by
    have h1 := (h.isCompact_preimage _ (hK.image continuous_fst)).prod
      (h'.isCompact_preimage _ (hK.image continuous_snd))
    convert isCompact_inter_preimage_of_continuousOn (f := Prod.map f g) h1
      ((h.contMDiffOn.continuousOn.mono inter_subset_left).prodMap
        (h'.contMDiffOn.continuousOn.mono inter_subset_left)) hK.isClosed using 1
    ext p
    exact ⟨fun hp => ⟨⟨⟨hp.1.1, _, hp.2, rfl⟩, ⟨hp.1.2, _, hp.2, rfl⟩⟩, hp.2⟩,
      fun hp => ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2⟩⟩

end Part

variable {F F' G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F']
  [NormedSpace ℂ F'] [NormedAddCommGroup G] [NormedSpace ℂ G] {Φ : X → F} {ℓ : F →L[ℂ] ℂ}
  {U : Set X} {f : X → ℂ} {Ψ : X → F'} {g : B → G}

/-- **Products with a closed complex submanifold** have coordinates of the same kind. -/
theorem HasPoleCoordinates.prodMap (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ)
    (hf : ContinuousOn f U) (hg : IsProperPart (E := Fin n → ℂ) univ g)
    (hgI : ∀ (b : B) (v : Fin n → ℂ), derivAt g b (Complex.I • v) = Complex.I • derivAt g b v) :
    HasPoleCoordinates (d := d + n) (Prod.map Φ g) (ℓ.comp (ContinuousLinearMap.fst ℂ F G))
      (Prod.fst ⁻¹' U) (f ∘ Prod.fst) (Prod.map Ψ g) where
  outer := by
    have h1 := h.outer.prodMap hg
    rw [prod_univ] at h1
    exact h1
  inner := by
    have h1 := h.inner.prodMap hg
    rw [prod_univ] at h1
    exact h1
  outer_smul p hp v := by
    obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    have key := derivAt_prodMap_joined (h.outer.mdifferentiableAt hp)
      (hg.mdifferentiableAt (mem_univ p.2))
    rw [← joinEquiv_smul]
    exact (key _ _).trans ((Prod.ext (h.outer_smul p.1 hp v) (hgI p.2 t)).trans
      (congrArg (Complex.I • ·) (key v t)).symm)
  inner_smul p hp v := by
    obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    have key := derivAt_prodMap_joined (h.inner.mdifferentiableAt hp)
      (hg.mdifferentiableAt (mem_univ p.2))
    rw [← joinEquiv_smul]
    exact (key _ _).trans ((Prod.ext (h.inner_smul p.1 hp v) (hgI p.2 t)).trans
      (congrArg (Complex.I • ·) (key v t)).symm)
  apply_eq_inv p hp := h.apply_eq_inv p.1 hp
  apply_eq_zero p hp := h.apply_eq_zero p.1 hp
  exists_norm_mul_le p hp h0 := by
    obtain ⟨C, hC⟩ := h.exists_norm_mul_le p.1 hp h0
    have h1 : ContinuousAt (fun q : X × B => ‖f q.1‖ * ‖g q.2‖) p :=
      (((hf.continuousAt (h.inner.isOpen.mem_nhds hp)).comp continuousAt_fst).norm).mul
        (((hg.contMDiffOn.continuousOn.continuousAt univ_mem).comp continuousAt_snd).norm)
    refine ⟨max C (‖f p.1‖ * ‖g p.2‖ + 1), ?_⟩
    filter_upwards [continuousAt_fst.eventually hC, h1.eventually_le_const (lt_add_one _)]
      with q hq hq' h0
    refine (mul_max_of_nonneg _ _ (norm_nonneg _)).trans_le (max_le_max (hq h0) hq')

/-- A map on a smooth manifold whose domain is closed in a vector space. -/
theorem isProperPart_univ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : B → W}
    (he : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, W) ∞ e) (hec : Topology.IsClosedEmbedding e)
    (hed : ∀ b, Injective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, W) e b)) :
    IsProperPart (E := Fin n → ℂ) univ e where
  isOpen := isOpen_univ
  contMDiffOn := he.contMDiffOn
  injOn := hec.injective.injOn
  injective_mfderiv b _ := hed b
  isCompact_preimage K hK := by
    rw [univ_inter]
    exact hec.isCompact_preimage hK

/-- The coordinates of the plane are complex linear. -/
theorem derivAt_planeEmbedding_smul (ζ : puncturedPlane) (v : Fin 1 → ℂ) :
    derivAt planeEmbedding ζ (Complex.I • v) = Complex.I • derivAt planeEmbedding ζ v := by
  have h1 : DifferentiableAt ℂ (fun w : Fin 1 → ℂ => (w 0, (w 0 + Complex.I)⁻¹)) ζ.1 :=
    (differentiableAt_apply 0 _).prodMk
      (((differentiableAt_apply 0 _).add_const _).inv (add_I_ne_zero ζ))
  have h2 : derivAt planeEmbedding ζ =
      (fderiv ℂ (fun w : Fin 1 → ℂ => (w 0, (w 0 + Complex.I)⁻¹)) ζ.1).restrictScalars ℝ :=
    (mfderiv_comp_opens_val (E := Fin 1 → ℂ) puncturedPlane (fun w : Fin 1 → ℂ =>
      (w 0, (w 0 + Complex.I)⁻¹)) ζ).trans
        (mfderiv_eq_fderiv.trans (h1.hasFDerivAt.restrictScalars ℝ).fderiv)
  rw [h2]
  exact (fderiv ℂ (fun w : Fin 1 → ℂ => (w 0, (w 0 + Complex.I)⁻¹)) ζ.1).map_smul Complex.I v

/-- The pair of planes is a closed submanifold. -/
theorem isProperPart_planePair : IsProperPart (E := Fin (1 + 1) → ℂ) (univ : Set PlanePair)
    (Prod.map planeEmbedding planeEmbedding) := by
  have h := isProperPart_univ contMDiff_planeEmbedding isClosedEmbedding_planeEmbedding
    injective_mfderiv_planeEmbedding
  have h1 := h.prodMap h
  rwa [univ_prod_univ] at h1

/-- Its coordinates are complex linear. -/
theorem derivAt_planePair_smul (ζ : PlanePair) (v : Fin (1 + 1) → ℂ) :
    derivAt (Prod.map planeEmbedding planeEmbedding) ζ (Complex.I • v) =
      Complex.I • derivAt (Prod.map planeEmbedding planeEmbedding) ζ v := by
  obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv 1 1).surjective v
  have hd (ζ : puncturedPlane) : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ × ℂ) planeEmbedding ζ :=
    contMDiff_planeEmbedding.mdifferentiableAt (by simp)
  have key := derivAt_prodMap_joined (p := ζ) (hd ζ.1) (hd ζ.2)
  rw [← joinEquiv_smul]
  exact (key _ _).trans ((Prod.ext (derivAt_planeEmbedding_smul ζ.1 v)
    (derivAt_planeEmbedding_smul ζ.2 t)).trans (congrArg (Complex.I • ·) (key v t)).symm)

/-- **The total space** of the discs with poles: products with some planes and the pair of
planes. -/
theorem HasPoleCoordinates.totalSpace (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ)
    (hf : ContinuousOn f U) (N : ℕ) :
    ∃ ℓ' : (F × (Fin N → ℂ)) × ((ℂ × ℂ) × (ℂ × ℂ)) →L[ℂ] ℂ,
      HasPoleCoordinates (d := d + N + (1 + 1)) (X := (X × (Fin N → ℂ)) × PlanePair)
        (Prod.map (Prod.map Φ id) (Prod.map planeEmbedding planeEmbedding)) ℓ' {p | p.1.1 ∈ U}
        (fun p => f p.1.1) (Prod.map (Prod.map Ψ id) (Prod.map planeEmbedding planeEmbedding)) := by
  have hid := isProperPart_univ (n := N) (e := (id : (Fin N → ℂ) → Fin N → ℂ)) contMDiff_id
    Topology.IsClosedEmbedding.id fun z => by
      rw [mfderiv_id]
      exact injective_id
  refine ⟨_, (h.prodMap hf hid fun z v => ?_).prodMap (hf.comp continuousOn_fst fun p hp => hp)
    isProperPart_planePair derivAt_planePair_smul⟩
  rw [derivAt, mfderiv_id]
  rfl

end SymplecticKhovanov
